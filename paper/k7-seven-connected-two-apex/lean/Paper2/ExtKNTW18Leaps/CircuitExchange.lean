module

public import Paper2.ExtKNTW18Leaps.TerminalExchange
public import Paper2.ExtKNTW18Leaps.PrefixChain
import Paper2.ExtKNTW18Leaps.SourceSlide
public import Paper2.ExtKNTW18Leaps.FourCycle
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM06.Section5Splice
import GraphMinor.GM09.Section2c
import Mathlib.Combinatorics.Graph.Simple

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}
variable {F : L.CircuitFrame}

/-- Split a circuit spoke at a contact to be made a new circuit tip. -/
structure SpokeCut (F : L.CircuitFrame) (i : Fin 3) (a : V) where
  initial : Graph V E
  tail : Graph V E
  initial_path : IsGraphPathWithEnds (F.spoke i) initial (F.root i) a
  tail_path : IsGraphPathWithEnds (F.spoke i) tail a (F.tip i)
  overlap : V(initial) ∩ V(tail) = {a}
  cover : V(F.spoke i) = V(initial) ∪ V(tail)

theorem exists_spokeCut {i : Fin 3} {a : V} (ha : a ∈ V(F.spoke i)) :
    Nonempty (F.SpokeCut i a) := by
  obtain ⟨P, T, _, _, hP, hT, he, hi, _⟩ := (F.path i).1.exists_split_at ha
  exact ⟨⟨P, T, hP, hT, hi, he ▸ vertexSet_subgraphUnion (F.spoke i) P T⟩⟩

namespace SpokeCut

variable {i : Fin 3} {a : V} (D : F.SpokeCut i a)
include D

private theorem prefix_old_tip (h : F.tip i ∈ V(D.initial)) : F.tip i = a :=
  show F.tip i ∈ ({a} : Set V) from D.overlap ▸ ⟨h, D.tail_path.right_mem⟩

private theorem tail_ordinary {z : V} (hz : z ∈ V(D.tail)) (hf : z ∈ L.ordinaryFrame) : z = a := by
  have e := (F.path i).eq_left_of_mem_X (D.tail_path.le.vertexSet_mono hz) hf
  exact (show z ∈ ({a} : Set V) from D.overlap ▸ ⟨e.symm ▸ D.initial_path.left_mem, hz⟩)

private theorem tip_ordinary (h : F.tip i ∈ L.ordinaryFrame) : F.tip i = a :=
  D.tail_ordinary D.tail_path.right_mem h

end SpokeCut

/-- A path between two circuit spokes whose remaining vertices avoid the
ordinary frame, the circuit, and all three spokes. -/
structure SpokeBridge (F : L.CircuitFrame) (P : Graph V E) (a b : V) : Prop where
  path : IsGraphPathWithEnds S.G P a b
  ordinary : V(P) ∩ L.ordinaryFrame ⊆ {a, b}
  circuit : V(P) ∩ V(F.cycle) ⊆ {a, b}
  spokes : ∀ i, V(P) ∩ V(F.spoke i) ⊆ {a, b}

namespace SpokeBridge

variable {P : Graph V E} {a b : V} (Q : F.SpokeBridge P a b)
include Q

private theorem left_contact {i j : Fin 3} (hij : i ≠ j) (hb : b ∈ V(F.spoke j))
    {z : V} (hp : z ∈ V(P)) (hz : z ∈ V(F.spoke i)) : z = a :=
  (Q.spokes i ⟨hp, hz⟩).resolve_right fun e => Set.disjoint_left.mp (F.disjoint hij) hz (e.symm ▸ hb)

private theorem right_contact {i j : Fin 3} (hij : i ≠ j) (ha : a ∈ V(F.spoke i))
    {z : V} (hp : z ∈ V(P)) (hz : z ∈ V(F.spoke j)) : z = b :=
  (Q.spokes j ⟨hp, hz⟩).resolve_left fun e => Set.disjoint_left.mp (F.disjoint hij) (e.symm ▸ ha) hz

private theorem disjoint_other {i j t : Fin 3} (hit : i ≠ t) (hjt : j ≠ t)
    (ha : a ∈ V(F.spoke i)) (hb : b ∈ V(F.spoke j)) : Disjoint V(P) V(F.spoke t) := by
  refine Set.disjoint_left.mpr fun z hz ht => ?_
  rcases Q.spokes t ⟨hz, ht⟩ with rfl | rfl
  · exact Set.disjoint_left.mp (F.disjoint hit) ha ht
  · exact Set.disjoint_left.mp (F.disjoint hjt) hb ht

end SpokeBridge

private theorem edges_disjoint_of_point_overlap {P B : Graph V E} {t : V}
    (hs : S.G.Simple) (hP : P ≤ S.G) (hB : B ≤ S.G) (h : V(P) ∩ V(B) ⊆ {t}) :
    Disjoint E(P) E(B) := by
  refine Set.disjoint_left.mpr fun e heP heB => ?_
  obtain ⟨x, y, hxy⟩ := P.exists_isLink_of_mem_edgeSet heP
  obtain ⟨u, v, huv⟩ := B.exists_isLink_of_mem_edgeSet heB
  have heq := (hxy.mono hP).eq_and_eq_or_eq_and_eq (huv.mono hB)
  have hx := h ⟨hxy.left_mem, heq.elim (fun e => e.1.symm ▸ huv.left_mem) (fun e => e.1.symm ▸ huv.right_mem)⟩
  have hy := h ⟨hxy.right_mem, heq.elim (fun e => e.2.symm ▸ huv.right_mem) (fun e => e.2.symm ▸ huv.left_mem)⟩
  exact hs.toLoopless.not_isLoopAt _ _ ((hx.trans hy.symm) ▸ hxy.mono hP)

/-- The new circuit keeps one old arc between the two tips. The other
arc consists of the bridge and the two spoke tails released by cutting
the spokes at the bridge ends. -/
def exchangeCircuit {i j : Fin 3} {a b : V} (A : F.SpokeCut i a) (B : F.SpokeCut j b)
    (P K : Graph V E) : Graph V E :=
  subgraphUnion S.G K (subgraphUnion S.G (subgraphUnion S.G A.tail P) B.tail)

private theorem exchange_is_circuit {i j : Fin 3} {a b : V} {P K : Graph V E}
    (A : F.SpokeCut i a) (B : F.SpokeCut j b)
    (hs : S.G.Simple) (hij : i ≠ j) (ha : a ≠ F.tip i)
    (hP : F.SpokeBridge P a b)
    (hK : IsGraphPathWithEnds F.cycle K (F.tip i) (F.tip j)) :
    IsGraphCircuit S.G (exchangeCircuit A B P K) := by
  let haS := A.initial_path.le.vertexSet_mono A.initial_path.right_mem
  let hbS := B.initial_path.le.vertexSet_mono B.initial_path.right_mem
  have haC : a ∉ V(F.cycle) := fun h => ha ((F.path i).eq_right_of_mem_Y haS h)
  have hAi := A.tail_path.mono (F.path i).1.le
  have hBj := B.tail_path.mono (F.path j).1.le
  have hAiP : V(A.tail) ∩ V(P) = {a} :=
    subset_antisymm (fun _ hz => hP.left_contact hij hbS hz.2 (A.tail_path.le.vertexSet_mono hz.1))
      (singleton_subset_iff.mpr ⟨A.tail_path.left_mem, hP.path.left_mem⟩)
  have hT := hAi.symm.subgraphUnion hP.path hAiP
  have hTj : V(subgraphUnion S.G A.tail P) ∩ V(B.tail) = {b} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr hP.path.right_mem, B.tail_path.left_mem⟩)
    rintro z ⟨ht | hp, hb⟩
    · exact (Set.disjoint_left.mp (F.disjoint hij) (A.tail_path.le.vertexSet_mono ht)
        (B.tail_path.le.vertexSet_mono hb)).elim
    · exact hP.right_contact hij haS hp (B.tail_path.le.vertexSet_mono hb)
  have hD := hT.subgraphUnion hBj hTj
  have hBc {z : V} (hz : z ∈ V(P)) (hc : z ∈ V(F.cycle)) : z = F.tip j := by
    rcases hP.circuit ⟨hz, hc⟩ with rfl | rfl
    · exact (haC hc).elim
    · exact (F.path j).eq_right_of_mem_Y hbS hc
  have hI : V(K) ∩ V(subgraphUnion S.G (subgraphUnion S.G A.tail P) B.tail) =
      {F.tip i, F.tip j} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, (hi | hp) | hj⟩
      · exact Or.inl ((F.path i).eq_right_of_mem_Y (A.tail_path.le.vertexSet_mono hi) (hK.le.vertexSet_mono hz))
      · exact Or.inr (hBc hp (hK.le.vertexSet_mono hz))
      · exact Or.inr ((F.path j).eq_right_of_mem_Y (B.tail_path.le.vertexSet_mono hj) (hK.le.vertexSet_mono hz))
    · rintro z (rfl | rfl)
      · exact ⟨hK.left_mem, Or.inl (Or.inl A.tail_path.right_mem)⟩
      · exact ⟨hK.right_mem, Or.inr B.tail_path.right_mem⟩
  have hKle := hK.le.trans F.circuit.1
  have hE : Disjoint E(subgraphUnion S.G (subgraphUnion S.G A.tail P) B.tail) E(K) := by
    rw [edgeSet_subgraphUnion hT.le hBj.le, edgeSet_subgraphUnion hAi.le hP.path.le]
    exact ((edges_disjoint_of_point_overlap hs hAi.le hKle (t := F.tip i)
      (fun _ h => (F.path i).eq_right_of_mem_Y (A.tail_path.le.vertexSet_mono h.1) (hK.le.vertexSet_mono h.2))).union_left
      (edges_disjoint_of_point_overlap hs hP.path.le hKle (t := F.tip j)
        (fun _ h => hBc h.1 (hK.le.vertexSet_mono h.2)))).union_left
      (edges_disjoint_of_point_overlap hs hBj.le hKle (t := F.tip j)
        (fun _ h => (F.path j).eq_right_of_mem_Y (B.tail_path.le.vertexSet_mono h.1) (hK.le.vertexSet_mono h.2)))
  exact isGraphCircuit_subgraphUnion (hK.mono F.circuit.1) hD (F.tip_injective.ne hij) hI hE.symm

/-- Absorb a bridge between two circuit spokes by cutting both spokes
at its ends. The retained arc contains the third tip, and each released
tail lies wholly on the replacement circuit. -/
theorem exchange_spokes_frame {i j : Fin 3} {a b : V} {P K : Graph V E}
    (A : F.SpokeCut i a) (B : F.SpokeCut j b)
    (hs : S.G.Simple) (hij : i ≠ j) (ha : a ≠ F.tip i)
    (hP : F.SpokeBridge P a b)
    (hK : IsGraphPathWithEnds F.cycle K (F.tip i) (F.tip j))
    (hkeep : ∀ t, t ≠ i → t ≠ j → F.tip t ∈ V(K)) :
    ∃ F' : L.CircuitFrame,
      F'.cycle = exchangeCircuit A B P K ∧ F'.root = F.root ∧
      F'.tip i = a ∧ F'.tip j = b ∧ F'.spoke i = A.initial ∧ F'.spoke j = B.initial ∧
      (∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t) ∧
      4 ≤ V(F'.cycle).ncard := by
  classical
  let C := exchangeCircuit A B P K
  have hC := exchange_is_circuit A B hs hij ha hP hK
  let t' := Function.update (Function.update F.tip i a) j b
  let p' := Function.update (Function.update F.spoke i A.initial) j B.initial
  have hai := A.initial_path.le.vertexSet_mono A.initial_path.right_mem
  have hbj := B.initial_path.le.vertexSet_mono B.initial_path.right_mem
  have hAi : IsFromToPathWithEnds S.G A.initial L.ordinaryFrame V(C) (F.root i) a := by
    refine ⟨A.initial_path.mono (F.path i).1.le,
      subset_antisymm (fun _ h => (F.path i).eq_left_of_mem_X (A.initial_path.le.vertexSet_mono h.1) h.2)
        (singleton_subset_iff.mpr ⟨A.initial_path.left_mem, (F.path i).left_mem_X⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨A.initial_path.right_mem,
        Or.inr (Or.inl (Or.inr hP.path.left_mem))⟩)⟩
    rintro z ⟨hz, hf | (hf | hf) | hf⟩
    · have e := (F.path i).eq_right_of_mem_Y (A.initial_path.le.vertexSet_mono hz) (hK.le.vertexSet_mono hf)
      exact e.trans (A.prefix_old_tip (e ▸ hz))
    · exact A.overlap ▸ ⟨hz, hf⟩
    · exact hP.left_contact hij hbj hf (A.initial_path.le.vertexSet_mono hz)
    · exact (Set.disjoint_left.mp (F.disjoint hij) (A.initial_path.le.vertexSet_mono hz)
        (B.tail_path.le.vertexSet_mono hf)).elim
  have hBj : IsFromToPathWithEnds S.G B.initial L.ordinaryFrame V(C) (F.root j) b := by
    refine ⟨B.initial_path.mono (F.path j).1.le,
      subset_antisymm (fun _ h => (F.path j).eq_left_of_mem_X (B.initial_path.le.vertexSet_mono h.1) h.2)
        (singleton_subset_iff.mpr ⟨B.initial_path.left_mem, (F.path j).left_mem_X⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨B.initial_path.right_mem,
        Or.inr (Or.inl (Or.inr hP.path.right_mem))⟩)⟩
    rintro z ⟨hz, hf | (hf | hf) | hf⟩
    · have e := (F.path j).eq_right_of_mem_Y (B.initial_path.le.vertexSet_mono hz) (hK.le.vertexSet_mono hf)
      exact e.trans (B.prefix_old_tip (e ▸ hz))
    · exact (Set.disjoint_left.mp (F.disjoint hij) (A.tail_path.le.vertexSet_mono hf)
        (B.initial_path.le.vertexSet_mono hz)).elim
    · exact hP.right_contact hij hai hf (B.initial_path.le.vertexSet_mono hz)
    · exact B.overlap ▸ ⟨hz, hf⟩
  have other_fromTo {t : Fin 3} (hti : t ≠ i) (htj : t ≠ j) :
      IsFromToPathWithEnds S.G (F.spoke t) L.ordinaryFrame V(C) (F.root t) (F.tip t) := by
    refine ⟨(F.path t).1, (F.path t).2.1, subset_antisymm ?_
      (singleton_subset_iff.mpr ⟨(F.path t).1.right_mem, Or.inl (hkeep t hti htj)⟩)⟩
    rintro z ⟨hz, hf | (hf | hf) | hf⟩
    · exact (F.path t).eq_right_of_mem_Y hz (hK.le.vertexSet_mono hf)
    · exact (Set.disjoint_left.mp (F.disjoint hti) hz (A.tail_path.le.vertexSet_mono hf)).elim
    · exact (Set.disjoint_left.mp (hP.disjoint_other hti.symm htj.symm hai hbj) hf hz).elim
    · exact (Set.disjoint_left.mp (F.disjoint htj) hz (B.tail_path.le.vertexSet_mono hf)).elim
  have hf' (t : Fin 3) : IsFromToPathWithEnds S.G (p' t) L.ordinaryFrame V(C) (F.root t) (t' t) := by
    rcases eq_or_ne t i with rfl | hti
    · simpa [p', t', hij] using hAi
    rcases eq_or_ne t j with rfl | htj
    · simpa [p', t'] using hBj
    simpa [p', t', hti, htj] using other_fromTo hti htj
  have hsub (t : Fin 3) : p' t ≤ F.spoke t := by
    rcases eq_or_ne t i with rfl | hti
    · simpa [p', hij] using A.initial_path.le
    rcases eq_or_ne t j with rfl | htj
    · simpa [p'] using B.initial_path.le
    simp [p', hti, htj]
  have ha_tip : t' i = a := by simp [t', hij]
  have hb_tip : t' j = b := by simp [t']
  have hc' : V(C) ∩ L.ordinaryFrame ⊆ range t' := by
    rintro z ⟨hz | (hz | hz) | hz, hf⟩
    · obtain ⟨t, rfl⟩ := F.cycle_contact ⟨hK.le.vertexSet_mono hz, hf⟩
      rcases eq_or_ne t i with rfl | hti
      · exact ⟨_, ha_tip.trans (A.tip_ordinary hf).symm⟩
      rcases eq_or_ne t j with rfl | htj
      · exact ⟨_, hb_tip.trans (B.tip_ordinary hf).symm⟩
      exact ⟨t, by simp [t', hti, htj]⟩
    · exact ⟨i, ha_tip.trans (A.tail_ordinary hz hf).symm⟩
    · rcases hP.ordinary ⟨hz, hf⟩ with rfl | rfl
      · exact ⟨i, ha_tip⟩
      · exact ⟨j, hb_tip⟩
    · exact ⟨j, hb_tip.trans (B.tail_ordinary hz hf).symm⟩
  refine ⟨⟨C, p', F.root, t', hC, hf', fun s t h => (F.disjoint h).mono
    (hsub s).vertexSet_mono (hsub t).vertexSet_mono, F.root_zero, F.root_one, F.root_two, hc'⟩,
    rfl, rfl, ha_tip, hb_tip, by simp [p', hij], by simp [p'], ?_, ?_⟩
  · intro t hti htj
    exact ⟨by simp [t', hti, htj], by simp [p', hti, htj]⟩
  · have hsub : insert a (range F.tip) ⊆ V(C) := by
      rintro z (rfl | ⟨t, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr hP.path.left_mem))
      rcases eq_or_ne t i with rfl | hti
      · exact Or.inl hK.left_mem
      rcases eq_or_ne t j with rfl | htj
      · exact Or.inl hK.right_mem
      exact Or.inl (hkeep t hti htj)
    have hn := Set.ncard_le_ncard hsub (S.finite_V.subset hC.1.vertexSet_mono)
    have hane : a ∉ range F.tip := fun ⟨t, e⟩ => ha ((F.path i).eq_right_of_mem_Y hai
      (e ▸ (F.path t).right_mem_Y))
    rw [ncard_insert_of_notMem hane (finite_range _), ncard_range_of_injective F.tip_injective, Nat.card_fin] at hn
    exact hn


private theorem retarget_ray_after_spoke_exchange
    {i j : Fin 3} {a b : V} {P K D : Graph V E} {F' : L.CircuitFrame}
    (A : F.SpokeCut i a) (B : F.SpokeCut j b) (hij : i ≠ j) (ha : a ≠ F.tip i)
    (hP : F.SpokeBridge P a b)
    (hK : IsGraphPathWithEnds F.cycle K (F.tip i) (F.tip j))
    (hD : IsGraphPathWithEnds F.cycle D (F.tip i) (F.tip j))
    (hKD : V(K) ∩ V(D) = {F.tip i, F.tip j})
    (hcover : V(F.cycle) = V(K) ∪ V(D))
    (hkeep : ∀ t, t ≠ i → t ≠ j → F.tip t ∈ V(K))
    (hF' : F'.cycle = exchangeCircuit A B P K)
    (hFi : F'.spoke i = A.initial) (hFj : F'.spoke j = B.initial)
    (hFother : ∀ t, t ≠ i → t ≠ j → F'.spoke t = F.spoke t)
    {H : Graph V E} {c x : V} (hH : F.Ray H c x) (hHP : Disjoint V(H) V(P)) :
    ∃ (H' : Graph V E) (c' : V), F'.Ray H' c' x ∧ V(H') ⊆ V(H) ∪ V(F.cycle) := by
  have haC : a ∉ V(F.cycle) := fun h =>
    ha ((F.path i).eq_right_of_mem_Y (A.initial_path.le.vertexSet_mono A.initial_path.right_mem) h)
  have corr {z : V} (hz : z ∈ V(P)) (hf : z ∈ V(F.cycle)) : z = F.tip j := by
    rcases hP.circuit ⟨hz, hf⟩ with rfl | rfl
    · exact (haC hf).elim
    · exact (F.path j).eq_right_of_mem_Y (B.initial_path.le.vertexSet_mono B.initial_path.right_mem) hf
  have hFsub (t : Fin 3) : V(F'.spoke t) ⊆ V(F.spoke t) := by
    rcases eq_or_ne t i with rfl | hi
    · rw [hFi]
      exact A.initial_path.le.vertexSet_mono
    rcases eq_or_ne t j with rfl | hj
    · rw [hFj]
      exact B.initial_path.le.vertexSet_mono
    rw [hFother t hi hj]
  have old_ray_hits_new {z : V} (hz : z ∈ V(H)) (hf : z ∈ V(F'.cycle)) : z = c ∧ z ∈ V(K) := by
    rw [hF'] at hf
    rcases hf with hf | (hf | hf) | hf
    · exact ⟨hH.path.eq_left_of_mem_X hz (hK.le.vertexSet_mono hf), hf⟩
    · exact (Set.disjoint_left.mp (hH.disjoint i) hz (A.tail_path.le.vertexSet_mono hf)).elim
    · exact (Set.disjoint_left.mp hHP hz hf).elim
    · exact (Set.disjoint_left.mp (hH.disjoint j) hz (B.tail_path.le.vertexSet_mono hf)).elim
  by_cases hcK : c ∈ V(K)
  · refine ⟨H, c, ⟨⟨hH.path.1, ?_, hH.path.2.2⟩,
        fun t => (hH.disjoint t).mono_right (hFsub t), hH.outside⟩, subset_union_left⟩
    refine subset_antisymm (fun _ hf => (old_ray_hits_new hf.1 hf.2).1) ?_
    rw [hF']
    exact singleton_subset_iff.mpr ⟨hH.path.1.left_mem, Or.inl hcK⟩
  · have hcD : c ∈ V(D) := ((hcover ▸ hH.path.left_mem_X : c ∈ V(K) ∪ V(D))).resolve_left hcK
    obtain ⟨U, W, hUD, _, hU', hW', _, hUW, _⟩ := hD.exists_split_at hcD
    have hU := hU'.mono hD.le
    have hUj : F.tip j ∉ V(U) := fun h =>
      Set.disjoint_left.mp (hH.disjoint j) hH.path.1.left_mem
        ((show F.tip j ∈ ({c} : Set V) from hUW ▸ ⟨h, hW'.right_mem⟩) ▸ (F.path j).1.right_mem)
    have hUt {t : Fin 3} (ht : t ≠ i) : F.tip t ∉ V(U) := by
      intro h
      rcases eq_or_ne t j with rfl | htj
      · exact hUj h
      have eh : F.tip t ∈ ({F.tip i, F.tip j} : Set V) :=
        hKD ▸ ⟨hkeep t ht htj, hUD.vertexSet_mono h⟩
      exact eh.elim (F.tip_injective.ne ht) (F.tip_injective.ne htj)
    have hUOrd : Disjoint V(U) L.ordinaryFrame := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      obtain ⟨t, rfl⟩ := F.cycle_contact ⟨hU.le.vertexSet_mono hz, hf⟩
      rcases eq_or_ne t i with rfl | ht
      · exact ha (A.tip_ordinary hf).symm
      · exact hUt ht hz
    have hUS (t : Fin 3) : Disjoint V(U) V(F'.spoke t) := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      have e := (F.path t).eq_right_of_mem_Y (hFsub t hf) (hU.le.vertexSet_mono hz)
      rcases eq_or_ne t i with rfl | ht
      · rw [hFi] at hf
        exact ha (A.prefix_old_tip (e ▸ hf)).symm
      · exact hUt ht (e ▸ hz)
    have hUint : V(U) ∩ V(F'.cycle) ⊆ {F.tip i} := by
      rintro z ⟨hz, hc⟩
      rw [hF'] at hc
      rcases hc with hc | (hc | hc) | hc
      · have h := (show z ∈ ({F.tip i, F.tip j} : Set V) from hKD ▸ ⟨hc, hUD.vertexSet_mono hz⟩)
        exact h.resolve_right fun e => hUj (e ▸ hz)
      · exact (F.path i).eq_right_of_mem_Y (A.tail_path.le.vertexSet_mono hc) (hU.le.vertexSet_mono hz)
      · exact (hUj (corr hc (hU.le.vertexSet_mono hz) ▸ hz)).elim
      · have e := (F.path j).eq_right_of_mem_Y (B.tail_path.le.vertexSet_mono hc) (hU.le.vertexSet_mono hz)
        exact (hUj (e ▸ hz)).elim
    have hUH : V(U) ∩ V(H) = {c} :=
      subset_antisymm (fun _ h => hH.path.eq_left_of_mem_X h.2 (hU.le.vertexSet_mono h.1))
        (singleton_subset_iff.mpr ⟨hU.right_mem, hH.path.1.left_mem⟩)
    let H' := subgraphUnion S.G U H
    have hH' := (hU.mono F.circuit.1).subgraphUnion hH.path.1 hUH
    refine ⟨H', F.tip i, ⟨⟨hH', ?_, ?_⟩, ?_, hH.outside⟩,
      union_subset_union hU.le.vertexSet_mono Subset.rfl |>.trans (union_comm _ _).subset⟩
    · refine subset_antisymm ?_ ?_
      · rintro z ⟨hz | hz, hf⟩
        · exact hUint ⟨hz, hf⟩
        · have h := old_ray_hits_new hz hf
          exact (hcK (h.1 ▸ h.2)).elim
      · rw [hF']
        exact singleton_subset_iff.mpr ⟨hH'.left_mem, Or.inl hK.left_mem⟩
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hH'.right_mem, hH.path.right_mem_Y⟩)
      rintro z ⟨hz | hz, hf⟩
      · exact (Set.disjoint_left.mp hUOrd hz hf).elim
      · exact hH.path.eq_right_of_mem_Y hz hf
    · intro t
      exact (hUS t).union_left ((hH.disjoint t).mono_right (hFsub t))


/-- Absorbing a bridge between two circuit spokes preserves the two
outside ray ends and their three bump sections. Both discarded spoke
tails become part of the new target set, and all added target vertices
lie on those tails or on the absorbed bridge. -/
theorem RayPair.exchange_spokes {i j : Fin 3} {a b : V} {P : Graph V E}
    (R : F.RayPair) (A : F.SpokeCut i a) (B : F.SpokeCut j b)
    (hs : S.G.Simple) (hij : i ≠ j) (ha : a ≠ F.tip i) (hP : F.SpokeBridge P a b)
    (hPleft : Disjoint V(R.leftRay) V(P)) (hPright : Disjoint V(R.rightRay) V(P)) :
    ∃ (F' : L.CircuitFrame) (R' : F'.RayPair),
      F'.root = F.root ∧ F'.tip i = a ∧ F'.tip j = b ∧
      F'.spoke i = A.initial ∧ F'.spoke j = B.initial ∧
      (∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t) ∧
      4 ≤ V(F'.cycle).ncard ∧ R'.roots = R.roots ∧
      R'.leftEnd = R.leftEnd ∧ R'.rightEnd = R.rightEnd ∧
      R'.leftSection = R.leftSection ∧ R'.rightSection = R.rightSection ∧ R'.middleSection = R.middleSection ∧
      V(A.tail) ∪ V(B.tail) ⊆ V(F'.cycle) ∧
      R'.targets ⊆ ((R.targets ∪ V(A.tail)) ∪ V(B.tail)) ∪ V(P) := by
  have use {K D : Graph V E} (hK : IsGraphPathWithEnds F.cycle K (F.tip i) (F.tip j))
      (hD : IsGraphPathWithEnds F.cycle D (F.tip i) (F.tip j))
      (hKD : V(K) ∩ V(D) = {F.tip i, F.tip j}) (hcover : V(F.cycle) = V(K) ∪ V(D))
      (hkeep : ∀ t, t ≠ i → t ≠ j → F.tip t ∈ V(K)) :
      ∃ (F' : L.CircuitFrame) (R' : F'.RayPair),
        F'.root = F.root ∧ F'.tip i = a ∧ F'.tip j = b ∧
        F'.spoke i = A.initial ∧ F'.spoke j = B.initial ∧
        (∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t) ∧
        4 ≤ V(F'.cycle).ncard ∧ R'.roots = R.roots ∧
        R'.leftEnd = R.leftEnd ∧ R'.rightEnd = R.rightEnd ∧
        R'.leftSection = R.leftSection ∧ R'.rightSection = R.rightSection ∧
        R'.middleSection = R.middleSection ∧ V(A.tail) ∪ V(B.tail) ⊆ V(F'.cycle) ∧
        R'.targets ⊆ ((R.targets ∪ V(A.tail)) ∪ V(B.tail)) ∪ V(P) := by
    obtain ⟨F', hC, hroot, hti, htj, hsi, hsj, hother, hcard⟩ :=
      exchange_spokes_frame A B hs hij ha hP hK hkeep
    have hspoke t hi hj := (hother t hi hj).2
    obtain ⟨G, g, hG, hGsub⟩ := retarget_ray_after_spoke_exchange A B hij ha hP hK hD hKD hcover
      hkeep hC hsi hsj hspoke R.left_ray hPleft
    obtain ⟨H, h, hH, hHsub⟩ := retarget_ray_after_spoke_exchange A B hij ha hP hK hD hKD hcover
      hkeep hC hsi hsj hspoke R.right_ray hPright
    let R' : F'.RayPair :=
      { leftRay := G
        rightRay := H
        leftContact := g
        rightContact := h
        leftEnd := R.leftEnd
        rightEnd := R.rightEnd
        left_ray := hG
        right_ray := hH
        distinct_ends := R.distinct_ends
        leftSection := R.leftSection
        rightSection := R.rightSection
        middleSection := R.middleSection
        left_path := R.left_path
        right_path := R.right_path
        middle_path := R.middle_path
        sections_disjoint := R.sections_disjoint
        left_inter := R.left_inter
        right_inter := R.right_inter }
    refine ⟨F', R', hroot, hti, htj, hsi, hsj, hother, hcard, ?_,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [RayPair.roots, hroot]
    · rw [hC]
      rintro z (hz | hz)
      · exact Or.inr (Or.inl (Or.inl hz))
      · exact Or.inr (Or.inr hz)
    · have old : R.targets ⊆ ((R.targets ∪ V(A.tail)) ∪ V(B.tail)) ∪ V(P) :=
        subset_union_left.trans (subset_union_left.trans subset_union_left)
      have onCycle : V(F.cycle) ⊆ R.targets :=
        subset_union_left.trans (subset_union_left.trans subset_union_left)
      rintro z (((hz | hz) | hz) | hz)
      · rw [hC] at hz
        rcases hz with hz | (hz | hz) | hz
        · exact old (onCycle (hK.le.vertexSet_mono hz))
        · exact Or.inl (Or.inl (Or.inr hz))
        · exact Or.inr hz
        · exact Or.inl (Or.inr hz)
      · rcases hGsub hz with hz | hz
        · exact old (Or.inl (Or.inl (Or.inr hz)))
        · exact old (onCycle hz)
      · rcases hHsub hz with hz | hz
        · exact old (Or.inl (Or.inr hz))
        · exact old (onCycle hz)
      · exact old (Or.inr hz)
  have hi := i.isLt
  have hj := j.isLt
  have hn : i.val ≠ j.val := Fin.val_ne_of_ne hij
  let t : Fin 3 := ⟨3 - i.val - j.val, by omega⟩
  have hti : t ≠ i := by
    intro e
    have ee := congrArg Fin.val e
    change 3 - i.val - j.val = i.val at ee
    omega
  have htj : t ≠ j := by
    intro e
    have ee := congrArg Fin.val e
    change 3 - i.val - j.val = j.val at ee
    omega
  have only_t {s : Fin 3} (hsi : s ≠ i) (hsj : s ≠ j) : s = t := by
    apply Fin.ext
    change s.val = 3 - i.val - j.val
    have hs' := s.isLt
    have h₀ := Fin.val_ne_of_ne hsi
    have h₁ := Fin.val_ne_of_ne hsj
    omega
  obtain ⟨K, D, hKC, hDC, hK', hD', _, _, hKD, _, he⟩ := F.circuit.exists_two_paths
    (F.path i).right_mem_Y (F.path j).right_mem_Y (F.tip_injective.ne hij)
  have hK : IsGraphPathWithEnds F.cycle K (F.tip i) (F.tip j) := ⟨hKC, hK'.2⟩
  have hD : IsGraphPathWithEnds F.cycle D (F.tip i) (F.tip j) := ⟨hDC, hD'.2⟩
  have hcover : V(F.cycle) = V(K) ∪ V(D) := he ▸ vertexSet_subgraphUnion S.G K D
  rcases (show F.tip t ∈ V(K) ∪ V(D) from hcover ▸ (F.path t).right_mem_Y) with ht | ht
  · exact use hK hD hKD hcover (fun _ hi hj => (only_t hi hj).symm ▸ ht)
  · exact use hD hK ((inter_comm _ _).trans hKD) (hcover.trans (union_comm _ _))
      (fun _ hi hj => (only_t hi hj).symm ▸ ht)


namespace RayPair

variable (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

local notation "firstThree" => Fin.castLE (by decide : 3 ≤ 5)

private theorem ordered_ends (hk : 3 ≤ k) (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t)) (t : Fin 5) :
    Λ.vertex t 0 = R.roots t ∧ Λ.vertex t (Fin.last (Λ.length t)) = R.tips t :=
  ⟨(R.fromTo hk t).eq_left_of_mem_X ((hΛ t) ▸ mem_range_self 0) ((Λ.mem_source t 0).mpr rfl),
    (R.fromTo hk t).eq_right_of_mem_Y ((hΛ t) ▸ mem_range_self _) ((Λ.mem_target t _).mpr rfl)⟩

private theorem ordered_spoke_cut (hk : 3 ≤ k)
    (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t))
    (hW : ∀ t, ∃ W : GraphWalk (R.paths t) (R.roots t) (R.tips t),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex t))
    (hinj : Function.Injective fun p : (t : Fin 5) × Fin (Λ.length t + 1) => Λ.vertex p.1 p.2)
    (i : Fin 3) (q : Fin (Λ.length (firstThree i) + 1)) :
    ∃ A : F.SpokeCut i (Λ.vertex (firstThree i) q),
      V(A.initial) = {z | ∃ p ≤ q, Λ.vertex (firstThree i) p = z} ∧
      V(A.tail) = {z | ∃ p, q ≤ p ∧ Λ.vertex (firstThree i) p = z} := by
  have hi : R.paths (firstThree i) = F.spoke i := by fin_cases i <;> rfl
  have hroot : R.roots (firstThree i) = F.root i := by fin_cases i <;> rfl
  have htip : R.tips (firstThree i) = F.tip i := by fin_cases i <;> rfl
  obtain ⟨W, hWs, hWsupp⟩ := hW (firstThree i)
  obtain ⟨hstart, hend⟩ := R.ordered_ends hk hΛ (firstThree i)
  have ex :
      ∃ W : GraphWalk (F.spoke i) (Λ.vertex (firstThree i) 0)
          (Λ.vertex (firstThree i) (Fin.last (Λ.length (firstThree i)))),
        W.IsSimple ∧ W.support = List.ofFn (Λ.vertex (firstThree i)) := by
    rw [hstart, hend, ← hi]
    exact ⟨W, hWs, hWsupp⟩
  obtain ⟨W, hWs, hWsupp⟩ := ex
  obtain ⟨A, B, hA, hB, hA', hB'⟩ := Λ.split_spoke_at W hWsupp hWs q
  have hApath : IsGraphPathWithEnds (F.spoke i) A (F.root i) (Λ.vertex (firstThree i) q) :=
    (hstart.trans hroot) ▸ hA
  have hBpath : IsGraphPathWithEnds (F.spoke i) B (Λ.vertex (firstThree i) q) (F.tip i) :=
    (hend.trans htip) ▸ hB
  have hover : V(A) ∩ V(B) = {Λ.vertex (firstThree i) q} := by
    refine subset_antisymm ?_
      (singleton_subset_iff.mpr ⟨hApath.right_mem, hBpath.left_mem⟩)
    rintro z ⟨ha, hb⟩
    obtain ⟨p, hp, ep⟩ := hA' ▸ ha
    obtain ⟨r, hr, er⟩ := hB' ▸ hb
    have pr : p = r := eq_of_heq (Sigma.mk.inj_iff.mp
      (hinj (a₁ := ⟨firstThree i, p⟩) (a₂ := ⟨firstThree i, r⟩) (ep.trans er.symm))).2
    exact ep.symm.trans (congrArg _ (le_antisymm hp (pr.symm ▸ hr)))
  have hcover : V(F.spoke i) = V(A) ∪ V(B) := by
    rw [← hi, ← hΛ (firstThree i), hA', hB']
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact (le_total p q).elim (fun h => Or.inl ⟨p, h, rfl⟩) (fun h => Or.inr ⟨p, h, rfl⟩)
    · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩)
      · exact mem_range_self p
      · exact mem_range_self p
  exact ⟨⟨A, B, hApath, hBpath, hover, hcover⟩, hA', hB'⟩

private theorem ordered_bridge_contacts (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t))
    {P : Graph V E} {i j : Fin 3} {a b : V}
    (hai : a ∈ V(F.spoke i)) (hbj : b ∈ V(F.spoke j))
    (hP : IsGraphPathWithEnds S.G P a b)
    (hPc : ∀ z ∈ V(P), z ≠ a → z ≠ b → z ∉ Λ.frame) :
    F.SpokeBridge P a b ∧ Disjoint V(R.leftRay) V(P) ∧ Disjoint V(R.rightRay) V(P) := by
  have hframe {z : V} (hf : z ∈ L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ t, V(F.spoke t)) : z ∈ Λ.frame :=
    R.covers_circuit_frame hΛ hf
  have meet {z : V} (hz : z ∈ V(P)) (hf : z ∈ Λ.frame) : z ∈ ({a, b} : Set V) := by
    by_contra hn
    exact hPc z hz (fun he => hn (Or.inl he)) (fun he => hn (Or.inr he)) hf
  have ray_dis {T : Graph V E} {c x : V} (hT : F.Ray T c x) (hTf : V(T) ⊆ R.targets) :
      Disjoint V(T) V(P) := by
    refine Set.disjoint_left.mpr fun z hz ht => ?_
    rcases meet ht (Or.inl (Or.inr (hTf hz))) with rfl | rfl
    · exact Set.disjoint_left.mp (hT.disjoint i) hz hai
    · exact Set.disjoint_left.mp (hT.disjoint j) hz hbj
  exact ⟨⟨hP, fun _ hz => meet hz.1 (hframe (Or.inl (Or.inl hz.2))),
      fun _ hz => meet hz.1 (hframe (Or.inl (Or.inr hz.2))),
      fun t _ hz => meet hz.1 (hframe (Or.inr (mem_iUnion.mpr ⟨t, hz.2⟩)))⟩,
    ray_dis R.left_ray (fun _ hz => Or.inl (Or.inl (Or.inr hz))),
    ray_dis R.right_ray (fun _ hz => Or.inl (Or.inr hz))⟩



private theorem truncated_walks (R : F.RayPair) {F' : L.CircuitFrame} (R' : F'.RayPair)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hk : 3 ≤ k) (cut : ∀ t, Fin (Λ.length t + 1))
    (meet_new : ∀ t (r : Fin (Λ.length t + 1)), r ≤ cut t →
      (Λ.vertex t r ∈ R'.targets ↔ r = cut t))
    (hW : ∀ t, ∃ W : GraphWalk (R.paths t) (R.roots t) (R.tips t),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex t))
    (hroots : R'.roots = R.roots) (old_le : ∀ t, R'.paths t ≤ R.paths t)
    (endCut : ∀ t, Λ.vertex t (cut t) = R'.tips t) :
    ∀ t, ∃ W : GraphWalk (R'.paths t) (R'.roots t) (R'.tips t),
      W.IsSimple ∧ W.support = List.ofFn ((Λ.truncateSpokes cut meet_new).vertex t) := by
  intro t
  obtain ⟨W, hWs, hWsupp⟩ := hW t
  let u : Fin W.support.length := ⟨(cut t).val, by simpa [hWsupp] using (cut t).isLt⟩
  obtain ⟨U, Z, hUZ, hUs, _⟩ := split_at_support_index W u
  have hterm : W.support[u] = R'.tips t := by
    change W.support[(cut t).val]'u.isLt = R'.tips t
    rw [← endCut]
    simp only [hWsupp, List.getElem_ofFn]
  have hUsimple := (isSimple_of_append (hUZ ▸ hWs)).1
  have hU : IsGraphPathWithEnds S.G (walkSubgraph U) (R'.roots t) (R'.tips t) := by
    rw [hroots, ← hterm]
    exact (isGraphPathWithEnds_walkSubgraph hUsimple).mono (R.fromTo hk t).1.le
  have heq := eq_of_isGraphPathWithEnds_le (R.fromTo hk t).1 hU (walkSubgraph_le U)
    (R'.fromTo hk t).1 (old_le t)
  obtain ⟨X, hXs, _⟩ := exists_walk_walkSubgraph U
  rw [← heq, hroots, ← hterm]
  refine ⟨X, ?_, ?_⟩
  · change X.support.Nodup
    rw [hXs]
    exact hUsimple
  rw [hXs, hUs]
  change List.take ((cut t).val + 1) W.support = List.ofFn ((Λ.truncateSpokes cut meet_new).vertex t)
  rw [hWsupp]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    change min ((cut t).val + 1) (Λ.length t + 1) = (cut t).val + 1
    exact Nat.min_eq_left (Nat.succ_le_succ (Fin.le_last (cut t)))
  · intro n hn hm
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

private theorem truncation_injective {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    {B' : Set V} (cut : ∀ t, Fin (Λ.length t + 1))
    (meet_new : ∀ t (r : Fin (Λ.length t + 1)), r ≤ cut t → (Λ.vertex t r ∈ B' ↔ r = cut t))
    (hinj : Function.Injective fun p : (t : Fin 5) × Fin (Λ.length t + 1) => Λ.vertex p.1 p.2) :
    Function.Injective (fun p : (t : Fin 5) × Fin ((Λ.truncateSpokes cut meet_new).length t + 1) =>
      (Λ.truncateSpokes cut meet_new).vertex p.1 p.2) := by
  rintro ⟨t, p⟩ ⟨r, q⟩ hpq
  let p' : Fin (Λ.length t + 1) := ⟨p.val, p.isLt.trans_le (Nat.succ_le_succ (Fin.le_last (cut t)))⟩
  let q' : Fin (Λ.length r + 1) := ⟨q.val, q.isLt.trans_le (Nat.succ_le_succ (Fin.le_last (cut r)))⟩
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨t, p'⟩) (a₂ := ⟨r, q'⟩) hpq)
  have h' : p' = q' := eq_of_heq h
  have hv : p'.val = q'.val := congrArg Fin.val h'
  have h'' : p = q := Fin.ext hv
  subst q
  rfl

/-- A bridge between two distinct circuit spokes shortens a chain by
absorbing the unused suffixes into the target circuit. The source and
the original order on each retained spoke prefix survive. -/
theorem shorten_at_exchange (hk : 3 ≤ k) (hs : S.G.Simple)
    (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t))
    (hW : ∀ t, ∃ W : GraphWalk (R.paths t) (R.roots t) (R.tips t),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex t))
    (hinj : Function.Injective fun p : (t : Fin 5) × Fin (Λ.length t + 1) => Λ.vertex p.1 p.2)
    {i j : Fin 3} (hij : i ≠ j)
    {p : Fin (Λ.length (firstThree i) + 1)} {q : Fin (Λ.length (firstThree j) + 1)}
    {x y : V} {d : V × V} {pre post : List (V × V)}
    (hx : x ∈ L.augmentationSources) (hxfree : ∀ t r, Λ.vertex t r ≠ x)
    (hchain : Λ.BridgeChain x y (pre ++ d ::
      (Λ.vertex (firstThree i) p, Λ.vertex (firstThree j) q) :: post))
    (hskip : ∀ l m r e f, pre ++ d :: (Λ.vertex (firstThree i) p, Λ.vertex (firstThree j) q) :: post =
      l ++ (e :: m) ++ (f :: r) → ¬ Λ.Bridge e.1 f.2) :
    ∃ (F' : L.CircuitFrame) (R' : F'.RayPair) (Λ' : OrderedLinkage S.G L.augmentationSources R'.targets 5),
      4 ≤ V(F'.cycle).ncard ∧ F'.root 2 = F.root 2 ∧
      (∀ t, range (Λ'.vertex t) = V(R'.paths t)) ∧
      (∀ t, ∃ W : GraphWalk (R'.paths t) (R'.roots t) (R'.tips t),
        W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex t)) ∧
      Function.Injective (fun p : (t : Fin 5) × Fin (Λ'.length t + 1) => Λ'.vertex p.1 p.2) ∧
      x ∉ R'.targets ∧ (∀ t r, Λ'.vertex t r ≠ x) ∧
      ∃ z ∈ R'.targets, (∀ t r, Λ'.vertex t r ≠ z) ∧ ∃ m,
        Λ'.BridgeChain x z m ∧ m <+: pre ++ [d] ∧
        (∀ f ∈ m, ∀ Q, IsGraphPathWithEnds S.G Q f.1 f.2 →
          (∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ.frame) →
          ∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ'.frame) ∧
        m.length < (pre ++ d :: (Λ.vertex (firstThree i) p, Λ.vertex (firstThree j) q) :: post).length := by
  classical
  let e : V × V := (Λ.vertex (firstThree i) p, Λ.vertex (firstThree j) q)
  have hall : Λ.BridgeChain x y (pre ++ d :: e :: post) := hchain
  have hback : Λ.Back d.2 e.1 := List.isChain_iff_forall_rel_of_append_cons_cons.mp hall.backwards
    (l₁ := pre) (l₂ := post) rfl
  obtain ⟨t, r, s, hrs, hds, hes⟩ := hback
  have hindex : (⟨firstThree i, p⟩ : (t : Fin 5) × Fin (Λ.length t + 1)) = ⟨t, r⟩ := hinj hes
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hindex
  obtain ⟨A, hA, hAt⟩ := R.ordered_spoke_cut hk hΛ hW hinj i p
  obtain ⟨B, hB, hBt⟩ := R.ordered_spoke_cut hk hΛ hW hinj j q
  obtain ⟨P, hP, hPc⟩ := hall.paths e (by simp)
  have hpa := A.initial_path.le.vertexSet_mono A.initial_path.right_mem
  have hqb := B.initial_path.le.vertexSet_mono B.initial_path.right_mem
  have htip (t : Fin 3) : R.tips (firstThree t) = F.tip t := by fin_cases t <;> rfl
  have hpath (t : Fin 3) : R.paths (firstThree t) = F.spoke t := by fin_cases t <;> rfl
  have hpa' : e.1 ≠ F.tip i := fun h => by
    have he := h.trans ((R.ordered_ends hk hΛ (firstThree i)).2.trans (htip i)).symm
    have ep := hinj (a₁ := ⟨firstThree i, p⟩) (a₂ := ⟨firstThree i, Fin.last _⟩) he
    exact (hrs.trans_le (Fin.le_last _)).ne (eq_of_heq (Sigma.mk.inj_iff.mp ep).2)
  obtain ⟨hP', hPleft, hPright⟩ := R.ordered_bridge_contacts hΛ hpa hqb hP hPc
  obtain ⟨F', R', _, hti, htj, hsi, hsj, hother, hcard, hroots, heleft, heright,
    hPleft', hPright', _, htail, hnewTarget⟩ := R.exchange_spokes A B hs hij hpa' hP' hPleft hPright
  have hnij : firstThree i ≠ firstThree j := (Fin.castLE_injective (by decide : 3 ≤ 5)).ne hij
  let cut (t : Fin 5) : Fin (Λ.length t + 1) :=
    if h : t = firstThree i then (by subst t; exact p)
    else if h : t = firstThree j then (by subst t; exact q)
    else Fin.last _
  have hp : cut (firstThree i) = p := by simp [cut]
  have hq : cut (firstThree j) = q := by simp [cut, hnij.symm]
  have hcutOther {t : Fin 5} (hi : t ≠ firstThree i) (hj : t ≠ firstThree j) :
      cut t = Fin.last _ := by simp [cut, hi, hj]
  have hNewTip (t : Fin 3) : R'.tips (firstThree t) = F'.tip t := by fin_cases t <;> rfl
  have hNewPath (t : Fin 3) : R'.paths (firstThree t) = F'.spoke t := by fin_cases t <;> rfl
  have hsame (t : Fin 5) (hi : t ≠ firstThree i) (hj : t ≠ firstThree j) :
      R'.tips t = R.tips t ∧ R'.paths t = R.paths t := by
    by_cases ht : t.val < 3
    · let l : Fin 3 := ⟨t.val, ht⟩
      have he : firstThree l = t := Fin.ext rfl
      rw [← he]
      obtain ⟨hL, hP⟩ := hother l (fun h => hi (he.symm ▸ congrArg firstThree h))
        (fun h => hj (he.symm ▸ congrArg firstThree h))
      exact ⟨(hNewTip l).trans (hL.trans (htip l).symm),
        (hNewPath l).trans (hP.trans (hpath l).symm)⟩
    · have h : t = 3 ∨ t = 4 := by
        have ht₅ := t.isLt
        have he : t.val = 3 ∨ t.val = 4 := by omega
        exact he.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
      rcases h with rfl | rfl
      · exact ⟨heleft, hPleft'⟩
      · exact ⟨heright, hPright'⟩
  have lastRange (t : Fin 5) :
      {z | ∃ r ≤ (Fin.last (Λ.length t)), Λ.vertex t r = z} = range (Λ.vertex t) := by
    ext z
    exact ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, Fin.le_last _, h⟩⟩
  have newRange (t : Fin 5) : {z | ∃ r ≤ cut t, Λ.vertex t r = z} = V(R'.paths t) := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hp, ← hA, hNewPath, hsi]
    rcases eq_or_ne t (firstThree j) with rfl | hj
    · rw [hq, ← hB, hNewPath, hsj]
    rw [hcutOther hi hj, lastRange, hΛ, (hsame t hi hj).2]
  have endCut (t : Fin 5) : Λ.vertex t (cut t) = R'.tips t := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hp, hNewTip, hti]
    rcases eq_or_ne t (firstThree j) with rfl | hj
    · rw [hq, hNewTip, htj]
    rw [hcutOther hi hj, (R.ordered_ends hk hΛ t).2, (hsame t hi hj).1]
  have meet_new (t : Fin 5) (r : Fin (Λ.length t + 1)) (hr : r ≤ cut t) :
      Λ.vertex t r ∈ R'.targets ↔ r = cut t := by
    have h := R'.fromTo hk t
    constructor
    · intro hf
      have hz : Λ.vertex t r ∈ V(R'.paths t) := newRange t ▸ ⟨r, hr, rfl⟩
      have eq := (h.eq_right_of_mem_Y hz hf).trans (endCut t).symm
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨t, r⟩) (a₂ := ⟨t, cut t⟩) eq)).2
    · rintro rfl
      rw [endCut]
      exact h.right_mem_Y
  have lost (t : Fin 5) (r : Fin (Λ.length t + 1)) (hr : cut t < r) : Λ.vertex t r ∈ R'.targets := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hp] at hr
      exact Or.inl (Or.inl (Or.inl (htail (Or.inl (hAt.symm ▸ ⟨r, hr.le, rfl⟩)))))
    rcases eq_or_ne t (firstThree j) with rfl | hj
    · rw [hq] at hr
      exact Or.inl (Or.inl (Or.inl (htail (Or.inr (hBt.symm ▸ ⟨r, hr.le, rfl⟩)))))
    rw [hcutOther hi hj] at hr
    exact ((Fin.le_last r).not_gt hr).elim
  let Λ' := Λ.truncateSpokes cut meet_new
  have noNewSpoke (t : Fin 5) (r : Fin (Λ'.length t + 1)) : Λ'.vertex t r ≠ x := hxfree t _
  have old_le (t : Fin 5) : R'.paths t ≤ R.paths t := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hNewPath, hpath, hsi]
      exact A.initial_path.le
    rcases eq_or_ne t (firstThree j) with rfl | hj
    · rw [hNewPath, hpath, hsj]
      exact B.initial_path.le
    rw [(hsame t hi hj).2]
  have new_walk := R.truncated_walks R' hk cut meet_new hW hroots old_le endCut
  have new_inj := R.truncation_injective cut meet_new hinj
  have frame_bound : Λ'.frame ⊆ Λ.frame ∪ V(P) := by
    have inOld {t : Fin 5} {z : V} (h : z ∈ range (Λ.vertex t)) : z ∈ Λ.frame :=
      Or.inr (mem_iUnion.mpr ⟨t, h⟩)
    rintro z ((hs | hb) | hb)
    · exact Or.inl (Or.inl (Or.inl hs))
    · rcases hnewTarget hb with (((hb | hb) | hb) | hb)
      · exact Or.inl (Or.inl (Or.inr hb))
      · obtain ⟨r, _, rfl⟩ := hAt ▸ hb
        exact Or.inl (inOld (mem_range_self r))
      · obtain ⟨r, _, rfl⟩ := hBt ▸ hb
        exact Or.inl (inOld (mem_range_self r))
      · exact Or.inr hb
    · obtain ⟨t, ht⟩ := mem_iUnion.mp hb
      obtain ⟨r, _, rfl⟩ := Λ.truncateSpokes_range cut meet_new t ▸ ht
      exact Or.inl (inOld (mem_range_self r))
  have hxB : x ∉ R.targets := by
    intro h
    have hxouter := (show x ∈ L.augmentationSources from hx)
    rcases hxouter with hf | hf
    · -- The old ray or circuit cannot contain an unused source if it
      -- also belongs to the ordinary frame off the outer bump.
      rcases h with (((h | h) | h) | h)
      · obtain ⟨t, rfl⟩ := F.cycle_contact ⟨h, hf.1⟩
        have eq := (R.ordered_ends hk hΛ (firstThree t)).2.trans (htip t)
        exact hxfree _ _ eq
      · exact hf.2 ((R.left_ray.path.eq_right_of_mem_Y h hf.1).symm ▸ R.left_ray.outside)
      · exact hf.2 ((R.right_ray.path.eq_right_of_mem_Y h hf.1).symm ▸ R.right_ray.outside)
      · exact hf.2 (R.middle_path.le.vertexSet_mono h)
    · rcases hf with hl | hr
      · exact hxfree 3 0 ((R.ordered_ends hk hΛ 3).1.trans hl.symm)
      · exact hxfree 4 0 ((R.ordered_ends hk hΛ 4).1.trans hr.symm)
  have hxB' : x ∉ R'.targets := by
    intro h
    rcases hnewTarget h with (((h | h) | h) | h)
    · exact hxB h
    · obtain ⟨r, _, hr⟩ := hAt ▸ h
      exact hxfree _ _ hr
    · obtain ⟨r, _, hr⟩ := hBt ▸ h
      exact hxfree _ _ hr
    · exact hPc x h (hxfree (firstThree i) p).symm (hxfree (firstThree j) q).symm
        (Or.inl (Or.inl hx))
  have prefixChain : Λ.BridgeChain x (Λ.vertex (firstThree i) s) (pre ++ [d]) := by
    rw [← hds]
    exact hall.take_through
  have lift {f : V × V} (hf : f ∈ pre ++ [d]) {Q : Graph V E}
      (hQ : IsGraphPathWithEnds S.G Q f.1 f.2)
      (hQc : ∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ.frame) :
      ∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ'.frame := by
    obtain ⟨l, m, he⟩ := List.append_of_mem hf
    have he' : pre ++ d :: e :: post = l ++ (f :: m) ++ (e :: post) := by
      have a : pre ++ d :: e :: post = (pre ++ [d]) ++ (e :: post) := by simp
      rw [a, he]
    have hno : ¬ Λ.Bridge f.1 e.2 := hskip l m post f e he'
    have hdis := OrderedLinkage.disjoint_off_frame_of_no_shortcut (he' ▸ hall) hno hQ hP hQc hPc
    intro z hz ha hb hframe
    have hn := hQc z hz ha hb
    exact Set.disjoint_left.mp hdis ⟨hz, hn⟩ ⟨(frame_bound hframe).resolve_left hn, hn⟩
  have keep (f : V × V) (hf : f ∈ pre ++ [d]) : Λ'.Bridge f.1 f.2 := by
    obtain ⟨Q, hQ, hQc⟩ := prefixChain.paths f hf
    exact ⟨Q, hQ, lift hf hQ hQc⟩
  have hps : cut (firstThree i) < s := hp.symm ▸ hrs
  obtain ⟨z, m, hz, hzf, hm, hlen, hprefix⟩ := Λ.chain_after_truncating_spokes cut meet_new lost hinj
    hps prefixChain keep
  refine ⟨F', R', Λ', hcard, congrFun hroots 2, ?_, new_walk, new_inj,
    hxB', noNewSpoke, z, hz, hzf, m, hm, hprefix, ?_, ?_⟩
  · intro t
    exact (Λ.truncateSpokes_range cut meet_new t).trans (newRange t)
  · intro f hf Q hQ hQi
    exact lift (hprefix.sublist.subset hf) hQ hQi
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega

end RayPair


private theorem ray_after_ear {F' : L.CircuitFrame} {P K D : Graph V E}
    {i : Fin 3} {a c : V}
    (A : F.SpokeCut i a) (hc : c ∉ range F.tip) (hP : F.Ear P c a)
    (hK : IsGraphPathWithEnds F.cycle K c (F.tip i))
    (hD : IsGraphPathWithEnds F.cycle D c (F.tip i))
    (hKD : V(K) ∩ V(D) = {c, F.tip i}) (hcover : V(F.cycle) = V(K) ∪ V(D))
    (hkeep : ∀ j, j ≠ i → F.tip j ∈ V(K))
    (hC' : F'.cycle = subgraphUnion S.G K (subgraphUnion S.G P A.tail))
    (hFs : ∀ j, V(F'.spoke j) ⊆ V(F.spoke j))
    {H : Graph V E} {w x : V} (hH : F.Ray H w x) :
    ∃ (H' : Graph V E) (w' : V), F'.Ray H' w' x ∧ V(H') ⊆ V(H) ∪ V(F.cycle) := by
  by_cases hmeets : (V(H) ∩ V(F'.cycle)).Nonempty
  · obtain ⟨z, _, T, hTH, hT, hTi, _⟩ := hH.path.1.exists_last_hit hmeets
    refine ⟨T, z, ⟨⟨hT.mono hH.path.1.le, hTi, ?_⟩,
      fun j => (hH.disjoint j).mono hTH.vertexSet_mono (hFs j), hH.outside⟩,
      hTH.vertexSet_mono.trans subset_union_left⟩
    exact subset_antisymm (fun _ h => hH.path.eq_right_of_mem_Y (hTH.vertexSet_mono h.1) h.2)
      (singleton_subset_iff.mpr ⟨hT.right_mem, hH.path.right_mem_Y⟩)
  · have hwK : w ∉ V(K) := fun h => hmeets ⟨w, hH.path.1.left_mem, hC'.symm ▸ Or.inl h⟩
    have hwD : w ∈ V(D) := ((hcover ▸ hH.path.left_mem_X : w ∈ V(K) ∪ V(D))).resolve_left hwK
    obtain ⟨U, W, hUD, _, hU', hW', _, hUW, _⟩ := hD.exists_split_at hwD
    have hU := hU'.mono hD.le
    have hUi : F.tip i ∉ V(U) := fun h =>
      Set.disjoint_left.mp (hH.disjoint i) hH.path.1.left_mem
        ((show F.tip i ∈ ({w} : Set V) from hUW ▸ ⟨h, hW'.right_mem⟩) ▸ (F.path i).1.right_mem)
    have hUtip (j : Fin 3) : F.tip j ∉ V(U) := by
      intro h
      rcases eq_or_ne j i with rfl | hi
      · exact hUi h
      have hi' : F.tip j ∈ ({c, F.tip i} : Set V) :=
        hKD ▸ ⟨hkeep j hi, hUD.vertexSet_mono h⟩
      rcases hi' with e | e
      · exact hc ⟨j, e⟩
      · exact F.tip_injective.ne hi e
    have hUO : Disjoint V(U) L.ordinaryFrame := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      obtain ⟨j, rfl⟩ := F.cycle_contact ⟨hU.le.vertexSet_mono hz, hf⟩
      exact hUtip j hz
    have hUsp (j : Fin 3) : Disjoint V(U) V(F'.spoke j) :=
      Set.disjoint_left.mpr fun z hz hf =>
        hUtip j ((F.path j).eq_right_of_mem_Y (hFs j hf) (hU.le.vertexSet_mono hz) ▸ hz)
    have hUC : V(U) ∩ V(F'.cycle) ⊆ {c} := by
      intro z hz
      have hc := hz.2
      rw [hC'] at hc
      rcases hc with hc | hc | hc
      · have he : z ∈ ({c, F.tip i} : Set V) := hKD ▸ ⟨hc, hUD.vertexSet_mono hz.1⟩
        exact he.resolve_right fun eq => hUi (eq ▸ hz.1)
      · exact hP.cycle_contact ⟨hc, hU.le.vertexSet_mono hz.1⟩
      · exact (hUi ((F.path i).eq_right_of_mem_Y (A.tail_path.le.vertexSet_mono hc)
          (hU.le.vertexSet_mono hz.1) ▸ hz.1)).elim
    have hUH : V(U) ∩ V(H) = {w} :=
      subset_antisymm (fun _ h => hH.path.eq_left_of_mem_X h.2 (hU.le.vertexSet_mono h.1))
        (singleton_subset_iff.mpr ⟨hU.right_mem, hH.path.1.left_mem⟩)
    let H' := subgraphUnion S.G U H
    have hH' := (hU.mono F.circuit.1).subgraphUnion hH.path.1 hUH
    refine ⟨H', c, ⟨⟨hH', ?_, ?_⟩,
      fun j => (hUsp j).union_left ((hH.disjoint j).mono_right (hFs j)), hH.outside⟩,
      union_subset_union hU.le.vertexSet_mono Subset.rfl |>.trans (union_comm _ _).subset⟩
    · refine subset_antisymm ?_ ?_
      · rintro z ⟨hz | hz, hf⟩
        · exact hUC ⟨hz, hf⟩
        · exact (hmeets ⟨z, hz, hf⟩).elim
      · rw [hC']
        exact singleton_subset_iff.mpr ⟨hH'.left_mem, Or.inl hK.left_mem⟩
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hH'.right_mem, hH.path.right_mem_Y⟩)
      rintro z ⟨hz | hz, hf⟩
      · exact (Set.disjoint_left.mp hUO hz hf).elim
      · exact hH.path.eq_right_of_mem_Y hz hf

/-- Absorb a circuit ear when the retained arc contains the two other
spoke tips. Each old ray either hits the replacement circuit directly
or can be extended along the discarded arc to it. -/
theorem RayPair.absorb_ear_with_retained_tips
    {i : Fin 3} {a c : V} {P K D : Graph V E}
    (R : F.RayPair) (A : F.SpokeCut i a) (hs : S.G.Simple)
    (ha : a ≠ F.tip i) (hc : c ∉ range F.tip) (hP : F.Ear P c a)
    (hK : IsGraphPathWithEnds F.cycle K c (F.tip i))
    (hD : IsGraphPathWithEnds F.cycle D c (F.tip i))
    (hKD : V(K) ∩ V(D) = {c, F.tip i}) (hcover : V(F.cycle) = V(K) ∪ V(D))
    (hkeep : ∀ j, j ≠ i → F.tip j ∈ V(K)) :
    ∃ (F' : L.CircuitFrame) (R' : F'.RayPair),
      4 ≤ V(F'.cycle).ncard ∧ F'.root = F.root ∧ F'.tip i = a ∧ F'.spoke i = A.initial ∧
      (∀ j, j ≠ i → F'.tip j = F.tip j ∧ F'.spoke j = F.spoke j) ∧
      R'.roots = R.roots ∧ R'.leftEnd = R.leftEnd ∧ R'.rightEnd = R.rightEnd ∧
      R'.leftSection = R.leftSection ∧ R'.rightSection = R.rightSection ∧ R'.middleSection = R.middleSection ∧
      V(A.tail) ⊆ V(F'.cycle) ∧ R'.targets ⊆ (R.targets ∪ V(A.tail)) ∪ V(P) := by
  classical
  let C := subgraphUnion S.G K (subgraphUnion S.G P A.tail)
  have haS := A.initial_path.le.vertexSet_mono A.initial_path.right_mem
  have hC := circuit_of_spoke_ear hs hP hK A.tail_path (fun h => hc ⟨i, h.symm⟩)
  let t' := Function.update F.tip i a
  let p' := Function.update F.spoke i A.initial
  have hPf (j : Fin 3) : IsFromToPathWithEnds S.G (p' j) L.ordinaryFrame V(C) (F.root j) (t' j) := by
    rcases eq_or_ne j i with rfl | hj
    · simpa [p', t', C] using prefix_to_replacement hP hK A.tail_path A.initial_path A.overlap ha
    · simpa [p', t', C, hj] using keep_spoke_at_replacement hP hK A.tail_path hj haS (hkeep j hj)
  have hsub (j : Fin 3) : p' j ≤ F.spoke j := by
    rcases eq_or_ne j i with rfl | hj
    · simpa [p'] using A.initial_path.le
    · simp [p', hj]
  have hCcontact : V(C) ∩ L.ordinaryFrame ⊆ range t' := by
    intro z hz
    rcases replacement_contact hP hK A.tail_path A.initial_path A.overlap ha hz with h | ⟨⟨_, j, rfl⟩, hn⟩
    · exact ⟨i, by simpa only [t', Function.update_self] using (show z = a from h).symm⟩
    · have hj : j ≠ i := fun e => hn (congrArg F.tip e)
      exact ⟨j, by simp [t', hj]⟩
  let F' : L.CircuitFrame :=
    ⟨C, p', F.root, t', hC, hPf, fun s t h => (F.disjoint h).mono
      (hsub s).vertexSet_mono (hsub t).vertexSet_mono, F.root_zero, F.root_one, F.root_two, hCcontact⟩
  obtain ⟨H₁, c₁, hH₁, hH₁s⟩ := ray_after_ear (F' := F') A hc hP hK hD hKD hcover hkeep rfl
    (fun i => (hsub i).vertexSet_mono) R.left_ray
  obtain ⟨H₂, c₂, hH₂, hH₂s⟩ := ray_after_ear (F' := F') A hc hP hK hD hKD hcover hkeep rfl
    (fun i => (hsub i).vertexSet_mono) R.right_ray
  let R' : F'.RayPair :=
    { leftRay := H₁
      rightRay := H₂
      leftContact := c₁
      rightContact := c₂
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := hH₁
      right_ray := hH₂
      distinct_ends := R.distinct_ends
      leftSection := R.leftSection
      rightSection := R.rightSection
      middleSection := R.middleSection
      left_path := R.left_path
      right_path := R.right_path
      middle_path := R.middle_path
      sections_disjoint := R.sections_disjoint
      left_inter := R.left_inter
      right_inter := R.right_inter }
  have haC : a ∉ V(F.cycle) := fun h => ha ((F.path i).eq_right_of_mem_Y haS h)
  have hcard : 4 ≤ V(F'.cycle).ncard := by
    have hmem : insert a (range F.tip) ⊆ V(F'.cycle) := by
      rintro z (rfl | ⟨j, rfl⟩)
      · exact Or.inr (Or.inl hP.path.right_mem)
      rcases eq_or_ne j i with rfl | hj
      · exact Or.inl hK.right_mem
      · exact Or.inl (hkeep j hj)
    have hn := Set.ncard_le_ncard hmem (S.finite_V.subset hC.1.vertexSet_mono)
    have hno : a ∉ range F.tip := fun ⟨j, e⟩ => haC (e ▸ (F.path j).right_mem_Y)
    rw [ncard_insert_of_notMem hno (finite_range _),
      ncard_range_of_injective F.tip_injective, Nat.card_fin] at hn
    exact hn
  refine ⟨F', R', hcard, rfl, by simp [F', t'], by simp [F', p'], ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ hz => Or.inr (Or.inr hz), ?_⟩
  · intro j hj
    exact ⟨by simp [F', t', hj], by simp [F', p', hj]⟩
  · have old {z : V} (hz : z ∈ R.targets) : z ∈ (R.targets ∪ V(A.tail)) ∪ V(P) :=
      Or.inl (Or.inl hz)
    have oldC {z : V} (hz : z ∈ V(F.cycle)) : z ∈ (R.targets ∪ V(A.tail)) ∪ V(P) :=
      old (Or.inl (Or.inl (Or.inl hz)))
    rintro z (((hz | hz) | hz) | hz)
    · rcases hz with hz | hz | hz
      · exact oldC (hK.le.vertexSet_mono hz)
      · exact Or.inr hz
      · exact Or.inl (Or.inr hz)
    · exact (hH₁s hz).elim (fun h => old (Or.inl (Or.inl (Or.inr h)))) oldC
    · exact (hH₂s hz).elim (fun h => old (Or.inl (Or.inr h))) oldC
    · exact old (Or.inr hz)


/-- A final bridge into the circuit or a ray can be extended to an ear
ending at a non-tip circuit vertex. Its only new vertices outside the
old target are on the original bridge. -/
theorem RayPair.ear_of_final_bridge (R : F.RayPair)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t))
    {i : Fin 3} {a b : V} {P : Graph V E}
    (hPa : a ∈ V(F.spoke i)) (ha : a ≠ F.tip i)
    (hb : b ∈ V(F.cycle) ∪ V(R.leftRay) ∪ V(R.rightRay))
    (hbfree : ∀ t r, Λ.vertex t r ≠ b)
    (hP : IsGraphPathWithEnds S.G P a b)
    (hPc : ∀ z ∈ V(P), z ≠ a → z ≠ b → z ∉ Λ.frame) :
    ∃ (J : Graph V E) (c : V), c ∈ V(F.cycle) ∧ c ∉ range F.tip ∧
      F.Ear J c a ∧ V(J) ⊆ V(P) ∪ R.targets ∧
      ((c = b ∧ J = P) ∨ ∃ H v, F.Ray H c v) := by
  let firstThree := Fin.castLE (by decide : 3 ≤ 5)
  have hthree (t : Fin 3) : R.paths (firstThree t) = F.spoke t := by fin_cases t <;> rfl
  have hbSp (t : Fin 3) : b ∉ V(F.spoke t) := by
    intro hb
    obtain ⟨r, hr⟩ := show b ∈ range (Λ.vertex (firstThree t)) from
      ((hΛ (firstThree t)).trans (congrArg (fun D : Graph V E => V(D)) (hthree t))).symm ▸ hb
    exact hbfree _ _ hr
  have hbleft : b ≠ R.leftEnd := fun e => by
    obtain ⟨r, hr⟩ := show R.leftEnd ∈ range (Λ.vertex 3) from
      (hΛ 3).symm ▸ R.left_path.right_mem
    exact hbfree 3 r (hr.trans e.symm)
  have hbright : b ≠ R.rightEnd := fun e => by
    obtain ⟨r, hr⟩ := show R.rightEnd ∈ range (Λ.vertex 4) from
      (hΛ 4).symm ▸ R.right_path.right_mem
    exact hbfree 4 r (hr.trans e.symm)
  have hbF : b ∉ L.ordinaryFrame := by
    intro hf
    rcases hb with (hb | hb) | hb
    · obtain ⟨t, rfl⟩ := F.cycle_contact ⟨hb, hf⟩
      exact hbSp _ (F.path t).1.right_mem
    · exact hbleft (R.left_ray.path.eq_right_of_mem_Y hb hf)
    · exact hbright (R.right_ray.path.eq_right_of_mem_Y hb hf)
  have haC : a ∉ V(F.cycle) := fun h => ha ((F.path i).eq_right_of_mem_Y hPa h)
  have meet {z : V} (hz : z ∈ V(P)) (hf : z ∈ Λ.frame) : z ∈ ({a, b} : Set V) := by
    by_contra hn
    exact hPc z hz (fun he => hn (Or.inl he)) (fun he => hn (Or.inr he)) hf
  have circ {z : V} (hz : z ∈ V(P)) (hf : z ∈ V(F.cycle)) : z = b :=
    (meet hz (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hf)))))).resolve_left fun e => haC (e ▸ hf)
  have spoke {t : Fin 3} {z : V} (hz : z ∈ V(P)) (hf : z ∈ V(F.spoke t)) : z = a := by
    have h := ((hΛ (firstThree t)).trans (congrArg (fun D : Graph V E => V(D)) (hthree t))).symm ▸ hf
    exact (meet hz (Or.inr (mem_iUnion.mpr ⟨firstThree t, h⟩))).resolve_right fun e => hbSp t (e ▸ hf)
  have onOrd {z : V} (hz : z ∈ V(P)) (hf : z ∈ L.ordinaryFrame) : z = a :=
    (meet hz (R.covers_circuit_frame hΛ (Or.inl (Or.inl hf)))).resolve_right fun e => hbF (e ▸ hf)
  have from_ray {H : Graph V E} {c v : V} (hH : F.Ray H c v) (hbH : b ∈ V(H)) (hbv : b ≠ v)
      (hHtarget : V(H) ⊆ R.targets) :
      ∃ (J : Graph V E) (c : V), c ∈ V(F.cycle) ∧ c ∉ range F.tip ∧
        F.Ear J c a ∧ V(J) ⊆ V(P) ∪ R.targets ∧
        ∃ H v, F.Ray H c v := by
    obtain ⟨U, W, hUH, _, hU, hW, _, hUW, _⟩ := hH.path.1.exists_split_at hbH
    have hUv : v ∉ V(U) := fun h =>
      hbv ((show v ∈ ({b} : Set V) from hUW ▸ ⟨h, hW.right_mem⟩).symm)
    have hUF : Disjoint V(U) L.ordinaryFrame := Set.disjoint_left.mpr fun z hz hf =>
      hUv (hH.path.eq_right_of_mem_Y (hUH.vertexSet_mono hz) hf ▸ hz)
    have hUS (j : Fin 3) := (hH.disjoint j).mono_left hUH.vertexSet_mono
    obtain ⟨J, hJ, hJs⟩ := Society.exists_path_subset_union_of_paths (hU.mono hH.path.1.le) hP.symm
    have hcn : c ∉ range F.tip := by
      rintro ⟨j, rfl⟩
      exact Set.disjoint_left.mp (hH.disjoint j) hH.path.1.left_mem (F.path j).1.right_mem
    refine ⟨J, c, hH.path.left_mem_X, hcn, ⟨hJ, ?_, ?_, ?_⟩,
      hJs.trans (union_subset_union (hUH.vertexSet_mono.trans hHtarget) Subset.rfl)
        |>.trans (union_comm _ _).subset, H, v, hH⟩
    · rintro z ⟨hz, hf⟩
      rcases hJs hz with hz | hz
      · exact hH.path.eq_left_of_mem_X (hUH.vertexSet_mono hz) hf
      · exact hH.path.eq_left_of_mem_X ((circ hz hf).symm ▸ hbH) hf
    · intro j z hz
      rcases hJs hz.1 with hz' | hz'
      · exact (Set.disjoint_left.mp (hUS j) hz' hz.2).elim
      · exact spoke hz' hz.2
    · rintro z ⟨hz, hf⟩
      rcases hJs hz with hz | hz
      · exact (Set.disjoint_left.mp hUF hz hf).elim
      · exact onOrd hz hf
  rcases hb with (hb | hb) | hb
  · refine ⟨P, b, hb, ?_, ⟨hP.symm, fun _ hz => circ hz.1 hz.2,
      fun _ _ hz => spoke hz.1 hz.2, fun _ hz => onOrd hz.1 hz.2⟩, subset_union_left, Or.inl ⟨rfl, rfl⟩⟩
    rintro ⟨j, rfl⟩
    exact hbSp _ (F.path j).1.right_mem
  · obtain ⟨J, c, hcC, hc, hJ, hsub, hr⟩ := from_ray R.left_ray hb hbleft
      (fun _ hz => Or.inl (Or.inl (Or.inr hz)))
    exact ⟨J, c, hcC, hc, hJ, hsub, Or.inr hr⟩
  · obtain ⟨J, c, hcC, hc, hJ, hsub, hr⟩ := from_ray R.right_ray hb hbright
      (fun _ hz => Or.inl (Or.inr hz))
    exact ⟨J, c, hcC, hc, hJ, hsub, Or.inr hr⟩


namespace RayPair

local notation "firstThree" => Fin.castLE (by decide : 3 ≤ 5)

/-- Shorten a chain whose final bridge has an ear through the circuit.
This case retains both other spoke tips on the replacement circuit,
so the new linkage is obtained by truncating one spoke. -/
theorem shorten_final_ear_with_retained_tips (R : F.RayPair)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hk : 3 ≤ k) (hs : S.G.Simple)
    (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t))
    (hW : ∀ t, ∃ W : GraphWalk (R.paths t) (R.roots t) (R.tips t),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex t))
    (hinj : Function.Injective fun p : (t : Fin 5) × Fin (Λ.length t + 1) => Λ.vertex p.1 p.2)
    {i : Fin 3} {p : Fin (Λ.length (firstThree i) + 1)}
    {x y c : V} {d : V × V} {pre : List (V × V)} {P J K D : Graph V E}
    (hx : x ∈ L.augmentationSources) (hxfree : ∀ t r, Λ.vertex t r ≠ x)
    (hxB : x ∉ R.targets) (hy : y ∈ R.targets)
    (hchain : Λ.BridgeChain x y (pre ++ [d, (Λ.vertex (firstThree i) p, y)]))
    (hskip : ∀ l m r e f, pre ++ [d, (Λ.vertex (firstThree i) p, y)] =
      l ++ (e :: m) ++ (f :: r) → ¬ Λ.Bridge e.1 f.2)
    (hP : IsGraphPathWithEnds S.G P (Λ.vertex (firstThree i) p) y)
    (hPc : ∀ z ∈ V(P), z ≠ Λ.vertex (firstThree i) p → z ≠ y → z ∉ Λ.frame)
    (hc : c ∉ range F.tip) (hJ : F.Ear J c (Λ.vertex (firstThree i) p))
    (hJsub : V(J) ⊆ V(P) ∪ R.targets)
    (hK : IsGraphPathWithEnds F.cycle K c (F.tip i))
    (hD : IsGraphPathWithEnds F.cycle D c (F.tip i))
    (hKD : V(K) ∩ V(D) = {c, F.tip i}) (hcover : V(F.cycle) = V(K) ∪ V(D))
    (hkeep : ∀ j, j ≠ i → F.tip j ∈ V(K)) :
    ∃ (F' : L.CircuitFrame) (R' : F'.RayPair) (Λ' : OrderedLinkage S.G L.augmentationSources R'.targets 5),
      4 ≤ V(F'.cycle).ncard ∧ F'.root 2 = F.root 2 ∧
      (∀ t, range (Λ'.vertex t) = V(R'.paths t)) ∧
      (∀ t, ∃ W : GraphWalk (R'.paths t) (R'.roots t) (R'.tips t),
        W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex t)) ∧
      Function.Injective (fun p : (t : Fin 5) × Fin (Λ'.length t + 1) => Λ'.vertex p.1 p.2) ∧
      x ∉ R'.targets ∧ (∀ t r, Λ'.vertex t r ≠ x) ∧
      ∃ z ∈ R'.targets, (∀ t r, Λ'.vertex t r ≠ z) ∧ ∃ m,
        Λ'.BridgeChain x z m ∧ m <+: pre ++ [d] ∧
        (∀ f ∈ m, ∀ Q, IsGraphPathWithEnds S.G Q f.1 f.2 →
          (∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ.frame) →
          ∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ'.frame) ∧
        m.length < (pre ++ [d, (Λ.vertex (firstThree i) p, y)]).length := by
  classical
  let e : V × V := (Λ.vertex (firstThree i) p, y)
  have hback : Λ.Back d.2 e.1 := (List.isChain_cons_cons.mp hchain.backwards.right_of_append).1
  obtain ⟨t, r, s, hrs, _, he⟩ := hback
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp
    (hinj (a₁ := ⟨firstThree i, p⟩) (a₂ := ⟨t, r⟩) he)
  obtain ⟨A, hA, hAt⟩ := R.ordered_spoke_cut hk hΛ hW hinj i p
  have htip (t : Fin 3) : R.tips (firstThree t) = F.tip t := by fin_cases t <;> rfl
  have hpath (t : Fin 3) : R.paths (firstThree t) = F.spoke t := by fin_cases t <;> rfl
  have ha : e.1 ≠ F.tip i := fun h => by
    have eq := h.trans ((R.ordered_ends hk hΛ (firstThree i)).2.trans (htip i)).symm
    have h := hinj (a₁ := ⟨firstThree i, p⟩) (a₂ := ⟨firstThree i, Fin.last _⟩) eq
    exact (hrs.trans_le (Fin.le_last _)).ne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  obtain ⟨F', R', hcard, _, hti, hsi, hother, hroots, hleft, hright, hleftS, hrightS, _,
    htail, htarget⟩ := R.absorb_ear_with_retained_tips A hs ha hc hJ hK hD hKD hcover hkeep
  let cut (t : Fin 5) : Fin (Λ.length t + 1) :=
    if h : t = firstThree i then (by subst t; exact p) else Fin.last _
  have hp : cut (firstThree i) = p := by simp [cut]
  have hNewTip (t : Fin 3) : R'.tips (firstThree t) = F'.tip t := by fin_cases t <;> rfl
  have hNewPath (t : Fin 3) : R'.paths (firstThree t) = F'.spoke t := by fin_cases t <;> rfl
  have hsame (t : Fin 5) (hi : t ≠ firstThree i) :
      R'.tips t = R.tips t ∧ R'.paths t = R.paths t := by
    by_cases ht : t.val < 3
    · let j : Fin 3 := ⟨t.val, ht⟩
      have eq : firstThree j = t := Fin.ext rfl
      obtain ⟨hT, hP⟩ := hother j (fun h => hi (eq.symm ▸ congrArg firstThree h))
      rw [← eq]
      exact ⟨(hNewTip j).trans (hT.trans (htip j).symm),
        (hNewPath j).trans (hP.trans (hpath j).symm)⟩
    · have hs := t.isLt
      have h : t.val = 3 ∨ t.val = 4 := by omega
      rcases h.imp (fun eq : t.val = 3 => show t = 3 from Fin.ext eq)
        (fun eq : t.val = 4 => show t = 4 from Fin.ext eq) with rfl | rfl
      · exact ⟨hleft, hleftS⟩
      · exact ⟨hright, hrightS⟩
  have path_le (t : Fin 5) : R'.paths t ≤ R.paths t := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hNewPath, hpath, hsi]
      exact A.initial_path.le
    rw [(hsame t hi).2]
  have endCut (t : Fin 5) : Λ.vertex t (cut t) = R'.tips t := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hp, hNewTip, hti]
    · rw [show cut t = Fin.last _ by simp [cut, hi], (R.ordered_ends hk hΛ t).2, (hsame t hi).1]
  have newRange (t : Fin 5) : {z | ∃ r ≤ cut t, Λ.vertex t r = z} = V(R'.paths t) := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hp, ← hA, hNewPath, hsi]
    · rw [show cut t = Fin.last _ by simp [cut, hi], (hsame t hi).2, ← hΛ]
      ext z
      exact ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, Fin.le_last _, h⟩⟩
  have meet_new (t : Fin 5) (r : Fin (Λ.length t + 1)) (hr : r ≤ cut t) :
      Λ.vertex t r ∈ R'.targets ↔ r = cut t := by
    have h := R'.fromTo hk t
    constructor
    · intro hf
      have hz : Λ.vertex t r ∈ V(R'.paths t) := newRange t ▸ ⟨r, hr, rfl⟩
      have eq := (h.eq_right_of_mem_Y hz hf).trans (endCut t).symm
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨t, r⟩) (a₂ := ⟨t, cut t⟩) eq)).2
    · rintro rfl
      rw [endCut]
      exact h.right_mem_Y
  have lost (t : Fin 5) (r : Fin (Λ.length t + 1)) (hr : cut t < r) : Λ.vertex t r ∈ R'.targets := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hp] at hr
      exact Or.inl (Or.inl (Or.inl (htail (hAt.symm ▸ ⟨r, hr.le, rfl⟩))))
    rw [show cut t = Fin.last _ by simp [cut, hi]] at hr
    exact ((Fin.le_last r).not_gt hr).elim
  have target_bound : R'.targets ⊆ Λ.frame ∪ V(P) := by
    intro z hz
    rcases htarget hz with (hz | hz) | hz
    · exact Or.inl (Or.inl (Or.inr hz))
    · obtain ⟨r, _, rfl⟩ := hAt ▸ hz
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨firstThree i, mem_range_self r⟩))
    · exact (hJsub hz).elim Or.inr (fun h => Or.inl (Or.inl (Or.inr h)))
  have hx' : x ∉ R'.targets := by
    intro h
    rcases htarget h with (h | h) | h
    · exact hxB h
    · obtain ⟨r, _, he⟩ := hAt ▸ h
      exact hxfree _ _ he
    · rcases hJsub h with h | h
      · exact hPc x h (hxfree (firstThree i) p).symm (fun he => hxB (he.symm ▸ hy)) (Or.inl (Or.inl hx))
      · exact hxB h
  let Λ' := Λ.truncateSpokes cut meet_new
  obtain ⟨z, m, hz, hzf, hm, hlen, hprefix⟩ :=
    Λ.shorter_chain_after_truncating cut meet_new lost hinj hP hPc target_bound hchain hskip
      ⟨firstThree i, by rw [hp]⟩
  refine ⟨F', R', Λ', hcard, congrFun hroots 2,
    fun t => (Λ.truncateSpokes_range cut meet_new t).trans (newRange t),
    R.truncated_walks R' hk cut meet_new hW hroots path_le endCut, R.truncation_injective cut meet_new hinj,
    hx', fun t r => hxfree t _, z, hz, hzf, m, hm, hprefix, ?_, hlen⟩
  have hFrame : Λ'.frame ⊆ Λ.frame ∪ V(P) := by
    rintro z ((h | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact target_bound h
    · obtain ⟨t, ht⟩ := mem_iUnion.mp h
      obtain ⟨r, _, rfl⟩ := Λ.truncateSpokes_range cut meet_new t ▸ ht
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨t, mem_range_self r⟩))
  intro f hf Q hQ hQc z hz hza hzb hf'
  obtain ⟨l, r, he⟩ := List.append_of_mem (hprefix.sublist.subset hf)
  have hEq : pre ++ [d, e] = l ++ (f :: r) ++ [e] := by
    have hEq : pre ++ [d, e] = (pre ++ [d]) ++ [e] := by simp
    rw [hEq, he]
  have hdis := OrderedLinkage.disjoint_off_frame_of_no_shortcut (hEq ▸ hchain)
    (hskip l r [] f e hEq) hQ hP hQc hPc
  have hn := hQc z hz hza hzb
  exact Set.disjoint_left.mp hdis ⟨hz, hn⟩ ⟨(hFrame hf').resolve_left hn, hn⟩

end RayPair


private theorem retaining_arcs_of_side {i j t : Fin 3} {U M W : Graph V E} {c : V}
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hU : IsGraphPathWithEnds F.cycle U (F.tip i) (F.tip j))
    (hV : IsGraphPathWithEnds F.cycle M (F.tip j) (F.tip t))
    (hW : IsGraphPathWithEnds F.cycle W (F.tip t) (F.tip i))
    (hUV : V(U) ∩ V(M) ⊆ {F.tip j})
    (hVW : V(M) ∩ V(W) ⊆ {F.tip t})
    (hWU : V(W) ∩ V(U) ⊆ {F.tip i})
    (hcover : V(F.cycle) = V(U) ∪ (V(M) ∪ V(W)))
    (hc : c ∈ V(U)) (hcn : c ∉ range F.tip) :
    ∃ K D, IsGraphPathWithEnds F.cycle K c (F.tip i) ∧
      IsGraphPathWithEnds F.cycle D c (F.tip i) ∧ V(K) ∩ V(D) = {c, F.tip i} ∧
      V(F.cycle) = V(K) ∪ V(D) ∧ ∀ s, s ≠ i → F.tip s ∈ V(K) := by
  obtain ⟨D, X, hDU, hXU, hD, hX, hu, hDX, _⟩ := hU.exists_split_at hc
  have hDj : F.tip j ∉ V(D) := fun h =>
    hcn ⟨j, show F.tip j ∈ ({c} : Set _) from hDX ▸ ⟨h, hX.right_mem⟩⟩
  have hXi : F.tip i ∉ V(X) := fun h =>
    hcn ⟨i, show F.tip i ∈ ({c} : Set _) from hDX ▸ ⟨hD.left_mem, h⟩⟩
  have hXV : V(X) ∩ V(M) = {F.tip j} :=
    subset_antisymm (fun _ h => hUV ⟨hXU.vertexSet_mono h.1, h.2⟩)
      (singleton_subset_iff.mpr ⟨hX.right_mem, hV.left_mem⟩)
  let N := subgraphUnion F.cycle X M
  have hM := (hX.mono hU.le).subgraphUnion hV hXV
  have hMW : V(N) ∩ V(W) = {F.tip t} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hM.right_mem, hW.left_mem⟩)
    rintro z ⟨hz | hz, hw⟩
    · exact (hXi (hWU ⟨hw, hXU.vertexSet_mono hz⟩ ▸ hz)).elim
    · exact hVW ⟨hz, hw⟩
  let K := subgraphUnion F.cycle N W
  have hK := hM.subgraphUnion hW hMW
  refine ⟨K, D, hK, hD.symm.mono hU.le, ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro z ⟨(hz | hz) | hz, hd⟩
      · exact Or.inl (show z ∈ ({c} : Set V) from hDX ▸ ⟨hd, hz⟩)
      · exact (hDj (hUV ⟨hDU.vertexSet_mono hd, hz⟩ ▸ hd)).elim
      · exact Or.inr (hWU ⟨hz, hDU.vertexSet_mono hd⟩)
    · rintro _ (rfl | rfl)
      · exact ⟨hK.left_mem, hD.right_mem⟩
      · exact ⟨hK.right_mem, hD.left_mem⟩
  · rw [hcover, ← hu]
    change (V(D) ∪ V(X)) ∪ (V(M) ∪ V(W)) = ((V(X) ∪ V(M)) ∪ V(W)) ∪ V(D)
    ac_rfl
  · intro s hs
    have hj : F.tip j ∈ V(K) := Or.inl (Or.inl hX.right_mem)
    have ht : F.tip t ∈ V(K) := Or.inl (Or.inr hV.right_mem)
    have h : s = j ∨ s = t := by
      have hiBound := i.isLt
      have hjBound := j.isLt
      have htBound := t.isLt
      have hsBound := s.isLt
      have ha := Fin.val_ne_of_ne hij
      have hb := Fin.val_ne_of_ne hit
      have hc := Fin.val_ne_of_ne hjt
      have hd := Fin.val_ne_of_ne hs
      have e : s.val = j.val ∨ s.val = t.val := by omega
      exact e.imp Fin.ext Fin.ext
    exact h.elim (fun e => e.symm ▸ hj) (fun e => e.symm ▸ ht)

/-- If the ear contact and the vacated spoke tip lie on one of the
original three circuit sections, the complementary arc keeps both
other spoke tips. -/
theorem Arcs.retaining_arcs_of_adjacent_contact (A : F.Arcs) {i : Fin 3} {c : V}
    (hc : c ∉ range F.tip)
    (hadj : c ∈ (![V(A.crossing) ∪ V(A.left), V(A.crossing) ∪ V(A.right), V(A.left) ∪ V(A.right)] :
      Fin 3 → Set V) i) :
    ∃ K D, IsGraphPathWithEnds F.cycle K c (F.tip i) ∧
      IsGraphPathWithEnds F.cycle D c (F.tip i) ∧ V(K) ∩ V(D) = {c, F.tip i} ∧
      V(F.cycle) = V(K) ∪ V(D) ∧ ∀ s, s ≠ i → F.tip s ∈ V(K) := by
  have hCl : V(A.left) ∩ V(A.crossing) ⊆ {F.tip 0} :=
    fun _ h => A.crossing_left ⟨h.2, h.1⟩
  have hCr : V(A.right) ∩ V(A.crossing) ⊆ {F.tip 1} :=
    fun _ h => A.crossing_right ⟨h.2, h.1⟩
  have hLr : V(A.right) ∩ V(A.left) ⊆ {F.tip 2} :=
    fun _ h => A.left_right ⟨h.2, h.1⟩
  fin_cases i
  · rcases hadj with h | h
    · exact retaining_arcs_of_side (by decide) (by decide) (by decide)
        A.crossing_path A.right_path A.left_path.symm A.crossing_right hLr hCl
        (by rw [A.cover]; ac_rfl) h hc
    · exact retaining_arcs_of_side (by decide) (by decide) (by decide)
        A.left_path A.right_path.symm A.crossing_path.symm A.left_right hCr A.crossing_left
        (by rw [A.cover]; ac_rfl) h hc
  · rcases hadj with h | h
    · exact retaining_arcs_of_side (by decide) (by decide) (by decide)
        A.crossing_path.symm A.left_path A.right_path.symm A.crossing_left A.left_right hCr
        A.cover h hc
    · exact retaining_arcs_of_side (by decide) (by decide) (by decide)
        A.right_path A.left_path.symm A.crossing_path hLr hCl A.crossing_right
        (by rw [A.cover]; ac_rfl) h hc
  · rcases hadj with h | h
    · exact retaining_arcs_of_side (by decide) (by decide) (by decide)
        A.left_path.symm A.crossing_path A.right_path hCl A.crossing_right hLr
        (by rw [A.cover]; ac_rfl) h hc
    · exact retaining_arcs_of_side (by decide) (by decide) (by decide)
        A.right_path.symm A.crossing_path.symm A.left_path hCr A.crossing_left A.left_right
        (by rw [A.cover]; ac_rfl) h hc


/-- The complementary arc may omit one old tip. Extend its spoke along
the discarded arc to the vacated tip of the truncated spoke. -/
theorem ear_frame_with_moved_contact {i j : Fin 3} {a c v : V} {P K D E' : Graph V E}
    (A : F.SpokeCut i a) (hs : S.G.Simple) (hij : i ≠ j)
    (ha : a ≠ F.tip i) (hc : c ∉ range F.tip) (hP : F.Ear P c a)
    (hK : IsGraphPathWithEnds F.cycle K c (F.tip i))
    (hKD : V(K) ∩ V(D) ⊆ {c, F.tip i})
    (hE : IsGraphPathWithEnds F.cycle E' (F.tip j) v)
    (hED : V(E') ⊆ V(D)) (hv : v ∈ ({c, F.tip i} : Set V))
    (hEnds : V(E') ∩ {c, F.tip i} ⊆ {v}) (hKj : F.tip j ∉ V(K))
    (hkeep : ∀ t, t ≠ i → t ≠ j → F.tip t ∈ V(K)) :
    ∃ F' : L.CircuitFrame,
      F'.cycle = subgraphUnion S.G K (subgraphUnion S.G P A.tail) ∧
      4 ≤ V(F'.cycle).ncard ∧ F'.root = F.root ∧ F'.tip i = a ∧ F'.tip j = v ∧
      F'.spoke i = A.initial ∧ F'.spoke j = subgraphUnion S.G (F.spoke j) E' ∧
      (∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t) := by
  classical
  let C := subgraphUnion S.G K (subgraphUnion S.G P A.tail)
  have hC := circuit_of_spoke_ear hs hP hK A.tail_path (fun e => hc ⟨i, e.symm⟩)
  have haS := A.initial_path.le.vertexSet_mono A.initial_path.right_mem
  have hiO : F.tip i ∉ L.ordinaryFrame := fun h => ha (A.tip_ordinary h).symm
  have haC : a ∉ V(F.cycle) := fun h => ha ((F.path i).eq_right_of_mem_Y haS h)
  have hEi {t : Fin 3} (ht : t ≠ j) (hti : t ≠ i) : F.tip t ∉ V(E') := by
    intro h
    have e := hKD ⟨hkeep t hti ht, hED h⟩
    exact e.elim (fun e => hc ⟨t, e⟩) (F.tip_injective.ne hti)
  have hvC : v ∈ V(C) := hv.elim (fun e => Or.inl (e.symm ▸ hK.left_mem))
    (fun e => Or.inl (e.symm ▸ hK.right_mem))
  have hEC : V(E') ∩ V(C) ⊆ {v} := by
    rintro z ⟨he, hz | hz | hz⟩
    · exact hEnds ⟨he, hKD ⟨hz, hED he⟩⟩
    · exact hEnds ⟨he, Or.inl (hP.cycle_contact ⟨hz, hE.le.vertexSet_mono he⟩)⟩
    · exact hEnds ⟨he, Or.inr ((F.path i).eq_right_of_mem_Y
        (A.tail_path.le.vertexSet_mono hz) (hE.le.vertexSet_mono he))⟩
  have hjC : Disjoint V(F.spoke j) V(C) := by
    refine Set.disjoint_left.mpr fun z hz hc => ?_
    rcases hc with h | h | h
    · exact hKj ((F.path j).eq_right_of_mem_Y hz (hK.le.vertexSet_mono h) ▸ h)
    · exact Set.disjoint_left.mp (F.disjoint hij) haS (hP.spoke_contact j ⟨h, hz⟩ ▸ hz)
    · exact Set.disjoint_left.mp (F.disjoint hij.symm) hz (A.tail_path.le.vertexSet_mono h)
  let R := subgraphUnion S.G (F.spoke j) E'
  have hR : IsGraphPathWithEnds S.G R (F.root j) v := by
    have hJE : V(F.spoke j) ∩ V(E') = {F.tip j} :=
      subset_antisymm (fun _ h => (F.path j).eq_right_of_mem_Y h.1 (hE.le.vertexSet_mono h.2))
        (singleton_subset_iff.mpr ⟨(F.path j).1.right_mem, hE.left_mem⟩)
    exact (F.path j).1.subgraphUnion (hE.mono F.circuit.1) hJE
  have hR' : IsFromToPathWithEnds S.G R L.ordinaryFrame V(C) (F.root j) v := by
    refine ⟨hR, subset_antisymm ?_
      (singleton_subset_iff.mpr ⟨hR.left_mem, (F.path j).left_mem_X⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hR.right_mem, hvC⟩)⟩
    · rintro z ⟨hz | hz, hf⟩
      · exact (F.path j).eq_left_of_mem_X hz hf
      · obtain ⟨t, rfl⟩ := F.cycle_contact ⟨hE.le.vertexSet_mono hz, hf⟩
        rcases eq_or_ne t i with rfl | hi
        · exact (hiO hf).elim
        rcases eq_or_ne t j with rfl | hj
        · exact (F.path t).eq_left_of_mem_X (F.path t).1.right_mem hf
        · exact (hEi hj hi hz).elim
    · rintro z ⟨hz | hz, hf⟩
      · exact (Set.disjoint_left.mp hjC hz hf).elim
      · exact hEC ⟨hz, hf⟩
  have hEinit : Disjoint V(E') V(A.initial) := by
    refine Set.disjoint_left.mpr fun z hz hf => ?_
    have e := (F.path i).eq_right_of_mem_Y (A.initial_path.le.vertexSet_mono hf) (hE.le.vertexSet_mono hz)
    exact ha (A.prefix_old_tip (e ▸ hf)).symm
  have hEother {t : Fin 3} (ht : t ≠ j) (hi : t ≠ i) : Disjoint V(E') V(F.spoke t) :=
    Set.disjoint_left.mpr fun _ hz hf => hEi ht hi
      ((F.path t).eq_right_of_mem_Y hf (hE.le.vertexSet_mono hz) ▸ hz)
  let p' := Function.update (Function.update F.spoke i A.initial) j R
  let t' := Function.update (Function.update F.tip i a) j v
  have hPf (t : Fin 3) : IsFromToPathWithEnds S.G (p' t) L.ordinaryFrame V(C) (F.root t) (t' t) := by
    rcases eq_or_ne t i with rfl | hi
    · simpa [p', t', C, hij] using prefix_to_replacement hP hK A.tail_path A.initial_path A.overlap ha
    rcases eq_or_ne t j with rfl | hj
    · simpa [p', t'] using hR'
    simpa [p', t', C, hi, hj] using keep_spoke_at_replacement hP hK A.tail_path hi haS (hkeep t hi hj)
  have hsub (t : Fin 3) (ht : t ≠ j) : p' t ≤ F.spoke t := by
    rcases eq_or_ne t i with rfl | hi
    · simpa [p', hij] using A.initial_path.le
    simp [p', hi, ht]
  have hdis : Pairwise fun s t => Disjoint V(p' s) V(p' t) := by
    suffices one : ∀ t, t ≠ j → Disjoint V(R) V(p' t) by
      intro s t h
      rcases eq_or_ne s j with rfl | hj
      · simpa [p'] using one t h.symm
      rcases eq_or_ne t j with rfl | ht
      · simpa [p'] using (one s h).symm
      exact (F.disjoint h).mono (hsub s hj).vertexSet_mono (hsub t ht).vertexSet_mono
    intro t ht
    rcases eq_or_ne t i with rfl | hi
    · have h := ((F.disjoint hij.symm).mono_right A.initial_path.le.vertexSet_mono).union_left hEinit
      simpa [p', hij, R] using h
    · have h := (F.disjoint ht.symm).union_left (hEother ht hi)
      simpa [p', hi, ht, R] using h
  have hC' : V(C) ∩ L.ordinaryFrame ⊆ range t' := by
    intro z hz
    rcases replacement_contact hP hK A.tail_path A.initial_path A.overlap ha hz with h | ⟨⟨hzK, t, rfl⟩, hn⟩
    · exact ⟨i, by simpa only [t', Function.update_of_ne hij, Function.update_self] using (show z = a from h).symm⟩
    · have hi : t ≠ i := fun e => hn (congrArg F.tip e)
      have hj : t ≠ j := fun e => hKj (congrArg F.tip e ▸ hzK)
      exact ⟨t, by simp [t', hi, hj]⟩
  let F' : L.CircuitFrame :=
    ⟨C, p', F.root, t', hC, hPf, hdis, F.root_zero, F.root_one, F.root_two, hC'⟩
  have hcard : 4 ≤ V(F'.cycle).ncard := by
    let w := if v = c then F.tip i else c
    have hw : w ∈ V(K) := by
      by_cases he : v = c
      · simpa [w, he] using hK.right_mem
      · simpa [w, he] using hK.left_mem
    have hwv : w ≠ v := by
      by_cases he : v = c
      · simpa [w, he] using (fun e => hc ⟨i, e⟩ : F.tip i ≠ c)
      · simpa [w, he] using (fun h => he h.symm : c ≠ v)
    have hwother {t : Fin 3} (hti : t ≠ i) : F.tip t ≠ w := by
      by_cases he : v = c
      · simpa [w, he] using F.tip_injective.ne hti
      · simpa [w, he] using (fun e => hc ⟨t, e⟩ : F.tip t ≠ c)
    have hwN : w ∉ range F'.tip := by
      rintro ⟨t, ht⟩
      rcases eq_or_ne t i with rfl | hi
      · have e : a = w := by simpa [F', t', hij] using ht
        exact haC (e.symm ▸ hK.le.vertexSet_mono hw)
      rcases eq_or_ne t j with rfl | hj
      · exact hwv (by simpa [F', t'] using ht.symm)
      exact hwother hi (by simpa [F', t', hi, hj] using ht)
    have hmem : insert w (range F'.tip) ⊆ V(F'.cycle) :=
      insert_subset (show w ∈ V(C) from Or.inl hw)
        (fun _ ⟨t, he⟩ => he ▸ (F'.path t).right_mem_Y)
    have hn := ncard_le_ncard hmem (S.finite_V.subset hC.1.vertexSet_mono)
    rw [ncard_insert_of_notMem hwN (finite_range _), ncard_range_of_injective F'.tip_injective, Nat.card_fin] at hn
    exact hn
  exact ⟨F', rfl, hcard, rfl, by simp [F', t', hij], by simp [F', t'],
    by simp [F', p', hij], by simp [F', p', R], fun t hi hj => ⟨by simp [F', t', hi, hj], by simp [F', p', hi, hj]⟩⟩



theorem ear_frame_with_moved_tip {i j : Fin 3} {a c : V} {P K D E' : Graph V E}
    (A : F.SpokeCut i a) (hs : S.G.Simple) (hij : i ≠ j)
    (ha : a ≠ F.tip i) (hc : c ∉ range F.tip) (hP : F.Ear P c a)
    (hK : IsGraphPathWithEnds F.cycle K c (F.tip i))
    (hKD : V(K) ∩ V(D) ⊆ {c, F.tip i})
    (hE : IsGraphPathWithEnds F.cycle E' (F.tip j) (F.tip i))
    (hED : V(E') ⊆ V(D)) (hEc : c ∉ V(E')) (hKj : F.tip j ∉ V(K))
    (hkeep : ∀ t, t ≠ i → t ≠ j → F.tip t ∈ V(K)) :
    ∃ F' : L.CircuitFrame,
      F'.cycle = subgraphUnion S.G K (subgraphUnion S.G P A.tail) ∧
      4 ≤ V(F'.cycle).ncard ∧ F'.root = F.root ∧ F'.tip i = a ∧ F'.tip j = F.tip i ∧
      F'.spoke i = A.initial ∧ F'.spoke j = subgraphUnion S.G (F.spoke j) E' ∧
      (∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t) := by
  apply ear_frame_with_moved_contact A hs hij ha hc hP hK hKD hE hED (Or.inr rfl) _ hKj hkeep
  rintro z ⟨hz, h | h⟩
  · exact (hEc (h ▸ hz)).elim
  · exact h

private theorem ray_after_ear_moving_tip {i j : Fin 3} {a c : V} {P K D E' T : Graph V E}
    {F' : L.CircuitFrame} (C₀ : F.Arcs) (A : F.SpokeCut i a) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S) (hij : i ≠ j)
    (hc : c ∉ range F.tip) (hP : F.Ear P c a)
    (hK : IsGraphPathWithEnds F.cycle K c (F.tip i))
    (hT : IsGraphPathWithEnds F.cycle T c (F.tip j))
    (hE : IsGraphPathWithEnds F.cycle E' (F.tip j) (F.tip i))
    (hKD : V(K) ∩ V(D) ⊆ {c, F.tip i}) (hcover : V(F.cycle) = V(K) ∪ V(D))
    (hDT : V(D) = V(E') ∪ V(T)) (hET : V(E') ∩ V(T) ⊆ {F.tip j})
    (hEL : V(E') ∩ V(C₀.left) ⊆ {F.tip i, F.tip j})
    (hkeep : ∀ t, t ≠ i → t ≠ j → F.tip t ∈ V(K))
    (hC' : F'.cycle = subgraphUnion S.G K (subgraphUnion S.G P A.tail))
    (hFi : F'.spoke i = A.initial) (hFj : F'.spoke j = subgraphUnion S.G (F.spoke j) E')
    (hFother : ∀ t, t ≠ i → t ≠ j → F'.spoke t = F.spoke t)
    {H : Graph V E} {w x : V} (hH : F.Ray H w x) :
    ∃ (H' : Graph V E) (w' : V), F'.Ray H' w' x ∧ V(H') ⊆ V(H) ∪ V(T) := by
  have hwleft := C₀.outside_ray_on_left hk hno hH
  have hHE : Disjoint V(H) V(E') := by
    refine Set.disjoint_left.mpr fun z hz he => ?_
    have eq := hH.path.eq_left_of_mem_X hz (hE.le.vertexSet_mono he)
    rcases hEL ⟨he, eq.symm ▸ hwleft⟩ with h | h
    · exact Set.disjoint_left.mp (hH.disjoint i) hz (h.symm ▸ (F.path i).1.right_mem)
    · exact Set.disjoint_left.mp (hH.disjoint j) hz (h.symm ▸ (F.path j).1.right_mem)
  have hHsp (t : Fin 3) : Disjoint V(H) V(F'.spoke t) := by
    rcases eq_or_ne t i with rfl | hi
    · rw [hFi]
      exact (hH.disjoint t).mono_right A.initial_path.le.vertexSet_mono
    rcases eq_or_ne t j with rfl | hj
    · rw [hFj]
      exact (hH.disjoint t).union_right hHE
    rw [hFother t hi hj]
    exact hH.disjoint t
  by_cases hmeets : (V(H) ∩ V(F'.cycle)).Nonempty
  · obtain ⟨z, _, U, hUH, hU, hUi, _⟩ := hH.path.1.exists_last_hit hmeets
    refine ⟨U, z, ⟨⟨hU.mono hH.path.1.le, hUi, ?_⟩,
        fun t => (hHsp t).mono_left hUH.vertexSet_mono, hH.outside⟩,
      hUH.vertexSet_mono.trans subset_union_left⟩
    exact subset_antisymm (fun _ h => hH.path.eq_right_of_mem_Y (hUH.vertexSet_mono h.1) h.2)
      (singleton_subset_iff.mpr ⟨hU.right_mem, hH.path.right_mem_Y⟩)
  · have hwK : w ∉ V(K) := fun h => hmeets ⟨w, hH.path.1.left_mem, hC'.symm ▸ Or.inl h⟩
    have hwD : w ∈ V(D) := ((hcover ▸ hH.path.left_mem_X : w ∈ V(K) ∪ V(D))).resolve_left hwK
    have hwT : w ∈ V(T) := ((hDT ▸ hwD : w ∈ V(E') ∪ V(T))).resolve_left
      (Set.disjoint_left.mp hHE hH.path.1.left_mem)
    obtain ⟨U, W, hUT, _, hU', hW', _, hUW, _⟩ := hT.exists_split_at hwT
    have hU := hU'.mono hT.le
    have hUj : F.tip j ∉ V(U) := fun h =>
      Set.disjoint_left.mp (hH.disjoint j) hH.path.1.left_mem
        ((show F.tip j ∈ ({w} : Set V) from hUW ▸ ⟨h, hW'.right_mem⟩) ▸ (F.path j).1.right_mem)
    have hUi : F.tip i ∉ V(U) := fun h =>
      F.tip_injective.ne hij (hET ⟨hE.right_mem, hUT.vertexSet_mono h⟩)
    have hUtip (t : Fin 3) : F.tip t ∉ V(U) := by
      rcases eq_or_ne t i with rfl | hi
      · exact hUi
      rcases eq_or_ne t j with rfl | hj
      · exact hUj
      intro h
      rcases hKD ⟨hkeep t hi hj, hDT.symm ▸ Or.inr (hUT.vertexSet_mono h)⟩ with h | h
      · exact hc ⟨t, h⟩
      · exact F.tip_injective.ne hi h
    have hUO : Disjoint V(U) L.ordinaryFrame := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      obtain ⟨t, rfl⟩ := F.cycle_contact ⟨hU.le.vertexSet_mono hz, hf⟩
      exact hUtip t hz
    have old (t : Fin 3) : Disjoint V(U) V(F.spoke t) :=
      Set.disjoint_left.mpr fun z hz hf => hUtip t
        ((F.path t).eq_right_of_mem_Y hf (hU.le.vertexSet_mono hz) ▸ hz)
    have hUS (t : Fin 3) : Disjoint V(U) V(F'.spoke t) := by
      rcases eq_or_ne t i with rfl | hi
      · rw [hFi]
        exact (old t).mono_right A.initial_path.le.vertexSet_mono
      rcases eq_or_ne t j with rfl | hj
      · rw [hFj]
        exact (old t).union_right (Set.disjoint_left.mpr fun z hz hf =>
          hUj (hET ⟨hf, hUT.vertexSet_mono hz⟩ ▸ hz))
      rw [hFother t hi hj]
      exact old t
    have hUC : V(U) ∩ V(F'.cycle) ⊆ {c} := by
      intro z hz
      have hf := hz.2
      rw [hC'] at hf
      rcases hf with hf | hf | hf
      · exact (hKD ⟨hf, hDT.symm ▸ Or.inr (hUT.vertexSet_mono hz.1)⟩).resolve_right fun eq => hUi (eq ▸ hz.1)
      · exact hP.cycle_contact ⟨hf, hU.le.vertexSet_mono hz.1⟩
      · exact (Set.disjoint_left.mp (old i) hz.1 (A.tail_path.le.vertexSet_mono hf)).elim
    have hUH : V(U) ∩ V(H) = {w} :=
      subset_antisymm (fun _ h => hH.path.eq_left_of_mem_X h.2 (hU.le.vertexSet_mono h.1))
        (singleton_subset_iff.mpr ⟨hU.right_mem, hH.path.1.left_mem⟩)
    let H' := subgraphUnion S.G U H
    have hH' := (hU.mono F.circuit.1).subgraphUnion hH.path.1 hUH
    refine ⟨H', c, ⟨⟨hH', ?_, ?_⟩, fun t => (hUS t).union_left (hHsp t), hH.outside⟩,
      union_subset_union hUT.vertexSet_mono Subset.rfl |>.trans (union_comm _ _).subset⟩
    · refine subset_antisymm ?_ ?_
      · rintro z ⟨hz | hz, hf⟩
        · exact hUC ⟨hz, hf⟩
        · exact (hmeets ⟨z, hz, hf⟩).elim
      · rw [hC']
        exact singleton_subset_iff.mpr ⟨hH'.left_mem, Or.inl hK.left_mem⟩
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hH'.right_mem, hH.path.right_mem_Y⟩)
      rintro z ⟨hz | hz, hf⟩
      · exact (Set.disjoint_left.mp hUO hz hf).elim
      · exact hH.path.eq_right_of_mem_Y hz hf


private theorem moving_arcs_of_side {i j t : Fin 3} {U M E' Z : Graph V E} {c : V}
    (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (hU : IsGraphPathWithEnds F.cycle U (F.tip j) (F.tip t))
    (hM : IsGraphPathWithEnds F.cycle M (F.tip t) (F.tip i))
    (hE : IsGraphPathWithEnds F.cycle E' (F.tip j) (F.tip i))
    (hUM : V(U) ∩ V(M) ⊆ {F.tip t})
    (hME : V(M) ∩ V(E') ⊆ {F.tip i})
    (hEU : V(E') ∩ V(U) ⊆ {F.tip j})
    (hcover : V(F.cycle) = V(U) ∪ (V(M) ∪ V(E')))
    (hEZ : V(E') ∩ V(Z) ⊆ {F.tip i, F.tip j})
    (hc : c ∈ V(U)) (hcn : c ∉ range F.tip) :
    ∃ (j : Fin 3) (K D E' T : Graph V E), i ≠ j ∧ IsGraphPathWithEnds F.cycle K c (F.tip i) ∧
      IsGraphPathWithEnds F.cycle T c (F.tip j) ∧ IsGraphPathWithEnds F.cycle E' (F.tip j) (F.tip i) ∧
      V(K) ∩ V(D) ⊆ {c, F.tip i} ∧ V(F.cycle) = V(K) ∪ V(D) ∧ V(D) = V(E') ∪ V(T) ∧
      V(E') ∩ V(T) ⊆ {F.tip j} ∧ V(E') ∩ V(Z) ⊆ {F.tip i, F.tip j} ∧
      c ∉ V(E') ∧ F.tip j ∉ V(K) ∧ (∀ s, s ≠ i → s ≠ j → F.tip s ∈ V(K)) ∧ V(T) ⊆ V(U) := by
  obtain ⟨X, Y, hX, hY, hX', hY', hUV, hXY, _⟩ := hU.exists_split_at hc
  have hXₜ : F.tip t ∉ V(X) := fun h =>
    hcn ⟨t, show F.tip t ∈ ({c} : Set _) from hXY ▸ ⟨h, hY'.right_mem⟩⟩
  have hYⱼ : F.tip j ∉ V(Y) := fun h =>
    hcn ⟨j, show F.tip j ∈ ({c} : Set _) from hXY ▸ ⟨hX'.left_mem, h⟩⟩
  have hYM : V(Y) ∩ V(M) = {F.tip t} :=
    subset_antisymm (fun _ h => hUM ⟨hY.vertexSet_mono h.1, h.2⟩)
      (singleton_subset_iff.mpr ⟨hY'.right_mem, hM.left_mem⟩)
  let K := subgraphUnion F.cycle Y M
  let D := subgraphUnion F.cycle E' X
  have hK := (hY'.mono hU.le).subgraphUnion hM hYM
  refine ⟨j, K, D, E', X, hij, hK, hX'.symm.mono hU.le, hE, ?_, ?_, rfl, ?_, hEZ, ?_, ?_, ?_,
    hX.vertexSet_mono⟩
  · rintro z ⟨hz | hz, hd | hd⟩
    · exact (hYⱼ (hEU ⟨hd, hY.vertexSet_mono hz⟩ ▸ hz)).elim
    · exact Or.inl (show z ∈ ({c} : Set _) from hXY ▸ ⟨hd, hz⟩)
    · exact Or.inr (hME ⟨hz, hd⟩)
    · exact (hXₜ (hUM ⟨hX.vertexSet_mono hd, hz⟩ ▸ hd)).elim
  · rw [hcover, ← hUV]
    change (V(X) ∪ V(Y)) ∪ (V(M) ∪ V(E')) = (V(Y) ∪ V(M)) ∪ (V(E') ∪ V(X))
    ac_rfl
  · exact fun _ h => hEU ⟨h.1, hX.vertexSet_mono h.2⟩
  · exact fun h => hcn ⟨j, (hEU ⟨h, hc⟩).symm⟩
  · rintro (h | h)
    · exact hYⱼ h
    · exact F.tip_injective.ne hjt (hUM ⟨hU.left_mem, h⟩)
  · intro s hs hs'
    have ht : s = t := by
      apply Fin.ext
      have hiBound := i.isLt
      have hjBound := j.isLt
      have htBound := t.isLt
      have hsBound := s.isLt
      have h₀ := Fin.val_ne_of_ne hij
      have h₁ := Fin.val_ne_of_ne hit
      have h₂ := Fin.val_ne_of_ne hjt
      have h₃ := Fin.val_ne_of_ne hs
      have h₄ := Fin.val_ne_of_ne hs'
      omega
    exact ht.symm ▸ (show F.tip t ∈ V(K) from Or.inr hM.left_mem)

/-- At a contact on the opposite arc, retain one of its tip vertices
and extend the omitted tip along the unused section of the circuit
to the vacated spoke tip. That section avoids all original ray contacts. -/
theorem Arcs.moving_arcs_of_opposite_contact (A : F.Arcs) {i : Fin 3} {c : V}
    (hc : c ∉ range F.tip)
    (hopp : c ∈ (![V(A.right), V(A.left), V(A.crossing)] : Fin 3 → Set V) i) :
    ∃ (j : Fin 3) (K D E' T : Graph V E), i ≠ j ∧ IsGraphPathWithEnds F.cycle K c (F.tip i) ∧
      IsGraphPathWithEnds F.cycle T c (F.tip j) ∧ IsGraphPathWithEnds F.cycle E' (F.tip j) (F.tip i) ∧
      V(K) ∩ V(D) ⊆ {c, F.tip i} ∧ V(F.cycle) = V(K) ∪ V(D) ∧ V(D) = V(E') ∪ V(T) ∧
      V(E') ∩ V(T) ⊆ {F.tip j} ∧ V(E') ∩ V(A.left) ⊆ {F.tip i, F.tip j} ∧
      c ∉ V(E') ∧ F.tip j ∉ V(K) ∧ (∀ s, s ≠ i → s ≠ j → F.tip s ∈ V(K)) ∧
      (i ≠ 1 → V(T) ∩ V(A.left) ⊆ range F.tip) := by
  have hCl : V(A.left) ∩ V(A.crossing) ⊆ {F.tip 0} :=
    fun _ h => A.crossing_left ⟨h.2, h.1⟩
  have hCr : V(A.right) ∩ V(A.crossing) ⊆ {F.tip 1} :=
    fun _ h => A.crossing_right ⟨h.2, h.1⟩
  have hLr : V(A.right) ∩ V(A.left) ⊆ {F.tip 2} :=
    fun _ h => A.left_right ⟨h.2, h.1⟩
  fin_cases i
  · obtain ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, hEc, hKj, hkeep, hTu⟩ :=
      moving_arcs_of_side (by decide) (by decide) (by decide)
      A.right_path A.left_path.symm A.crossing_path.symm hLr hCl A.crossing_right
      (by rw [A.cover]; ac_rfl) (fun _ h => Or.inl (A.crossing_left h)) hopp hc
    exact ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, hEc, hKj, hkeep,
      fun _ _ h => ⟨2, (hLr ⟨hTu h.1, h.2⟩).symm⟩⟩
  · obtain ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, hEc, hKj, hkeep, _⟩ :=
      moving_arcs_of_side (by decide) (by decide) (by decide)
      A.left_path A.right_path.symm A.crossing_path A.left_right hCr A.crossing_left
      (by rw [A.cover]; ac_rfl) (fun _ h => Or.inr (A.crossing_left h)) hopp hc
    exact ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, hEc, hKj, hkeep,
      fun hi => (hi rfl).elim⟩
  · obtain ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, hEc, hKj, hkeep, hTu⟩ :=
      moving_arcs_of_side (by decide) (by decide) (by decide)
      A.crossing_path.symm A.left_path A.right_path A.crossing_left A.left_right hCr
      A.cover (fun _ h => Or.inl (hLr h)) hopp hc
    exact ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, hEc, hKj, hkeep,
      fun _ _ h => ⟨0, (A.crossing_left ⟨hTu h.1, h.2⟩).symm⟩⟩


/-- Absorb a final ear to the opposite arc. One old spoke extends along
the discarded circuit section, while the ear's spoke is truncated. The
two outside ray ends and the sections of the outside bump survive. -/
theorem RayPair.absorb_ear_by_moving_tip {i : Fin 3} {a c : V} {P : Graph V E}
    (R : F.RayPair) (C₀ : F.Arcs) (A : F.SpokeCut i a)
    (hk : 3 ≤ k) (hs : S.G.Simple) (hno : ¬ HasSocietyObstruction S)
    (ha : a ≠ F.tip i) (hc : c ∉ range F.tip) (hP : F.Ear P c a)
    (hopp : c ∈ (![V(C₀.right), V(C₀.left), V(C₀.crossing)] : Fin 3 → Set V) i) :
    ∃ (j : Fin 3) (E' : Graph V E) (F' : L.CircuitFrame) (R' : F'.RayPair),
      i ≠ j ∧ IsGraphPathWithEnds F.cycle E' (F.tip j) (F.tip i) ∧
      4 ≤ V(F'.cycle).ncard ∧ F'.root = F.root ∧ F'.tip i = a ∧ F'.tip j = F.tip i ∧
      F'.spoke i = A.initial ∧ F'.spoke j = subgraphUnion S.G (F.spoke j) E' ∧
      (∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t) ∧
      R'.roots = R.roots ∧ R'.leftEnd = R.leftEnd ∧ R'.rightEnd = R.rightEnd ∧
      R'.leftSection = R.leftSection ∧ R'.rightSection = R.rightSection ∧ R'.middleSection = R.middleSection ∧
      V(A.tail) ⊆ V(F'.cycle) ∧ R'.targets ⊆ (R.targets ∪ V(A.tail)) ∪ V(P) := by
  obtain ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, hEc, hKj, hkeep, _⟩ :=
    C₀.moving_arcs_of_opposite_contact hc hopp
  have hED : V(E') ⊆ V(D) := hDT.symm ▸ subset_union_left
  obtain ⟨F', hC', hcard, hroot, hti, htj, hsi, hsj, hother⟩ :=
    ear_frame_with_moved_tip A hs hij ha hc hP hK hKD hE hED hEc hKj hkeep
  have hspokes t hi hj := (hother t hi hj).2
  obtain ⟨H₁, c₁, hH₁, hH₁s⟩ := ray_after_ear_moving_tip C₀ A hk hno hij hc hP hK hT hE hKD
    hcover hDT hET hEL hkeep hC' hsi hsj hspokes R.left_ray
  obtain ⟨H₂, c₂, hH₂, hH₂s⟩ := ray_after_ear_moving_tip C₀ A hk hno hij hc hP hK hT hE hKD
    hcover hDT hET hEL hkeep hC' hsi hsj hspokes R.right_ray
  let R' : F'.RayPair :=
    { leftRay := H₁
      rightRay := H₂
      leftContact := c₁
      rightContact := c₂
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := hH₁
      right_ray := hH₂
      distinct_ends := R.distinct_ends
      leftSection := R.leftSection
      rightSection := R.rightSection
      middleSection := R.middleSection
      left_path := R.left_path
      right_path := R.right_path
      middle_path := R.middle_path
      sections_disjoint := R.sections_disjoint
      left_inter := R.left_inter
      right_inter := R.right_inter }
  refine ⟨j, E', F', R', hij, hE, hcard, hroot, hti, htj, hsi, hsj, hother, ?_,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [RayPair.roots, hroot]
  · rw [hC']
    exact fun _ hz => Or.inr (Or.inr hz)
  · have old {z : V} (hz : z ∈ R.targets) : z ∈ (R.targets ∪ V(A.tail)) ∪ V(P) :=
      Or.inl (Or.inl hz)
    have oldC {z : V} (hz : z ∈ V(F.cycle)) : z ∈ (R.targets ∪ V(A.tail)) ∪ V(P) :=
      old (Or.inl (Or.inl (Or.inl hz)))
    rintro z (((hz | hz) | hz) | hz)
    · rw [hC'] at hz
      rcases hz with hz | hz | hz
      · exact oldC (hK.le.vertexSet_mono hz)
      · exact Or.inr hz
      · exact Or.inl (Or.inr hz)
    · exact (hH₁s hz).elim (fun h => old (Or.inl (Or.inl (Or.inr h)))) (fun h => oldC (hT.le.vertexSet_mono h))
    · exact (hH₂s hz).elim (fun h => old (Or.inl (Or.inr h))) (fun h => oldC (hT.le.vertexSet_mono h))
    · exact old (Or.inr hz)


/-- An ear from the middle-indexed circuit spoke to the opposite
section is already forbidden. Moving the first spoke makes the old
right section the new left section. A surviving ray misses it. -/
theorem RayPair.no_middle_spoke_left_ear (R : F.RayPair) (C₀ : F.Arcs) {a c : V} {P : Graph V E}
    (A : F.SpokeCut 1 a) (hk : 3 ≤ k) (hs : S.G.Simple) (hno : ¬ HasSocietyObstruction S)
    (ha : a ≠ F.tip 1) (hc : c ∉ range F.tip) (hCL : c ∈ V(C₀.left))
    (hP : F.Ear P c a) : False := by
  have h₁₀ : (1 : Fin 3) ≠ 0 := by decide
  have h₀₂ : F.tip 0 ≠ F.tip 2 := F.tip_injective.ne (by decide)
  have h₁₂ : F.tip 1 ≠ F.tip 2 := F.tip_injective.ne (by decide)
  obtain ⟨X, Y, hX, hY, hX', hY', hXYcover, hXY, _⟩ := C₀.left_path.exists_split_at hCL
  have hX₂ : F.tip 2 ∉ V(X) := fun h =>
    hc ⟨2, show F.tip 2 ∈ ({c} : Set V) from hXY ▸ ⟨h, hY'.right_mem⟩⟩
  have hY₀ : F.tip 0 ∉ V(Y) := fun h =>
    hc ⟨0, show F.tip 0 ∈ ({c} : Set V) from hXY ▸ ⟨hX'.left_mem, h⟩⟩
  have hYR : V(Y) ∩ V(C₀.right) = {F.tip 2} :=
    subset_antisymm (fun _ h => C₀.left_right ⟨hY.vertexSet_mono h.1, h.2⟩)
      (singleton_subset_iff.mpr ⟨hY'.right_mem, C₀.right_path.right_mem⟩)
  let K := subgraphUnion F.cycle Y C₀.right
  let D := subgraphUnion F.cycle C₀.crossing X
  have hK := (hY'.mono C₀.left_path.le).subgraphUnion C₀.right_path.symm hYR
  have hKD : V(K) ∩ V(D) ⊆ {c, F.tip 1} := by
    rintro z ⟨hz | hz, hd | hd⟩
    · exact (hY₀ (C₀.crossing_left ⟨hd, hY.vertexSet_mono hz⟩ ▸ hz)).elim
    · exact Or.inl (show z ∈ ({c} : Set V) from hXY ▸ ⟨hd, hz⟩)
    · exact Or.inr (C₀.crossing_right ⟨hd, hz⟩)
    · exact (hX₂ (C₀.left_right ⟨hX.vertexSet_mono hd, hz⟩ ▸ hd)).elim
  have hcover : V(F.cycle) = V(K) ∪ V(D) := by
    rw [C₀.cover, ← hXYcover]
    change V(C₀.crossing) ∪ ((V(X) ∪ V(Y)) ∪ V(C₀.right)) =
      (V(Y) ∪ V(C₀.right)) ∪ (V(C₀.crossing) ∪ V(X))
    ac_rfl
  have hcE : c ∉ V(C₀.crossing) := fun h => hc ⟨0, (C₀.crossing_left ⟨h, hCL⟩).symm⟩
  have hK₀ : F.tip 0 ∉ V(K) := fun h => h.elim hY₀ C₀.first_tip_not_mem_right
  have hkeep (i : Fin 3) (hi : i ≠ 1) (hj : i ≠ 0) : F.tip i ∈ V(K) := by
    fin_cases i
    · exact (hj rfl).elim
    · exact (hi rfl).elim
    · exact Or.inr C₀.right_path.right_mem
  obtain ⟨F', hC', _, _, hnew₁, hnew₀, hps₁, hps₀, hother⟩ :=
    ear_frame_with_moved_tip A hs h₁₀ ha hc hP hK hKD C₀.crossing_path subset_union_left hcE hK₀ hkeep
  have hnew₂ := (hother 2 (by decide) (by decide)).1
  obtain ⟨H, w, hH, hHsub⟩ := ray_after_ear_moving_tip C₀ A hk hno h₁₀ hc hP hK
    (hX'.symm.mono C₀.left_path.le) C₀.crossing_path hKD hcover rfl
    (fun _ h => C₀.crossing_left ⟨h.1, hX.vertexSet_mono h.2⟩)
    (fun _ h => Or.inr (C₀.crossing_left h)) hkeep hC' hps₁ hps₀
    (fun t hi hj => (hother t hi hj).2) R.left_ray
  have hRayDis : Disjoint V(H) V(C₀.right) := by
    have hp := C₀.outside_ray_on_left hk hno R.left_ray
    refine Set.disjoint_left.mpr fun z hz hr => ?_
    rcases hHsub hz with ho | ho
    · have e := R.left_ray.path.eq_left_of_mem_X ho (C₀.right_path.le.vertexSet_mono hr)
      have e' := C₀.left_right ⟨e.symm ▸ hp, hr⟩
      exact Set.disjoint_left.mp (R.left_ray.disjoint 2) ho (e'.symm ▸ (F.path 2).1.right_mem)
    · exact hX₂ (C₀.left_right ⟨hX.vertexSet_mono ho, hr⟩ ▸ ho)
  let C := subgraphUnion S.G K (subgraphUnion S.G P A.tail)
  let J := subgraphUnion S.G P Y
  have hP_Y : V(P) ∩ V(Y) = {c} :=
    subset_antisymm (fun _ h => hP.cycle_contact ⟨h.1, C₀.left_path.le.vertexSet_mono (hY.vertexSet_mono h.2)⟩)
      (singleton_subset_iff.mpr ⟨hP.path.left_mem, hY'.left_mem⟩)
  have hJ := hP.path.symm.subgraphUnion (hY'.mono (C₀.left_path.le.trans F.circuit.1)) hP_Y
  have hKG := hK.le.trans F.circuit.1
  have hYle : Y ≤ K := le_subgraphUnion_left (hY'.le.trans C₀.left_path.le) C₀.right_path.le
  have hKle : K ≤ C := le_subgraphUnion_left hKG (subgraphUnion_le hP.path.le (A.tail_path.le.trans (F.path 1).1.le))
  have hPle : P ≤ C := (le_subgraphUnion_left hP.path.le (A.tail_path.le.trans (F.path 1).1.le)).trans
    (le_subgraphUnion_right hKG (subgraphUnion_le hP.path.le (A.tail_path.le.trans (F.path 1).1.le)))
  have hTle : A.tail ≤ C := (le_subgraphUnion_right hP.path.le (A.tail_path.le.trans (F.path 1).1.le)).trans
    (le_subgraphUnion_right hKG (subgraphUnion_le hP.path.le (A.tail_path.le.trans (F.path 1).1.le)))
  have hCle : C ≤ S.G := by
    dsimp [C]
    rw [← hC']
    exact F'.circuit.1
  have hJle : J ≤ C :=
    (subgraphUnion_le_iff hP.path.le (hY'.le.trans C₀.left_path.le |>.trans F.circuit.1)
      hCle).mpr ⟨hPle, hYle.trans hKle⟩
  have hLeftLe : C₀.right ≤ C := (le_subgraphUnion_right (hY'.le.trans C₀.left_path.le) C₀.right_path.le).trans hKle
  have hTL : V(A.tail) ∩ V(C₀.right) ⊆ {F.tip 1} :=
    fun _ h => (F.path 1).eq_right_of_mem_Y (A.tail_path.le.vertexSet_mono h.1)
      (C₀.right_path.le.vertexSet_mono h.2)
  have hTJ : V(A.tail) ∩ V(J) ⊆ {a} := by
    rintro z ⟨ht, hp | hy⟩
    · exact hP.spoke_contact 1 ⟨hp, A.tail_path.le.vertexSet_mono ht⟩
    · have h := (F.path 1).eq_right_of_mem_Y (A.tail_path.le.vertexSet_mono ht) (C₀.left_path.le.vertexSet_mono (hY.vertexSet_mono hy))
      exact (C₀.second_tip_not_mem_left (h ▸ hY.vertexSet_mono hy)).elim
  have hLJ : V(C₀.right) ∩ V(J) ⊆ {F.tip 2} := by
    rintro z ⟨hz, hp | hy⟩
    · have e := hP.cycle_contact ⟨hp, C₀.right_path.le.vertexSet_mono hz⟩
      exact (hc ⟨2, (C₀.left_right ⟨hCL, e ▸ hz⟩).symm⟩).elim
    · exact C₀.left_right ⟨hY.vertexSet_mono hy, hz⟩
  let A' : F'.Arcs :=
    { crossing := A.tail
      left := C₀.right
      right := J
      crossing_path := by rw [hC', hnew₀, hnew₁]; exact ⟨hTle, A.tail_path.symm.2⟩
      left_path := by rw [hC', hnew₀, hnew₂]; exact ⟨hLeftLe, C₀.right_path.2⟩
      right_path := by rw [hC', hnew₁, hnew₂]; exact ⟨hJle, hJ.2⟩
      crossing_left := by rwa [hnew₀]
      crossing_right := by rwa [hnew₁]
      left_right := by rwa [hnew₂]
      cover := by
        rw [hC']
        change (V(Y) ∪ V(C₀.right)) ∪ (V(P) ∪ V(A.tail)) =
          V(A.tail) ∪ (V(C₀.right) ∪ (V(P) ∪ V(Y)))
        ac_rfl }
  exact Set.disjoint_left.mp hRayDis hH.path.1.left_mem (A'.outside_ray_on_left hk hno hH)


/-- For an outer-indexed spoke, an ear to the opposite arc lets the
omitted spoke extend to the ear's circuit contact. The old tip of the
truncated spoke is then unused. The original rays keep their contacts. -/
theorem RayPair.absorb_outer_ear_to_opposite_contact {i : Fin 3} {a c : V} {P : Graph V E}
    (R : F.RayPair) (C₀ : F.Arcs) (A : F.SpokeCut i a)
    (hk : 3 ≤ k) (hs : S.G.Simple) (hno : ¬ HasSocietyObstruction S)
    (hi : i ≠ 1) (ha : a ≠ F.tip i) (hc : c ∉ range F.tip) (hP : F.Ear P c a)
    (hopp : c ∈ (![V(C₀.right), V(C₀.left), V(C₀.crossing)] : Fin 3 → Set V) i)
    (hPL : Disjoint V(R.leftRay) V(P)) (hPR : Disjoint V(R.rightRay) V(P)) :
    ∃ (j : Fin 3) (T : Graph V E) (F' : L.CircuitFrame) (R' : F'.RayPair),
      i ≠ j ∧ IsGraphPathWithEnds F.cycle T (F.tip j) c ∧ F.tip i ∉ V(T) ∧
      4 ≤ V(F'.cycle).ncard ∧ F'.root = F.root ∧ F'.tip i = a ∧ F'.tip j = c ∧
      F'.spoke i = A.initial ∧ F'.spoke j = subgraphUnion S.G (F.spoke j) T ∧
      (∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t) ∧
      R'.roots = R.roots ∧ R'.leftEnd = R.leftEnd ∧ R'.rightEnd = R.rightEnd ∧
      R'.leftSection = R.leftSection ∧ R'.rightSection = R.rightSection ∧ R'.middleSection = R.middleSection ∧
      V(A.tail) ⊆ V(F'.cycle) ∧ R'.targets ⊆ (R.targets ∪ V(A.tail)) ∪ V(P) := by
  obtain ⟨j, K, D, E', T, hij, hK, hT, hE, hKD, hcover, hDT, hET, hEL, _, hKj, hkeep, hTL⟩ :=
    C₀.moving_arcs_of_opposite_contact hc hopp
  have hTends : V(T) ∩ {c, F.tip i} ⊆ {c} := by
    rintro z ⟨hz, h | h⟩
    · exact h
    · exact (F.tip_injective.ne hij (hET ⟨hE.right_mem, h ▸ hz⟩)).elim
  obtain ⟨F', hC', hcard, hroots, hti, htj, hsi, hsj, hother⟩ :=
    ear_frame_with_moved_contact A hs hij ha hc hP hK hKD hT.symm (hDT.symm ▸ subset_union_right)
      (Or.inl rfl) hTends hKj hkeep
  have keepRay {H : Graph V E} {w x : V} (hH : F.Ray H w x)
      (hHP : Disjoint V(H) V(P)) : F'.Ray H w x := by
    have hwL := C₀.outside_ray_on_left hk hno hH
    have hwt : w ∉ range F.tip := by
      rintro ⟨t, rfl⟩
      exact Set.disjoint_left.mp (hH.disjoint t) hH.path.1.left_mem (F.path t).1.right_mem
    have hHT : Disjoint V(H) V(T) := by
      refine Set.disjoint_left.mpr fun z hz ht => ?_
      have he := hH.path.eq_left_of_mem_X hz (hT.le.vertexSet_mono ht)
      exact hwt (hTL hi ⟨he ▸ ht, hwL⟩)
    have hwK : w ∈ V(K) := by
      rcases (show w ∈ V(K) ∪ V(D) from hcover ▸ hH.path.left_mem_X) with h | h
      · exact h
      · rcases (show w ∈ V(E') ∪ V(T) from hDT ▸ h) with h | h
        · rcases hEL ⟨h, hwL⟩ with eq | eq
          · exact (hwt ⟨i, eq.symm⟩).elim
          · exact (hwt ⟨j, eq.symm⟩).elim
        · exact (Set.disjoint_left.mp hHT hH.path.1.left_mem h).elim
    refine ⟨⟨hH.path.1, ?_, hH.path.2.2⟩, ?_, hH.outside⟩
    · rw [hC']
      refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hH.path.1.left_mem, Or.inl hwK⟩)
      rintro z ⟨hz, hf | hf | hf⟩
      · exact hH.path.eq_left_of_mem_X hz (hK.le.vertexSet_mono hf)
      · exact (Set.disjoint_left.mp hHP hz hf).elim
      · exact (Set.disjoint_left.mp (hH.disjoint i) hz (A.tail_path.le.vertexSet_mono hf)).elim
    · intro t
      rcases eq_or_ne t i with rfl | hi
      · rw [hsi]
        exact (hH.disjoint t).mono_right A.initial_path.le.vertexSet_mono
      rcases eq_or_ne t j with rfl | hj
      · rw [hsj]
        exact (hH.disjoint t).union_right hHT
      rw [(hother t hi hj).2]
      exact hH.disjoint t
  let R' : F'.RayPair :=
    { leftRay := R.leftRay
      rightRay := R.rightRay
      leftContact := R.leftContact
      rightContact := R.rightContact
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := keepRay R.left_ray hPL
      right_ray := keepRay R.right_ray hPR
      distinct_ends := R.distinct_ends
      leftSection := R.leftSection
      rightSection := R.rightSection
      middleSection := R.middleSection
      left_path := R.left_path
      right_path := R.right_path
      middle_path := R.middle_path
      sections_disjoint := R.sections_disjoint
      left_inter := R.left_inter
      right_inter := R.right_inter }
  have hTi : F.tip i ∉ V(T) := fun h => F.tip_injective.ne hij (hET ⟨hE.right_mem, h⟩)
  refine ⟨j, T, F', R', hij, hT.symm, hTi, hcard, hroots, hti, htj, hsi, hsj, hother, ?_,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [RayPair.roots, hroots]
  · rw [hC']
    exact fun _ hz => Or.inr (Or.inr hz)
  · have old {z : V} (hz : z ∈ R.targets) : z ∈ (R.targets ∪ V(A.tail)) ∪ V(P) :=
      Or.inl (Or.inl hz)
    rintro z (((hz | hz) | hz) | hz)
    · rw [hC'] at hz
      rcases hz with hz | hz | hz
      · exact old (Or.inl (Or.inl (Or.inl (hK.le.vertexSet_mono hz))))
      · exact Or.inr hz
      · exact Or.inl (Or.inr hz)
    · exact old (Or.inl (Or.inl (Or.inr hz)))
    · exact old (Or.inl (Or.inr hz))
    · exact old (Or.inr hz)


private theorem initial_walk {P Q : Graph V E} {u v : V}
    (hP : IsGraphPathWithEnds S.G P u v) (W : GraphWalk P u v) (hW : W.IsSimple)
    (r : Fin W.support.length)
    (hQ : IsGraphPathWithEnds S.G Q u W.support[r]) (hQP : Q ≤ P) :
    ∃ T : GraphWalk Q u W.support[r], T.IsSimple ∧
      V(Q) = {z | z ∈ T.support} ∧ T.support = W.support.take (r.val + 1) := by
  obtain ⟨L, R, he, hL, _⟩ := split_at_support_index W r
  have hLs := (isSimple_of_append (he ▸ hW)).1
  have hLpath := (isGraphPathWithEnds_walkSubgraph hLs).mono hP.le
  have hG := eq_of_isGraphPathWithEnds_le hP hLpath (walkSubgraph_le L) hQ hQP
  obtain ⟨T, hT, _⟩ := exists_walk_walkSubgraph L
  rw [← hG]
  refine ⟨T, ?_, ?_, hT.trans hL⟩
  · change T.support.Nodup
    rwa [hT]
  · rw [vertexSet_walkSubgraph, hT]

private theorem extended_walk {P Q : Graph V E} {u v w : V}
    (hP : IsGraphPathWithEnds S.G P u v) (W : GraphWalk P u v)
    (hW : W.IsSimple) (hWV : V(P) = {z | z ∈ W.support})
    (hQ : IsGraphPathWithEnds S.G Q v w) (hPQ : V(P) ∩ V(Q) = {v}) :
    ∃ T : GraphWalk (subgraphUnion S.G P Q) u w, T.IsSimple ∧
      V(subgraphUnion S.G P Q) = {z | z ∈ T.support} ∧ W.support <+: T.support := by
  obtain ⟨U, hUs, hUV, _⟩ := hQ.2
  obtain ⟨L, hL, _⟩ := exists_walk_up_of_le (le_subgraphUnion_left hP.le hQ.le) W
  obtain ⟨R, hR, _⟩ := exists_walk_up_of_le (le_subgraphUnion_right hP.le hQ.le) U
  have hLs : L.IsSimple := by change L.support.Nodup; rwa [hL]
  have hRs : R.IsSimple := by change R.support.Nodup; rwa [hR]
  have hWs : (L.append R).IsSimple :=
    GraphMinor.GM06.isSimple_append_at_only_common_vertex L R hLs hRs fun z hz hr =>
      show z ∈ ({v} : Set V) from hPQ ▸ ⟨hWV.symm ▸ hL ▸ hz, hUV.symm ▸ hR ▸ hr⟩
  refine ⟨L.append R, hWs, ?_, ?_⟩
  · rw [vertexSet_subgraphUnion, hWV, hUV]
    ext z
    simp only [mem_union, mem_ofPred_eq, GraphWalk.mem_support_append, hL, hR]
  · rw [GraphWalk.support_append, hL]
    exact ⟨R.support.tail, rfl⟩


namespace RayPair

local notation "firstThree" => Fin.castLE (by decide : 3 ≤ 5)

private theorem ordered_after_tip_move (R : F.RayPair) {F' : L.CircuitFrame} (R' : F'.RayPair)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hk : 3 ≤ k) (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t))
    (hW : ∀ t, ∃ W : GraphWalk (R.paths t) (R.roots t) (R.tips t),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex t))
    {i j : Fin 3} (hij : i ≠ j) (p : Fin (Λ.length (firstThree i) + 1))
    {c : V} {E' : Graph V E} (A : F.SpokeCut i (Λ.vertex (firstThree i) p))
    (hE' : IsGraphPathWithEnds F.cycle E' (F.tip j) c)
    (hroots : R'.roots = R.roots)
    (hti : F'.tip i = Λ.vertex (firstThree i) p) (htj : F'.tip j = c)
    (hsi : F'.spoke i = A.initial) (hsj : F'.spoke j = subgraphUnion S.G (F.spoke j) E')
    (hother : ∀ t, t ≠ i → t ≠ j → F'.tip t = F.tip t ∧ F'.spoke t = F.spoke t)
    (hleft : R'.leftEnd = R.leftEnd) (hright : R'.rightEnd = R.rightEnd)
    (hleftS : R'.leftSection = R.leftSection) (hrightS : R'.rightSection = R.rightSection) :
    ∃ Λ' : OrderedLinkage S.G L.augmentationSources R'.targets 5,
      (∀ t, range (Λ'.vertex t) = V(R'.paths t)) ∧
      (∀ t, ∃ W : GraphWalk (R'.paths t) (R'.roots t) (R'.tips t),
        W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex t)) ∧
      Function.Injective (fun p : (t : Fin 5) × Fin (Λ'.length t + 1) => Λ'.vertex p.1 p.2) ∧
      List.ofFn (Λ'.vertex (firstThree i)) = (List.ofFn (Λ.vertex (firstThree i))).take (p.val + 1) ∧
      ∀ t, t ≠ firstThree i → List.ofFn (Λ.vertex t) <+: List.ofFn (Λ'.vertex t) := by
  have oldTip (t : Fin 3) : R.tips (firstThree t) = F.tip t := by fin_cases t <;> rfl
  have oldPath (t : Fin 3) : R.paths (firstThree t) = F.spoke t := by fin_cases t <;> rfl
  have newTip (t : Fin 3) : R'.tips (firstThree t) = F'.tip t := by fin_cases t <;> rfl
  have newPath (t : Fin 3) : R'.paths (firstThree t) = F'.spoke t := by fin_cases t <;> rfl
  have hsame (t : Fin 5) (hi : t ≠ firstThree i) (hj : t ≠ firstThree j) :
      R'.tips t = R.tips t ∧ R'.paths t = R.paths t := by
    by_cases ht : t.val < 3
    · let l : Fin 3 := ⟨t.val, ht⟩
      have he : firstThree l = t := Fin.ext rfl
      obtain ⟨htip, hpath⟩ := hother l (fun h => hi (he.symm ▸ congrArg firstThree h))
        (fun h => hj (he.symm ▸ congrArg firstThree h))
      rw [← he, newTip, oldTip, newPath, oldPath]
      exact ⟨htip, hpath⟩
    · have hb := t.isLt
      have he : t.val = 3 ∨ t.val = 4 := by omega
      rcases he.imp (fun e : t.val = 3 => show t = 3 from Fin.ext e)
        (fun e : t.val = 4 => show t = 4 from Fin.ext e) with rfl | rfl
      · exact ⟨hleft, hleftS⟩
      · exact ⟨hright, hrightS⟩
  have hnij : firstThree i ≠ firstThree j := (Fin.castLE_injective (by decide : 3 ≤ 5)).ne hij
  choose W hWs hWsup using hW
  have hWV (t : Fin 5) : V(R.paths t) = {z | z ∈ (W t).support} := by
    rw [hWsup, ← hΛ]
    ext z
    exact List.mem_ofFn.symm
  have make (t : Fin 5) :
      ∃ W' : GraphWalk (R'.paths t) (R'.roots t) (R'.tips t),
        W'.IsSimple ∧ V(R'.paths t) = {z | z ∈ W'.support} ∧
        (t = firstThree i → W'.support = (List.ofFn (Λ.vertex (firstThree i))).take (p.val + 1)) ∧
        (t ≠ firstThree i → List.ofFn (Λ.vertex t) <+: W'.support) := by
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · let r : Fin (W (firstThree i)).support.length :=
        ⟨p.val, by simpa only [hWsup, List.length_ofFn] using p.isLt⟩
      have he : (W (firstThree i)).support[r] = R'.tips (firstThree i) := by
        change (W (firstThree i)).support[p.val]'r.isLt = _
        rw [newTip, hti]
        simp only [hWsup, List.getElem_ofFn]
      have hNew : IsGraphPathWithEnds S.G (R'.paths (firstThree i)) (R.roots (firstThree i))
          (W (firstThree i)).support[r] := by
        rw [he, ← hroots]
        exact (R'.fromTo hk _).1
      have hLe : R'.paths (firstThree i) ≤ R.paths (firstThree i) := by
        rw [newPath, hsi, oldPath]
        exact A.initial_path.le
      obtain ⟨U, hUs, hUV, hUp⟩ := initial_walk (R.fromTo hk _).1 (W (firstThree i)) (hWs _) r hNew hLe
      have hsupp : U.support = (List.ofFn (Λ.vertex (firstThree i))).take (p.val + 1) := by
        rw [hUp]
        change (W (firstThree i)).support.take (p.val + 1) = _
        rw [hWsup]
      have aux : ∃ U' : GraphWalk (R'.paths (firstThree i)) (R'.roots (firstThree i)) (R'.tips (firstThree i)),
          U'.IsSimple ∧ V(R'.paths (firstThree i)) = {z | z ∈ U'.support} ∧
          U'.support = (List.ofFn (Λ.vertex (firstThree i))).take (p.val + 1) := by
        rw [hroots, ← he]
        exact ⟨U, hUs, hUV, hsupp⟩
      obtain ⟨U, hUs, hUV, hUp⟩ := aux
      exact ⟨U, hUs, hUV, fun _ => hUp, fun h => (h rfl).elim⟩
    · rcases eq_or_ne t (firstThree j) with rfl | hj
      · have hExt : IsGraphPathWithEnds S.G E' (R.tips (firstThree j)) (R'.tips (firstThree j)) := by
          rw [oldTip, newTip, htj]
          exact hE'.mono F.circuit.1
        have hmeet : V(R.paths (firstThree j)) ∩ V(E') = {R.tips (firstThree j)} := by
          rw [oldPath, oldTip]
          exact subset_antisymm
            (fun _ h => (F.path j).eq_right_of_mem_Y h.1 (hE'.le.vertexSet_mono h.2))
            (singleton_subset_iff.mpr ⟨(F.path j).1.right_mem, hE'.left_mem⟩)
        obtain ⟨U, hUs, hUV, hUp⟩ := extended_walk (R.fromTo hk _).1 (W (firstThree j)) (hWs _)
          (hWV _) hExt hmeet
        have he : R'.paths (firstThree j) = subgraphUnion S.G (R.paths (firstThree j)) E' := by
          rw [newPath, hsj, oldPath]
        have aux : ∃ U : GraphWalk (R'.paths (firstThree j)) (R'.roots (firstThree j)) (R'.tips (firstThree j)),
            U.IsSimple ∧ V(R'.paths (firstThree j)) = {z | z ∈ U.support} ∧
            List.ofFn (Λ.vertex (firstThree j)) <+: U.support := by
          rw [he, hroots]
          exact ⟨U, hUs, hUV, hWsup _ ▸ hUp⟩
        obtain ⟨U, hUs, hUV, hUp⟩ := aux
        exact ⟨U, hUs, hUV, fun h => (hi h).elim, fun _ => hUp⟩
      · obtain ⟨ht, hPath⟩ := hsame t hi hj
        rw [hPath, hroots, ht]
        exact ⟨W t, hWs t, hWV t, fun h => (hi h).elim,
          fun _ => ⟨[], by simp [hWsup]⟩⟩
  choose W' hW's hW'V hW'i hW'o using make
  obtain ⟨Λ', hNew, hNewOrder, hInj⟩ :=
    OrderedLinkage.of_disjoint_walks W' (R'.fromTo hk) hW's hW'V (R'.disjoint hk)
  refine ⟨Λ', hNew, fun t => ⟨W' t, hW's t, (hNewOrder t).symm⟩, hInj,
    (hNewOrder _).trans (hW'i _ rfl), ?_⟩
  intro t ht
  rw [hNewOrder]
  exact hW'o t ht

end RayPair


namespace RayPair

local notation "firstThree" => Fin.castLE (by decide : 3 ≤ 5)

/-- Finish the opposite-arc terminal exchange for an outer-indexed
circuit spoke. The omitted spoke gains a suffix, so every old position
on that spoke retains its order. The truncated spoke's entire released
suffix consists of unused targets. -/
theorem shorten_final_ear_with_tip_move (R : F.RayPair) (C₀ : F.Arcs)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hk : 3 ≤ k) (hs : S.G.Simple) (hno : ¬ HasSocietyObstruction S)
    (hΛ : ∀ t, range (Λ.vertex t) = V(R.paths t))
    (hW : ∀ t, ∃ W : GraphWalk (R.paths t) (R.roots t) (R.tips t),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex t))
    (hinj : Function.Injective fun p : (t : Fin 5) × Fin (Λ.length t + 1) => Λ.vertex p.1 p.2)
    {i : Fin 3} (hi : i ≠ 1) {p : Fin (Λ.length (firstThree i) + 1)}
    {x y c : V} {d : V × V} {pre : List (V × V)} {P J : Graph V E}
    (hx : x ∈ L.augmentationSources) (hxfree : ∀ t r, Λ.vertex t r ≠ x)
    (hxB : x ∉ R.targets) (hy : y ∈ R.targets)
    (hchain : Λ.BridgeChain x y (pre ++ [d, (Λ.vertex (firstThree i) p, y)]))
    (hskip : ∀ l m r e f, pre ++ [d, (Λ.vertex (firstThree i) p, y)] =
      l ++ (e :: m) ++ (f :: r) → ¬ Λ.Bridge e.1 f.2)
    (hP : IsGraphPathWithEnds S.G P (Λ.vertex (firstThree i) p) y)
    (hPc : ∀ z ∈ V(P), z ≠ Λ.vertex (firstThree i) p → z ≠ y → z ∉ Λ.frame)
    (hc : c ∉ range F.tip) (hJ : F.Ear J c (Λ.vertex (firstThree i) p))
    (hJsub : V(J) ⊆ V(P) ∪ R.targets)
    (hopp : c ∈ (![V(C₀.right), V(C₀.left), V(C₀.crossing)] : Fin 3 → Set V) i)
    (hJL : Disjoint V(R.leftRay) V(J)) (hJR : Disjoint V(R.rightRay) V(J)) :
    ∃ (F' : L.CircuitFrame) (R' : F'.RayPair) (Λ' : OrderedLinkage S.G L.augmentationSources R'.targets 5),
      4 ≤ V(F'.cycle).ncard ∧ F'.root 2 = F.root 2 ∧
      (∀ t, range (Λ'.vertex t) = V(R'.paths t)) ∧
      (∀ t, ∃ W : GraphWalk (R'.paths t) (R'.roots t) (R'.tips t),
        W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex t)) ∧
      Function.Injective (fun p : (t : Fin 5) × Fin (Λ'.length t + 1) => Λ'.vertex p.1 p.2) ∧
      x ∉ R'.targets ∧ (∀ t r, Λ'.vertex t r ≠ x) ∧
      ∃ z ∈ R'.targets, (∀ t r, Λ'.vertex t r ≠ z) ∧ ∃ m,
        Λ'.BridgeChain x z m ∧ m <+: pre ++ [d] ∧
        (∀ f ∈ m, ∀ Q, IsGraphPathWithEnds S.G Q f.1 f.2 →
          (∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ.frame) →
          ∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ'.frame) ∧
        m.length < (pre ++ [d, (Λ.vertex (firstThree i) p, y)]).length := by
  classical
  let e : V × V := (Λ.vertex (firstThree i) p, y)
  have hback : Λ.Back d.2 e.1 := (List.isChain_cons_cons.mp hchain.backwards.right_of_append).1
  obtain ⟨t, r, s, hrs, hd, he⟩ := hback
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp
    (hinj (a₁ := ⟨firstThree i, p⟩) (a₂ := ⟨t, r⟩) he)
  obtain ⟨A, hA, hAt⟩ := R.ordered_spoke_cut hk hΛ hW hinj i p
  have htip (t : Fin 3) : R.tips (firstThree t) = F.tip t := by fin_cases t <;> rfl
  have hpath (t : Fin 3) : R.paths (firstThree t) = F.spoke t := by fin_cases t <;> rfl
  have ha : e.1 ≠ F.tip i := fun h => by
    have eq := h.trans ((R.ordered_ends hk hΛ (firstThree i)).2.trans (htip i)).symm
    have h := hinj (a₁ := ⟨firstThree i, p⟩) (a₂ := ⟨firstThree i, Fin.last _⟩) eq
    exact (hrs.trans_le (Fin.le_last _)).ne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  obtain ⟨j, T, F', R', hij, hT, hTi, hcard, _, hti, htj, hsi, hsj, hother, hroots, hleft, hright,
    hleftS, hrightS, _, htail, htarget⟩ :=
    R.absorb_outer_ear_to_opposite_contact C₀ A hk hs hno hi ha hc hJ hopp hJL hJR
  obtain ⟨Λ', hNew, hW', hInj, hNewOrder, hOldPrefix⟩ := R.ordered_after_tip_move R' hk hΛ hW hij p A
    hT hroots hti htj hsi hsj hother hleft hright hleftS hrightS
  have hNewPath (t : Fin 3) : R'.paths (firstThree t) = F'.spoke t := by fin_cases t <;> rfl
  have hsame (t : Fin 5) (hi : t ≠ firstThree i) (hj : t ≠ firstThree j) : R'.paths t = R.paths t := by
    by_cases ht : t.val < 3
    · let l : Fin 3 := ⟨t.val, ht⟩
      have eq : firstThree l = t := Fin.ext rfl
      rw [← eq, hNewPath, hpath]
      exact (hother l (fun h => hi (eq.symm ▸ congrArg firstThree h))
        (fun h => hj (eq.symm ▸ congrArg firstThree h))).2
    · have hh := t.isLt
      have eq : t.val = 3 ∨ t.val = 4 := by omega
      rcases eq.imp (fun e : t.val = 3 => show t = 3 from Fin.ext e)
        (fun e : t.val = 4 => show t = 4 from Fin.ext e) with rfl | rfl
      · exact hleftS
      · exact hrightS
  have unused (r : Fin (Λ.length (firstThree i) + 1)) (hr : p < r) :
      Λ.vertex (firstThree i) r ∈ R'.targets ∧ ∀ t q, Λ'.vertex t q ≠ Λ.vertex (firstThree i) r := by
    let z := Λ.vertex (firstThree i) r
    have hzTail : z ∈ V(A.tail) := hAt.symm ▸ ⟨r, hr.le, rfl⟩
    have hzold : z ∈ V(F.spoke i) := A.tail_path.le.vertexSet_mono hzTail
    refine ⟨Or.inl (Or.inl (Or.inl (htail hzTail))), fun t q eq => ?_⟩
    have h := hNew t ▸ (show z ∈ range (Λ'.vertex t) from ⟨q, eq⟩)
    rcases eq_or_ne t (firstThree i) with rfl | ht
    · rw [hNewPath, hsi, hA] at h
      obtain ⟨r', hr', he⟩ := h
      have he' := hinj (a₁ := ⟨firstThree i, r'⟩) (a₂ := ⟨firstThree i, r⟩) he
      exact hr.not_ge ((eq_of_heq (Sigma.mk.inj_iff.mp he').2) ▸ hr')
    rcases eq_or_ne t (firstThree j) with rfl | htj
    · rw [hNewPath, hsj] at h
      rcases h with h | h
      · exact Set.disjoint_left.mp (F.disjoint hij) hzold h
      · have he := (F.path i).eq_right_of_mem_Y hzold (hT.le.vertexSet_mono h)
        exact hTi (he ▸ h)
    rw [hsame t ht htj, ← hΛ] at h
    obtain ⟨r', he⟩ := h
    exact ht (congrArg Sigma.fst (hinj (a₁ := ⟨t, r'⟩) (a₂ := ⟨firstThree i, r⟩) he))
  have frame_bound : Λ'.frame ⊆ Λ.frame ∪ V(P) := by
    have oldTarget {v : V} (hv : v ∈ R.targets) : v ∈ Λ.frame := Or.inl (Or.inr hv)
    have oldCircuit : V(F.cycle) ⊆ Λ.frame := fun _ hv => oldTarget (Or.inl (Or.inl (Or.inl hv)))
    have oldVertex {t : Fin 5} {v : V} (hv : v ∈ V(R.paths t)) : v ∈ Λ.frame :=
      Or.inr (mem_iUnion.mpr ⟨t, (hΛ t).symm ▸ hv⟩)
    rintro z ((hz | hz) | hz)
    · exact Or.inl (Or.inl (Or.inl hz))
    · rcases htarget hz with (h | h) | h
      · exact Or.inl (oldTarget h)
      · exact Or.inl (oldVertex (t := firstThree i) ((hpath i).symm ▸ A.tail_path.le.vertexSet_mono h))
      · exact (hJsub h).elim Or.inr (fun h => Or.inl (oldTarget h))
    · obtain ⟨t, ht⟩ := mem_iUnion.mp hz
      have ht' := hNew t ▸ ht
      rcases eq_or_ne t (firstThree i) with rfl | hi
      · rw [hNewPath, hsi] at ht'
        exact Or.inl (oldVertex (t := firstThree i) ((hpath i).symm ▸ A.initial_path.le.vertexSet_mono ht'))
      rcases eq_or_ne t (firstThree j) with rfl | hj
      · rw [hNewPath, hsj] at ht'
        exact ht'.elim (fun h => Or.inl (oldVertex (t := firstThree j) ((hpath j).symm ▸ h)))
          (fun h => Or.inl (oldCircuit (hT.le.vertexSet_mono h)))
      · exact Or.inl (oldVertex (hsame t hi hj ▸ ht'))
  have hxf : ∀ t r, Λ'.vertex t r ≠ x := by
    intro t r eq
    have h := hNew t ▸ (show x ∈ range (Λ'.vertex t) from ⟨r, eq⟩)
    have old {t : Fin 5} (h : x ∈ V(R.paths t)) : False := by
      obtain ⟨r, e⟩ := (hΛ t).symm ▸ h
      exact hxfree t r e
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · rw [hNewPath, hsi] at h
      exact old (t := firstThree i) ((hpath i).symm ▸ A.initial_path.le.vertexSet_mono h)
    rcases eq_or_ne t (firstThree j) with rfl | hj
    · rw [hNewPath, hsj] at h
      exact h.elim (fun h => old (t := firstThree j) ((hpath j).symm ▸ h))
        (fun h => hxB (Or.inl (Or.inl (Or.inl (hT.le.vertexSet_mono h)))))
    · exact old (hsame t hi hj ▸ h)
  have hxB' : x ∉ R'.targets := by
    intro h
    rcases htarget h with (h | h) | h
    · exact hxB h
    · obtain ⟨r, _, he⟩ := hAt ▸ h
      exact hxfree _ _ he
    · rcases hJsub h with h | h
      · exact hPc x h (hxfree (firstThree i) p).symm (fun he => hxB (he.symm ▸ hy)) (Or.inl (Or.inl hx))
      · exact hxB h
  have move {t : Fin 5} (r : Fin (Λ.length t + 1))
      (h : ∀ e : t = firstThree i, (e.symm ▸ p : Fin (Λ.length t + 1)).val ≥ r.val) :
      ∃ r' : Fin (Λ'.length t + 1), r'.val = r.val ∧ Λ'.vertex t r' = Λ.vertex t r := by
    have use {l : List V} (hp : l <+: List.ofFn (Λ'.vertex t)) (hr : r.val < l.length)
        (he : l[r.val] = Λ.vertex t r) :
        ∃ r' : Fin (Λ'.length t + 1), r'.val = r.val ∧ Λ'.vertex t r' = Λ.vertex t r := by
      have hr' : r.val < Λ'.length t + 1 := by
        simpa only [List.length_ofFn] using hr.trans_le hp.length_le
      refine ⟨⟨r.val, hr'⟩, rfl, ?_⟩
      have hq : Λ'.vertex t ⟨r.val, hr'⟩ = l[r.val] := by
        simpa only [List.getElem_ofFn] using (hp.getElem hr).symm
      exact hq.trans he
    rcases eq_or_ne t (firstThree i) with rfl | ht
    · have hle := h rfl
      have hr : r.val < ((List.ofFn (Λ.vertex (firstThree i))).take (p.val + 1)).length := by
        simp only [List.length_take, List.length_ofFn, lt_min_iff]
        exact ⟨Nat.lt_succ_of_le (by simpa using hle), r.isLt⟩
      have hp : (List.ofFn (Λ.vertex (firstThree i))).take (p.val + 1) <+:
          List.ofFn (Λ'.vertex (firstThree i)) := ⟨[], by rw [List.append_nil, hNewOrder]⟩
      apply use hp hr
      simp only [List.getElem_take, List.getElem_ofFn]
    · have hr : r.val < (List.ofFn (Λ.vertex t)).length := by
        simpa only [List.length_ofFn] using r.isLt
      exact use (hOldPrefix t ht) hr (by simp only [List.getElem_ofFn])
  have step (u v : V) (h : Λ.Back u v) :
      Λ'.Back u v ∨ (u ∈ R'.targets ∧ ∀ t r, Λ'.vertex t r ≠ u) := by
    obtain ⟨t, r, s, hrs, rfl, rfl⟩ := h
    rcases eq_or_ne t (firstThree i) with rfl | hi
    · by_cases h : p < s
      · exact Or.inr (unused s h)
      · have hs : s ≤ p := le_of_not_gt h
        obtain ⟨r', hr, her⟩ := move r (fun e => by cases e; exact hrs.le.trans hs)
        obtain ⟨s', hs', hes⟩ := move s (fun e => by cases e; exact hs)
        exact Or.inl ⟨firstThree i, r', s', by change r'.val < s'.val; rwa [hr, hs'], hes.symm, her.symm⟩
    · obtain ⟨r', hr, her⟩ := move r (fun e => (hi e).elim)
      obtain ⟨s', hs, hes⟩ := move s (fun e => (hi e).elim)
      exact Or.inl ⟨t, r', s', by change r'.val < s'.val; rwa [hr, hs], hes.symm, her.symm⟩
  have hpre : Λ.BridgeChain x d.2 (pre ++ [d]) := hchain.take_through
  have lift {f : V × V} (hf : f ∈ pre ++ [d]) {Q : Graph V E}
      (hQ : IsGraphPathWithEnds S.G Q f.1 f.2)
      (hQc : ∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ.frame) :
      ∀ z ∈ V(Q), z ≠ f.1 → z ≠ f.2 → z ∉ Λ'.frame := by
    obtain ⟨l, r, he⟩ := List.append_of_mem hf
    have hEq : pre ++ [d, e] = l ++ (f :: r) ++ [e] := by
      have hEq : pre ++ [d, e] = (pre ++ [d]) ++ [e] := by simp
      rw [hEq, he]
    have hdis := OrderedLinkage.disjoint_off_frame_of_no_shortcut (hEq ▸ hchain)
      (hskip l r [] f e hEq) hQ hP hQc hPc
    intro z hz ha hb hf'
    have hn := hQc z hz ha hb
    exact Set.disjoint_left.mp hdis ⟨hz, hn⟩ ⟨(frame_bound hf').resolve_left hn, hn⟩
  have keep (f : V × V) (hf : f ∈ pre ++ [d]) : Λ'.Bridge f.1 f.2 := by
    obtain ⟨Q, hQ, hQc⟩ := hpre.paths f hf
    exact ⟨Q, hQ, lift hf hQ hQc⟩
  obtain ⟨z, m, hz, hzf, hm, hlen, hprefix⟩ := OrderedLinkage.transfer_until hpre keep step (hd.symm ▸ unused s hrs)
  refine ⟨F', R', Λ', hcard, congrFun hroots 2,
    hNew, hW', hInj, hxB', hxf, z, hz, hzf, m, hm, hprefix, ?_, ?_⟩
  · intro f hf Q hQ hQi
    exact lift (hprefix.sublist.subset hf) hQ hQi
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega

end RayPair

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame
