module

public import Paper2.ExtKNTW18Leaps.DiverseLinkage
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM16.Section5Degree
import Mathlib.Combinatorics.Graph.Simple

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}
variable {F : L.CircuitFrame}

/-- An ear from the circuit to a spoke, with no other contacts with
the circuit or the interiors of the three spokes. -/
structure Ear (F : L.CircuitFrame) (P : Graph V E) (c u : V) : Prop where
  path : IsGraphPathWithEnds S.G P c u
  cycle_contact : V(P) ∩ V(F.cycle) ⊆ {c}
  spoke_contact : ∀ i, V(P) ∩ V(F.spoke i) ⊆ {u}
  frame_contact : V(P) ∩ L.ordinaryFrame ⊆ {u}

private theorem other_tip_not_mem_spoke {i j : Fin 3} (h : i ≠ j) :
    F.tip i ∉ V(F.spoke j) :=
  Set.disjoint_left.mp (F.disjoint h) (F.path i).1.right_mem

private theorem no_tip_has_ordinary_contact {i : Fin 3} {u : V}
    (hu : u ∈ V(F.spoke i)) (hne : u ≠ F.tip i) : F.tip i ∉ L.ordinaryFrame := by
  intro hf
  have h := F.path i
  have e := h.eq_left_of_mem_X h.1.right_mem hf
  let W : GraphWalk (F.spoke i) (F.tip i) (F.tip i) := .nil h.1.right_mem
  have he : IsGraphPathWithEnds (F.spoke i) (walkSubgraph W) (F.tip i) (F.tip i) :=
    isGraphPathWithEnds_walkSubgraph (List.nodup_singleton _)
  have h' : IsGraphPathWithEnds S.G (F.spoke i) (F.tip i) (F.tip i) := e.symm ▸ h.1
  have eq := eq_of_isGraphPathWithEnds_le h' h' le_rfl (he.mono h'.le) he.le
  have hv : V(walkSubgraph W) = {F.tip i} := by rw [vertexSet_walkSubgraph]; ext z; simp [W]
  exact hne (show u ∈ ({F.tip i} : Set V) from hv ▸ eq ▸ hu)

/-- Replacing one of the two circuit sections by the ear followed by
the spoke tail gives a circuit. The simple host supplies looplessness
for the edge-disjointness check. -/
private theorem circuit_of_spoke_ear {P B T : Graph V E} {c u : V} {i : Fin 3}
    (hs : S.G.Simple) (hP : F.Ear P c u)
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip i))
    (hT : IsGraphPathWithEnds (F.spoke i) T u (F.tip i))
    (hne : c ≠ F.tip i) :
    IsGraphCircuit S.G (subgraphUnion S.G B (subgraphUnion S.G P T)) := by
  have hp := hP.path
  have hps := hT.mono (F.path i).1.le
  have hpt : V(P) ∩ V(T) = {u} :=
    subset_antisymm (fun _ h => hP.spoke_contact i ⟨h.1, hT.le.vertexSet_mono h.2⟩)
      (singleton_subset_iff.mpr ⟨hp.right_mem, hT.left_mem⟩)
  have hD := hp.subgraphUnion hps hpt
  have ht {z : V} (h₁ : z ∈ V(T)) (h₂ : z ∈ V(F.cycle)) : z = F.tip i :=
    (F.path i).eq_right_of_mem_Y (hT.le.vertexSet_mono h₁) h₂
  have hp' {z : V} (h₁ : z ∈ V(P)) (h₂ : z ∈ V(F.cycle)) : z = c := hP.cycle_contact ⟨h₁, h₂⟩
  have hV : V(B) ∩ V(subgraphUnion S.G P T) = {c, F.tip i} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, hp | ht'⟩
      · exact Or.inl (hp' hp (hB.le.vertexSet_mono hz))
      · exact Or.inr (ht ht' (hB.le.vertexSet_mono hz))
    · rintro z (rfl | rfl)
      · exact ⟨hB.left_mem, Or.inl hp.left_mem⟩
      · exact ⟨hB.right_mem, Or.inr hT.right_mem⟩
  have hb := hB.mono F.circuit.1
  have hE : Disjoint E(B) E(subgraphUnion S.G P T) := by
    rw [edgeSet_subgraphUnion hp.le hps.le]
    refine Set.disjoint_left.mpr fun e he hd => ?_
    obtain ⟨x, y, hxy⟩ := B.exists_isLink_of_mem_edgeSet he
    have hxC := hB.le.vertexSet_mono hxy.left_mem
    have hyC := hB.le.vertexSet_mono hxy.right_mem
    rcases hd with heP | heT
    · obtain ⟨s, t, hst⟩ := P.exists_isLink_of_mem_edgeSet heP
      have hl := (hst.mono hp.le).eq_and_eq_or_eq_and_eq (hxy.mono hb.le)
      have hsc : s ∈ V(F.cycle) := hl.elim (fun e => e.1.symm ▸ hxC) (fun e => e.1.symm ▸ hyC)
      have htc : t ∈ V(F.cycle) := hl.elim (fun e => e.2.symm ▸ hyC) (fun e => e.2.symm ▸ hxC)
      have eₛ := hp' hst.left_mem hsc
      have eₜ := hp' hst.right_mem htc
      exact hs.toLoopless.not_isLoopAt _ _ ((eₛ.trans eₜ.symm) ▸ hst.mono hp.le)
    · obtain ⟨s, t, hst⟩ := T.exists_isLink_of_mem_edgeSet heT
      have hl := (hst.mono hps.le).eq_and_eq_or_eq_and_eq (hxy.mono hb.le)
      have hsc : s ∈ V(F.cycle) := hl.elim (fun e => e.1.symm ▸ hxC) (fun e => e.1.symm ▸ hyC)
      have htc : t ∈ V(F.cycle) := hl.elim (fun e => e.2.symm ▸ hyC) (fun e => e.2.symm ▸ hxC)
      have eₛ := ht hst.left_mem hsc
      have eₜ := ht hst.right_mem htc
      exact hs.toLoopless.not_isLoopAt _ _ ((eₛ.trans eₜ.symm) ▸ hst.mono hps.le)
  exact isGraphCircuit_subgraphUnion hb hD hne hV hE

/-- A four-vertex circuit has exactly one vertex outside the three
distinct spoke tips. -/
private theorem four_cycle_vertices {c : V} (h₄ : V(F.cycle).ncard = 4)
    (hc : c ∈ V(F.cycle)) (hne : c ∉ range F.tip) :
    V(F.cycle) = insert c (range F.tip) := by
  symm
  apply eq_of_subset_of_ncard_le (insert_subset hc (by rintro _ ⟨i, rfl⟩; exact (F.path i).right_mem_Y)) _
    (S.finite_V.subset F.circuit.1.vertexSet_mono)
  rw [ncard_insert_of_notMem hne, ncard_range_of_injective F.tip_injective, Nat.card_fin, h₄]


private theorem keep_spoke_at_replacement {P B T : Graph V E} {c u : V} {i j : Fin 3}
    (hP : F.Ear P c u)
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip i))
    (hT : IsGraphPathWithEnds (F.spoke i) T u (F.tip i))
    (hji : j ≠ i) (hu : u ∈ V(F.spoke i)) (hj : F.tip j ∈ V(B)) :
    IsFromToPathWithEnds S.G (F.spoke j) L.ordinaryFrame
      V(subgraphUnion S.G B (subgraphUnion S.G P T)) (F.root j) (F.tip j) := by
  refine ⟨(F.path j).1, (F.path j).2.1, subset_antisymm ?_
    (singleton_subset_iff.mpr ⟨(F.path j).1.right_mem, Or.inl hj⟩)⟩
  rintro z ⟨hz, hBz | hPz | hTz⟩
  · exact (F.path j).eq_right_of_mem_Y hz (hB.le.vertexSet_mono hBz)
  · have e := hP.spoke_contact j ⟨hPz, hz⟩
    exact (Set.disjoint_left.mp (F.disjoint hji) hz (e.symm ▸ hu)).elim
  · exact (Set.disjoint_left.mp (F.disjoint hji) hz (hT.le.vertexSet_mono hTz)).elim

private theorem prefix_to_replacement {P B T R : Graph V E} {c u : V} {i : Fin 3}
    (hP : F.Ear P c u)
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip i))
    (hT : IsGraphPathWithEnds (F.spoke i) T u (F.tip i))
    (hR : IsGraphPathWithEnds (F.spoke i) R (F.root i) u)
    (hRT : V(R) ∩ V(T) = {u}) (hne : u ≠ F.tip i) :
    IsFromToPathWithEnds S.G R L.ordinaryFrame V(subgraphUnion S.G B (subgraphUnion S.G P T))
      (F.root i) u := by
  refine ⟨hR.mono (F.path i).1.le, subset_antisymm
    (fun _ h => (F.path i).eq_left_of_mem_X (hR.le.vertexSet_mono h.1) h.2)
    (singleton_subset_iff.mpr ⟨hR.left_mem, (F.path i).left_mem_X⟩),
    subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hR.right_mem, Or.inr (Or.inl hP.path.right_mem)⟩)⟩
  rintro z ⟨hz, hf | hf | hf⟩
  · have e := (F.path i).eq_right_of_mem_Y (hR.le.vertexSet_mono hz) (hB.le.vertexSet_mono hf)
    exact (hne ((show z ∈ ({u} : Set V) from hRT ▸ ⟨hz, e.symm ▸ hT.right_mem⟩).symm.trans e)).elim
  · exact hP.spoke_contact i ⟨hf, hR.le.vertexSet_mono hz⟩
  · exact hRT ▸ ⟨hz, hf⟩

private theorem replacement_contact {P B T R : Graph V E} {c u : V} {i : Fin 3}
    (hP : F.Ear P c u)
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip i))
    (hT : IsGraphPathWithEnds (F.spoke i) T u (F.tip i))
    (hR : IsGraphPathWithEnds (F.spoke i) R (F.root i) u)
    (hRT : V(R) ∩ V(T) = {u}) (hne : u ≠ F.tip i) :
    V(subgraphUnion S.G B (subgraphUnion S.G P T)) ∩ L.ordinaryFrame ⊆
      {u} ∪ ((V(B) ∩ range F.tip) \ {F.tip i}) := by
  have htip := no_tip_has_ordinary_contact (F := F) (hR.le.vertexSet_mono hR.right_mem) hne
  rintro z ⟨hz | hz | hz, hf⟩
  · exact Or.inr ⟨⟨hz, F.cycle_contact ⟨hB.le.vertexSet_mono hz, hf⟩⟩, fun e => htip (e ▸ hf)⟩
  · exact Or.inl (hP.frame_contact ⟨hz, hf⟩)
  · have e := (F.path i).eq_left_of_mem_X (hT.le.vertexSet_mono hz) hf
    exact Or.inl (hRT ▸ (show z ∈ V(R) ∩ V(T) from ⟨e.symm ▸ hR.left_mem, hz⟩))

private theorem larger_frame_with_all_tips {P B : Graph V E} {c u : V} {i : Fin 3}
    (hs : S.G.Simple) (hP : F.Ear P c u)
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip i))
    (hBV : V(B) = V(F.cycle)) (h₄ : V(F.cycle).ncard = 4)
    (hu : u ∈ V(F.spoke i)) (huc : u ≠ c) (hui : u ≠ F.tip i) (hci : c ≠ F.tip i) :
    ∃ F' : L.CircuitFrame, 5 ≤ V(F'.cycle).ncard := by
  classical
  obtain ⟨R, T, _, _, hR, hT, _, hRT, _⟩ := (F.path i).1.exists_split_at hu
  let C' := subgraphUnion S.G B (subgraphUnion S.G P T)
  have hc := circuit_of_spoke_ear hs hP hB hT hci
  let P' := Function.update F.spoke i R
  let t' := Function.update F.tip i u
  have hpaths (j : Fin 3) : IsFromToPathWithEnds S.G (P' j) L.ordinaryFrame V(C') (F.root j) (t' j) := by
    rcases eq_or_ne j i with rfl | hj
    · simpa [P', t', C'] using prefix_to_replacement hP hB hT hR hRT hui
    · simpa [P', t', C', hj] using keep_spoke_at_replacement hP hB hT hj hu (hBV.symm ▸ (F.path j).right_mem_Y)
  have hdisjoint : Pairwise fun a b => Disjoint V(P' a) V(P' b) := by
    intro a b hab
    rcases eq_or_ne a i with rfl | ha
    · simpa [P', hab.symm] using (F.disjoint hab).mono_left hR.le.vertexSet_mono
    rcases eq_or_ne b i with rfl | hb
    · simpa [P', ha] using (F.disjoint ha).mono_right hR.le.vertexSet_mono
    simpa [P', ha, hb] using F.disjoint hab
  have hct : V(C') ∩ L.ordinaryFrame ⊆ range t' := by
    intro z hz
    rcases replacement_contact hP hB hT hR hRT hui hz with he | ⟨⟨_, j, he⟩, hn⟩
    · exact ⟨i, by simpa only [t', Function.update_self] using (show z = u from he).symm⟩
    · have hj : j ≠ i := fun e => hn (e ▸ he.symm)
      exact ⟨j, by simpa only [t', Function.update_of_ne hj] using he⟩
  refine ⟨⟨C', P', F.root, t', hc, hpaths, hdisjoint, F.root_zero, F.root_one, F.root_two, hct⟩, ?_⟩
  have hsub : insert u V(F.cycle) ⊆ V(C') := by
    rintro z (rfl | hz)
    · exact Or.inr (Or.inl hP.path.right_mem)
    · exact Or.inl (hBV.symm ▸ hz)
  have hl := ncard_le_ncard hsub (S.finite_V.subset hc.1.vertexSet_mono)
  rw [ncard_insert_of_notMem (fun hz => huc (hP.cycle_contact ⟨hP.path.right_mem, hz⟩))
    (S.finite_V.subset F.circuit.1.vertexSet_mono), h₄] at hl
  exact hl


private theorem larger_frame_with_moved_tip {P B K : Graph V E} {c u v : V}
    (hs : S.G.Simple) (hP : F.Ear P c u)
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip 1))
    (hB₀ : F.tip 0 ∉ V(B)) (hB₂ : F.tip 2 ∈ V(B))
    (hK : IsGraphPathWithEnds F.cycle K (F.tip 0) c)
    (hKV : V(K) ⊆ {F.tip 0, c})
    (hc : c ∉ range F.tip)
    (hu : u ∈ V(F.spoke 1)) (hui : u ≠ F.tip 1)
    (hv : (F.spoke 1).Adj (F.tip 1) v) (hvu : v ≠ u) :
    ∃ F' : L.CircuitFrame, 5 ≤ V(F'.cycle).ncard := by
  obtain ⟨R, T, _, _, hR, hT, _, hRT, _⟩ := (F.path 1).1.exists_split_at hu
  have hct {i : Fin 3} : c ≠ F.tip i := fun e => hc ⟨i, e.symm⟩
  have hcF : c ∉ L.ordinaryFrame := fun he => hc (F.cycle_contact ⟨hK.le.vertexSet_mono hK.right_mem, he⟩)
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  let C' := subgraphUnion S.G B (subgraphUnion S.G P T)
  have hC' : IsGraphCircuit S.G C' := circuit_of_spoke_ear hs hP hB hT hct
  have hRT' := prefix_to_replacement hP hB hT hR hRT hui
  have hR₂ := keep_spoke_at_replacement hP hB hT h₁₂.symm hu hB₂
  let R₀ := subgraphUnion S.G (F.spoke 0) K
  have hR₀ : IsGraphPathWithEnds S.G R₀ (F.root 0) c := by
    have hint : V(F.spoke 0) ∩ V(K) = {F.tip 0} :=
      subset_antisymm (fun _ h => (F.path 0).eq_right_of_mem_Y h.1 (hK.le.vertexSet_mono h.2))
        (singleton_subset_iff.mpr ⟨(F.path 0).1.right_mem, hK.left_mem⟩)
    exact (F.path 0).1.subgraphUnion (hK.mono F.circuit.1) hint
  have hC'₀ : Disjoint V(F.spoke 0) V(C') := by
    refine Set.disjoint_left.mpr fun z hz hzc => ?_
    rcases hzc with hBz | hPz | hTz
    · exact hB₀ ((F.path 0).eq_right_of_mem_Y hz (hB.le.vertexSet_mono hBz) ▸ hBz)
    · exact Set.disjoint_left.mp (F.disjoint h₀₁) hz
        ((show z = u from hP.spoke_contact 0 ⟨hPz, hz⟩).symm ▸ hu)
    · exact Set.disjoint_left.mp (F.disjoint h₀₁) hz (hT.le.vertexSet_mono hTz)
  have hR₀' : IsFromToPathWithEnds S.G R₀ L.ordinaryFrame V(C') (F.root 0) c := by
    refine ⟨hR₀, subset_antisymm ?_
      (singleton_subset_iff.mpr ⟨hR₀.left_mem, (F.path 0).left_mem_X⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hR₀.right_mem, Or.inl hB.left_mem⟩)⟩
    · rintro z ⟨hz | hz, hf⟩
      · exact (F.path 0).eq_left_of_mem_X hz hf
      · rcases hKV hz with e | e
        · exact (F.path 0).eq_left_of_mem_X (e.symm ▸ (F.path 0).1.right_mem) hf
        · exact (hcF (e ▸ hf)).elim
    · rintro z ⟨hz | hz, hf⟩
      · exact (Set.disjoint_left.mp hC'₀ hz hf).elim
      · rcases hKV hz with e | e
        · exact (Set.disjoint_left.mp hC'₀ (e.symm ▸ (F.path 0).1.right_mem) hf).elim
        · exact e
  have hKdis {i : Fin 3} (hi : i ≠ 0) : Disjoint V(K) V(F.spoke i) := by
    refine Set.disjoint_left.mpr fun z hz hzi => ?_
    have e := (F.path i).eq_right_of_mem_Y hzi (hK.le.vertexSet_mono hz)
    rcases hKV hz with h | h
    · exact (F.tip_injective.ne hi) (e.symm.trans h)
    · exact hct (h.symm.trans e)
  let P' : Fin 3 → Graph V E := ![R₀, R, F.spoke 2]
  let t' : Fin 3 → V := ![c, u, F.tip 2]
  have hpaths (i : Fin 3) : IsFromToPathWithEnds S.G (P' i) L.ordinaryFrame V(C') (F.root i) (t' i) := by
    fin_cases i
    · exact hR₀'
    · exact hRT'
    · exact hR₂
  have h₀₁' : Disjoint V(R₀) V(R) :=
    ((F.disjoint h₀₁).union_left (hKdis h₀₁.symm)).mono_right hR.le.vertexSet_mono
  have h₀₂' : Disjoint V(R₀) V(F.spoke 2) := (F.disjoint h₀₂).union_left (hKdis h₀₂.symm)
  have h₁₂' : Disjoint V(R) V(F.spoke 2) := (F.disjoint h₁₂).mono_left hR.le.vertexSet_mono
  have hdis : Pairwise fun i j => Disjoint V(P' i) V(P' j) := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (h rfl).elim
      | exact h₀₁' | exact h₀₂' | exact h₁₂'
      | exact h₀₁'.symm | exact h₀₂'.symm | exact h₁₂'.symm
  have hC't : V(C') ∩ L.ordinaryFrame ⊆ range t' := by
    intro z hz
    rcases replacement_contact hP hB hT hR hRT hui hz with e | ⟨⟨hh, i, rfl⟩, hn⟩
    · exact ⟨1, (show z = u from e).symm⟩
    · fin_cases i
      · exact (hB₀ hh).elim
      · exact (hn rfl).elim
      · exact ⟨2, rfl⟩
  refine ⟨⟨C', P', F.root, t', hC', hpaths, hdis, F.root_zero, F.root_one, F.root_two, hC't⟩, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, T.Adj (F.tip 1) w := by
    obtain ⟨_, W, _, _, _⟩ := hT.symm
    cases W with
    | nil _ => exact (hui rfl).elim
    | @cons _ w _ e he _ => exact ⟨w, e, he⟩
  have hTv : v ∈ V(T) := by
    obtain ⟨e, he⟩ := hw
    have e' := GraphMinor.GM16.path_start_neighbors_subsingleton (F.path 1).1.symm
      (show (F.spoke 1).Adj (F.tip 1) w from ⟨e, he.mono hT.le⟩) hv
    exact e' ▸ he.right_mem
  obtain ⟨e, he⟩ := hv
  have hvn : v ≠ F.tip 1 := fun e' => hs.toLoopless.not_isLoopAt _ _ (e'.symm ▸ he.mono (F.path 1).1.le)
  have out_of_circuit {z : V} (hz : z ∈ V(F.spoke 1)) (hn : z ≠ F.tip 1) : z ∉ V(F.cycle) :=
    fun hf => hn ((F.path 1).eq_right_of_mem_Y hz hf)
  have huC := out_of_circuit hu hui
  have hvC := out_of_circuit he.right_mem hvn
  have hx₂ := (F.path 2).right_mem_Y
  have hlc := hB.le.vertexSet_mono hB.left_mem
  have hsub : ({c, F.tip 1, F.tip 2, u, v} : Set V) ⊆ V(C') := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl hB.left_mem
    · exact Or.inl hB.right_mem
    · exact Or.inl hB₂
    · exact Or.inr (Or.inl hP.path.right_mem)
    · exact Or.inr (Or.inr hTv)
  have hcard := ncard_le_ncard hsub (S.finite_V.subset hC'.1.vertexSet_mono)
  rw [ncard_insert_of_notMem (by simp [hct (i := 1), hct (i := 2), ne_of_mem_of_not_mem hlc huC,
        ne_of_mem_of_not_mem hlc hvC]),
    ncard_insert_of_notMem (by simp [F.tip_injective.ne h₁₂,
        ne_of_mem_of_not_mem (F.path 1).right_mem_Y huC, ne_of_mem_of_not_mem (F.path 1).right_mem_Y hvC]),
    ncard_insert_of_notMem (by simp [ne_of_mem_of_not_mem hx₂ huC, ne_of_mem_of_not_mem hx₂ hvC]),
    ncard_pair hvu.symm] at hcard
  exact hcard


/-- A circuit of order four can be enlarged along an ear to either
adjacent spoke. An ear to the opposite spoke also suffices when its
spoke tail contains a vertex distinct from both its ends. -/
theorem Arcs.larger_frame_of_four_cycle_ear (A : F.Arcs)
    {i : Fin 3} {P : Graph V E} {c u : V}
    (hs : S.G.Simple) (h₄ : V(F.cycle).ncard = 4) (hc : c ∈ V(A.left))
    (hc' : c ∉ range F.tip) (hP : F.Ear P c u) (hu : u ∈ V(F.spoke i))
    (hne : u ≠ F.tip i)
    (hlong : i = 1 → ∃ v, (F.spoke i).Adj (F.tip i) v ∧ v ≠ u) :
    ∃ F' : L.CircuitFrame, 5 ≤ V(F'.cycle).ncard := by
  have hcc := A.left_path.le.vertexSet_mono hc
  have hn (j : Fin 3) : c ≠ F.tip j := fun e => hc' ⟨j, e.symm⟩
  have huc : u ≠ c := fun e => hne ((F.path i).eq_right_of_mem_Y hu (e.symm ▸ hcc))
  have h₀₁ : F.tip 0 ≠ F.tip 1 := F.tip_injective.ne (by decide)
  have h₀₂ : F.tip 0 ≠ F.tip 2 := F.tip_injective.ne (by decide)
  have h₁₂ : F.tip 1 ≠ F.tip 2 := F.tip_injective.ne (by decide)
  have hCset : V(F.cycle) = {c, F.tip 0, F.tip 1, F.tip 2} := by
    rw [four_cycle_vertices h₄ hcc hc']
    ext z
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact Or.inl rfl
      · fin_cases j
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (mem_range_self 0)
      · exact Or.inr (mem_range_self 1)
      · exact Or.inr (mem_range_self 2)
  have four {z : V} (hz : z ∈ V(F.cycle)) :
      z = c ∨ z = F.tip 0 ∨ z = F.tip 1 ∨ z = F.tip 2 :=
    show z ∈ ({c, F.tip 0, F.tip 1, F.tip 2} : Set V) from hCset ▸ hz
  have hAc : V(A.crossing) = {F.tip 0, F.tip 1} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      rcases four (A.crossing_path.le.vertexSet_mono hz) with rfl | rfl | rfl | rfl
      · exact (hn 0 (A.crossing_left ⟨hz, hc⟩)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (A.third_tip_not_mem_crossing hz).elim
    · rintro _ (rfl | rfl)
      · exact A.crossing_path.left_mem
      · exact A.crossing_path.right_mem
  have hAr : V(A.right) = {F.tip 1, F.tip 2} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      rcases four (A.right_path.le.vertexSet_mono hz) with rfl | rfl | rfl | rfl
      · exact (hn 2 (A.left_right ⟨hc, hz⟩)).elim
      · exact (A.first_tip_not_mem_right hz).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro _ (rfl | rfl)
      · exact A.right_path.left_mem
      · exact A.right_path.right_mem
  obtain ⟨U, W, hU, hW, hU', hW', _, hUW, _⟩ := A.left_path.exists_split_at hc
  have hUC := hU'.mono A.left_path.le
  have hWC := hW'.mono A.left_path.le
  have hUv : V(U) = {F.tip 0, c} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      rcases four (hUC.le.vertexSet_mono hz) with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact (A.second_tip_not_mem_left (hU.vertexSet_mono hz)).elim
      · have e : F.tip 2 ∈ ({c} : Set V) := hUW ▸ ⟨hz, hW'.right_mem⟩
        exact (hn 2 e.symm).elim
    · rintro _ (rfl | rfl)
      · exact hU'.left_mem
      · exact hU'.right_mem
  have hWv : V(W) = {c, F.tip 2} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      rcases four (hWC.le.vertexSet_mono hz) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · have e : F.tip 0 ∈ ({c} : Set V) := hUW ▸ ⟨hU'.left_mem, hz⟩
        exact (hn 0 e.symm).elim
      · exact (A.second_tip_not_mem_left (hW.vertexSet_mono hz)).elim
      · exact Or.inr rfl
    · rintro _ (rfl | rfl)
      · exact hW'.left_mem
      · exact hW'.right_mem
  have hjoint : V(W) ∩ V(A.right) = {F.tip 2} := by
    ext z
    simp only [hWv, hAr, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    grind [hn 1, hn 2]
  let J := subgraphUnion F.cycle W A.right
  have hJ : IsGraphPathWithEnds F.cycle J c (F.tip 1) :=
    hWC.subgraphUnion A.right_path.symm hjoint
  have hJv : V(J) = {c, F.tip 2, F.tip 1} := by
    ext z
    change z ∈ V(W) ∪ V(A.right) ↔ _
    simp only [hWv, hAr, mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  fin_cases i
  · have hIj : V(J) ∩ V(A.crossing) = {F.tip 1} := by
      ext z
      simp only [hJv, hAc, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      grind [hn 0, hn 1]
    let B := subgraphUnion F.cycle J A.crossing
    have hB : IsGraphPathWithEnds F.cycle B c (F.tip 0) :=
      hJ.subgraphUnion A.crossing_path.symm hIj
    have hBv : V(B) = V(F.cycle) := by
      ext z
      change z ∈ V(J) ∪ V(A.crossing) ↔ _
      simp only [hJv, hAc, hCset, mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    exact larger_frame_with_all_tips hs hP hB hBv h₄ hu huc hne (hn 0)
  · obtain ⟨v, hv, hvu⟩ := hlong rfl
    have hJ₀ : F.tip 0 ∉ V(J) := by rw [hJv]; simp [h₀₁, h₀₂, (hn 0).symm]
    have hJ₂ : F.tip 2 ∈ V(J) := by rw [hJv]; simp
    exact larger_frame_with_moved_tip hs hP hJ hJ₀ hJ₂ hUC hUv.subset hc' hu hne hv hvu
  · have hI₀ : V(U) ∩ V(A.crossing) = {F.tip 0} := by
      ext z
      simp only [hUv, hAc, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      grind [hn 0, hn 1]
    let H := subgraphUnion F.cycle U A.crossing
    have hH : IsGraphPathWithEnds F.cycle H c (F.tip 1) :=
      hUC.symm.subgraphUnion A.crossing_path hI₀
    have hHv : V(H) = {c, F.tip 0, F.tip 1} := by
      ext z
      change z ∈ V(U) ∪ V(A.crossing) ↔ _
      simp only [hUv, hAc, mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    have hI₂ : V(H) ∩ V(A.right) = {F.tip 1} := by
      ext z
      simp only [hHv, hAr, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      grind [hn 1, hn 2]
    let B := subgraphUnion F.cycle H A.right
    have hB : IsGraphPathWithEnds F.cycle B c (F.tip 2) :=
      hH.subgraphUnion A.right_path hI₂
    have hBv : V(B) = V(F.cycle) := by
      ext z
      change z ∈ V(H) ∪ V(A.right) ↔ _
      simp only [hHv, hAr, hCset, mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    exact larger_frame_with_all_tips hs hP hB hBv h₄ hu huc hne (hn 2)

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame
