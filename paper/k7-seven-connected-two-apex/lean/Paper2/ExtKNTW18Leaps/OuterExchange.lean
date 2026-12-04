module

public import Paper2.ExtKNTW18Leaps.FrameShortening
public import Paper2.ExtKNTW18Leaps.PrefixChain
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}

private theorem Leap.replace_outer (L : Leap S k) {O : Graph V E}
    (hO : IsBump S O (L.left 1) (L.right 1))
    (hd : ∀ i, i ≠ 1 → Disjoint V(O) V(L.path i)) :
    ∃ M : Leap S k, M.feet = L.feet ∧ M.path 1 = O ∧
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧ M.augmentationSources = L.augmentationSources := by
  classical
  let M : Leap S k :=
    { L with
      path := Function.update L.path 1 O
      bump := fun i => by
        rcases eq_or_ne i 1 with rfl | hi
        · simpa only [Function.update_self] using hO
        · simpa only [Function.update_of_ne hi] using L.bump i
      disjoint := fun i j hij => by
        change Disjoint V(Function.update L.path 1 O i) V(Function.update L.path 1 O j)
        rcases eq_or_ne i 1 with rfl | hi
        · simpa only [Function.update_self, Function.update_of_ne hij.symm] using hd j hij.symm
        rcases eq_or_ne j 1 with rfl | hj
        · simpa only [Function.update_self, Function.update_of_ne hi] using (hd i hi).symm
        simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using L.disjoint hij }
  have hp : ∀ i, i ≠ 1 → M.path i = L.path i := fun _ hi => Function.update_of_ne hi _ _
  refine ⟨M, rfl, Function.update_self _ _ _, hp, ?_⟩
  rw [M.augmentationSources_eq, L.augmentationSources_eq]
  congr 1
  exact iUnion_congr fun i => congrArg Graph.vertexSet (hp i.val i.property.2)

namespace Leap.CircuitFrame.RayPair

variable {F : L.CircuitFrame} (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

private theorem retained_frame_at_outer_replacement (hk : 3 ≤ k) (A : F.Arcs)
    (hcan : L.path 0 = A.crossingBump)
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ V(R.leftSection)) (hb : b ∈ V(R.rightSection))
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hQi : ∀ z ∈ V(Q), z ≠ a → z ≠ b → z ∉ Λ.frame)
    {X Y : Graph V E} (hX : IsGraphPathWithEnds (L.path 1) X (L.left 1) a)
    (hY : IsGraphPathWithEnds (L.path 1) Y b (L.right 1))
    (hXL : X ≤ R.leftSection) (hYR : Y ≤ R.rightSection) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame),
      M.feet = L.feet ∧ M.augmentationSources = L.augmentationSources ∧
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧
      M.path 1 = subgraphUnion S.G (subgraphUnion S.G X Q) Y ∧
      F'.cycle = F.cycle ∧ F'.root = F.root ∧ F'.tip = F.tip ∧ F'.spoke = F.spoke := by
  let O := subgraphUnion S.G (subgraphUnion S.G X Q) Y
  have hXF := hX.mono (L.bump 1).1.1.le
  have hYF := hY.mono (L.bump 1).1.1.le
  have hXY := R.sections_disjoint.mono hXL.vertexSet_mono hYR.vertexSet_mono
  have hQa {z : V} (hz : z ∈ V(Q)) (hf : z ∈ Λ.frame) : z = a ∨ z = b := by
    by_contra! hn
    exact hQi z hz hn.1 hn.2 hf
  have frame := R.covers_circuit_frame hΛ
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have he := congrArg (fun i : Fin (k + 1) => i.val) e
    change 1 % (k + 1) = 0 at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hside {z : V} (hz : z ∈ V(L.path 1)) : z ∈ Λ.frame := by
    exact frame (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨1, h₁⟩, hz⟩))))
  have hbX : b ∉ V(X) := fun h => Set.disjoint_left.mp R.sections_disjoint (hXL.vertexSet_mono h) hb
  have haY : a ∉ V(Y) := fun h => Set.disjoint_left.mp R.sections_disjoint ha (hYR.vertexSet_mono h)
  have hXQ : V(X) ∩ V(Q) = {a} := by
    refine subset_antisymm (fun z h => (hQa h.2 (hside (hX.le.vertexSet_mono h.1))).resolve_right
      (fun e => hbX (e ▸ h.1))) (singleton_subset_iff.mpr ⟨hX.right_mem, hQ.left_mem⟩)
  have hIQY : V(subgraphUnion S.G X Q) ∩ V(Y) = {b} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr hQ.right_mem, hY.left_mem⟩)
    rintro z ⟨hz | hz, hy⟩
    · exact (Set.disjoint_left.mp hXY hz hy).elim
    · exact (hQa hz (hside (hY.le.vertexSet_mono hy))).resolve_left (fun e => haY (e ▸ hy))
  have hOP := (hXF.subgraphUnion hQ hXQ).subgraphUnion hYF hIQY
  have ha₁ := R.left_path.le.vertexSet_mono ha
  have hb₁ := R.right_path.le.vertexSet_mono hb
  have hn {U : Graph V E} (hUF : V(U) ⊆ Λ.frame) (hd : Disjoint V(L.path 1) V(U)) :
      Disjoint V(O) V(U) := by
    refine Set.disjoint_left.mpr fun z hz hu => ?_
    rcases hz with (hz | hz) | hz
    · exact Set.disjoint_left.mp hd (hX.le.vertexSet_mono hz) hu
    · rcases hQa hz (hUF hu) with rfl | rfl
      · exact Set.disjoint_left.mp hd ha₁ hu
      · exact Set.disjoint_left.mp hd hb₁ hu
    · exact Set.disjoint_left.mp hd (hY.le.vertexSet_mono hz) hu
  have hcanF : V(L.path 0) ⊆ Λ.frame := by
    rw [hcan, A.crossingBump_vertices]
    rintro z ((h | h) | h)
    · exact frame (Or.inr (mem_iUnion.mpr ⟨0, h⟩))
    · exact frame (Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono h)))
    · exact frame (Or.inr (mem_iUnion.mpr ⟨1, h⟩))
  have hOdis (i : Fin (k + 1)) (hi : i ≠ 1) : Disjoint V(O) V(L.path i) := by
    rcases eq_or_ne i 0 with rfl | hi₀
    · exact hn hcanF (L.disjoint hi.symm)
    · exact hn (fun _ hz => frame (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi₀⟩, hz⟩)))))
        (L.disjoint hi.symm)
  have hOb : IsBump S O (L.left 1) (L.right 1) := by
    refine ⟨⟨hOP, (L.bump 1).1.2⟩, ?_⟩
    rintro z ⟨(hz | hz) | hz, hf⟩
    · exact (L.bump 1).2 ⟨hX.le.vertexSet_mono hz, hf⟩
    · rcases hQa hz (frame (Or.inl (Or.inl (Or.inl hf)))) with rfl | rfl
      · exact (L.bump 1).2 ⟨ha₁, hf⟩
      · exact (L.bump 1).2 ⟨hb₁, hf⟩
    · exact (L.bump 1).2 ⟨hY.le.vertexSet_mono hz, hf⟩
  obtain ⟨M, hfeet, hMO, hMp, hMS⟩ := L.replace_outer hOb hOdis
  have hCF := hn (fun _ hz => frame (Or.inl (Or.inr hz))) (F.cycle_disjoint_outside hk).symm
  have hSF (i : Fin 3) := hn (fun _ hz => frame (Or.inr (mem_iUnion.mpr ⟨i, hz⟩)))
    (F.spoke_disjoint_outside hk i).symm
  have eqOn {U : Graph V E} (ho : Disjoint V(U) V(L.path 1)) (hn : Disjoint V(U) V(O)) :
      V(U) ∩ M.ordinaryFrame = V(U) ∩ L.ordinaryFrame := by
    rw [M.ordinaryFrame_eq_sources_union h₁, L.ordinaryFrame_eq_sources_union h₁, hMS, hMO,
      inter_union_distrib_left, inter_union_distrib_left, ho.inter_eq, hn.inter_eq]
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      spoke := F.spoke
      root := F.root
      tip := F.tip
      circuit := F.circuit
      path := fun i => ⟨(F.path i).1, (eqOn (F.spoke_disjoint_outside hk i) (hSF i).symm).trans
        (F.path i).2.1, (F.path i).2.2⟩
      disjoint := F.disjoint
      root_zero := F.root_zero.trans (congrFun hfeet _).symm
      root_one := F.root_one.trans (congrFun hfeet _).symm
      root_two := by
        rcases F.root_two with h | ⟨i, hi, hik, h⟩
        · exact Or.inl (by simpa only [Leap.middleBoundary, Leap.left, Leap.right, hfeet] using h)
        · exact Or.inr ⟨i, hi, hik, hMp i hi.ne.symm ▸ h⟩
      cycle_contact := fun _ hz => F.cycle_contact ((eqOn (F.cycle_disjoint_outside hk) hCF.symm) ▸ hz) }
  exact ⟨M, F', hfeet, hMS, hMp, hMO, rfl, rfl, rfl, rfl⟩

private theorem split_at_ends {P : Graph V E} {i : Fin 5} {u w : V}
    (cut : Fin (Λ.length i + 1))
    (W : GraphWalk P u w) (hu : u = Λ.vertex i 0) (hw : w = Λ.vertex i (Fin.last (Λ.length i)))
    (hW : W.support = List.ofFn (Λ.vertex i)) (hs : W.IsSimple) :
    ∃ X Y, IsGraphPathWithEnds P X u (Λ.vertex i cut) ∧
      IsGraphPathWithEnds P Y (Λ.vertex i cut) w ∧
      V(X) = {v | ∃ p ≤ cut, Λ.vertex i p = v} ∧ V(Y) = {v | ∃ p, cut ≤ p ∧ Λ.vertex i p = v} := by
  subst u w
  exact OrderedLinkage.split_spoke_at W hW hs cut

theorem walks_after_prefixes {M : Leap S k} {F' : M.CircuitFrame} (R' : F'.RayPair)
    (hk : 3 ≤ k) (hroots : R'.roots = R.roots) (hsub : ∀ i, R'.paths i ≤ R.paths i)
    (cut : ∀ i, Fin (Λ.length i + 1))
    (htips : ∀ i, R'.tips i = Λ.vertex i (cut i))
    (hB : ∀ i (p : Fin (Λ.length i + 1)), p ≤ cut i → (Λ.vertex i p ∈ R'.targets ↔ p = cut i))
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (W : ∀ i, GraphWalk (R.paths i) (R.roots i) (R.tips i))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i)) (hs : ∀ i, (W i).IsSimple) :
    ∀ i, ∃ U : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
      U.IsSimple ∧ U.support = List.ofFn ((Λ.truncateSpokes cut hB).vertex i) := by
  intro i
  have hr : R'.roots i = R.roots i := congrFun hroots i
  have hP := (R.fromTo hk i).1
  have hx : IsGraphPathWithEnds (R.paths i) (R'.paths i) (R.roots i) (R'.tips i) := by
    rw [← hr]
    obtain ⟨_, U, hs, hv, he⟩ := (R'.fromTo hk i).1
    exact ⟨hsub i, U, hs, hv, he⟩
  obtain ⟨U, hsU, hU⟩ := OrderedLinkage.walk_on_prefix_at_ends (cut i) (hends i).1.symm (hends i).2.symm
    (htips i) (W i) (hW i) (hs i) hP hx
  rw [hr]
  exact ⟨U, hsU, hU.trans (Λ.truncateSpokes_order cut hB i).symm⟩

/-- Replace the outside bump's middle section by a bridge between the
side spokes. Extend both rays along the released suffixes. The new
ordered linkage consists of retained prefixes, and both released
suffixes lie in its target set. -/
theorem reroute_between_outer_sections (hk : 3 ≤ k) (A : F.Arcs) (hcan : L.path 0 = A.crossingBump)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (W : ∀ i, GraphWalk (R.paths i) (R.roots i) (R.tips i))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i)) (hs : ∀ i, (W i).IsSimple)
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    (p : Fin (Λ.length 3 + 1)) (q : Fin (Λ.length 4 + 1))
    {Q : Graph V E} (hQ : IsGraphPathWithEnds S.G Q (Λ.vertex 3 p) (Λ.vertex 4 q))
    (hQi : ∀ z ∈ V(Q), z ≠ Λ.vertex 3 p → z ≠ Λ.vertex 4 q → z ∉ Λ.frame) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (cut : ∀ i, Fin (Λ.length i + 1)),
      M.feet = L.feet ∧ M.augmentationSources = L.augmentationSources ∧
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧ F'.cycle = F.cycle ∧
      cut 3 = p ∧ cut 4 = q ∧
      R'.roots = R.roots ∧ (∀ i, R'.paths i ≤ R.paths i) ∧
      (∀ i, V(R'.paths i) = {v | ∃ j ≤ cut i, Λ.vertex i j = v}) ∧
      (∀ i, R'.tips i = Λ.vertex i (cut i)) ∧
      (∀ i (j : Fin (Λ.length i + 1)), cut i < j → Λ.vertex i j ∈ R'.targets) ∧
      R'.targets ⊆ Λ.frame ∪ V(Q) := by
  classical
  let a := Λ.vertex 3 p
  let b := Λ.vertex 4 q
  obtain ⟨X, U, hX, hU, hXV, hUV⟩ := R.split_at_ends p (W 3)
    (hends 3).1.symm (hends 3).2.symm (hW 3) (hs 3)
  obtain ⟨Y, T, hY, hT, hYV, hTV⟩ := R.split_at_ends q (W 4)
    (hends 4).1.symm (hends 4).2.symm (hW 4) (hs 4)
  have hX : IsGraphPathWithEnds R.leftSection X (L.left 1) a := hX
  have hY : IsGraphPathWithEnds R.rightSection Y (L.right 1) b := hY
  have hU : IsGraphPathWithEnds R.leftSection U a R.leftEnd := hU
  have hT : IsGraphPathWithEnds R.rightSection T b R.rightEnd := hT
  have ha := hX.le.vertexSet_mono hX.right_mem
  have hb := hY.le.vertexSet_mono hY.right_mem
  have hx := R.left_ray.outside
  have hy := R.right_ray.outside
  have hQcontact {z : V} (hz : z ∈ V(Q)) (hf : z ∈ Λ.frame) : z = a ∨ z = b := by
    by_contra! h
    exact hQi z hz h.1 h.2 hf
  have hOrd := R.covers_circuit_frame hΛ
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have hv := congrArg (fun i : Fin (k + 1) => i.val) e
    change 1 % (k + 1) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hPOrd : V(L.path 1) ⊆ L.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1, h₁⟩, h⟩)
  obtain ⟨M, F', hfeet, hMS, hMp, hMO, hMC, hr, ht, hsp⟩ :=
    R.retained_frame_at_outer_replacement hk A hcan hQ ha hb hΛ hQi
      (hX.mono R.left_path.le) (hY.symm.mono R.right_path.le) hX.le hY.le
  let O := subgraphUnion S.G (subgraphUnion S.G X Q) Y
  have hNew : M.ordinaryFrame = L.augmentationSources ∪ V(O) := by
    rw [M.ordinaryFrame_eq_sources_union h₁, hMS, hMO]
  have hSame {i : Fin 5} {j : Fin (Λ.length i + 1)} {r : Fin (Λ.length i + 1)}
      (e : Λ.vertex i j = Λ.vertex i r) : j = r :=
    eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨i, j⟩) (a₂ := ⟨i, r⟩) e)).2
  have hcut {i : Fin 5} {p : Fin (Λ.length i + 1)} {X T : Graph V E}
      (hx : V(X) = {v | ∃ j ≤ p, Λ.vertex i j = v})
      (ht : V(T) = {v | ∃ j, p ≤ j ∧ Λ.vertex i j = v}) :
      V(X) ∩ V(T) ⊆ {Λ.vertex i p} := by
    rintro z ⟨hz, hm⟩
    obtain ⟨j, hj, rfl⟩ := hx ▸ hz
    obtain ⟨l, hl, he⟩ := ht ▸ hm
    exact congrArg (Λ.vertex i) (le_antisymm hj ((hSame he) ▸ hl))
  have hUold := hU.le.trans R.left_path.le
  have hTold := hT.le.trans R.right_path.le
  have hUO : V(U) ∩ V(O) ⊆ {a} := by
    rintro z ⟨hz, (ho | ho) | ho⟩
    · exact hcut hXV hUV ⟨ho, hz⟩
    · exact (hQcontact ho (hOrd (Or.inl (Or.inl (hPOrd (hUold.vertexSet_mono hz)))))).resolve_right
        (fun e => Set.disjoint_left.mp R.sections_disjoint (hU.le.vertexSet_mono hz) (e.symm ▸ hb))
    · exact (Set.disjoint_left.mp R.sections_disjoint (hU.le.vertexSet_mono hz)
        (hY.le.vertexSet_mono ho)).elim
  have hTO : V(T) ∩ V(O) ⊆ {b} := by
    rintro z ⟨hz, (ho | ho) | ho⟩
    · exact (Set.disjoint_left.mp R.sections_disjoint (hX.le.vertexSet_mono ho)
        (hT.le.vertexSet_mono hz)).elim
    · exact (hQcontact ho (hOrd (Or.inl (Or.inl (hPOrd (hTold.vertexSet_mono hz)))))).resolve_left
        (fun e => Set.disjoint_left.mp R.sections_disjoint (e.symm ▸ ha) (hT.le.vertexSet_mono hz))
    · exact hcut hYV hTV ⟨ho, hz⟩
  have feet_on_O : ({L.left 1, L.right 1} : Set V) ⊆ V(O) := by
    rintro z (rfl | rfl)
    · exact Or.inl (Or.inl hX.left_mem)
    · exact Or.inr hY.left_mem
  have hOF {v : V} (hv : v ∈ V(L.path 1)) (hS : v ∈ L.augmentationSources) : v ∈ V(O) :=
    hS.elim (fun h => (h.2 hv).elim) (fun h => feet_on_O h)
  have extend {D Z : Graph V E} {d x r : V}
      (hD : F.Ray D d x) (hZ : IsGraphPathWithEnds (L.path 1) Z r x)
      (hZO : V(Z) ∩ V(O) ⊆ {r}) (hrO : r ∈ V(O)) (hDr : V(D) ⊆ R.targets) :
      F'.Ray (subgraphUnion S.G D Z) d r := by
    have hDZ : V(D) ∩ V(Z) = {x} :=
      subset_antisymm (fun _ hz => hD.path.eq_right_of_mem_Y hz.1 (hPOrd (hZ.le.vertexSet_mono hz.2)))
        (singleton_subset_iff.mpr ⟨hD.path.1.right_mem, hZ.right_mem⟩)
    have hDpath := hD.path.1.subgraphUnion (hZ.symm.mono (L.bump 1).1.1.le) hDZ
    have hZC := (F.cycle_disjoint_outside hk).symm.mono_left hZ.le.vertexSet_mono
    have new_end {z : V} (hz : z ∈ V(Z)) (hf : z ∈ M.ordinaryFrame) : z = r := by
      rw [hNew] at hf
      exact hZO ⟨hz, hf.elim (hOF (hZ.le.vertexSet_mono hz)) id⟩
    refine ⟨⟨hDpath, ?_, ?_⟩, ?_, hMO.symm ▸ hrO⟩
    · rw [hMC, vertexSet_subgraphUnion, union_inter_distrib_right, hZC.inter_eq, union_empty]
      exact hD.path.2.1
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hDpath.right_mem, hNew.symm ▸ Or.inr hrO⟩)
      rintro z ⟨hz | hz, ho⟩
      · have hXcase (he : z = x) : z = r := new_end (he.symm ▸ hZ.right_mem) ho
        rcases (hNew ▸ ho : z ∈ L.augmentationSources ∪ V(O)) with h | (h | h) | h
        · exact hXcase (hD.path.eq_right_of_mem_Y hz ((L.ordinaryFrame_eq_sources_union h₁).symm ▸ Or.inl h))
        · exact hXcase (hD.path.eq_right_of_mem_Y hz (hPOrd (hX.le.trans R.left_path.le |>.vertexSet_mono h)))
        · rcases hQcontact h (Or.inl (Or.inr (hDr hz))) with e | e
          · exact hXcase (hD.path.eq_right_of_mem_Y hz (e.symm ▸ hPOrd (R.left_path.le.vertexSet_mono ha)))
          · exact hXcase (hD.path.eq_right_of_mem_Y hz (e.symm ▸ hPOrd (R.right_path.le.vertexSet_mono hb)))
        · exact hXcase (hD.path.eq_right_of_mem_Y hz (hPOrd (hY.le.trans R.right_path.le |>.vertexSet_mono h)))
      · exact new_end hz ho
    · intro i
      rw [congrFun hsp i, vertexSet_subgraphUnion]
      exact (hD.disjoint i).union_left ((F.spoke_disjoint_outside hk i).symm.mono_left hZ.le.vertexSet_mono)
  let Ql := subgraphUnion S.G R.leftRay U
  let Qr := subgraphUnion S.G R.rightRay T
  have hQl : F'.Ray Ql R.leftContact a :=
    extend R.left_ray (hU.mono R.left_path.le) hUO (Or.inl (Or.inl hX.right_mem))
      (fun _ h => Or.inl (Or.inl (Or.inr h)))
  have hQr : F'.Ray Qr R.rightContact b :=
    extend R.right_ray (hT.mono R.right_path.le) hTO (Or.inr hY.right_mem)
      (fun _ h => Or.inl (Or.inr h))
  have he : a ≠ b := fun e => Set.disjoint_left.mp R.sections_disjoint ha (e.symm ▸ hb)
  have hXn : IsGraphPathWithEnds (M.path 1) X (M.left 1) a := by
    rw [hMO, show M.left 1 = L.left 1 from congrFun hfeet _]
    obtain ⟨_, W, hs, hv, he⟩ := hX
    have hx := hX.le.trans (R.left_path.le.trans (L.bump 1).1.1.le)
    exact ⟨(le_subgraphUnion_left hx hQ.le).trans
      (le_subgraphUnion_left (subgraphUnion_le hx hQ.le) (hY.le.trans (R.right_path.le.trans (L.bump 1).1.1.le))),
      W, hs, hv, he⟩
  have hYn : IsGraphPathWithEnds (M.path 1) Y (M.right 1) b := by
    rw [hMO, show M.right 1 = L.right 1 from congrFun hfeet _]
    obtain ⟨hy, W, hs, hv, he⟩ := hY
    exact ⟨le_subgraphUnion_right
      (subgraphUnion_le (hX.le.trans (R.left_path.le.trans (L.bump 1).1.1.le)) hQ.le)
      (hy.trans (R.right_path.le.trans (L.bump 1).1.1.le)), W, hs, hv, he⟩
  have hQn : IsGraphPathWithEnds (M.path 1) Q a b := by
    rw [hMO]
    have hx := hX.le.trans (R.left_path.le.trans (L.bump 1).1.1.le)
    have hy := hY.le.trans (R.right_path.le.trans (L.bump 1).1.1.le)
    obtain ⟨hle, W, hs, hv, he⟩ := hQ
    exact ⟨(le_subgraphUnion_right hx hle).trans (le_subgraphUnion_left (subgraphUnion_le hx hle) hy),
      W, hs, hv, he⟩
  let R' : F'.RayPair :=
    { leftRay := Ql, rightRay := Qr, leftContact := R.leftContact, rightContact := R.rightContact
      leftEnd := a, rightEnd := b, left_ray := hQl, right_ray := hQr, distinct_ends := he
      leftSection := X, rightSection := Y, middleSection := Q
      left_path := hXn, right_path := hYn, middle_path := hQn
      sections_disjoint := R.sections_disjoint.mono hX.le.vertexSet_mono hY.le.vertexSet_mono
      left_inter := fun _ hz =>
        (hQcontact hz.1 (hOrd (Or.inl (Or.inl (hPOrd (R.left_path.le.vertexSet_mono
          (hX.le.vertexSet_mono hz.2))))))).resolve_right
          (fun e => Set.disjoint_left.mp R.sections_disjoint (hX.le.vertexSet_mono hz.2) (e.symm ▸ hb))
      right_inter := fun _ hz =>
        (hQcontact hz.1 (hOrd (Or.inl (Or.inl (hPOrd (R.right_path.le.vertexSet_mono
          (hY.le.vertexSet_mono hz.2))))))).resolve_left
          (fun e => Set.disjoint_left.mp R.sections_disjoint (e.symm ▸ ha) (hY.le.vertexSet_mono hz.2)) }
  let cut : ∀ i, Fin (Λ.length i + 1) := fun i =>
    if e : i = 3 then e.symm ▸ p else if e : i = 4 then e.symm ▸ q else Fin.last (Λ.length i)
  refine ⟨M, F', R', cut, hfeet, hMS, hMp, hMC, by simp [cut], by simp [cut], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · exact congrFun hr 0
    · exact congrFun hr 1
    · exact congrFun hr 2
    · exact congrFun hfeet (leapLeft 1)
    · exact congrFun hfeet (leapRight 1)
  · intro i
    fin_cases i
    · change F'.spoke 0 ≤ F.spoke 0
      rw [hsp]
    · change F'.spoke 1 ≤ F.spoke 1
      rw [hsp]
    · change F'.spoke 2 ≤ F.spoke 2
      rw [hsp]
    · exact hX.le
    · exact hY.le
  · have hfull (i : Fin 5) :
        V(R.paths i) = {v | ∃ j ≤ Fin.last (Λ.length i), Λ.vertex i j = v} := by
      rw [← hΛ]
      ext z
      exact ⟨fun ⟨j, h⟩ => ⟨j, Fin.le_last j, h⟩, fun ⟨j, _, h⟩ => ⟨j, h⟩⟩
    intro i
    fin_cases i
    · change V(F'.spoke 0) = _
      rw [hsp]
      exact hfull 0
    · change V(F'.spoke 1) = _
      rw [hsp]
      exact hfull 1
    · change V(F'.spoke 2) = _
      rw [hsp]
      exact hfull 2
    · simpa [cut, R', paths] using hXV
    · simpa [cut, R', paths] using hYV
  · intro i
    fin_cases i
    · change F'.tip 0 = _
      rw [ht]
      exact (hends 0).2.symm
    · change F'.tip 1 = _
      rw [ht]
      exact (hends 1).2.symm
    · change F'.tip 2 = _
      rw [ht]
      exact (hends 2).2.symm
    · rfl
    · rfl
  · intro i j hj
    fin_cases i
    all_goals first
      | exact ((not_lt_of_ge (Fin.le_last j)) hj).elim
      | exact Or.inl (Or.inl (Or.inr (Or.inr (hUV.symm ▸ ⟨j, hj.le, rfl⟩))))
      | exact Or.inl (Or.inr (Or.inr (hTV.symm ▸ ⟨j, hj.le, rfl⟩)))
  · intro z hz
    change z ∈ V(F'.cycle) ∪ (V(R.leftRay) ∪ V(U)) ∪ (V(R.rightRay) ∪ V(T)) ∪ V(Q) at hz
    rcases hz with (((hz | (hz | hz)) | (hz | hz)) | hz)
    · exact Or.inl (hOrd (Or.inl (Or.inr (hMC ▸ hz))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hz)))))
    · exact Or.inl (hOrd (Or.inl (Or.inl (hPOrd (hUold.vertexSet_mono hz)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hz))))
    · exact Or.inl (hOrd (Or.inl (Or.inl (hPOrd (hTold.vertexSet_mono hz)))))
    · exact Or.inr hz

/-- A bridge from one outer section to the other yields an augmentation
using only a prefix before that bridge. The unused source is retained,
and the source set and nonouter bumps are unchanged. -/
theorem shorter_chain_of_outer_bridge (hk : 3 ≤ k) (A : F.Arcs) (hcan : L.path 0 = A.crossingBump)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (W : ∀ i, GraphWalk (R.paths i) (R.roots i) (R.tips i))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i)) (hs : ∀ i, (W i).IsSimple)
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    (p : Fin (Λ.length 3 + 1)) (q : Fin (Λ.length 4 + 1))
    {x y : V} (hx : ∀ i j, Λ.vertex i j ≠ x)
    {pre post : List (V × V)} {u t : V × V}
    (hl : Λ.BridgeChain x y (pre ++ u :: t :: post))
    (hskip : ∀ l₁ l₂ l₃ c d, pre ++ u :: t :: post = l₁ ++ (c :: l₂) ++ (d :: l₃) →
      ¬ Λ.Bridge c.1 d.2)
    (ht : t = (Λ.vertex 3 p, Λ.vertex 4 q) ∨ t = (Λ.vertex 4 q, Λ.vertex 3 p)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (T : OrderedLinkage S.G L.augmentationSources R'.targets 5) (z : V) (m : List (V × V)),
      M.feet = L.feet ∧ M.augmentationSources = L.augmentationSources ∧
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧ F'.cycle = F.cycle ∧ F'.root 2 = F.root 2 ∧
      (∀ i, range (T.vertex i) = V(R'.paths i)) ∧
      (∀ i, ∃ W : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        W.IsSimple ∧ W.support = List.ofFn (T.vertex i)) ∧
      Function.Injective (fun p : (i : Fin 5) × Fin (T.length i + 1) => T.vertex p.1 p.2) ∧
      z ∈ R'.targets ∧ (∀ i j, T.vertex i j ≠ x) ∧ (∀ i j, T.vertex i j ≠ z) ∧
      T.BridgeChain x z m ∧ m.length < (pre ++ u :: t :: post).length ∧ m <+: pre ++ [u] := by
  obtain ⟨Q, hQ, hQi⟩ := hl.paths t (by simp)
  have hQ' : IsGraphPathWithEnds S.G Q (Λ.vertex 3 p) (Λ.vertex 4 q) := by
    rcases ht with rfl | rfl
    · exact hQ
    · exact hQ.symm
  have hQi' : ∀ v ∈ V(Q), v ≠ Λ.vertex 3 p → v ≠ Λ.vertex 4 q → v ∉ Λ.frame := by
    rcases ht with rfl | rfl
    · exact hQi
    · exact fun _ hv h₁ h₂ => hQi _ hv h₂ h₁
  obtain ⟨M, F', R', cut, hf, hS, hM, hC, hp, hq, hroots, hsub, hpaths, htips, htail, htargets⟩ :=
    R.reroute_between_outer_sections hk A hcan hΛ hends W hW hs hinj p q hQ' hQi'
  have mem_graph {i : Fin 5} {r s : Fin (Λ.length i + 1)}
      (h : Λ.vertex i r = Λ.vertex i s) : r = s :=
    eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨i, r⟩) (a₂ := ⟨i, s⟩) h)).2
  have hcB (i : Fin 5) (r : Fin (Λ.length i + 1)) (hr : r ≤ cut i) :
      Λ.vertex i r ∈ R'.targets ↔ r = cut i := by
    have hrp : Λ.vertex i r ∈ V(R'.paths i) := (hpaths i).symm ▸ ⟨r, hr, rfl⟩
    refine ⟨fun h => mem_graph ((R'.fromTo hk i).eq_right_of_mem_Y hrp h |>.trans (htips i)), fun h => ?_⟩
    exact h.symm ▸ ((htips i) ▸ (R'.fromTo hk i).right_mem_Y)
  let T := Λ.truncateSpokes cut hcB
  have htu : ∃ i, t.1 = Λ.vertex i (cut i) := by
    rcases ht with rfl | rfl
    · exact ⟨3, hp.symm ▸ rfl⟩
    · exact ⟨4, hq.symm ▸ rfl⟩
  obtain ⟨z, m, hz, hfree, hm, hlen, hprefix⟩ :=
    OrderedLinkage.shorter_chain_after_truncating cut hcB htail hinj hQ hQi htargets hl hskip htu
  refine ⟨M, F', R', T, z, m, hf, hS, hM, hC, congrFun hroots 2, ?_,
    R.walks_after_prefixes R' hk hroots hsub cut htips hcB hends W hW hs,
    Λ.truncateSpokes_injective cut hcB hinj, hz, ?_, hfree, hm, hlen, hprefix⟩
  · intro i
    exact (Λ.truncateSpokes_range cut hcB i).trans (hpaths i).symm
  · exact fun i j => hx i _

end Leap.CircuitFrame.RayPair

end Paper2.ExtKNTW18Leaps
