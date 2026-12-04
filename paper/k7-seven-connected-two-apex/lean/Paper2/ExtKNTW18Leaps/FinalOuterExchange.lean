module

public import Paper2.ExtKNTW18Leaps.OuterExchange
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

open Set Graph GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}
variable {F : L.CircuitFrame} (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

/-- Extend a bridge arriving at an unused circuit or ray vertex back
to the circuit, keeping its only ordinary-frame contact at its start. -/
theorem circuit_path_of_last_bridge (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (haF : a ∈ L.ordinaryFrame) (haC : a ∉ V(F.cycle)) (haS : ∀ i, a ∉ V(F.spoke i))
    (hb : b ∈ V(F.cycle) ∪ V(R.leftRay) ∪ V(R.rightRay))
    (hfree : ∀ i j, Λ.vertex i j ≠ b)
    (hQi : ∀ z ∈ V(Q), z ≠ a → z ≠ b → z ∉ Λ.frame) :
    ∃ P c, IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame c a ∧
      (∀ i, Disjoint V(P) V(F.spoke i)) ∧ V(P) ⊆ Λ.frame ∪ V(Q) := by
  have frame := R.covers_circuit_frame hΛ
  have unused {i : Fin 5} (h : b ∈ V(R.paths i)) : False := by
    obtain ⟨j, h⟩ := (hΛ i).symm ▸ h
    exact hfree i j h
  have hbS (i : Fin 3) : b ∉ V(F.spoke i) := by
    fin_cases i
    · exact fun h => unused (i := 0) h
    · exact fun h => unused (i := 1) h
    · exact fun h => unused (i := 2) h
  have hnL : b ≠ R.leftEnd := fun e => unused (i := 3) (e.symm ▸ R.left_path.right_mem)
  have hnR : b ≠ R.rightEnd := fun e => unused (i := 4) (e.symm ▸ R.right_path.right_mem)
  have hbF : b ∉ L.ordinaryFrame := by
    intro hf
    rcases hb with (h | h) | h
    · obtain ⟨i, rfl⟩ := F.cycle_contact ⟨h, hf⟩
      exact hbS i (F.path i).1.right_mem
    · exact hnL (R.left_ray.path.eq_right_of_mem_Y h hf)
    · exact hnR (R.right_ray.path.eq_right_of_mem_Y h hf)
  have meet {z : V} (hz : z ∈ V(Q)) (hf : z ∈ L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)) :
      z = a ∨ z = b := by
    by_contra! hn
    exact hQi z hz hn.1 hn.2 (frame hf)
  have hQF : V(Q) ∩ L.ordinaryFrame ⊆ {a} := by
    rintro z ⟨hz, hf⟩
    exact (meet hz (Or.inl (Or.inl hf))).resolve_right (fun e => hbF (e ▸ hf))
  have hQC : V(Q) ∩ V(F.cycle) ⊆ {b} := by
    rintro z ⟨hz, hf⟩
    exact (meet hz (Or.inl (Or.inr hf))).resolve_left (fun e => haC (e ▸ hf))
  have hQS (i : Fin 3) : Disjoint V(Q) V(F.spoke i) := by
    refine Set.disjoint_left.mpr fun z hz hf => ?_
    rcases meet hz (Or.inr (mem_iUnion.mpr ⟨i, hf⟩)) with rfl | rfl
    · exact haS i hf
    · exact hbS i hf
  by_cases hbC : b ∈ V(F.cycle)
  · exact ⟨Q, b, ⟨hQ.symm, subset_antisymm hQC (singleton_subset_iff.mpr ⟨hQ.right_mem, hbC⟩),
      subset_antisymm hQF (singleton_subset_iff.mpr ⟨hQ.left_mem, haF⟩)⟩, hQS, subset_union_right⟩
  have extend {D : Graph V E} {c d : V} (hD : F.Ray D c d) (hbD : b ∈ V(D)) (hd : b ≠ d)
      (hDt : V(D) ⊆ R.targets) :
      ∃ P c, IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame c a ∧
        (∀ i, Disjoint V(P) V(F.spoke i)) ∧ V(P) ⊆ Λ.frame ∪ V(Q) := by
    obtain ⟨I, J, hID, _, hI, hJ, _, hIJ, _⟩ := hD.path.1.exists_split_at hbD
    obtain ⟨P, hP, hPs⟩ := Society.exists_path_subset_union_of_paths (hI.mono hD.path.1.le) hQ.symm
    refine ⟨P, c, ⟨hP, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hP.left_mem, hD.path.left_mem_X⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hP.right_mem, haF⟩)⟩, ?_, ?_⟩
    · rintro z ⟨hz, hc⟩
      rcases hPs hz with hz | hz
      · exact hD.path.eq_left_of_mem_X (hID.vertexSet_mono hz) hc
      · exact (hbC ((hQC ⟨hz, hc⟩ : z = b) ▸ hc)).elim
    · rintro z ⟨hz, hf⟩
      rcases hPs hz with hz | hz
      · have e := hD.path.eq_right_of_mem_Y (hID.vertexSet_mono hz) hf
        have eb : z ∈ ({b} : Set V) := hIJ ▸ ⟨hz, e.symm ▸ hJ.right_mem⟩
        exact (hd (eb.symm.trans e)).elim
      · exact hQF ⟨hz, hf⟩
    · exact fun i =>
        ((hD.disjoint i).mono_left hID.vertexSet_mono |>.union_left (hQS i)).mono_left hPs
    · exact hPs.trans (union_subset (fun _ h => Or.inl (Or.inl (Or.inr (hDt (hID.vertexSet_mono h)))))
        subset_union_right)
  rcases hb with (h | h) | h
  · exact (hbC h).elim
  · exact extend R.left_ray h hnL (fun _ h => Or.inl (Or.inl (Or.inr h)))
  · exact extend R.right_ray h hnR (fun _ h => Or.inl (Or.inr h))

private theorem ray_of_last_bridge (hk : 3 ≤ k) (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ V(L.path 1)) (hb : b ∈ V(F.cycle) ∪ V(R.leftRay) ∪ V(R.rightRay))
    (hfree : ∀ i j, Λ.vertex i j ≠ b)
    (hQi : ∀ z ∈ V(Q), z ≠ a → z ≠ b → z ∉ Λ.frame) :
    ∃ P c, F.Ray P c a ∧ V(P) ⊆ Λ.frame ∪ V(Q) := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    change 1 % (k + 1) = 0 at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  have haF : a ∈ L.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨1, h₁⟩, ha⟩)
  obtain ⟨P, c, hP, hd, hV⟩ := R.circuit_path_of_last_bridge hΛ hQ haF
    (disjoint_left.mp (F.cycle_disjoint_outside hk).symm ha)
    (fun i => disjoint_left.mp (F.spoke_disjoint_outside hk i).symm ha) hb hfree hQi
  exact ⟨P, c, ⟨hP, hd, ha⟩, hV⟩

private theorem slide_ray_section {U D M : Graph V E} {s a b : V} {i : Fin 5}
    (hU : IsGraphPathWithEnds (L.path 1) U s a)
    (hM : IsGraphPathWithEnds (L.path 1) M a b)
    (hUD : Disjoint V(U) V(D)) (hMU : V(M) ∩ V(U) ⊆ {a}) (hMD : V(M) ∩ V(D) ⊆ {b})
    (W : GraphWalk U s a) (hWs : W.IsSimple) (hW : W.support = List.ofFn (Λ.vertex i))
    (hends : s = Λ.vertex i 0 ∧ a = Λ.vertex i (Fin.last (Λ.length i)))
    (hinj : Function.Injective (Λ.vertex i)) (p : Fin (Λ.length i + 1)) :
    ∃ X M', IsGraphPathWithEnds (L.path 1) X s (Λ.vertex i p) ∧
      IsGraphPathWithEnds (L.path 1) M' (Λ.vertex i p) b ∧ Disjoint V(X) V(D) ∧
      V(M') ∩ V(X) ⊆ {Λ.vertex i p} ∧ V(M') ∩ V(D) ⊆ {b} ∧
      V(X) = {v | ∃ j ≤ p, Λ.vertex i j = v} ∧
      V(M') ⊆ V(U) ∪ V(M) ∧ (∀ j, p < j → Λ.vertex i j ∈ V(M')) ∧ X ≤ U := by
  obtain ⟨hs, ha⟩ := hends
  subst s a
  obtain ⟨X, T, hX, hT, hXV, hTV⟩ := OrderedLinkage.split_spoke_at W hW hWs p
  let M' := subgraphUnion (L.path 1) T M
  have hTM : V(T) ∩ V(M) = {Λ.vertex i (Fin.last (Λ.length i))} :=
    subset_antisymm (fun _ hz => hMU ⟨hz.2, hT.le.vertexSet_mono hz.1⟩)
      (singleton_subset_iff.mpr ⟨hT.right_mem, hM.left_mem⟩)
  have hM' := (hT.mono hU.le).subgraphUnion hM hTM
  have meet {z : V} (hz : z ∈ V(X)) (ht : z ∈ V(T)) : z = Λ.vertex i p := by
    obtain ⟨j, hj, rfl⟩ := hXV ▸ hz
    obtain ⟨l, hl, he⟩ := hTV ▸ ht
    exact congrArg (Λ.vertex i) (le_antisymm hj (hinj he ▸ hl))
  refine ⟨X, M', hX.mono hU.le, hM', hUD.mono_left hX.le.vertexSet_mono, ?_, ?_, hXV,
    union_subset_union hT.le.vertexSet_mono Subset.rfl, ?_, hX.le⟩
  · rintro z ⟨hz | hz, hx⟩
    · exact meet hx hz
    · exact meet hx (hMU ⟨hz, hX.le.vertexSet_mono hx⟩ |>.symm ▸ hT.right_mem)
  · rintro z ⟨hz | hz, hd⟩
    · exact (Set.disjoint_left.mp hUD (hT.le.vertexSet_mono hz) hd).elim
    · exact hMD ⟨hz, hd⟩
  · exact fun j hj => Or.inl (hTV.symm ▸ ⟨j, hj.le, rfl⟩)

/-- An earlier ray end on a side section releases that section's
suffix into the middle. The opposite ray and section are retained. -/
theorem move_outer_ray_end (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (W : ∀ i, GraphWalk (R.paths i) (R.roots i) (R.tips i))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i)) (hs : ∀ i, (W i).IsSimple)
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    {i : Fin 5} (hi : i = 3 ∨ i = 4) (p : Fin (Λ.length i + 1))
    {P : Graph V E} {c : V} {X : Set V} (hP : F.Ray P c (Λ.vertex i p)) (hPV : V(P) ⊆ Λ.frame ∪ X) :
    ∃ (R' : F.RayPair) (cut : ∀ j, Fin (Λ.length j + 1)),
      cut i = p ∧ (∀ j, R'.paths j ≤ R.paths j) ∧
      (∀ j, V(R'.paths j) = {v | ∃ a ≤ cut j, Λ.vertex j a = v}) ∧
      (∀ j, R'.tips j = Λ.vertex j (cut j)) ∧
      (∀ j (a : Fin (Λ.length j + 1)), cut j < a → Λ.vertex j a ∈ R'.targets) ∧
      R'.targets ⊆ Λ.frame ∪ X := by
  let cut : ∀ j, Fin (Λ.length j + 1) := fun j => if e : j = i then e.symm ▸ p else Fin.last (Λ.length j)
  have hcut : cut i = p := by simp [cut]
  have hcut' (j : Fin 5) (hj : j ≠ i) : cut j = Fin.last (Λ.length j) := by simp [cut, hj]
  have hinj' : Function.Injective (Λ.vertex i) := fun _ _ e =>
    eq_of_heq (Sigma.mk.inj_iff.mp (hinj e)).2
  have old {z : V} (h : z ∈ R.targets) : z ∈ Λ.frame := Or.inl (Or.inr h)
  have oldpath {j : Fin 5} {z : V} (h : z ∈ V(R.paths j)) : z ∈ Λ.frame :=
    Or.inr (mem_iUnion.mpr ⟨j, (hΛ j).symm ▸ h⟩)
  have finish (R' : F.RayPair)
      (hSide : R'.paths i ≤ R.paths i)
      (hSideV : V(R'.paths i) = {v | ∃ a ≤ p, Λ.vertex i a = v})
      (hTip : R'.tips i = Λ.vertex i p)
      (hR : ∀ j, j ≠ i → R'.paths j = R.paths j)
      (hT : ∀ j, j ≠ i → R'.tips j = R.tips j)
      (hLost : ∀ a, p < a → Λ.vertex i a ∈ R'.targets)
      (hB : R'.targets ⊆ Λ.frame ∪ X) :
      ∃ (R' : F.RayPair) (cut : ∀ j, Fin (Λ.length j + 1)),
        cut i = p ∧ (∀ j, R'.paths j ≤ R.paths j) ∧
        (∀ j, V(R'.paths j) = {v | ∃ a ≤ cut j, Λ.vertex j a = v}) ∧
        (∀ j, R'.tips j = Λ.vertex j (cut j)) ∧
        (∀ j (a : Fin (Λ.length j + 1)), cut j < a → Λ.vertex j a ∈ R'.targets) ∧
        R'.targets ⊆ Λ.frame ∪ X := by
    refine ⟨R', cut, hcut, ?_, ?_, ?_, ?_, hB⟩
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · exact hSide
      · rw [hR j hj]
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · rwa [hcut]
      · rw [hR j hj, ← hΛ, hcut' _ hj]
        ext z
        exact ⟨fun ⟨a, h⟩ => ⟨a, Fin.le_last a, h⟩, fun ⟨a, _, h⟩ => ⟨a, h⟩⟩
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · rwa [hcut]
      · rw [hT j hj, hcut' _ hj, (hends j).2]
    · intro j a ha
      rcases eq_or_ne j i with rfl | hj
      · exact hLost a (hcut ▸ ha)
      · exact ((not_lt_of_ge (Fin.le_last a)) (hcut' _ hj ▸ ha)).elim
  rcases hi with rfl | rfl
  · obtain ⟨U, N, hU, hN, hd, hNU, hNR, hUV, hNV, hExtra, hle⟩ :=
      R.slide_ray_section R.left_path R.middle_path R.sections_disjoint R.left_inter R.right_inter (W 3)
        (hs 3) (hW 3) ⟨(hends 3).1.symm, (hends 3).2.symm⟩ hinj' p
    let R' : F.RayPair :=
      { R with
        leftRay := P
        leftContact := c
        leftEnd := Λ.vertex 3 p
        left_ray := hP
        distinct_ends := fun e => Set.disjoint_left.mp R.sections_disjoint (hle.vertexSet_mono hU.right_mem)
          (e.symm ▸ R.right_path.right_mem)
        leftSection := U
        middleSection := N
        left_path := hU
        middle_path := hN
        sections_disjoint := hd
        left_inter := hNU
        right_inter := hNR }
    refine finish R' hle hUV rfl ?_ ?_ (fun a h => Or.inr (hExtra a h)) ?_
    · intro j hj
      fin_cases j <;> first | rfl | exact (hj rfl).elim
    · intro j hj
      fin_cases j <;> first | rfl | exact (hj rfl).elim
    · rintro z (((h | h) | h) | h)
      · exact Or.inl (old (Or.inl (Or.inl (Or.inl h))))
      · exact hPV h
      · exact Or.inl (old (Or.inl (Or.inr h)))
      · exact Or.inl ((hNV h).elim (oldpath (j := 3)) (fun h => old (Or.inr h)))
  · obtain ⟨U, N, hU, hN, hd, hNU, hNL, hUV, hNV, hExtra, hle⟩ :=
      R.slide_ray_section R.right_path R.middle_path.symm R.sections_disjoint.symm R.right_inter R.left_inter
        (W 4) (hs 4) (hW 4) ⟨(hends 4).1.symm, (hends 4).2.symm⟩ hinj' p
    let R' : F.RayPair :=
      { R with
        rightRay := P
        rightContact := c
        rightEnd := Λ.vertex 4 p
        right_ray := hP
        distinct_ends := fun e => Set.disjoint_left.mp R.sections_disjoint R.left_path.right_mem
          (e.symm ▸ hle.vertexSet_mono hU.right_mem)
        rightSection := U
        middleSection := N
        right_path := hU
        middle_path := hN.symm
        sections_disjoint := hd.symm
        left_inter := hNL
        right_inter := hNU }
    refine finish R' hle hUV rfl ?_ ?_ (fun a h => Or.inr (hExtra a h)) ?_
    · intro j hj
      fin_cases j <;> first | rfl | exact (hj rfl).elim
    · intro j hj
      fin_cases j <;> first | rfl | exact (hj rfl).elim
    · rintro z (((h | h) | h) | h)
      · exact Or.inl (old (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (old (Or.inl (Or.inl (Or.inr h))))
      · exact hPV h
      · exact Or.inl ((hNV h).elim (oldpath (j := 4)) (fun h => old (Or.inr h)))

/-- If the final bridge runs from an outer spoke to the circuit or
one of the rays, it gives an earlier ray end. The preceding bridges
then contain a strictly shorter augmentation. -/
theorem shorter_chain_after_final_outer_bridge (hk : 3 ≤ k)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (W : ∀ i, GraphWalk (R.paths i) (R.roots i) (R.tips i))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i)) (hs : ∀ i, (W i).IsSimple)
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    {i : Fin 5} (hi : i = 3 ∨ i = 4) (p : Fin (Λ.length i + 1))
    {x y : V} (hx : ∀ i j, Λ.vertex i j ≠ x) (hy : ∀ i j, Λ.vertex i j ≠ y)
    (hy₀ : y ∈ V(F.cycle) ∪ V(R.leftRay) ∪ V(R.rightRay))
    {pre : List (V × V)} {u : V × V}
    (hl : Λ.BridgeChain x y (pre ++ [u, (Λ.vertex i p, y)]))
    (hskip : ∀ l₁ l₂ l₃ c d, pre ++ [u, (Λ.vertex i p, y)] = l₁ ++ (c :: l₂) ++ (d :: l₃) →
      ¬ Λ.Bridge c.1 d.2) :
    ∃ (R' : F.RayPair) (T : OrderedLinkage S.G L.augmentationSources R'.targets 5)
      (z : V) (m : List (V × V)),
      (∀ i, range (T.vertex i) = V(R'.paths i)) ∧
      (∀ i, ∃ W : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        W.IsSimple ∧ W.support = List.ofFn (T.vertex i)) ∧
      Function.Injective (fun p : (i : Fin 5) × Fin (T.length i + 1) => T.vertex p.1 p.2) ∧
      z ∈ R'.targets ∧ (∀ i j, T.vertex i j ≠ x) ∧ (∀ i j, T.vertex i j ≠ z) ∧
      T.BridgeChain x z m ∧ m.length < (pre ++ [u, (Λ.vertex i p, y)]).length ∧ m <+: pre ++ [u] := by
  obtain ⟨Q, hQ, hQi⟩ := hl.paths (Λ.vertex i p, y) (by simp)
  have ha : Λ.vertex i p ∈ V(L.path 1) := by
    rcases hi with rfl | rfl
    · exact R.left_path.le.vertexSet_mono (hΛ 3 ▸ mem_range_self p)
    · exact R.right_path.le.vertexSet_mono (hΛ 4 ▸ mem_range_self p)
  obtain ⟨D, c, hD, hDF⟩ := R.ray_of_last_bridge hk hΛ hQ ha hy₀ hy hQi
  obtain ⟨R', cut, hcut, hsub, hpaths, htips, htail, htargets⟩ := R.move_outer_ray_end hΛ hends W hW hs
    hinj hi p hD hDF
  have hcB (j : Fin 5) (r : Fin (Λ.length j + 1)) (hr : r ≤ cut j) :
      Λ.vertex j r ∈ R'.targets ↔ r = cut j := by
    have hrp : Λ.vertex j r ∈ V(R'.paths j) := (hpaths j).symm ▸ ⟨r, hr, rfl⟩
    refine ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨j, r⟩) (a₂ := ⟨j, cut j⟩)
      ((R'.fromTo hk j).eq_right_of_mem_Y hrp h |>.trans (htips j)))).2, fun h =>
      h.symm ▸ ((htips j) ▸ (R'.fromTo hk j).right_mem_Y)⟩
  obtain ⟨z, m, hz, hfree, hm, hlen, hprefix⟩ :=
    OrderedLinkage.shorter_chain_after_truncating cut hcB htail hinj hQ hQi htargets
      (post := []) hl hskip ⟨i, hcut.symm ▸ rfl⟩
  exact ⟨R', Λ.truncateSpokes cut hcB, z, m, fun j =>
    (Λ.truncateSpokes_range cut hcB j).trans (hpaths j).symm,
    R.walks_after_prefixes R' hk rfl hsub cut htips hcB hends W hW hs,
    Λ.truncateSpokes_injective cut hcB hinj, hz, fun j _ => hx j _, hfree, hm, hlen, hprefix⟩

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair
