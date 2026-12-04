module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S : Society V E}

/-- The unions of the bags on either side of a gap are a separation of
order at most the depth of the decomposition. -/
theorem exists_bag_separation_at_linear_gap {n d : ℕ} {t : Fin n → V} {X : Fin n → Graph V E}
    (h : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d) (q : ℕ) :
    ∃ L R, IsGraphSeparation S.G L R ∧
      (∀ i : Fin n, i.val < q → X i ≤ L) ∧ (∀ i : Fin n, q ≤ i.val → X i ≤ R) ∧
      (V(L) ∩ V(R)).ncard ≤ d := by
  let A : Set (Graph V E) := X '' {i | i.val < q}
  let B : Set (Graph V E) := X '' {i | q ≤ i.val}
  let L := subgraphSUnion S.G A
  let R := subgraphSUnion S.G B
  have hA : A ⊆ range X := image_subset_range _ _
  have hB : B ⊆ range X := image_subset_range _ _
  have hX : ∀ P ∈ range X, P ≤ S.G := by
    rintro _ ⟨i, rfl⟩
    exact h.le_G i
  have hL : L ≤ S.G := subgraphSUnion_le (fun P hp => hX P (hA hp))
  have hR : R ≤ S.G := subgraphSUnion_le (fun P hp => hX P (hB hp))
  have hcover : A ∪ B = range X := by
    refine (union_subset hA hB).antisymm ?_
    rintro _ ⟨i, rfl⟩
    rcases lt_or_ge i.val q with hi | hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  have hV : V(L) ∪ V(R) = V(S.G) := by
    change V(subgraphSUnion S.G A) ∪ V(subgraphSUnion S.G B) = V(S.G)
    rw [← h.union_eq, ← hcover, vertexSet_subgraphSUnion, vertexSet_subgraphSUnion,
      vertexSet_subgraphSUnion]
    simp only [biUnion_union]
  have hE : E(L) ∪ E(R) = E(S.G) := by
    change E(subgraphSUnion S.G A) ∪ E(subgraphSUnion S.G B) = E(S.G)
    rw [edgeSet_subgraphSUnion (fun P hp => hX P (hA hp)),
      edgeSet_subgraphSUnion (fun P hp => hX P (hB hp)), ← h.union_eq]
    rw [edgeSet_subgraphSUnion hX, ← hcover]
    simp only [biUnion_union]
  have hdisj : Disjoint E(L) E(R) := by
    rw [Set.disjoint_left]
    intro e heL heR
    rw [show L = subgraphSUnion S.G A from rfl,
      edgeSet_subgraphSUnion (fun P hp => hX P (hA hp))] at heL
    rw [show R = subgraphSUnion S.G B from rfl,
      edgeSet_subgraphSUnion (fun P hp => hX P (hB hp))] at heR
    obtain ⟨_, ⟨i, hi, rfl⟩, heᵢ⟩ := mem_iUnion₂.mp heL
    obtain ⟨_, ⟨j, hj, rfl⟩, heⱼ⟩ := mem_iUnion₂.mp heR
    exact Set.disjoint_left.mp (h.edge_disjoint i j (show i.val < j.val from lt_of_lt_of_le hi hj)) heᵢ heⱼ
  refine ⟨L, R, ⟨hL, hR, hV, hE, hdisj⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact le_subgraphSUnion (fun P hp => hX P (hA hp)) ⟨i, hi, rfl⟩
  · intro i hi
    exact le_subgraphSUnion (fun P hp => hX P (hB hp)) ⟨i, hi, rfl⟩
  have hsplit {x : V} (hx : x ∈ V(L) ∩ V(R)) :
      ∃ i j : Fin n, i.val < q ∧ q ≤ j.val ∧ x ∈ V(X i) ∩ V(X j) := by
    have hxL := hx.1
    have hxR := hx.2
    rw [show L = subgraphSUnion S.G A from rfl, vertexSet_subgraphSUnion] at hxL
    rw [show R = subgraphSUnion S.G B from rfl, vertexSet_subgraphSUnion] at hxR
    obtain ⟨_, ⟨i, hi, rfl⟩, hxi⟩ := mem_iUnion₂.mp hxL
    obtain ⟨_, ⟨j, hj, rfl⟩, hxj⟩ := mem_iUnion₂.mp hxR
    exact ⟨i, j, hi, hj, hxi, hxj⟩
  rcases (V(L) ∩ V(R)).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  obtain ⟨i, j, hi, hj, _⟩ := hsplit hx
  let u : Fin n := ⟨q - 1, by omega⟩
  let v : Fin n := ⟨q, by omega⟩
  have huv : u < v := show q - 1 < q by omega
  refine (ncard_le_ncard ?_ (S.finite_V.subset (inter_subset_left.trans (h.le_G u).vertexSet_mono))).trans
    (hd u v huv)
  intro y hy
  obtain ⟨a, b, ha, hb, hab⟩ := hsplit hy
  have hiu : a ≤ u := show a.val ≤ q - 1 by omega
  have hiv : a ≤ v := show a.val ≤ q by omega
  have hub : u ≤ b := show q - 1 ≤ b.val by omega
  have hvb : v ≤ b := hb
  have hm (c : Fin n) (hac : a ≤ c) (hcb : c ≤ b) : y ∈ V(X c) :=
    (h.inter_le a c b hac hcb).vertexSet_mono ((vertexSet_subgraphInter _ _ _).symm ▸ hab)
  exact ⟨hm u hiu hub, hm v hiv hvb⟩

/-- A gap separates the corresponding two blocks of boundary vertices. -/
theorem exists_separation_at_linear_gap {n d : ℕ} {t : Fin n → V} {X : Fin n → Graph V E}
    (h : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d) (q : ℕ) :
    ∃ L R, IsGraphSeparation S.G L R ∧
      (∀ i : Fin n, i.val < q → t i ∈ V(L)) ∧ (∀ i : Fin n, q ≤ i.val → t i ∈ V(R)) ∧
      (V(L) ∩ V(R)).ncard ≤ d := by
  obtain ⟨L, R, hs, hl, hr, hcard⟩ := exists_bag_separation_at_linear_gap h hd q
  exact ⟨L, R, hs, fun i hi => (hl i hi).vertexSet_mono (h.mem_vertexSet i),
    fun i hi => (hr i hi).vertexSet_mono (h.mem_vertexSet i), hcard⟩


private theorem ncard_le_two_mul_depth_of_fence {n d : ℕ} {t : Fin (n + 1) → V}
    {X : Fin (n + 1) → Graph V E} (h : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin (n + 1), i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    {A B : Set V} {Q : Set (Graph V E)} (hf : S.IsFenceFor Q A B)
    (hfirst : t 0 ∈ A) : Q.ncard ≤ 2 * d := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · simp
  let I := Finset.univ.filter fun i : Fin (n + 1) => t i ∈ B
  have hI : I.Nonempty := by
    obtain ⟨_, _, b, hb, _⟩ := hf.2.2 P hP
    obtain ⟨i, hi⟩ := h.range_t.symm ▸ hf.2.1.2.1 hb
    exact ⟨i, by simpa [I, hi] using hb⟩
  let l := I.min' hI
  let r := I.max' hI
  have hmem (i : Fin (n + 1)) : i ∈ I ↔ t i ∈ B := by simp [I]
  have hl := (hmem l).mp (I.min'_mem hI)
  have hr := (hmem r).mp (I.max'_mem hI)
  have hb_bounds {i : Fin (n + 1)} (hi : t i ∈ B) : l ≤ i ∧ i ≤ r :=
    ⟨I.min'_le _ ((hmem i).mpr hi), I.le_max' _ ((hmem i).mpr hi)⟩
  have h0l : (0 : Fin (n + 1)) < l := by
    refine lt_of_le_of_ne (Fin.zero_le _) ?_
    rintro he
    exact Set.disjoint_left.mp hf.2.1.2.2.1 hfirst (he.symm ▸ hl)
  have hbetween {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k) :
      t j ∈ S.Ω.interval (t i) (t k) := by
    have hi : i.val < j.val := hij
    have hj : j.val < k.val := hjk
    have hk : k.val < (List.ofFn t).length := by simpa only [List.length_ofFn] using k.isLt
    simpa only [List.getElem_ofFn] using S.Ω.mem_interval_of_lt h.clockwise_t hi hj hk
  have hA_out {i : Fin (n + 1)} (hi : t i ∈ A) : i < l ∨ r < i := by
    by_contra! hbetween_lr
    have hli : l < i := lt_of_le_of_ne hbetween_lr.1
      (fun he => Set.disjoint_left.mp hf.2.1.2.2.1 hi (he ▸ hl))
    have hir : i < r := lt_of_le_of_ne hbetween_lr.2
      (fun he => Set.disjoint_left.mp hf.2.1.2.2.1 hi (he.symm ▸ hr))
    have hcross : S.Ω.Crosses (t 0) (t i) (t l) (t r) :=
      S.Ω.crosses_iff_interval.mpr (Or.inl
        ⟨hbetween h0l hli, S.Ω.mem_interval_rotate_left (hbetween (h0l.trans hli) hir)⟩)
    exact hf.2.1.2.2.2.2 _ hfirst _ hi (h.injective_t.ne (h0l.trans hli).ne)
      _ hl _ hr (h.injective_t.ne (hli.trans hir).ne) hcross
  obtain ⟨L₁, R₁, hs₁, hL₁, hR₁, hd₁⟩ := exists_separation_at_linear_gap h hd l.val
  obtain ⟨L₂, R₂, hs₂, hL₂, hR₂, hd₂⟩ := exists_separation_at_linear_gap h hd (r.val + 1)
  let Z := (V(L₁) ∩ V(R₁)) ∪ (V(L₂) ∩ V(R₂))
  have hmeet (P : Q) : ∃ x, x ∈ V(P.val) ∧ x ∈ Z := by
    obtain ⟨a, ha, b, hb, hP⟩ := hf.2.2 P.val P.property
    obtain ⟨i, rfl⟩ := h.range_t.symm ▸ hf.2.1.1 ha
    obtain ⟨j, rfl⟩ := h.range_t.symm ▸ hf.2.1.2.1 hb
    rcases hA_out ha with hi | hi
    · obtain ⟨x, hx, hx'⟩ := exists_mem_inter_of_isGraphSeparation_of_path hs₁ hP.1
        (hL₁ i hi) (hR₁ j (hb_bounds hb).1)
      exact ⟨x, hx, Or.inl hx'⟩
    · obtain ⟨x, hx, hx'⟩ := exists_mem_inter_of_isGraphSeparation_of_path hs₂ hP.1.symm
        (hL₂ j (Nat.lt_succ_of_le (hb_bounds hb).2)) (hR₂ i hi)
      exact ⟨x, hx, Or.inr hx'⟩
  choose f hfV hfZ using hmeet
  have hinj : Function.Injective f := by
    intro P R he
    by_contra hne
    exact Set.disjoint_left.mp (hf.1.2 P.property R.property (fun e => hne (Subtype.ext e)))
      (hfV P) (he.symm ▸ hfV R)
  have hfin : Z.Finite := S.finite_V.subset
    (union_subset (inter_subset_left.trans hs₁.1.vertexSet_mono)
      (inter_subset_left.trans hs₂.1.vertexSet_mono))
  have hcard : Q.ncard ≤ Z.ncard := by
    rw [← Nat.card_coe_set_eq, ← ncard_range_of_injective hinj]
    exact ncard_le_ncard (range_subset_iff.mpr hfZ) hfin
  exact hcard.trans ((ncard_union_le _ _).trans (by omega))

/-- The forward implication of KNTW Lemma 8.4. All members of a
transaction meet one of the two cuts at the ends of its fence. -/
theorem ncard_le_two_mul_depth_of_transaction {d : ℕ} {Q : Set (Graph V E)}
    (h : S.HasLinearDecompositionOfDepthLE d) (hQ : S.IsTransaction Q) :
    Q.ncard ≤ 2 * d := by
  obtain ⟨n, t, X, h, hd⟩ := h
  obtain ⟨A, B, hf⟩ := hQ
  cases n with
  | zero =>
    rcases Q.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · simp
    · obtain ⟨a, ha, _, _, _⟩ := hf.2.2 P hP
      obtain ⟨i, _⟩ := h.range_t.symm ▸ hf.2.1.1 ha
      exact i.elim0
  | succ n =>
    have h0 : t 0 ∈ S.Ω.bar := h.range_t ▸ mem_range_self 0
    have hAB : t 0 ∈ A ∪ B := hf.2.1.2.2.2.1.symm ▸ h0
    rcases hAB with ha | hb
    · exact ncard_le_two_mul_depth_of_fence h hd hf ha
    · refine ncard_le_two_mul_depth_of_fence h hd ⟨hf.1, hf.2.1.symm, ?_⟩ hb
      intro P hP
      obtain ⟨a, ha, b, hb, hP⟩ := hf.2.2 P hP
      exact ⟨b, hb, a, ha, Society.IsOmegaPathWithEnds.symm S hP⟩

/-- The depth bound after a restriction of the boundary and graph, as in
KNTW Lemma 8.5. A non-null graph needs at least one boundary vertex. -/
theorem depth_of_subgraph_with_restricted_boundary {U : Society V E} {d : ℕ}
    (h : S.HasLinearDecompositionOfDepthLE d) (hG : U.G ≤ S.G)
    (hΩ : S.Ω.IsRestriction U.Ω.bar U.Ω) (hne : U.Ω.bar.Nonempty ∨ U.G = ⊥) :
    U.HasLinearDecompositionOfDepthLE (2 * d) := by
  apply U.theorem_8_1_proof hne
  rintro Q ⟨A, B, hf⟩
  have hY : U.Ω.bar ⊆ S.Ω.bar := hΩ.1.subset.trans inter_subset_left
  have hf' : (S.Ω.restrict U.Ω.bar hY).IsFence A B := by
    refine ⟨?_, ?_, hf.2.1.2.2.1, ?_, ?_⟩
    · rw [S.Ω.restrict_bar]
      exact hf.2.1.1
    · rw [S.Ω.restrict_bar]
      exact hf.2.1.2.1
    · rw [S.Ω.restrict_bar]
      exact hf.2.1.2.2.2.1
    · intro a ha a' ha' haa' b hb b' hb' hbb' hcross
      exact hf.2.1.2.2.2.2 a ha a' ha' haa' b hb b' hb' hbb'
        (hΩ.crosses_iff.mpr ((S.Ω.crosses_restrict_iff hY).mp hcross))
  obtain ⟨A', B', hfAB, hA, hB⟩ := S.Ω.exists_isFence_of_restrict hY hf'
  have hlift {P : Graph V E} {a b : V} (hP : U.IsOmegaPathWithEnds P a b) :
      S.IsOmegaPathWithEnds P a b :=
    ⟨⟨hP.1.le.trans hG, hP.1.2⟩, hP.2.1, hY hP.2.2.1, hY hP.2.2.2⟩
  refine ncard_le_two_mul_depth_of_transaction h ⟨A', B', ⟨?_, hf.1.2⟩, hfAB, ?_⟩
  · intro P hP
    obtain ⟨a, b, h⟩ := hf.1.1 P hP
    exact ⟨a, b, hlift h⟩
  · intro P hP
    obtain ⟨a, ha, b, hb, h⟩ := hf.2.2 P hP
    exact ⟨a, hA ha, b, hB hb, hlift h⟩

end Paper2.ExtKNTW18
