module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Section10e

/-! The cyclic-to-linear decomposition step in KNTW Lemma 9.3. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

private theorem clockwise_four_indices {V : Type} {Ω : CyclicPerm V} {n : ℕ}
    {t : Fin n → V} (ht : Ω.IsClockwiseSeq (List.ofFn t))
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Ω.IsClockwise4 (t a) (t b) (t c) (t d) := by
  let f : Fin 4 → Fin n := ![a, b, c, d]
  have hf : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  change Ω.IsClockwiseSeq [t a, t b, t c, t d]
  apply ht.sublist
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let e : Fin ([t a, t b, t c, t d] : List V).length ↪o Fin (List.ofFn t).length :=
    (OrderEmbedding.ofStrictMono f hf).trans
      ((Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding)
  refine ⟨e, ?_⟩
  intro i
  fin_cases i <;> simp [e, f]

private theorem linear_bags_of_cyclic {V : Type} {Ω : CyclicPerm V} {n : ℕ}
    (t : Fin (n + 1) → V) (ht : Ω.IsClockwiseSeq (List.ofFn t))
    (B : Fin (n + 1) → Set V)
    (hB : ∀ a b c d, Ω.IsClockwise4 (t a) (t b) (t c) (t d) → B a ∩ B c ⊆ B b ∪ B d) :
    let W := B 0 ∩ B (Fin.last n)
    ∀ i j k, i ≤ j → j ≤ k → (B i ∪ W) ∩ (B k ∪ W) ⊆ B j ∪ W := by
  intro W i j k hij hjk x ⟨hi, hk⟩
  rcases hi with hi | hW
  · rcases hk with hk | hW
    · rcases hij.lt_or_eq with hij | rfl
      · rcases hjk.lt_or_eq with hjk | rfl
        · by_cases hj : x ∈ B j
          · exact Or.inl hj
          right
          constructor
          · rcases (Fin.zero_le i).lt_or_eq with h0 | h0
            · have hclock := clockwise_four_indices ht h0 hij hjk
              exact (hB i j k 0 (Ω.isClockwise4_rotate hclock) ⟨hi, hk⟩).resolve_left hj
            · exact h0 ▸ hi
          · rcases (Fin.le_last k).lt_or_eq with hl | hl
            · exact (hB i j k (Fin.last n) (clockwise_four_indices ht hij hjk hl) ⟨hi, hk⟩).resolve_left hj
            · exact hl ▸ hk
        · exact Or.inl hk
      · exact Or.inl hi
    · exact Or.inr hW
  · exact Or.inr hW

private theorem linear_decomposition_of_bags {V E : Type} {S : Society V E}
    {n : ℕ} (t : Fin n → V) (B : Fin n → Set V)
    (htinj : Function.Injective t) (htrange : range t = S.Ω.bar)
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hroot : ∀ i, t i ∈ B i)
    (hcover : ⋃ i, B i = V(S.G))
    (hedge : ∀ e ∈ E(S.G), ∃ i, ∀ x, S.G.Inc e x → x ∈ B i)
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → B i ∩ B k ⊆ B j) :
    ∃ X : Fin n → Graph V E, S.IsLinearDecomposition t X ∧ ∀ i, V(X i) = B i := by
  classical
  let assigned (i : Fin n) : Set E := {e | ∃ he : e ∈ E(S.G), (hedge e he).choose = i}
  let X (i : Fin n) := (S.G.induce (B i)).restrict (assigned i)
  have hle (i : Fin n) : X i ≤ S.G :=
    restrict_le.trans (induce_le (hcover ▸ subset_iUnion B i))
  have hV (i : Fin n) : V(X i) = B i := rfl
  have hE (i : Fin n) : E(X i) ⊆ assigned i := inter_subset_right
  have hdisj (i j : Fin n) (hij : i < j) : Disjoint E(X i) E(X j) := by
    rw [Set.disjoint_left]
    intro e hi hj
    obtain ⟨_, hei⟩ := hE _ hi
    obtain ⟨_, hej⟩ := hE _ hj
    exact hij.ne (hei.symm.trans hej)
  refine ⟨X, ⟨htinj, htrange, ht, hle, ?_, hdisj, ?_, ?_⟩, hV⟩
  · have hUle : subgraphSUnion S.G (range X) ≤ S.G :=
      subgraphSUnion_le (by rintro _ ⟨i, rfl⟩; exact hle i)
    refine (Compatible.of_le_le hUle le_rfl).ext ?_ ?_
    · rw [vertexSet_subgraphSUnion, ← hcover]
      ext v
      constructor
      · intro hv
        obtain ⟨_, ⟨i, rfl⟩, hv⟩ := mem_iUnion₂.mp hv
        exact mem_iUnion.mpr ⟨i, hv⟩
      · intro hv
        obtain ⟨i, hv⟩ := mem_iUnion.mp hv
        exact mem_iUnion₂.mpr ⟨X i, ⟨i, rfl⟩, hv⟩
    · refine hUle.edgeSet_mono.antisymm ?_
      intro e he
      let i := (hedge e he).choose
      obtain ⟨u, v, huv⟩ := S.G.exists_isLink_of_mem_edgeSet he
      have hlink : (X i).IsLink e u v := ⟨⟨he, rfl⟩, huv,
        (hedge e he).choose_spec u huv.inc_left, (hedge e he).choose_spec v huv.inc_right⟩
      rw [edgeSet_subgraphSUnion (by rintro _ ⟨j, rfl⟩; exact hle j)]
      exact mem_iUnion₂.mpr ⟨X i, ⟨i, rfl⟩, hlink.edge_mem⟩
  · intro i
    rw [hV]
    exact hroot i
  · intro i j k hij hjk
    rcases hij.lt_or_eq with hij | rfl
    · rcases hjk.lt_or_eq with hjk | rfl
      · have hsub := subgraphInter_le (hle i) (G₂ := X k)
        rw [(Compatible.of_le_le hsub (hle j)).le_iff]
        constructor
        · rw [vertexSet_subgraphInter, hV, hV, hV]
          exact hinterval i j k hij.le hjk.le
        · rw [edgeSet_subgraphInter (hle i) (hle k), (hdisj i k (hij.trans hjk)).inter_eq]
          exact empty_subset _
      · exact subgraphInter_le_right (hle i) (hle j)
    · exact subgraphInter_le_left (hle i) (hle k)

/-- Cut a vortical decomposition at its wraparound gap. Adding its
intersection to all bags gives a linear decomposition of at most twice
the maximum adjacent intersection, including the wraparound gap. -/
theorem linear_decomposition_of_vortical {V E : Type} {S : Society V E}
    {n b : ℕ} (t : Fin (n + 1) → V) (B : Fin (n + 1) → Set V)
    (htinj : Function.Injective t) (htrange : range t = S.Ω.bar)
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hroot : ∀ i, t i ∈ B i)
    (hcover : ⋃ i, B i = V(S.G))
    (hedge : ∀ e ∈ E(S.G), ∃ i, ∀ x, S.G.Inc e x → x ∈ B i)
    (hB : ∀ i j k l, S.Ω.IsClockwise4 (t i) (t j) (t k) (t l) → B i ∩ B k ⊆ B j ∪ B l)
    (hadj : ∀ i : Fin n, (B i.castSucc ∩ B i.succ).ncard ≤ b)
    (hwrap : 0 < n → (B 0 ∩ B (Fin.last n)).ncard ≤ b) :
    S.HasLinearDecompositionOfDepthLE (2 * b) := by
  let W := B 0 ∩ B (Fin.last n)
  let A (i : Fin (n + 1)) := B i ∪ W
  have hI := linear_bags_of_cyclic t ht B hB
  have hAV : ⋃ i, A i = V(S.G) := by
    apply subset_antisymm
    · rintro x hx
      obtain ⟨i, hi | hi⟩ := mem_iUnion.mp hx
      · exact hcover ▸ mem_iUnion.mpr ⟨i, hi⟩
      · exact hcover ▸ mem_iUnion.mpr ⟨0, hi.1⟩
    · rw [← hcover]
      exact iUnion_mono fun _ => subset_union_left
  obtain ⟨X, hX, hXV⟩ := linear_decomposition_of_bags t A htinj htrange ht
    (fun i => Or.inl (hroot i)) hAV
    (by
      intro e he
      obtain ⟨i, hi⟩ := hedge e he
      exact ⟨i, fun x hx => Or.inl (hi x hx)⟩) hI
  refine ⟨_, t, X, hX, ?_⟩
  intro i j hij
  let k : Fin n := ⟨i.val, by omega⟩
  have hi : k.castSucc = i := Fin.ext rfl
  have hki : i ≤ k.succ := show i.val ≤ i.val + 1 by omega
  have hkj : k.succ ≤ j := show i.val + 1 ≤ j.val by omega
  have hs : A i ∩ A j ⊆ A i ∩ A k.succ :=
    fun x hx => ⟨hx.1, hI i k.succ j hki hkj hx⟩
  have hfin : (A i ∩ A k.succ).Finite := by
    apply S.finite_V.subset
    rw [← hAV]
    exact inter_subset_left.trans (subset_iUnion A i)
  rw [hXV, hXV]
  refine (ncard_le_ncard hs hfin).trans ?_
  change ((B i ∪ W) ∩ (B k.succ ∪ W)).ncard ≤ _
  rw [← inter_union_distrib_right, ← hi]
  have hw : W.ncard ≤ b := hwrap (by omega)
  exact (ncard_union_le _ _).trans (by have := hadj k; omega)

end Paper2.ExtLinkages
