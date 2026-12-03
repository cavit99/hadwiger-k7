module

public import Paper2.HighTangle.AnnularPocket
public import Paper2.HighTangle.CycleSplice

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private theorem path_interval_meets_separator {a b : V} (P : G.Walk a b) (hp : P.IsPath)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.length) {S C : Set V}
    (hbd : boundary G S ⊆ C)
    (hends : (P.getVert i ∈ S ∧ P.getVert j ∉ S) ∨ (P.getVert j ∈ S ∧ P.getVert i ∉ S)) :
    (P.getVert '' Icc i j ∩ C).Nonempty := by
  obtain ⟨Q, _, hQ⟩ := indexed_path_segment P hp hij hj
  have hconn : (G.induce (P.getVert '' Icc i j)).Connected :=
    hQ ▸ Q.connected_induce_support
  have hi : P.getVert i ∈ P.getVert '' Icc i j := ⟨i, ⟨le_rfl, hij⟩, rfl⟩
  have hj' : P.getVert j ∈ P.getVert '' Icc i j := ⟨j, ⟨hij, le_rfl⟩, rfl⟩
  rcases hends with ⟨hiS, hjS⟩ | ⟨hjS, hiS⟩
  · exact (boundary_meets_connected_set hconn ⟨_, hi, hiS⟩ ⟨_, hj', hjS⟩).mono
      (inter_subset_inter_right _ hbd)
  · exact (boundary_meets_connected_set hconn ⟨_, hj', hjS⟩ ⟨_, hi, hiS⟩).mono
      (inter_subset_inter_right _ hbd)

/-- A singular spanning linkage cannot cross `|X| + 2` disjoint rings,
return to the inner side of them all, and then cross them again. The
three traversals on that arm are obtained by cutting the original path,
so no new pairing of the terminals is imposed. -/
theorem singular_linkage_no_return [Finite V] (dkw : DKW2012_5_1) {X Y : Set V}
    (P : SourceLinkage G X Y)
    (hbij : Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)))
    (hspan : (⋃ x : X, walkVertices (P.walk x)) = univ)
    (hsingular : ∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) → Q.edges = P.edges)
    (C I : Fin (X.ncard + 2) → Set V)
    (hC : ∀ i, (G.induce (C i)).Connected) (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hIC : ∀ i, Disjoint (I i) (C i)) (hsep : ∀ i, boundary G (I i) ⊆ C i)
    (hX : ∀ i, X ⊆ I i) (hY : ∀ i, Disjoint Y (I i ∪ C i))
    (x : X) {k l : ℕ} (hkl : k < l) (hl : l ≤ (P.walk x).length)
    (hout : ∀ i, (P.walk x).getVert k ∉ I i ∪ C i)
    (hin : ∀ i, (P.walk x).getVert l ∈ I i) : False := by
  classical
  let Q := P.walk x
  let N := Q.length
  have hlN : l ≤ N := hl
  have hkN : k ≤ N := hkl.le.trans hlN
  have outer (i) : Q.getVert k ∉ I i := fun h => hout i (Or.inl h)
  have outer_ring (i) : Q.getVert k ∉ C i := fun h => hout i (Or.inr h)
  have inside_ring (i) : Q.getVert l ∉ C i := fun h => Set.disjoint_left.1 (hIC i) (hin i) h
  have hStart (i) : Q.getVert 0 ∈ I i := by simpa [Q] using hX i x.2
  have hEnd (i) : Q.getVert N ∉ I i := fun h =>
    Set.disjoint_left.1 (hY i) (P.finish_mem x) (Or.inl (by simpa [N, Q] using h))
  have first_hits (i) : (Q.getVert '' Icc 0 (k - 1) ∩ C i).Nonempty := by
    obtain ⟨_, ⟨j, hj, rfl⟩, hjC⟩ := path_interval_meets_separator Q (P.isPath x)
      (Nat.zero_le k) hkN (hsep i) (Or.inl ⟨hStart i, outer i⟩)
    have hne : j ≠ k := fun h => outer_ring i (h ▸ hjC)
    exact ⟨_, ⟨j, ⟨hj.1, by have := hj.2; omega⟩, rfl⟩, hjC⟩
  have second_hits (i) : (Q.getVert '' Icc (k + 1) (l - 1) ∩ C i).Nonempty := by
    obtain ⟨_, ⟨j, hj, rfl⟩, hjC⟩ := path_interval_meets_separator Q (P.isPath x)
      hkl.le hl (hsep i) (Or.inr ⟨hin i, outer i⟩)
    have hnek : j ≠ k := fun h => outer_ring i (h ▸ hjC)
    have hnel : j ≠ l := fun h => inside_ring i (h ▸ hjC)
    exact ⟨_, ⟨j, ⟨by have := hj.1; omega, by have := hj.2; omega⟩, rfl⟩, hjC⟩
  have third_hits (i) : (Q.getVert '' Icc l N ∩ C i).Nonempty :=
    path_interval_meets_separator Q (P.isPath x) hl le_rfl (hsep i) (Or.inl ⟨hin i, hEnd i⟩)
  have h0 : k ≠ 0 := fun h => outer 0 (h ▸ hStart 0)
  have hMid : k + 1 ≤ l - 1 := by
    obtain ⟨_, ⟨j, hj, _⟩, _⟩ := second_hits 0
    exact hj.1.trans hj.2
  let lo (s : Fin 3) : ℕ := ![0, k + 1, l] s
  let hi (s : Fin 3) : ℕ := ![k - 1, l - 1, N] s
  let E (s : Fin 3) : Set V := Q.getVert '' Icc (lo s) (hi s)
  have bounds (s : Fin 3) : lo s ≤ hi s ∧ hi s ≤ N := by
    fin_cases s <;> simp [lo, hi] <;> omega
  have Econn (s) : (G.induce (E s)).Connected := by
    obtain ⟨A, _, hA⟩ := indexed_path_segment Q (P.isPath x) (bounds s).1 (bounds s).2
    change (G.induce (Q.getVert '' Icc (lo s) (hi s))).Connected
    rw [← hA]
    exact A.connected_induce_support
  have Esub (s) : E s ⊆ walkVertices Q := by
    rintro _ ⟨j, _, rfl⟩
    exact Q.getVert_mem_support j
  have Ehit (i s) : (C i ∩ E s).Nonempty := by
    rw [inter_comm]
    fin_cases s
    · exact first_hits i
    · exact second_hits i
    · exact third_hits i
  have Edis : Pairwise fun s t => Disjoint (E s) (E t) := by
    intro s t hne
    refine Set.disjoint_left.2 ?_
    rintro v ⟨i, ⟨hi₁, hi₂⟩, he⟩ ⟨j, ⟨hj₁, hj₂⟩, he'⟩
    have eq := (P.isPath x).getVert_injOn (show i ≤ N from hi₂.trans (bounds s).2)
      (show j ≤ N from hj₂.trans (bounds t).2) (he.trans he'.symm)
    subst j
    fin_cases s <;> fin_cases t
    all_goals first | exact hne rfl | (simp [lo, hi] at hi₁ hi₂ hj₁ hj₂; omega)
  let R : X ⊕ Fin 2 → Set V := Sum.elim (fun y => if y = x then E 2 else walkVertices (P.walk y))
    (fun s => E s.castSucc)
  have Rsub (y : X) : R (Sum.inl y) ⊆ walkVertices (P.walk y) := by
    by_cases h : y = x
    · subst y
      simpa [R] using Esub (2 : Fin 3)
    · simp [R, h]
  have Rconn (y) : (G.induce (R y)).Connected := by
    rcases y with y | s
    · by_cases h : y = x
      · rw [show R (Sum.inl y) = E 2 by simp only [R, Sum.elim_inl, h, ite_true]]
        exact Econn 2
      · rw [show R (Sum.inl y) = walkVertices (P.walk y) by simp only [R, Sum.elim_inl, h, ite_false]]
        exact (P.walk y).connected_induce_support
    · exact Econn s.castSucc
  have Rhit (i y) : (C i ∩ R y).Nonempty := by
    rcases y with y | s
    · by_cases h : y = x
      · simpa [R, h] using Ehit i (2 : Fin 3)
      · simp only [R, Sum.elim_inl, h, ite_false]
        rw [inter_comm]
        exact boundary_meets_connected_set (P.walk y).connected_induce_support
          (D := I i) ⟨_, (P.walk y).start_mem_support, hX i y.2⟩
          ⟨_, (P.walk y).end_mem_support,
            fun hz => Set.disjoint_left.1 (hY i) (P.finish_mem y) (Or.inl hz)⟩ |>.mono
            (inter_subset_inter_right _ (hsep i))
    · exact Ehit i s.castSucc
  have one_side (y : X) (s : Fin 2) : Disjoint (R (Sum.inl y)) (R (Sum.inr s)) := by
    by_cases h : y = x
    · simp only [R, Sum.elim_inl, Sum.elim_inr, h, ite_true]
      apply Edis
      intro hEq
      have hval : 2 = s.val := congrArg Fin.val hEq
      exact (by omega : s.val ≠ 2) hval.symm
    · exact (P.disjoint h).mono (Rsub y) (Esub s.castSucc)
  have Rdis : Pairwise fun y z => Disjoint (R y) (R z) := by
    rintro (y | s) (z | t) hne
    · exact (P.disjoint (fun h => hne (congrArg Sum.inl h))).mono (Rsub y) (Rsub z)
    · exact one_side y t
    · exact (one_side z s).symm
    · exact Edis (fun h => hne (congrArg Sum.inr (Fin.castSucc_injective _ h)))
  let _ : Fintype X := Fintype.ofFinite X
  let e : X ⊕ Fin 2 ≃ Fin (X.ncard + 2) := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sum, Fintype.card_fin, Set.fintypeCard_eq_ncard])
  exact no_extra_traversals_of_singular_linkage dkw P hbij hspan hsingular C (R ∘ e.symm) hC
    (fun i => Rconn (e.symm i)) hdis (fun _ _ he => Rdis (e.symm.injective.ne he))
    (fun i j => Rhit i (e.symm j))

end Paper2.HighTangle
