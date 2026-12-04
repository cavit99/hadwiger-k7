module

public import Paper2.ExtLinkages.SocietyTruncation
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section7

/-! Boundary order in the clean configuration alternative of KNTW
Theorem 5.1. The separated doublecross uses the two gaps in the figure. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

/-- Realise the prescribed endpoint pairs by mutually disjoint clean paths
with the marked feet in clockwise order. -/
def CleanPathSystem {V E : Type} (S : Society V E) {m n : ℕ} (a b : Fin m → Fin n) : Prop :=
  ∃ (t : Fin n → V) (P : Fin m → Graph V E),
    S.Ω.IsClockwiseSeq (List.ofFn t) ∧
    (∀ i, IsCleanBoundaryPath S (P i) (t (a i)) (t (b i))) ∧
    Pairwise (fun i j => Disjoint V(P i) V(P j))

def ThreeCrossedPaths {V E : Type} (S : Society V E) : Prop :=
  CleanPathSystem S (n := 6) ![0, 1, 2] ![3, 4, 5]

def LeapOfFive {V E : Type} (S : Society V E) : Prop :=
  CleanPathSystem S (n := 12) ![0, 1, 2, 3, 4, 5] ![6, 11, 10, 9, 8, 7]

/-- The two connector ends are the fifth and tenth clockwise feet,
so each is in the open gap between the two crossing pairs. -/
def OpenSeparatedDoublecross {V E : Type} (S : Society V E) : Prop :=
  CleanPathSystem S (n := 10) ![0, 1, 5, 6, 9] ![2, 3, 7, 8, 4]

private theorem clean_of_disjoint_interior {V E : Type} {S : Society V E}
    {P : Graph V E} {a b : V} (hP : S.IsOmegaPathWithEnds P a b)
    (hd : Disjoint (pathInternalVerts S.G P) S.Ω.bar) : IsCleanBoundaryPath S P a b := by
  refine ⟨hP, subset_antisymm ?_ ?_⟩
  · rintro x ⟨hx, hxb⟩
    by_contra h
    apply Set.disjoint_left.mp hd _ hxb
    refine ⟨hx, ?_⟩
    rwa [hP.1.pathEnds_eq]
  · rintro x (rfl | rfl)
    · exact ⟨hP.1.left_mem, hP.2.2.1⟩
    · exact ⟨hP.1.right_mem, hP.2.2.2⟩

private theorem clean_symm {V E : Type} {S : Society V E} {P : Graph V E} {a b : V}
    (h : IsCleanBoundaryPath S P a b) : IsCleanBoundaryPath S P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _)⟩

private theorem indexed_clean_paths {V E : Type} {S : Society V E} {Q : Set (Graph V E)}
    {n : ℕ} {P : Fin n → Graph V E} {a b : Fin n → V} (hinj : Function.Injective P)
    (hrange : range P = Q) (hd : Q.Pairwise fun X Y => Disjoint V(X) V(Y))
    (hP : ∀ i, S.IsOmegaPathWithEnds (P i) (a i) (b i))
    (hclean : ∀ R ∈ Q, Disjoint (pathInternalVerts S.G R) S.Ω.bar) :
    (∀ i, IsCleanBoundaryPath S (P i) (a i) (b i)) ∧
      Pairwise (fun i j => Disjoint V(P i) V(P j)) := by
  have hmem (i : Fin n) : P i ∈ Q := hrange ▸ mem_range_self i
  exact ⟨fun i => clean_of_disjoint_interior (hP i) (hclean _ (hmem i)),
    fun i j hij => hd (hmem i) (hmem j) (hinj.ne hij)⟩

private theorem three_crossed_paths_of_transaction {V E : Type} {S : Society V E}
    {Q : Set (Graph V E)} (hn : Q.ncard = 3) (h : S.IsCrosscapTransaction Q)
    (hclean : ∀ R ∈ Q, Disjoint (pathInternalVerts S.G R) S.Ω.bar) : ThreeCrossedPaths S := by
  obtain ⟨_, _, hF, n, _, P, a, b, hi, hQ, hP, hcw⟩ := h
  have hsize := ncard_range_of_injective hi
  rw [hQ, Nat.card_fin, hn] at hsize
  subst n
  obtain ⟨hp, hd⟩ := indexed_clean_paths hi hQ hF.1.2 (fun i => (hP i).2.2) hclean
  let t : Fin 6 → V := ![a 2, a 1, a 0, b 2, b 1, b 0]
  let k : Fin 3 → Fin 3 := ![2, 1, 0]
  have hk : Function.Injective k := by decide
  refine ⟨t, P ∘ k, ?_, ?_, fun i j hij => hd (hk.ne hij)⟩
  · convert hcw using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  · intro i
    fin_cases i
    · exact hp 2
    · exact hp 1
    · exact hp 0

private theorem leap_of_five_of_transaction {V E : Type} {S : Society V E}
    {Q : Set (Graph V E)} (hn : Q.ncard = 6) (h : S.IsLeapTransaction Q)
    (hclean : ∀ R ∈ Q, Disjoint (pathInternalVerts S.G R) S.Ω.bar) : LeapOfFive S := by
  obtain ⟨_, _, hF, n, _, P, a, b, hi, hQ, hP, hcw⟩ := h
  have hsize := ncard_range_of_injective hi
  rw [hQ, Nat.card_fin, hn] at hsize
  subst n
  obtain ⟨hp, hd⟩ := indexed_clean_paths hi hQ hF.1.2 (fun i => (hP i).2.2) hclean
  let t : Fin 12 → V := ![a 0, b 1, b 2, b 3, b 4, b 5, b 0, a 5, a 4, a 3, a 2, a 1]
  have hrot : S.Ω.IsClockwiseSeq (([a 5, a 4, a 3, a 2, a 1] : List V) ++
      [a 0, b 1, b 2, b 3, b 4, b 5, b 0]) := by
    convert hcw using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  refine ⟨t, P, ?_, ?_, hd⟩
  · convert hrot.append_comm using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  · intro i
    fin_cases i
    · exact hp 0
    · exact clean_symm (hp 1)
    · exact clean_symm (hp 2)
    · exact clean_symm (hp 3)
    · exact clean_symm (hp 4)
    · exact clean_symm (hp 5)

private theorem open_doublecross_of_transaction {V E : Type} {S : Society V E}
    {Q : Set (Graph V E)} (hn : Q.ncard = 5) (h : S.IsDoublecrossTransaction Q)
    (hclean : ∀ R ∈ Q, Disjoint (pathInternalVerts S.G R) S.Ω.bar) : OpenSeparatedDoublecross S := by
  obtain ⟨_, _, hF, n, _, P, a, b, hi, hQ, hP, hcw⟩ := h
  have hsize := ncard_range_of_injective hi
  rw [hQ, Nat.card_fin, hn] at hsize
  subst n
  obtain ⟨hp, hd⟩ := indexed_clean_paths hi hQ hF.1.2 (fun i => (hP i).2.2) hclean
  let t : Fin 10 → V := ![a 1, a 0, b 1, b 0, b 2, b 4, b 3, a 4, a 3, a 2]
  let k : Fin 5 → Fin 5 := ![1, 0, 4, 3, 2]
  have hk : Function.Injective k := by decide
  have hrot : S.Ω.IsClockwiseSeq (([a 4, a 3, a 2] : List V) ++
      [a 1, a 0, b 1, b 0, b 2, b 4, b 3]) := by
    convert hcw using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  refine ⟨t, P ∘ k, ?_, ?_, fun i j hij => hd (hk.ne hij)⟩
  · convert hrot.append_comm using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  · intro i
    fin_cases i
    · exact hp 1
    · exact hp 0
    · exact clean_symm (hp 4)
    · exact clean_symm (hp 3)
    · exact hp 2

/-- The configuration alternative of KNTW Theorem 5.1 in a deep rural
composition, with the marked feet in the orders used in KNTW. -/
theorem clean_configurations_or_truncation {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hconn : S.IsKConnected 4) (hcomp : S.IsComposition S₀ N)
    (hrural : N.IsRural) (hnest : N.HasBreadthGe 25) :
    ThreeCrossedPaths S ∨ LeapOfFive S ∨ OpenSeparatedDoublecross S ∨
    ∃ (S' : Society V E) (N' : Neighborhood V E),
      S.IsComposition S' N' ∧ N'.IsRural ∧ S'.HasLinearDecompositionOfDepthLE 79 := by
  rcases clean_transactions_or_truncation hconn hcomp hrural hnest with ⟨Q, hQ, hc⟩ | h
  · rcases hQ with ⟨hn, h⟩ | ⟨hn, h⟩ | ⟨hn, h⟩
    · exact Or.inl (three_crossed_paths_of_transaction hn h hc)
    · exact Or.inr (Or.inl (leap_of_five_of_transaction hn h hc))
    · exact Or.inr (Or.inr (Or.inl (open_doublecross_of_transaction hn h hc)))
  · exact Or.inr (Or.inr (Or.inr h))

end Paper2.ExtLinkages
