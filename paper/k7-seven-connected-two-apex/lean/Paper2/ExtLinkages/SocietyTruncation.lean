module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Section6c
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10g

/-! The bounded-depth truncation step in Kawarabayashi–Norine–Thomas–Wollan,
Theorem 5.1 (arXiv:1203.2192). The three configurations are represented by
the corresponding transactions of Graph Minors IX. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09 GraphMinor.GM09.Society

/-- A boundary path is clean when its only boundary vertices are its two ends. -/
def IsCleanBoundaryPath {V E : Type} (S : Society V E) (P : Graph V E) (a b : V) : Prop :=
  S.IsOmegaPathWithEnds P a b ∧ V(P) ∩ S.Ω.bar = {a, b}

private theorem exists_clean_path_crossing {V E : Type} {S : Society V E}
    {P : Graph V E} {a b c d : V} (hP : S.IsOmegaPathWithEnds P a b)
    (hc : c ∈ S.Ω.bar) (hd : d ∈ S.Ω.bar) (hcd : c ≠ d)
    (hcP : c ∉ V(P)) (hdP : d ∉ V(P)) (hcross : S.Ω.Crosses c d a b) :
    ∃ P' ≤ P, ∃ a' b', IsCleanBoundaryPath S P' a' b' ∧ S.Ω.Crosses c d a' b' := by
  let X := S.Ω.interval c d
  let Y := S.Ω.interval d c
  have hshores : X ∪ Y = S.Ω.bar \ {c, d} :=
    S.Ω.interval_union_interval_swap hc hd hcd
  have hsub : ∃ x ∈ X, ∃ y ∈ Y, ∃ Q ≤ P, IsFromToPathWithEnds S.G Q X Y x y := by
    rcases (S.Ω.crosses_iff_interval.mp hcross) with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hP.1.exists_isFromToPathWithEnds ha hb
    · exact hP.1.symm.exists_isFromToPathWithEnds hb ha
  obtain ⟨x, hx, y, hy, Q, hQP, hQ⟩ := hsub
  have hxY : x ∉ Y := fun h => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap c d) hx h
  refine ⟨Q, hQP, x, y, ⟨⟨hQ.1, fun he => hxY (he.symm ▸ hy), hx.1.1, hy.1.1⟩, ?_⟩,
    S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hx, hy⟩)⟩
  have hshore : V(Q) ∩ S.Ω.bar = V(Q) ∩ (X ∪ Y) := by
    rw [hshores]
    ext z
    refine ⟨fun hz => ⟨hz.1, hz.2, ?_⟩, fun hz => ⟨hz.1, hz.2.1⟩⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hcP (hQP.vertexSet_mono hz.1)
    · exact hdP (hQP.vertexSet_mono hz.1)
  rw [hshore, inter_union_distrib_left, hQ.2.1, hQ.2.2, singleton_union]

/-- Two disjoint paths with crossing boundary ends contain a pair of
boundary-clean paths whose ends still cross. -/
theorem exists_clean_cross_subpaths {V E : Type} {S : Society V E} {P Q : Graph V E}
    {a b c d : V} (hP : S.IsOmegaPathWithEnds P a b) (hQ : S.IsOmegaPathWithEnds Q c d)
    (hdisj : Disjoint V(P) V(Q)) (hcross : S.Ω.Crosses a b c d) :
    ∃ P' ≤ P, ∃ Q' ≤ Q, ∃ a' b' c' d',
      IsCleanBoundaryPath S P' a' b' ∧ IsCleanBoundaryPath S Q' c' d' ∧
      Disjoint V(P') V(Q') ∧ S.Ω.Crosses a' b' c' d' := by
  obtain ⟨P', hP'P, a', b', hP', hc'⟩ :=
    exists_clean_path_crossing hP hQ.2.2.1 hQ.2.2.2 hQ.2.1
      (fun h => Set.disjoint_left.mp hdisj h hQ.1.left_mem)
      (fun h => Set.disjoint_left.mp hdisj h hQ.1.right_mem) (CyclicPerm.Crosses.symm S.Ω hcross)
  obtain ⟨Q', hQ'Q, c', d', hQ', hd'⟩ :=
    exists_clean_path_crossing hQ hP'.1.2.2.1 hP'.1.2.2.2 hP'.1.2.1
      (fun h => Set.disjoint_left.mp hdisj (hP'P.vertexSet_mono hP'.1.1.left_mem) h)
      (fun h => Set.disjoint_left.mp hdisj (hP'P.vertexSet_mono hP'.1.1.right_mem) h)
      (CyclicPerm.Crosses.symm S.Ω hc')
  exact ⟨P', hP'P, Q', hQ'Q, a', b', c', d', hP', hQ',
    hdisj.mono hP'P.vertexSet_mono hQ'Q.vertexSet_mono, hd'⟩

/-- The three transaction sizes sufficient in the bounded-depth reduction. -/
def HasTruncationObstruction {V E : Type} (S : Society V E) : Prop :=
  ∃ P : Set (Graph V E),
    (P.ncard = 3 ∧ S.IsCrosscapTransaction P) ∨
    (P.ncard = 6 ∧ S.IsLeapTransaction P) ∨
    (P.ncard = 5 ∧ S.IsDoublecrossTransaction P)

private theorem truncation_boundary_nonempty_or_null {V E : Type} {S S' : Society V E}
    {N : Neighborhood V E} (hconn : S.IsKConnected 4) (h : S.IsComposition S' N) :
    S'.Ω.bar.Nonempty ∨ S'.G = ⊥ := by
  by_cases hb : S'.Ω.bar.Nonempty
  · exact Or.inl hb
  right
  have hsep := h.1
  have he : V(S'.G) ∩ V(N.G) = ∅ := h.2.2.2.symm.trans (not_nonempty_iff_eq_empty.mp hb)
  rcases eq_bot_or_vertexSet_nonempty S'.G with hnull | ⟨v, hv⟩
  · exact hnull
  have hneq : V(N.G) ≠ V(S.G) := by
    intro heq
    have hv' : v ∈ V(S.G) := hsep.1.1.vertexSet_mono hv
    have hh : v ∈ V(S'.G) ∩ V(N.G) := ⟨hv, heq.symm ▸ hv'⟩
    rw [he] at hh
    exact hh
  exact (hconn 0 (by decide) S'.G N.G ⟨hsep, by simp [he], hneq⟩).elim

private theorem truncation_or_crooked {V E : Type} (S : Society V E) (hconn : S.IsKConnected 4)
    {p : ℕ} (hp : 4 ≤ p) :
    (∃ P : Set (Graph V E), S.IsCrookedTransaction P ∧ P.ncard = p) ∨
      ∃ (S' : Society V E) (N : Neighborhood V E),
        S.IsComposition S' N ∧ N.IsRural ∧ S'.HasLinearDecompositionOfDepthLE (3 * p + 7) := by
  classical
  by_cases h : ∃ P : Set (Graph V E), S.IsCrookedTransaction P ∧ P.ncard = p
  · exact Or.inl h
  right
  have h₃ : S.IsKConnected 3 := fun q hq => hconn q (by omega)
  have h₄ : S.IsInternallyKConnected 4 := fun q hq A B hh => hconn q hq A B hh.1
  have hcrooked (P : Set (Graph V E)) (hP : S.IsCrookedTransaction P) : P.ncard ≠ p :=
    fun hn => h ⟨P, hP, hn⟩
  obtain ⟨S', N, hcomp, hrural, htrans⟩ :=
    (S.theorem_6_1_proof (p := p) (by omega) (by omega) h₃ h₄ hcrooked).1
  exact ⟨S', N, hcomp, hrural,
    S'.theorem_8_1_proof (truncation_boundary_nonempty_or_null hconn hcomp) (3 * p + 7) htrans⟩

/-- A planar truncation of bounded depth or a transaction of the prescribed
size. The sizes can be increased before extracting boundary-clean paths. -/
theorem truncation_or_transactions {V E : Type} (S : Society V E) (hconn : S.IsKConnected 4)
    {r s t : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) (ht : 4 ≤ t) :
    (∃ P : Set (Graph V E), (P.ncard = r ∧ S.IsCrosscapTransaction P) ∨
      (P.ncard = s ∧ S.IsLeapTransaction P) ∨ (P.ncard = t ∧ S.IsDoublecrossTransaction P)) ∨
      ∃ (S' : Society V E) (N : Neighborhood V E),
        S.IsComposition S' N ∧ N.IsRural ∧
          S'.HasLinearDecompositionOfDepthLE (3 * max 4 ((r - 1) * (2 * s + t - 7)) + 7) := by
  rcases truncation_or_crooked S hconn (p := max 4 ((r - 1) * (2 * s + t - 7)))
    (le_max_left _ _) with ⟨P, hP, hn⟩ | h
  · obtain ⟨Q, _, hQ⟩ := S.theorem_7_1_proof hr hs ht hP (hn ▸ le_max_right _ _)
    exact Or.inl ⟨Q, hQ⟩
  · exact Or.inr h

/-- Each crooked transaction path contributes two disjoint annular tails.
Their trimmed starting vertices form a linked outer set of twice the size
of the transaction. -/
theorem linked_outer_set_of_crooked {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N) (hrural : N.IsRural)
    {P : Set (Graph V E)} (hP : S.IsCrookedTransaction P) :
    ∃ X : Set V, N.IsLinked X ∧ X.ncard = 2 * P.ncard := by
  classical
  obtain ⟨_, _, hfence⟩ := hP.1
  let _ : Finite P := (Society.IsDisjointOmegaPathSet.finite S hfence.1).to_subtype
  have ht (Q : P) : ∃ L R : Graph V E, ∃ a b c d : V,
      L ≤ Q.val ∧ R ≤ Q.val ∧ Disjoint V(L) V(R) ∧
      a ∈ N.Ω.bar ∧ b ∈ N.Ω₀.bar ∧ c ∈ N.Ω.bar ∧ d ∈ N.Ω₀.bar ∧
      IsFromToPathWithEnds N.G L N.Ω.bar N.Ω₀.bar a b ∧
      IsFromToPathWithEnds N.G R N.Ω.bar N.Ω₀.bar c d := by
    obtain ⟨s, t, hQ⟩ := hfence.1.1 Q.val Q.property
    obtain ⟨u, hu, v, hv, _, L, _, R, hLQ, _, hRQ, hL, _, hR, _, _, hd, _, _⟩ :=
      exists_middle_subpath_in_composition hcomp hQ
        (forall_not_le_right_of_isCrookedTransaction hcomp hrural hP Q.val Q.property)
    obtain ⟨a, ha, b, hb, L', hL'L, hL'⟩ := hL.exists_isFromToPathWithEnds
      (hcomp.2.1.symm ▸ hQ.2.2.1) (hcomp.2.2.1.symm ▸ hu)
    obtain ⟨c, hc, d, hd', R', hR'R, hR'⟩ := hR.exists_isFromToPathWithEnds
      (hcomp.2.1.symm ▸ hQ.2.2.2) (hcomp.2.2.1.symm ▸ hv)
    exact ⟨L', R', a, b, c, d, hL'L.trans hLQ, hR'R.trans hRQ,
      hd.mono hL'L.vertexSet_mono hR'R.vertexSet_mono, ha, hb, hc, hd', hL', hR'⟩
  choose L R a b c d hL hR hd ha hb hc hdn hpL hpR using ht
  let Tail (i : P × Fin 2) := if i.2 = 0 then L i.1 else R i.1
  have htsp (i : P × Fin 2) : Tail i ≤ i.1.val := by
    change (if i.2 = 0 then L i.1 else R i.1) ≤ i.1.val
    split
    · exact hL i.1
    · exact hR i.1
  have htp (i : P × Fin 2) : ∃ u ∈ N.Ω.bar, ∃ v ∈ N.Ω₀.bar,
      IsFromToPathWithEnds N.G (Tail i) N.Ω.bar N.Ω₀.bar u v := by
    by_cases he : i.2 = 0
    · exact ⟨a i.1, ha i.1, b i.1, hb i.1, by simpa only [Tail, he, ite_true] using hpL i.1⟩
    · exact ⟨c i.1, hc i.1, d i.1, hdn i.1, by simpa only [Tail, he, ite_false] using hpR i.1⟩
  have htd : Pairwise fun i j => Disjoint V(Tail i) V(Tail j) := by
    rintro ⟨Q, i⟩ ⟨R', j⟩ hij
    by_cases he : Q = R'
    · subst R'
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hd Q
      · exact (hd Q).symm
      · exact (hij rfl).elim
    · exact (hfence.1.2 Q.property R'.property (fun h => he (Subtype.ext h))).mono
        (htsp (Q, i)).vertexSet_mono (htsp (R', j)).vertexSet_mono
  choose f hf g hg hp using htp
  have hfinj : Function.Injective f := by
    intro i j he
    by_contra hij
    exact Set.disjoint_left.mp (htd hij) (hp i).1.left_mem (he.symm ▸ (hp j).1.left_mem)
  let X := range f
  have hcard : X.ncard = Nat.card (P × Fin 2) := ncard_range_of_injective hfinj
  let e := (Finite.equivFinOfCardEq hcard.symm).symm
  refine ⟨X, ⟨range_subset_iff.mpr hf, fun i => Tail (e i), ?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨f (e i), mem_range_self _, g (e i), hg _, hp _⟩
  · intro i j hij
    exact htd (e.injective.ne hij)
  · rw [hcard, Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, Nat.mul_comm]

/-- In a rural composition of breadth at least 25, the configuration
alternative of the depth-79 truncation has only clean boundary paths.
The original society and its nest are retained in this alternative. -/
theorem clean_transactions_or_truncation {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hconn : S.IsKConnected 4) (hcomp : S.IsComposition S₀ N)
    (hrural : N.IsRural) (hnest : N.HasBreadthGe 25) :
    (∃ P : Set (Graph V E),
      ((P.ncard = 3 ∧ S.IsCrosscapTransaction P) ∨ (P.ncard = 6 ∧ S.IsLeapTransaction P) ∨
        (P.ncard = 5 ∧ S.IsDoublecrossTransaction P)) ∧
      (∀ Q ∈ P, Disjoint (pathInternalVerts S.G Q) S.Ω.bar)) ∨
    ∃ (S' : Society V E) (N' : Neighborhood V E),
      S.IsComposition S' N' ∧ N'.IsRural ∧ S'.HasLinearDecompositionOfDepthLE 79 := by
  rcases truncation_or_crooked S hconn (p := 24) (by decide) with ⟨P, hP, hpcard⟩ | h
  · have hpcard' : 20 ≤ P.ncard := by omega
    obtain ⟨X, hX, hcard⟩ := linked_outer_set_of_crooked hcomp hrural hP
    have hXcard : 48 ≤ X.ncard := by omega
    obtain ⟨P', hP', hcard', _, hclean⟩ := theorem_10_4_proof (p := 20)
      (by decide) (by decide) hnest hX hXcard hcomp hP hpcard'
    obtain ⟨Q, hsub, hQ⟩ := S.theorem_7_1_proof (r := 3) (s := 6) (t := 5)
      (by decide) (by decide) (by decide) hP' hcard'
    exact Or.inl ⟨Q, hQ, fun R hR => hclean R (hsub hR)⟩
  · exact Or.inr h

/-- Theorem 5.1 in transaction form with depth at most 67. -/
theorem kntwlarge_5_1 {V E : Type} (S : Society V E) (hconn : S.IsKConnected 4) :
    HasTruncationObstruction S ∨
      ∃ (S' : Society V E) (N : Neighborhood V E),
        S.IsComposition S' N ∧ N.IsRural ∧ S'.HasLinearDecompositionOfDepthLE 67 :=
  truncation_or_transactions S hconn (r := 3) (s := 6) (t := 5)
    (by decide) (by decide) (by decide)

end Paper2.ExtLinkages
