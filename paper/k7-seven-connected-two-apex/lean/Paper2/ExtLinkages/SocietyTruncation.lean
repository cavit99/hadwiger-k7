module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Section6c
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section3a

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

/-- A planar truncation of bounded depth or a transaction of the prescribed
size. The sizes can be increased before extracting boundary-clean paths. -/
theorem truncation_or_transactions {V E : Type} (S : Society V E) (hconn : S.IsKConnected 4)
    {r s t : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) (ht : 4 ≤ t) :
    (∃ P : Set (Graph V E), (P.ncard = r ∧ S.IsCrosscapTransaction P) ∨
      (P.ncard = s ∧ S.IsLeapTransaction P) ∨ (P.ncard = t ∧ S.IsDoublecrossTransaction P)) ∨
      ∃ (S' : Society V E) (N : Neighborhood V E),
        S.IsComposition S' N ∧ N.IsRural ∧
          S'.HasLinearDecompositionOfDepthLE (3 * max 4 ((r - 1) * (2 * s + t - 7)) + 7) := by
  classical
  let p := max 4 ((r - 1) * (2 * s + t - 7))
  have hp : 4 ≤ p := le_max_left _ _
  by_cases h : ∃ P : Set (Graph V E), S.IsCrookedTransaction P ∧ P.ncard = p
  · obtain ⟨P, hP, hn⟩ := h
    obtain ⟨Q, _, hQ⟩ := S.theorem_7_1_proof hr hs ht hP (hn ▸ le_max_right _ _)
    exact Or.inl ⟨Q, hQ⟩
  right
  have h₃ : S.IsKConnected 3 := fun q hq => hconn q (by omega)
  have h₄ : S.IsInternallyKConnected 4 := fun q hq A B hh => hconn q hq A B hh.1
  have hcrooked (P : Set (Graph V E)) (hP : S.IsCrookedTransaction P) : P.ncard ≠ p :=
    fun hn => h ⟨P, hP, hn⟩
  obtain ⟨S', N, hcomp, hrural, htrans⟩ :=
    (S.theorem_6_1_proof (p := p) (by omega) (by omega) h₃ h₄ hcrooked).1
  exact ⟨S', N, hcomp, hrural,
    S'.theorem_8_1_proof (truncation_boundary_nonempty_or_null hconn hcomp) (3 * p + 7) htrans⟩

/-- Theorem 5.1 in transaction form with depth at most 67. -/
theorem kntwlarge_5_1 {V E : Type} (S : Society V E) (hconn : S.IsKConnected 4) :
    HasTruncationObstruction S ∨
      ∃ (S' : Society V E) (N : Neighborhood V E),
        S.IsComposition S' N ∧ N.IsRural ∧ S'.HasLinearDecompositionOfDepthLE 67 :=
  truncation_or_transactions S hconn (r := 3) (s := 6) (t := 5)
    (by decide) (by decide) (by decide)

end Paper2.ExtLinkages
