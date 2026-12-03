module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Section6c
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section8

/-! The bounded-depth truncation step in Kawarabayashi–Norine–Thomas–Wollan,
Theorem 5.1 (arXiv:1203.2192). The three configurations are represented by
the corresponding transactions of Graph Minors IX. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09 GraphMinor.GM09.Society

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

/-- Theorem 5.1 in transaction form. The truncation in the last alternative
has depth at most 67. -/
theorem kntwlarge_5_1 {V E : Type} (S : Society V E) (hconn : S.IsKConnected 4) :
    HasTruncationObstruction S ∨
      ∃ (S' : Society V E) (N : Neighborhood V E),
        S.IsComposition S' N ∧ N.IsRural ∧ S'.HasLinearDecompositionOfDepthLE 67 := by
  classical
  by_cases h : ∃ P : Set (Graph V E), S.IsCrookedTransaction P ∧ P.ncard = 20
  · obtain ⟨P, hP, hn⟩ := h
    obtain ⟨Q, _, hQ⟩ := S.theorem_7_1_proof (r := 3) (s := 6) (t := 5)
      (by decide) (by decide) (by decide) hP (by rw [hn])
    exact Or.inl ⟨Q, hQ⟩
  right
  have h₃ : S.IsKConnected 3 := fun q hq => hconn q (by omega)
  have h₄ : S.IsInternallyKConnected 4 := fun q hq A B h => hconn q hq A B h.1
  have hcrooked (P : Set (Graph V E)) (hP : S.IsCrookedTransaction P) : P.ncard ≠ 20 :=
    fun hn => h ⟨P, hP, hn⟩
  obtain ⟨S', N, hcomp, hrural, htrans⟩ :=
    (S.theorem_6_1_proof (p := 20) (by decide) (by decide) h₃ h₄ hcrooked).1
  exact ⟨S', N, hcomp, hrural,
    S'.theorem_8_1_proof (truncation_boundary_nonempty_or_null hconn hcomp) 67 htrans⟩

end Paper2.ExtLinkages
