module

public import GraphMinor.GM11.Defs
import GraphMinor.GM11.Walks
import Mathlib.Topology.LocallyFinite

public section

namespace Paper2.ExtTW2022

open GraphMinor Surface Set

/-- Homotopies of the closed edges of a finite drawing combine into a
homotopy of its circle parameterization when they fix the incident
vertices. The resulting curve lies in the target carrier. -/
theorem exists_homotopic_curve_of_edge_homotopies {S : Type} [TopologicalSpace S] [T2Space S]
    (B : Drawing S) (e : Circle ≃ₜ B.U) {X Y : Set S} (hV : B.V ⊆ X ∩ Y)
    (hEdge : ∀ A ∈ B.E, ∃ H : C((closure A) × unitInterval, S),
      (∀ p, H p ∈ X) ∧ (∀ z : closure A, H (z, 0) = z.val) ∧
      (∀ z : closure A, H (z, 1) ∈ Y) ∧
      ∀ z : closure A, z.val ∈ B.V → ∀ t, H (z, t) = z.val) :
    ∃ φ : C(Circle, S), range φ ⊆ Y ∧ ClosedCurvesHomotopicIn X
      ⟨fun z => (e z).val, continuous_subtype_val.comp e.continuous⟩ φ := by
  classical
  let : Finite B.E := B.finite_edges.to_subtype
  choose G hGX hG₀ hG₁ hFix using fun A : B.E => hEdge A.val A.property
  let P := B.U × unitInterval
  let closedEdge (A : B.E) : Set P := {p | p.1.val ∈ closure A.val}
  let H (p : P) : S := if h : ∃ A : B.E, p ∈ closedEdge A then
    G h.choose (⟨p.1.val, h.choose_spec⟩, p.2) else p.1.val
  have hAtVertex (p : P) (hp : p.1.val ∈ B.V) : H p = p.1.val := by
    dsimp only [H]
    split
    · rename_i h
      exact hFix h.choose _ hp _
    · rfl
  have hAtEdge (A : B.E) (p : P) (hp : p ∈ closedEdge A) :
      H p = G A (⟨p.1.val, hp⟩, p.2) := by
    dsimp only [H]
    split
    · rename_i h
      by_cases he : h.choose = A
      · subst A
        rfl
      · have hv : p.1.val ∈ B.V := by
          by_contra hv
          apply he
          apply Subtype.ext
          have h1 : p.1.val ∈ closure h.choose.val \ B.V := ⟨h.choose_spec, hv⟩
          have h2 : p.1.val ∈ closure A.val \ B.V := ⟨hp, hv⟩
          rw [B.closure_diff_V h.choose.property] at h1
          rw [B.closure_diff_V A.property] at h2
          exact B.edge_eq_of_mem h.choose.property A.property h1 h2
        exact (hFix h.choose _ hv _).trans (hFix A ⟨p.1.val, hp⟩ hv p.2).symm
    · rename_i h
      exact (h ⟨A, hp⟩).elim
  let patch : Option B.E → Set P
    | none => {p | p.1.val ∈ B.V}
    | some A => closedEdge A
  have hCover (p : P) : p.1.val ∈ B.V ∨ ∃ A : B.E, p ∈ closedEdge A := by
    by_cases hv : p.1.val ∈ B.V
    · exact Or.inl hv
    · obtain ⟨A, hA, hp⟩ := B.exists_edge_of_mem p.1.property hv
      exact Or.inr ⟨⟨A, hA⟩, subset_closure hp⟩
  have hPatchCover : (⋃ i, patch i) = univ := by
    refine eq_univ_of_univ_subset fun p _ => ?_
    rcases hCover p with hv | ⟨A, hA⟩
    · exact mem_iUnion.mpr ⟨none, hv⟩
    · exact mem_iUnion.mpr ⟨some A, hA⟩
  have hClosed : ∀ i, IsClosed (patch i) := by
    intro i
    cases i with
    | none => exact B.finite_V.isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    | some A => exact isClosed_closure.preimage (continuous_subtype_val.comp continuous_fst)
  have hOnPatch : ∀ i, ContinuousOn H (patch i) := by
    intro i
    cases i with
    | none =>
      exact (continuous_subtype_val.comp continuous_fst).continuousOn.congr
        (fun p hp => hAtVertex p hp)
    | some A =>
      rw [continuousOn_iff_continuous_domRestrict]
      let f (p : patch (some A)) : (closure A.val) × unitInterval :=
        (⟨p.val.1.val, p.property⟩, p.val.2)
      have hF : Continuous f := by
        apply Continuous.prodMk
        · exact ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).subtype_mk _
        · exact continuous_snd.comp continuous_subtype_val
      have heq : (patch (some A)).domRestrict H = G A ∘ f := funext fun p => hAtEdge A p.val p.property
      rw [heq]
      exact (G A).continuous.comp hF
  have hHC : Continuous H :=
    (locallyFinite_of_finite patch).continuous hPatchCover hClosed hOnPatch
  let Ψ : C(Circle × unitInterval, S) := ⟨fun p => H (e p.1, p.2),
    hHC.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let φ : C(Circle, S) := ⟨fun z => Ψ (z, 1), Ψ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hImage (p : P) : H p ∈ X := by
    rcases hCover p with hv | ⟨A, hA⟩
    · rw [hAtVertex p hv]
      exact (hV hv).1
    · rw [hAtEdge A p hA]
      exact hGX A _
  have hStart (z : B.U) : H (z, 0) = z.val := by
    rcases hCover (z, 0) with hv | ⟨A, hA⟩
    · exact hAtVertex (z, 0) hv
    · exact (hAtEdge A (z, 0) hA).trans (hG₀ A _)
  have hEnd (z : B.U) : H (z, 1) ∈ Y := by
    rcases hCover (z, 1) with hv | ⟨A, hA⟩
    · rw [hAtVertex (z, 1) hv]
      exact (hV hv).2
    · rw [hAtEdge A (z, 1) hA]
      exact hG₁ A _
  refine ⟨φ, ?_, Ψ, fun p => hImage (e p.1, p.2), fun z => hStart (e z), fun _ => rfl⟩
  intro w hw
  obtain ⟨z, hz⟩ := hw
  rw [← hz]
  exact hEnd (e z)

end Paper2.ExtTW2022
