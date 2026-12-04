module

public import Paper2.HighTangle.SubcubicLift

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {C R V : Type}

/-- Lift the unmarked subcubic collar of a planted receiver to a literal
subdivision, retaining the marked receiver branch sets. At each collar
leaf adjacent to a receiver vertex, prescribe the actual contact as the
leaf root. This keeps both separating cycles and marked bags available in
the original host. -/
theorem receiver_collar_subdivision [Finite C] [LinearOrder C]
    {H : SimpleGraph (C ⊕ R)} {G : SimpleGraph V} (M : MinorModel H G)
    (degree : ∀ u : C, Paper2.degree (H.comap Sum.inl) u ≤ 3)
    (nonisolated : ∀ u : C, ∃ v, (H.comap Sum.inl).Adj u v)
    (L : Set C) (target : L → R)
    (leaves : ∀ l : L, Paper2.degree (H.comap Sum.inl) l.val ≤ 1)
    (attach : ∀ l : L, H.Adj (.inl l.val) (.inr (target l))) :
    ∃ S : TemplateSubdivision (H.comap Sum.inl) G,
      (∀ x : C, ∀ r : R, S.vertex x ∉ M.bag (Sum.inr r)) ∧
      (∀ e z, z ∈ (S.path e).support → ∀ r : R, z ∉ M.bag (Sum.inr r)) ∧
      ∀ l : L, ∃ v ∈ M.bag (Sum.inr (target l)), G.Adj (S.vertex l.val) v := by
  classical
  let K : SimpleGraph C := H.comap Sum.inl
  let F : MinorModel K G := {
    bag := fun i => M.bag (Sum.inl i)
    connected := fun i => M.connected (Sum.inl i)
    disjoint := fun _ _ e => M.disjoint (fun h => e (Sum.inl.inj h))
    contact := fun {_ _} e => M.contact e }
  choose root hroot port hport edge using fun l => M.contact (attach l)
  obtain ⟨S, hS, hpath⟩ := subcubic_subdivision_with_leaf_roots F degree L root hroot leaves
  have avoid (e : TemplateEdge K) (z : V) (hz : z ∈ (S.path e).support) (r : R) :
      z ∉ M.bag (Sum.inr r) := by
    intro hr
    obtain hl | hright := hpath e z hz
    · exact disjoint_left.1 (M.disjoint Sum.inl_ne_inr) hl hr
    · exact disjoint_left.1 (M.disjoint Sum.inl_ne_inr) hright hr
  refine ⟨S, ?_, avoid, fun l => ⟨port l, hport l, (hS l).symm ▸ edge l⟩⟩
  intro x r
  obtain ⟨y, e⟩ := nonisolated x
  by_cases h : x < y
  · let e' : TemplateEdge K := ⟨(x, y), h, e⟩
    exact avoid e' _ (S.path e').start_mem_support r
  · have h' : y < x := lt_of_le_of_ne (le_of_not_gt h) e.ne.symm
    let e' : TemplateEdge K := ⟨(y, x), h', e.symm⟩
    exact avoid e' _ (S.path e').end_mem_support r

end Paper2.HighTangle
