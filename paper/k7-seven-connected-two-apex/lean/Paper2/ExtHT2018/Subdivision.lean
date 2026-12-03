module

public import Paper2.HandoffRouting
public import Paper2.Surfaces.LocallyPlanar

/-! Contracting the segments of a subdivision while retaining its branch vertices. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

namespace Subdivision

private def route (M : Subdivision F G) {u v : U} (h : F.Adj u v) :
    ConnectingPath G {M.branch u} {M.branch v} :=
  ⟨M.branch u, M.branch v, rfl, rfl, M.path h, M.isPath h⟩

private def routedModel [LinearOrder U] (M : Subdivision F G) : RoutedModel F G where
  region u := {M.branch u}
  connected u := by
    simp
  disjoint u v huv := Set.disjoint_singleton.mpr (M.branch.injective.ne huv)
  path := fun {_ _} _ h => M.route h
  clean := by
    intro u v _ h w
    rw [Set.disjoint_left]
    rintro x ⟨hx, hu, hv⟩ (rfl : x = M.branch w)
    exact (M.no_inner_branch h w hx).elim (fun e => hu (congrArg M.branch e))
      (fun e => hv (congrArg M.branch e))
  independent := by
    intro u v x y huv hxy h h' hux
    rw [Set.disjoint_left]
    rintro z ⟨hz, hzu, hzv⟩ ⟨hz', _, _⟩
    have hne : s(u, v) ≠ s(x, y) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux rfl
      · exact (lt_asymm huv hxy)
    obtain ⟨a, rfl, ha, _⟩ := M.disjoint_paths h h' hne z hz hz'
    exact ha.elim (fun e => hzu (congrArg M.branch e)) (fun e => hzv (congrArg M.branch e))

/-- Contract each segment towards its earlier branch vertex. Every bag
lies in the subdivision image and retains its branch vertex. -/
theorem exists_minorModel_ordered [LinearOrder U] (M : Subdivision F G) :
    ∃ N : MinorModel F G,
      (∀ u, M.branch u ∈ N.bag u ∧ N.bag u ⊆ (M.image ⊤).verts) ∧
      ∀ ⦃u v⦄ (h : F.Adj u v), u < v → ∀ x ∈ (M.path h).support,
        x ≠ M.branch v → x ∈ N.bag u := by
  refine ⟨(M.routedModel).toMinorModel, fun u => ⟨Or.inl rfl, ?_⟩, ?_⟩
  · rintro x (rfl | ⟨v, _, h, hx⟩)
    · exact Or.inl ⟨u, trivial, rfl⟩
    · exact Or.inr ⟨u, v, h, hx.1⟩
  · intro u v h huv x hx hne
    by_cases he : x = M.branch u
    · exact Or.inl he
    · exact Or.inr ⟨v, huv, h, hx, he, hne⟩

theorem exists_minorModel [Finite U] (M : Subdivision F G) :
    ∃ N : MinorModel F G, ∀ u, M.branch u ∈ N.bag u ∧ N.bag u ⊆ (M.image ⊤).verts := by
  let _ : LinearOrder U := LinearOrder.lift' (Finite.equivFin U) (Finite.equivFin U).injective
  obtain ⟨N, hN, _⟩ := M.exists_minorModel_ordered
  exact ⟨N, hN⟩

theorem isMinor [Finite U] (M : Subdivision F G) : IsMinor F G :=
  let ⟨N, _⟩ := M.exists_minorModel
  ⟨N⟩

end Subdivision

end Paper2.Surfaces.HegdeThomas
