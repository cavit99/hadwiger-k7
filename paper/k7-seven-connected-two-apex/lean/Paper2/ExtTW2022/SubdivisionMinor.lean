module

public import Paper2.Surfaces.LocallyPlanar
public import Paper2.Surfaces.TWRendition

public section

namespace Paper2.ExtTW2022

open Set SimpleGraph Paper2.Surfaces

/-- Each subdividing path donates its internal vertices to its smaller
endpoint. The resulting connected branch sets give the minor. -/
theorem isMinor_of_subdivision {V W : Type} [LinearOrder W] {G : SimpleGraph V}
    {H : SimpleGraph W} (M : HegdeThomas.Subdivision H G) : IsMinor H G := by
  let bag (u : W) : Set V := {M.branch u} ∪
    {z | ∃ v, ∃ h : H.Adj u v, u < v ∧ z ∈ (M.path h).dropLast.support}
  have hNil {u v : W} (h : H.Adj u v) : ¬ (M.path h).Nil :=
    fun hn => h.ne (M.branch.injective hn.eq)
  have hPrefix {u v : W} (h : H.Adj u v) :
      ∀ z ∈ (M.path h).dropLast.support, z ∈ (M.path h).support ∧ z ≠ M.branch v := by
    intro z hz
    have hSupport := (M.path h).support_dropLast_concat (hNil h)
    have hNodup := (M.isPath h).support_nodup
    rw [← hSupport] at hNodup ⊢
    exact ⟨List.mem_append_left _ hz, fun he =>
      (List.nodup_append.mp hNodup).2.2 _ hz _ (by simp) he⟩
  have hBranch {u a : W} (hz : M.branch a ∈ bag u) : a = u := by
    rcases hz with he | ⟨v, h, _, hz⟩
    · exact M.branch.injective he
    · rcases M.no_inner_branch h a (hPrefix h _ hz).1 with ha | rfl
      · exact ha
      · exact ((hPrefix h _ hz).2 rfl).elim
  have hRoot (u : W) : M.branch u ∈ bag u := Or.inl rfl
  have hDisjoint : Pairwise fun u v => Disjoint (bag u) (bag v) := by
    intro u v huv
    refine Set.disjoint_left.mpr (fun z hu hv => ?_)
    rcases hu with he | ⟨x, hx, hux, hz₁⟩
    · exact huv (hBranch (show M.branch u ∈ bag v from he ▸ hv))
    rcases hv with he | ⟨y, hy, hvy, hz₂⟩
    · exact huv (hBranch (show M.branch v ∈ bag u from he ▸ Or.inr ⟨x, hx, hux, hz₁⟩)).symm
    have hEdges : s(u, x) ≠ s(v, y) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨he, he'⟩
      · exact huv he
      · exact (lt_asymm hux (he.symm ▸ he'.symm ▸ hvy))
    obtain ⟨a, rfl, _, _⟩ := M.disjoint_paths hx hy hEdges z
      (hPrefix hx _ hz₁).1 (hPrefix hy _ hz₂).1
    exact huv ((hBranch (Or.inr ⟨x, hx, hux, hz₁⟩)).symm.trans
      (hBranch (Or.inr ⟨y, hy, hvy, hz₂⟩)))
  have hContact {u v : W} (h : H.Adj u v) (hlt : u < v) :
      ∃ x ∈ bag u, ∃ y ∈ bag v, G.Adj x y :=
    ⟨(M.path h).penultimate, Or.inr ⟨v, h, hlt, (M.path h).dropLast.end_mem_support⟩,
      M.branch v, hRoot v, (M.path h).adj_penultimate (hNil h)⟩
  refine ⟨{ bag := bag, connected := ?_, disjoint := hDisjoint, contact := ?_ }⟩
  · intro u
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨M.branch u, hRoot u⟩, ?_⟩
    rintro ⟨z, he | ⟨v, h, hlt, hz⟩⟩
    · have he' : (⟨z, Or.inl he⟩ : bag u) = ⟨M.branch u, hRoot u⟩ := Subtype.ext he
      rw [he']
    · let p := (M.path h).dropLast
      let f := G.induceHomOfLE (show twWalkVertices p ⊆ bag u from
        fun _ hz => Or.inr ⟨v, h, hlt, hz⟩)
      exact (p.connected_induce_support.preconnected ⟨_, p.start_mem_support⟩ ⟨z, hz⟩).map f.toHom
  · intro u v h
    rcases lt_or_gt_of_ne h.ne with hlt | hgt
    · exact hContact h hlt
    · obtain ⟨y, hy, x, hx, hadj⟩ := hContact h.symm hgt
      exact ⟨x, hx, y, hy, hadj.symm⟩

end Paper2.ExtTW2022
