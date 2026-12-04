module

public import Paper2.ExtLinkages.TurtleForkRecovery
public import Paper2.ExtLinkages.TargetMinor
public import Paper2.ExtLinkages.LargeSocietyMinors
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.Section9

/-! Comb the opposite-leg fork, keeping a reserve of rings for its
possible exterior chord. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

/-- An opposite-leg fork with its seven leaves in clockwise order
forces a six-clique minor in a sufficiently deep nested society with
ordinary edge labels. -/
theorem opposite_leg_fork_minor_of_nested_labelled_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      (S : Society V (Sym2 V)),
      S.G ≤ Graph.ofSimpleGraph G → IsNestedSociety S L →
      (∃ fixed : Fin 10 → V, S.Ω.IsClockwiseSeq (List.ofFn fun i : Fin 7 => fixed (i.castAdd 3)) ∧
        oppositeLegForkTemplate.Placement fixed fixed ∧
        Nonempty (SubdivisionPaths S.G fixed oppositeLegForkTemplate.a oppositeLegForkTemplate.b)) →
      IsMinor (clique 6) S.G.toSimpleGraph := by
  have hleaves : ∀ i : Fin 10, i ∈ oppositeLegForkTemplate.leaves ↔ i.val < 7 := fun _ => Iff.rfl
  have cert : IsMinor (clique 6) (cappedCylinder (rails := 7) (junctions := 3)
      (List.ofFn fun e => (oppositeLegForkTemplate.a e, oppositeLegForkTemplate.b e))) := by
    rw [oppositeLegForkTemplate_edges]
    exact opposite_leg_fork_cylinder_certificate
  obtain ⟨u, hu, hcomb⟩ := target_minor_of_deep_nest_without_exterior_leaf_paths
    (m := 7) (j := 3) (r := 8) (F := clique 6) oppositeLegForkTemplate (Or.inl rfl) hleaves cert
  obtain ⟨v, hv, hrecovery⟩ := opposite_leg_fork_template_outer_dichotomy
  let depth := v + u + 2
  refine ⟨depth, by dsimp [depth]; omega, ?_⟩
  intro V _ G S hSG hnest ⟨fixed, hcw, hc, ⟨P⟩⟩
  by_cases hm : IsMinor (clique 6) S.G.toSimpleGraph
  · exact hm
  obtain ⟨T, N, ht, D, R, _, hR⟩ := hnest
  obtain ⟨U, hcomp, _⟩ := ht.exists_composition
  let f (i : Fin 7) := fixed (i.castAdd 3)
  have hf : range f ⊆ S.Ω.bar := by
    rintro _ ⟨i, rfl⟩
    exact hcw.2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let S' := S.restrictOmega (range f) hf
  obtain ⟨N', hcomp', _, D', R', hR'⟩ := nested_restrictOmega hcomp ⟨D, R, hR⟩ hf
  have hbar : S'.Ω.bar = range f := S.Ω.restrict_bar hf
  have hcw' : S'.Ω.IsClockwiseSeq (List.ofFn f) := by
    refine (S.Ω.isRestriction_restrict hf).isClockwiseSeq_iff.mpr ⟨?_, hcw⟩
    intro x hx
    exact (S.Ω.restrict_bar hf).symm ▸ List.mem_ofFn.mp hx
  let zero : Fin depth := ⟨0, by dsimp [depth]; omega⟩
  obtain ⟨pre⟩ := exists_cut_at_ring D' hR' zero
  obtain ⟨T', hpre, _, _, _⟩ := pre.compose hcomp'
  let idx : Fin (depth - (zero.val + 1)) := ⟨v, by dsimp [depth, zero]; omega⟩
  obtain ⟨reserve⟩ := exists_cut_at_ring pre.outerPresentation pre.outer_nest idx
  obtain ⟨T'', hout, _, _, _⟩ := reserve.compose hpre
  have hω : reserve.outer.Ω = S'.Ω := hout.2.1
  have hbreadth : u ≤ depth - (zero.val + 1) - (idx.val + 1) := by
    dsimp [depth, zero, idx]
    omega
  refine minor_toSimpleGraph_of_adj ?_ six_clique_has_neighbour (adj_of_labelled_shadow hSG)
  apply hcomb (S := S') (Ω := S'.Ω) hbreadth (labelled_le_own_shadow hSG) hout
    ⟨reserve.outerPresentation, _, reserve.outer_nest⟩ (Or.inl hω.symm)
    hcw' (hω.symm ▸ hbar) hc P
  intro c hc' Q J x y hJQ hJ hx hy
  have at_leaf (j : Fin 7) : c (j.castAdd 3) = fixed (j.castAdd 3) :=
    hc'.1 _ ((hleaves _).mpr j.isLt)
  have hle : S'.Ω.bar ⊆ range (fun j : Fin 7 => c (j.castAdd 3)) := by
    rw [hbar]
    rintro _ ⟨j, rfl⟩
    exact ⟨j, at_leaf j⟩
  have hword : S'.Ω.IsClockwiseSeq [c 0, c 1, c 2, c 3, c 4, c 5, c 6] := by
    have he : (fun j : Fin 7 => c (j.castAdd 3)) = f := funext at_leaf
    have hcw'' : S'.Ω.IsClockwiseSeq (List.ofFn fun j : Fin 7 => c (j.castAdd 3)) := he.symm ▸ hcw'
    have hl : (List.ofFn fun j : Fin 7 => c (j.castAdd 3)) = [c 0, c 1, c 2, c 3, c 4, c 5, c 6] := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    exact hl ▸ hcw''
  rcases hrecovery reserve (le_rfl : v ≤ idx.val) hpre pre.cut_disc.1 pre.outer_nest hword hle hc' Q with
    hminor | hno
  · exact (hm hminor).elim
  · exact hno hJQ hJ (hω ▸ hx) (hω ▸ hy)

end Paper2.ExtLinkages
