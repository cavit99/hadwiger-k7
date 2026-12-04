module

public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
public import Paper2.ExtLinkages.SimpleSocieties
import Paper2.RootedRings

/-! Place the minor models from the simple edge-labelled society
arguments in the vertex subtype of the original society graph. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

/-- An ambient simple model with no isolated model vertices can be
placed in the underlying simple graph of a graph carrying its edges. -/
theorem minor_toSimpleGraph_of_adj {U V E : Type} {F : SimpleGraph U}
    {G : SimpleGraph V} {H : Graph V E}
    (hFG : IsMinor F G) (hne : ∀ u, ∃ v, F.Adj u v)
    (hGH : ∀ ⦃x y⦄, G.Adj x y → H.Adj x y) : IsMinor F H.toSimpleGraph := by
  obtain ⟨M⟩ := hFG
  have hV : ∀ i, M.bag i ⊆ V(H) := by
    intro i x hx
    obtain ⟨j, hij⟩ := hne i
    obtain ⟨u, hu, v, _, huv⟩ := M.contact hij
    obtain ⟨p⟩ := (M.connected i).preconnected ⟨x, hx⟩ ⟨u, hu⟩
    cases p with
    | nil => exact (hGH huv).left_mem
    | cons h p =>
      exact (hGH (show G.Adj x _ from h)).left_mem
  have hle : G.induce V(H) ≤ H.toSimpleGraph := by
    intro u v huv
    have ha : G.Adj u.val v.val := huv
    exact ⟨fun he => ha.ne (congrArg Subtype.val he), hGH ha⟩
  exact ⟨widenMinorModel hle (M.induceHost V(H) hV)⟩

/-- A graph with ordinary edge labels embeds in the simple graph
defined by those labels on the ambient vertex type. -/
theorem labelled_le_own_shadow {V : Type} {G : SimpleGraph V} {H : Graph V (Sym2 V)}
    (hH : H ≤ Graph.ofSimpleGraph G) :
    H ≤ Graph.ofSimpleGraph (fromEdgeSet E(H)) := by
  refine ⟨subset_univ _, ?_⟩
  intro e x y he
  have h := he.mono hH
  rw [Graph.ofSimpleGraph_isLink] at h ⊢
  obtain ⟨rfl, hab⟩ := h
  exact ⟨rfl, (fromEdgeSet_adj _).mpr ⟨he.edge_mem, (show G.Adj x y from hab).ne⟩⟩

/-- Adjacency in the ambient graph of ordinary edge labels lifts to
adjacency in the labelled graph. -/
theorem adj_of_labelled_shadow {V : Type} {G : SimpleGraph V} {H : Graph V (Sym2 V)}
    (hH : H ≤ Graph.ofSimpleGraph G) ⦃x y : V⦄
    (hxy : (fromEdgeSet E(H)).Adj x y) : H.Adj x y := by
  obtain ⟨a, b, h⟩ := H.exists_isLink_of_mem_edgeSet ((fromEdgeSet_adj _).mp hxy).1
  have hg := h.mono hH
  rw [Graph.ofSimpleGraph_isLink] at hg
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.mp hg.1
  · exact ⟨_, h₁.symm ▸ h₂.symm ▸ h⟩
  · exact ⟨_, h₁.symm ▸ h₂.symm ▸ h.symm⟩

theorem six_clique_has_neighbour : ∀ i : Fin 6, ∃ j, (clique 6).Adj i j := by
  have h : ∀ i : Fin 6, i ≠ i + 1 := by decide
  exact fun i => ⟨i + 1, h i⟩

/-- The three-crossed-paths and gridlet cases on the nested-society
interface, for finite vertex types and simple edge labels. -/
theorem crossed_paths_or_gridlet_minor_of_nested_labelled_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      (S : Society V (Sym2 V)),
      S.G ≤ Graph.ofSimpleGraph G → IsNestedSociety S L →
      (HasThreeCrossedPaths S ∨ HasGridlet S) → IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨L₁, hL₁, hc⟩ := three_crossed_paths_minor_of_deep_nest
  obtain ⟨L₂, _, hg⟩ := gridlet_minor_of_deep_nest
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro V _ G S hSG ⟨U, N, hUN, D, C, _, hnest⟩ h
  obtain ⟨T, hcomp, _⟩ := hUN.exists_composition
  refine minor_toSimpleGraph_of_adj ?_ six_clique_has_neighbour (adj_of_labelled_shadow hSG)
  have hl := labelled_le_own_shadow hSG
  rcases h with ⟨a, b, P, hcw, hbump, hd⟩ | ⟨a, b, P, hcw, hbump, hd⟩
  · exact hc a b (le_max_left _ _) hl hcomp ⟨D, C, hnest⟩
      (fun i => hcomp.2.1.symm ▸ (hbump i).1.2.2.1)
      (fun i => hcomp.2.1.symm ▸ (hbump i).1.2.2.2) (fun i => (hbump i).1.2.1)
      (hcomp.2.1.symm ▸ three_crossings_of_clockwise hcw) ⟨P, fun i => (hbump i).1.1, hd⟩
  · exact hg a b P (le_max_right _ _) hl hcomp ⟨D, C, hnest⟩ hcw (fun i => (hbump i).1) hd


/-- The three-crossed-paths and gridlet minor theorems hold for arbitrary
edge labels on a finite ambient vertex type. -/
theorem crossed_paths_or_gridlet_minor_of_nested_finite_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} [Finite V] (S : Society V E),
      IsNestedSociety S L → (HasThreeCrossedPaths S ∨ HasGridlet S) →
        IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨L, hL, hm⟩ := crossed_paths_or_gridlet_minor_of_nested_labelled_society
  refine ⟨L + 2, by omega, ?_⟩
  intro V E _ S hn h
  have ho : HasSocietyObstructionOriented S :=
    h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
  have hsimple := simpleSociety_nested_of_oriented_obstruction hn ho
  have hminor := hm (simpleSociety S) (simpleSocietyGraph_le S.G) hsimple
    (h.imp three_crossed_paths_simpleSociety gridlet_simpleSociety)
  change IsMinor (clique 6) (simpleSocietyGraph S.G).toSimpleGraph at hminor
  rwa [simpleSocietyGraph_toSimpleGraph] at hminor

end Paper2.ExtLinkages
