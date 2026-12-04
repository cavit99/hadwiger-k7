module

public import Paper2.ExtHT2018.CrossCycle
public import Paper2.ExtHT2018.CrossPromotion
public import Paper2.ExtHT2018.ProjectedCycle
public import Paper2.ExtHT2018.SegmentProjection

/-! Promote a cross whose feet admit a matching to the branch rim. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- A matching to four distinct carriers gives a cross minor on four
cyclically ordered branch vertices. -/
theorem exists_branch_cross_minor_of_matching [Finite U] [LinearOrder U]
    (M : Subdivision F G) {C : F.Subgraph} (hC : IsCircuit C)
    (f : Fin 4 ↪ V) (hface : ∀ i, f i ∈ (M.image C).verts)
    (hcyc : CyclicFour (M.image C) (f 0) (f 1) (f 2) (f 3))
    (A : Fin 4 → Set U) (g : Fin 4 ↪ U)
    (hA : ∀ i, M.Carrier (f i) (A i)) (hg : ∀ i, g i ∈ A i)
    (p : G.Walk (f 0) (f 2)) (q : G.Walk (f 1) (f 3)) (hp : p.IsPath) (hq : q.IsPath)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = f 0 ∨ t = f 2)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = f 1 ∨ t = f 3)
    (hpq : p.support.Disjoint q.support) :
    ∃ g' : Fin 4 ↪ U, CyclicFour C (g' 0) (g' 1) (g' 2) (g' 3) ∧
      IsMinor (addEdge (addEdge F (g' 0) (g' 2)) (g' 1) (g' 3)) G := by
  classical
  have hTop := M.image_le_top C
  let t (i : Fin 4) : (M.image ⊤).verts := ⟨f i,hTop.1 (hface i)⟩
  obtain ⟨g',cut,hg',hc⟩ := M.exists_ordered_cuts_of_matching f A g hA hg
  obtain ⟨N,hN,hpart⟩ := M.exists_minorModel_of_segmentCuts cut
  obtain ⟨P,hP,hbranch,hside⟩ := M.exists_tracked_projection_of_segmentCuts cut
  have pins (i : Fin 4) : P.project (t i) = g' i ∧ f i ∈ N.bag (g' i) := by
    have h := hA i
    have hgi := hg' i
    generalize hB : A i = B at h hgi
    cases h with
    | branch a he =>
      have ha : g' i = a := hgi
      have ht : t i = ⟨M.branch a,Or.inl ⟨a,trivial,rfl⟩⟩ := Subtype.ext he
      exact ⟨ht.symm ▸ ha.symm ▸ hbranch a,he.symm ▸ ha.symm ▸ (hN a).1⟩
    | @segment a b e he ha hb =>
      have atFront {a b : U} (h : F.Adj a b) (hab : a < b) (ha : A i = {a,b}) (hown : g' i = a) :
          P.project (t i) = g' i ∧ f i ∈ N.bag (g' i) := by
        have hm := (hc h hab i ha).1 hown
        exact ⟨((hside h hab (t i)).1 hm).trans hown.symm,hown.symm ▸ (hpart h hab).1 hm⟩
      have atBack {a b : U} (h : F.Adj a b) (hab : a < b) (ha : A i = {a,b}) (hown : g' i = b) :
          P.project (t i) = g' i ∧ f i ∈ N.bag (g' i) := by
        have hm := (hc h hab i ha).2 hown
        exact ⟨((hside h hab (t i)).2 hm).trans hown.symm,hown.symm ▸ (hpart h hab).2 hm⟩
      rcases lt_or_gt_of_ne e.ne with hab | hba
      · exact hgi.elim (atFront e hab hB) (atBack e hab hB)
      · have hAB : ({a,b} : Set U) = {b,a} := by ext z; simp [or_comm]
        exact hgi.elim (atBack e.symm hba (hB.trans hAB)) (atFront e.symm hba (hB.trans hAB))
  have hlabels (i : Fin 4) : P.project (t i) = g' i := (pins i).1
  have hne {i j : Fin 4} (h : i ≠ j) : P.project (t i) ≠ P.project (t j) := by
    rw [hlabels,hlabels]
    exact g'.injective.ne h
  have hcyc' : CyclicFour (M.relativeImage C) (t 0) (t 1) (t 2) (t 3) :=
    hcyc.comap_inclusion hTop (t 0).property (t 1).property (t 2).property (t 3).property
  have hcyc'' := P.cyclicFour_project_of_tracks hC (hP C) hcyc'
    (hne (by decide : (0 : Fin 4) ≠ 1)) (hne (by decide : (1 : Fin 4) ≠ 2))
    (hne (by decide : (2 : Fin 4) ≠ 3)) (hne (by decide : (3 : Fin 4) ≠ 0))
  refine ⟨g',by simpa only [hlabels] using hcyc'',?_⟩
  exact M.isMinor_add_cross_of_pinned_feet N (fun a => (hN a).2)
    (pins 0).2 (pins 1).2 (pins 2).2 (pins 3).2
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 2)) (f.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    p q hp hq hpS hqS hpq

end Paper2.Surfaces.HegdeThomas.Subdivision
