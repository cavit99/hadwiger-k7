import C21.Linkage
import C21.SixConnectivity

/-! Disjoint anticomplete heavy five-fragments in a minimum counterexample.
The path packing stays outside both open fragments. -/

namespace C21.Graph.HeavyLinkage

open RootedSeparation FragmentEnd FragmentEnd.Region
open Linkage

variable {G : Graph} {A B : Finset (Fin G.n)}

theorem exterior_light (h : ProperFiveFragment G A) (heavy : 2 ≤ density G A)
    (helpers : RootedHelpers) (extract : SmallRootExtraction) (reduction : MaximalReduction)
    (minimal : MinBad 7 G) : Light G (A ∪ G.boundary A)ᶜ := by
  classical
  obtain ⟨P,hA,hS,_⟩ := SixConnectivity.realize A h
  have inc : (A ∪ G.boundary A)ᶜ ⊆ P.openSide true := by
    intro x hx
    have na : x ∉ A := fun m => Finset.mem_compl.mp hx (Finset.mem_union_left _ m)
    have ns : x ∉ G.boundary A := fun m => Finset.mem_compl.mp hx (Finset.mem_union_right _ m)
    rw [← hA] at na
    rw [← hS] at ns
    change x ∉ P.toCut.part (shore false) at na
    change x ∈ P.toCut.part (shore true)
    simp only [mem_part] at na ns ⊢
    cases e : P.region x with
    | separator => exact (ns e).elim
    | shore b => cases b <;> simp_all
  have light := opposite_light P helpers extract reduction minimal false (hA ▸ heavy)
  exact fun Z hz => light Z (Finset.Subset.trans hz inc)

private theorem disjointBoundary (sep : G.Separated A B) : Disjoint (G.boundary A) B := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hb
  obtain ⟨_,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp hx
  exact sep.2 _ ha _ hb e

private theorem separated_symm (sep : G.Separated A B) : G.Separated B A :=
  ⟨sep.1.symm, fun _ hb _ ha e => sep.2 _ ha _ hb e.symm⟩

theorem inside_exterior (sep : G.Separated A B) : B ⊆ (A ∪ G.boundary A)ᶜ := by
  intro x hb
  exact Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim
    (fun t => Finset.disjoint_left.mp sep.1 t hb)
    (fun t => Finset.disjoint_left.mp (disjointBoundary sep) t hb))

private theorem boundary_middle (sep : G.Separated A B) : G.boundary A ⊆ (A ∪ B)ᶜ := by
  intro x hs
  exact Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim
    ((mem_vertexBoundary _ _ _).mp hs).1 (Finset.disjoint_left.mp (disjointBoundary sep) hs))

private theorem labelled_side {r : Fin 5 ↪ Fin G.n} (hr : rootSet r = G.boundary A) :
    Side G r A := by
  constructor
  · rw [hr]
    exact Finset.disjoint_left.mpr (fun {x} ha hs => ((mem_vertexBoundary _ _ _).mp hs).1 ha)
  · rw [hr]

private theorem density_for_roots (h : ProperFiveFragment G A) (heavy : 2 ≤ density G A)
    (r : Fin 5 ↪ Fin G.n) (hr : rootSet r = G.boundary A)
    (targets : RootedTargets) (helpers : RootedHelpers) (extract : SmallRootExtraction)
    (reduction : MaximalReduction) (minimal : MinBad 7 G) :
    (missing G r : ℤ) + 3 ≤ 2 * density G A := by
  obtain ⟨P,hA,hS,_⟩ := SixConnectivity.realize A h
  let Q : FiveCut G := ⟨P.toCut,r,hS.trans hr.symm⟩
  have left : Q.openSide false = A := hA
  have lb := minimal.1.2.2.1
  have dense : -7 ≤ globalDensity G := by unfold globalDensity; omega
  obtain ⟨b,_,low,bound⟩ := orientation_minBad Q targets helpers extract reduction minimal
  change globalDensity G + 9 + (missing G r : ℤ) ≤ _ at bound
  cases b with
  | false => rw [left] at bound; omega
  | true => change density G (Q.openSide false) ≤ 1 at low; rw [left] at low; omega

private theorem boundary_cut_bound (sep : G.Separated A B) (hA : ProperFiveFragment G A)
    (r : Fin 5 ↪ Fin G.n) (hr : rootSet r = G.boundary B)
    (light : Light G (A ∪ G.boundary A)ᶜ) {i j : Fin 7} (ij : i ≠ j)
    (H : RootedModel (helperGraph i j) G r B rootSlot)
    (extract : SmallRootExtraction) (reduction : MaximalReduction) (minimal : MinBad 7 G) :
    CutBound G.graph (A ∪ B)ᶜ (G.boundary A) (G.boundary B) 5 := by
  classical
  intro L R cut
  by_contra small
  let X := L ∩ R
  let E := B ∪ (R \ L)
  have sm : X.card ≤ 4 := by change ¬ 5 ≤ X.card at small; omega
  have rmid : R ⊆ (A ∪ B)ᶜ := fun x hx => cut.cover ▸ Finset.mem_union_right _ hx
  have lmid : L ⊆ (A ∪ B)ᶜ := fun x hx => cut.cover ▸ Finset.mem_union_left _ hx
  have info {x : Fin G.n} (d : x ∈ E) : x ∉ A ∧ x ∉ G.boundary A := by
    rcases Finset.mem_union.mp d with hb | hx
    · exact ⟨fun ha => Finset.disjoint_left.mp sep.1 ha hb,
        fun hs => Finset.disjoint_left.mp (disjointBoundary sep) hs hb⟩
    · obtain ⟨r,nl⟩ := Finset.mem_sdiff.mp hx
      exact ⟨fun ha => Finset.mem_compl.mp (rmid r) (Finset.mem_union_left _ ha),
        fun hs => nl (cut.source hs)⟩
  have eout : E ⊆ (A ∪ G.boundary A)ᶜ := fun x hx =>
    Finset.mem_compl.mpr (fun hu => (Finset.mem_union.mp hu).elim (info hx).1 (info hx).2)
  have dis : Disjoint E X := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hX
    obtain ⟨hl,_⟩ := Finset.mem_inter.mp hX
    rcases Finset.mem_union.mp hx with hb | he
    · exact Finset.mem_compl.mp (lmid hl) (Finset.mem_union_right _ hb)
    · exact (Finset.mem_sdiff.mp he).2 hl
  have bound : G.boundary E ⊆ X := by
    intro x hx
    obtain ⟨outside,y,hy,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
    have nb : x ∉ B := fun m => outside (Finset.mem_union_left _ m)
    have na : x ∉ A := by
      intro ax
      exact (info hy).2 ((mem_vertexBoundary _ _ _).mpr ⟨(info hy).1,x,ax,edge.symm⟩)
    have mid : x ∈ L ∪ R := cut.cover.symm ▸ Finset.mem_compl.mpr
      (fun hu => (Finset.mem_union.mp hu).elim na nb)
    have xl : x ∈ L := by
      by_contra nL
      exact outside (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp mid).resolve_left nL,nL⟩))
    refine Finset.mem_inter.mpr ⟨xl,?_⟩
    rcases Finset.mem_union.mp hy with yb | yt
    · exact cut.target ((mem_vertexBoundary _ _ _).mpr ⟨nb,y,yb,edge⟩)
    · by_contra nR
      obtain ⟨yr,ny⟩ := Finset.mem_sdiff.mp yt
      exact cut.noCross x xl nR y yr ny edge.symm
  have rx : rootSet r ⊆ E ∪ X := by
    rw [hr]
    intro x hx
    have hR := cut.target hx
    by_cases hL : x ∈ L
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hL,hR⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hR,hL⟩))
  have boundCard := (Finset.card_le_card bound).trans sm
  obtain ⟨Y,hY,_,red⟩ := extract G E X dis bound sm
    (fun Z hz hZ => light Z (Finset.Subset.trans hz eout) (by omega))
    (light E eout boundCard) r B (labelled_side hr) Finset.subset_union_left rx i j ij H
  have away : G.boundary A ⊆ Yᶜ := fun x hx =>
    Finset.mem_compl.mpr (fun hy => (info (hY hy)).2 hx)
  have order := Finset.card_le_card away
  rw [hA.2.1] at order
  exact no_reducible reduction minimal Y ⟨red,by omega⟩

/-- Carry each of five clique bags along its own middle path. The new
clique model is rooted on the helper boundary and avoids the helper interior. -/
private theorem transportClique {r t : Fin 5 ↪ Fin G.n} (sep : G.Separated A B)
    (hr : rootSet r = G.boundary A) (ht : rootSet t = G.boundary B)
    (P : Packing G.graph (A ∪ B)ᶜ (G.boundary A) (G.boundary B) 5)
    (first : ∀ i, (P.route i).start = r i) (last : ∀ i, (P.route i).finish = t i)
    (K : RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G t (B ∪ G.boundary B)ᶜ id) := by
  classical
  let bag i x := K.bag i x ∨ (P.route i).visits x
  have common (i j : Fin 5) (x) (hx : K.bag i x) (hp : (P.route j).visits x) : i = j := by
    have mid := P.support j x hp
    rcases K.support i x hx with h | h
    · exact (Finset.mem_compl.mp mid (Finset.mem_union_left _ h)).elim
    · obtain ⟨l,eq⟩ := (mem_roots r x).mp h
      have own := K.exclusive hx (eq ▸ K.rooted l)
      have startEq := (first l).trans eq
      exact own.trans (P.exclusive l j x (startEq ▸ (P.route l).walk.start_mem_support) hp)
  have attach (i : Fin 5) (x) (hx : bag i x) : Within G.graph (bag i) (r i) x := by
    rcases hx with h | h
    · exact (K.connected (K.rooted i) h).mono (fun _ v => Or.inl v)
    · have path := (walkWithin (P.route i).walk x h).mono (fun _ v => Or.inr v : ∀ z,
        z ∈ (P.route i).walk.support → bag i z)
      rwa [first i] at path
  refine ⟨{ bag := bag
            inhabited := fun i => ⟨r i,Or.inl (K.rooted i)⟩
            exclusive := ?_
            connected := fun {i x y} hx hy => (attach i x hx).reverse.trans (attach i y hy)
            contact := ?_
            rooted := fun i => Or.inr (last i ▸ (P.route i).walk.end_mem_support)
            support := ?_ }⟩
  · intro i j x hx hy
    rcases hx with h | h <;> rcases hy with q | q
    · exact K.exclusive h q
    · exact common _ _ _ h q
    · exact (common _ _ _ q h).symm
    · exact P.exclusive _ _ _ h q
  · intro i j e
    obtain ⟨x,y,hx,hy,edge⟩ := K.contact e
    exact ⟨x,y,.inl hx,.inl hy,edge⟩
  · intro i x hx
    by_cases sb : x ∈ G.boundary B
    · exact Or.inr (ht ▸ sb)
    have nb : x ∉ B := by
      intro hb
      rcases hx with h | h
      · rcases K.support i x h with ha | hs
        · exact Finset.disjoint_left.mp sep.1 ha hb
        · exact Finset.disjoint_left.mp (disjointBoundary sep) (hr ▸ hs) hb
      · exact Finset.mem_compl.mp (P.support i x h) (Finset.mem_union_right _ hb)
    exact Or.inl (Finset.mem_compl.mpr (fun hu => (Finset.mem_union.mp hu).elim nb sb))

/-- The two separated heavy fragments are excluded before deriving any
connectivity bound for the minimum counterexample. -/
theorem noHeavy (targets : RootedTargets) (helpers : RootedHelpers)
    (extract : SmallRootExtraction) (reduction : MaximalReduction) (G : Graph)
    (minimal : MinBad 7 G) : SixConnectivity.NoSeparatedHeavy G := by
  classical
  intro A B hA hB sep denA denB
  have lightExtA := exterior_light hA denA helpers extract reduction minimal
  have lightExtB := exterior_light hB denB helpers extract reduction minimal
  have lightA : Light G A := fun Z hz => lightExtB Z
    (Finset.Subset.trans hz (inside_exterior (separated_symm sep)))
  have lightB : Light G B := fun Z hz => lightExtA Z (Finset.Subset.trans hz (inside_exterior sep))
  obtain ⟨Q,_,boundaryB,_⟩ := SixConnectivity.realize B hB
  have labels : rootSet Q.roots = G.boundary B := Q.labels.symm.trans boundaryB
  obtain ⟨i,j,ij,⟨H⟩⟩ := helpers G Q.roots B (labelled_side labels) lightB denB
  have bound := boundary_cut_bound sep hA Q.roots labels lightExtA ij H extract reduction minimal
  have bmid : G.boundary B ⊆ (A ∪ B)ᶜ := by
    simpa [Finset.union_comm] using boundary_middle (separated_symm sep)
  obtain ⟨P⟩ := menger G.graph (A ∪ B)ᶜ (G.boundary A) (G.boundary B) 5 (boundary_middle sep) bmid bound
  let r : Fin 5 ↪ Fin G.n := ⟨fun i => (P.route i).start,by
    intro i j eq
    change (P.route i).start = (P.route j).start at eq
    exact P.exclusive i j _ (P.route i).walk.start_mem_support (eq ▸ (P.route j).walk.start_mem_support)⟩
  let t : Fin 5 ↪ Fin G.n := ⟨fun i => (P.route i).finish,by
    intro i j eq
    change (P.route i).finish = (P.route j).finish at eq
    exact P.exclusive i j _ (P.route i).walk.end_mem_support (eq ▸ (P.route j).walk.end_mem_support)⟩
  have rSet : rootSet r = G.boundary A := by
    ext x
    rw [mem_roots]
    exact ⟨fun ⟨i,e⟩ => e ▸ P.source i,P.start_covers hA.2.1 x⟩
  have tSet : rootSet t = G.boundary B := by
    ext x
    rw [mem_roots]
    exact ⟨fun ⟨i,e⟩ => e ▸ P.target i,P.finish_covers hB.2.1 x⟩
  obtain ⟨K⟩ := rootedClique targets r A (labelled_side rSet) lightA
    (density_for_roots hA denA r rSet targets helpers extract reduction minimal)
  obtain ⟨K'⟩ := transportClique sep rSet tSet P (fun _ => rfl) (fun _ => rfl) K
  obtain ⟨a,b,ab,⟨H'⟩⟩ := helpers G t B (labelled_side tSet) lightB denB
  have dis : Disjoint (B ∪ G.boundary B)ᶜ B := Finset.disjoint_left.mpr
    (fun {x} hx hb => Finset.mem_compl.mp hx (Finset.mem_union_left _ hb))
  exact minimal.1.2.2.2 (glue dis ab K' H')

end C21.Graph.HeavyLinkage
