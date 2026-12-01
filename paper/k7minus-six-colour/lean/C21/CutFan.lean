import C21.FanBags
import C21.Linkage
import C21.Quotient

namespace C21.Graph.FanBags

open Linkage

variable {G : Graph} {A : Finset (Fin G.n)} {k : ℕ}

private theorem closedNeighbour {x y : Fin G.n} (hx : x ∈ A) (e : G.graph.Adj x y) :
    y ∈ A ∪ G.boundary A := by
  by_cases hy : y ∈ A
  · exact Finset.mem_union_left _ hy
  · exact Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨hy,x,hx,e⟩)

/-- Every interior vertex of an internally k-connected rooted graph has k
disjoint arms (away from the common centre), ending at all k roots. -/
theorem initial (internal : ∀ X ⊆ A, X.Nonempty → k ≤ (G.boundary X).card)
    (r : Fin k ↪ Fin G.n) (roots : Finset.univ.image r = G.boundary A)
    {v : Fin G.n} (hv : v ∈ A) : Nonempty (Bags G ((A ∪ G.boundary A).erase v) r v) := by
  classical
  let W := (A ∪ G.boundary A).erase v
  have root (i) : r i ∈ G.boundary A := roots ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have size : (G.boundary A).card = k := by
    rw [← roots,Finset.card_image_of_injective _ r.injective]
    simp
  have left : G.boundary A ⊆ W := fun x hx => Finset.mem_erase.mpr
    ⟨fun eq => ((mem_vertexBoundary _ _ _).mp hx).1 (eq ▸ hv),Finset.mem_union_right _ hx⟩
  have right : G.neighbours v ⊆ W := by
    intro x hx
    have e := (mem_neighbours G v x).mp hx
    exact Finset.mem_erase.mpr ⟨e.ne.symm,closedNeighbour hv e⟩
  obtain ⟨P⟩ := menger G.graph W (G.boundary A) (G.neighbours v) k left right (by
    intro L R cut
    let U := insert v (R \ L)
    have sub : U ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hv
      obtain ⟨xr,xl⟩ := Finset.mem_sdiff.mp h
      have inside := Finset.mem_erase.mp (cut.cover ▸ Finset.mem_union_right L xr)
      exact (Finset.mem_union.mp inside.2).resolve_right (fun hx => xl (cut.source hx))
    apply (internal U sub ⟨v,Finset.mem_insert_self _ _⟩).trans (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨wu,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    have wv : w ≠ v := fun eq => wu (eq ▸ Finset.mem_insert_self _ _)
    have wc : w ∈ L ∪ R := cut.cover.symm ▸ Finset.mem_erase.mpr ⟨wv,closedNeighbour (sub hx) e⟩
    have wr : w ∈ R := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact cut.target ((mem_neighbours _ _ _).mpr e)
      · by_contra outside
        exact cut.noCross w ((Finset.mem_union.mp wc).resolve_right outside) outside
          x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2 e.symm
    exact Finset.mem_inter.mpr ⟨by by_contra h; exact wu (Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨wr,h⟩)),wr⟩)
  choose f start using fun i => P.start_covers size _ (root i)
  have inj : Function.Injective f := fun i j eq =>
    r.injective ((start i).symm.trans ((congrArg (fun n => (P.route n).start) eq).trans (start j)))
  let route i := P.route (f i)
  let bag i := (route i).walk.support.toFinset
  have mem (i x) : x ∈ bag i ↔ (route i).visits x := List.mem_toFinset
  refine ⟨{ bag := bag
            rooted := fun i => (mem _ _).mpr (start i ▸ (route i).walk.start_mem_support)
            support := fun i x hx => P.support _ _ ((mem _ _).mp hx)
            exclusive := fun {i j x} hx hy => inj (P.exclusive _ _ x ((mem _ _).mp hx) ((mem _ _).mp hy))
            connected := ?_
            touch := ?_ }⟩
  · intro i x y hx hy
    exact (((walkWithin (route i).walk _ ((mem _ _).mp hx)).reverse.trans
      (walkWithin (route i).walk _ ((mem _ _).mp hy))).mono (fun z hz => (mem i z).mpr hz))
  · intro i
    exact ⟨(route i).finish,(mem _ _).mpr (route i).walk.end_mem_support,
      (mem_neighbours _ _ _).mp (P.target _)⟩

/-- Adjacency between two root bags, with their labels kept distinct. -/
def Bags.contact {W r v} (P : @Bags G W k r v) (i j : Fin k) : Prop :=
  i ≠ j ∧ ∃ x ∈ P.bag i, ∃ y ∈ P.bag j, G.graph.Adj x y

theorem Bags.contact_symm {W r v} (P : @Bags G W k r v) {i j : Fin k}
    (h : P.contact i j) : P.contact j i := by
  obtain ⟨ne,x,hx,y,hy,e⟩ := h
  exact ⟨ne.symm,y,hy,x,hx,e.symm⟩

/-- Any union of quotient components containing a second interior vertex
has at least k−1 distinct roots: the centre and those roots bound its nonroots. -/
theorem component_size {v w : Fin G.n} {r : Fin k ↪ Fin G.n}
    (internal : ∀ X ⊆ A, X.Nonempty → k ≤ (G.boundary X).card)
    (roots : Finset.univ.image r = G.boundary A)
    (P : Bags G ((A ∪ G.boundary A).erase v) r v)
    (cover : ∀ x ∈ (A ∪ G.boundary A).erase v, ∃ i, x ∈ P.bag i)
    (hw : w ∈ A) (wv : w ≠ v) (i : Fin k) (wi : w ∈ P.bag i)
    (T : Finset (Fin k)) (it : i ∈ T) (closed : ∀ i ∈ T, ∀ j, P.contact i j → j ∈ T) :
    k ≤ T.card + 1 := by
  classical
  let D := A.filter (fun x => x ≠ v ∧ ∃ i ∈ T, x ∈ P.bag i)
  have wd : w ∈ D := Finset.mem_filter.mpr ⟨hw,wv,i,it,wi⟩
  have count := internal D (Finset.filter_subset _ _) ⟨w,wd⟩
  have bound : G.boundary D ⊆ insert v (T.image r) := by
    intro y hy
    obtain ⟨yd,x,hx,edge⟩ := (mem_vertexBoundary _ _ _).mp hy
    obtain ⟨xa,_,j,jt,xj⟩ := Finset.mem_filter.mp hx
    by_cases yv : y = v
    · exact yv ▸ Finset.mem_insert_self _ _
    have ys := closedNeighbour xa edge
    obtain ⟨l,yl⟩ := cover y (Finset.mem_erase.mpr ⟨yv,ys⟩)
    have lt : l ∈ T := by
      by_cases jl : j = l
      · exact jl ▸ jt
      · exact closed j jt l ⟨jl,x,xj,y,yl,edge⟩
    have yb := (Finset.mem_union.mp ys).resolve_left
      (fun ya => yd (Finset.mem_filter.mpr ⟨ya,yv,l,lt,yl⟩))
    obtain ⟨q,_,eq⟩ := Finset.mem_image.mp (show y ∈ Finset.univ.image r from roots ▸ yb)
    have lq : l = q := P.exclusive yl (eq ▸ P.rooted q)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,lq ▸ lt,eq⟩)
  have cap := Finset.card_le_card bound
  have insertCap := Finset.card_insert_le v (T.image r)
  have imageCap := Finset.card_image_le (s := T) (f := r)
  omega

end C21.Graph.FanBags
