import C21.HelperDeletion
import C21.HelperWeighted

/-! The split-off at two nonadjacent neighbours of a degree-five vertex. -/

namespace C21.Graph.HelperSplit

open RootedSeparation HelperReductions Finset

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)} {v a b : Fin G.n}

/-- Isolate the deleted vertex, preserving the labels of the remaining
vertices, and insert the edge between the two split ends. -/
private def splitGraph (G : Graph) (v a b : Fin G.n) (ab : a ≠ b) : Graph where
  n := G.n
  graph := {
    Adj := fun x y => x ≠ v ∧ y ≠ v ∧
      (G.graph.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    symm := by rintro x y ⟨h,k,e|p|q⟩; exact ⟨k,h,.inl e.symm⟩; exact ⟨k,h,.inr (.inr p.symm)⟩
               exact ⟨k,h,.inr (.inl q.symm)⟩
    loopless := by rintro x ⟨_,_,e|p|q⟩; exact e.ne rfl; exact ab (p.1.symm.trans p.2)
                   exact ab (q.2.symm.trans q.1) }

/-- Lift the new edge through v, assigning v to the bag of a whenever
a belongs to a bag. The isolated vertex has no bag in a model supported
on the smaller side. -/
private theorem liftHelpers (side : Side G r A) (hv : v ∈ A) (va : G.graph.Adj v a)
    (vb : G.graph.Adj v b) (ab : a ≠ b) :
    HasHelpers (splitGraph G v a b ab) r (A.erase v) → HasHelpers G r A := by
  intro h
  obtain ⟨c,d,ne,⟨M⟩⟩ := h
  let B (i : Fin 7) (x : Fin G.n) := M.bag i x ∨ x = v ∧ M.bag i a
  have absent (i) : ¬M.bag i v := fun m => (M.support i _ m).elim
    (fun e => (Finset.mem_erase.mp e).1 rfl) (fun rt => Finset.disjoint_left.mp side.disjoint hv rt)
  have join {i x y} (path : Within (splitGraph G v a b ab).graph (M.bag i) x y) :
      Within G.graph (B i) x y := by
    induction path with
    | refl hx => exact .refl (.inl hx)
    | @step u w path edge hw ih =>
      rcases edge.2.2 with adj|⟨ua,wb⟩|⟨ub,wa⟩
      · exact ih.step adj (.inl hw)
      · exact (ih.step (ua ▸ va.symm) (.inr ⟨rfl,(congrArg (M.bag i) ua).mp path.finish⟩)).step (wb ▸ vb) (.inl hw)
      · exact (ih.step (ub ▸ vb.symm) (.inr ⟨rfl,(congrArg (M.bag i) wa).mp hw⟩)).step (wa ▸ va) (.inl hw)
  have anchored {i x} (hx : B i x) : ∃ z, M.bag i z ∧ Within G.graph (B i) x z := by
    rcases hx with m|⟨rfl,m⟩
    · exact ⟨_,m,.refl (.inl m)⟩
    · exact ⟨a,m,(Within.refl (.inr ⟨rfl,m⟩)).step va (.inl m)⟩
  refine ⟨c,d,ne,⟨{ toModel := { bag := B, inhabited := fun i => (M.inhabited i).imp (fun _ h => .inl h),
                                  exclusive := ?_, connected := ?_, contact := ?_ },
                    rooted := fun i => .inl (M.rooted i), support := ?_ }⟩⟩
  · intro i j x hi hj
    rcases hi with h|⟨rfl,h⟩ <;> rcases hj with m|⟨eq,m⟩
    · exact M.exclusive h m
    · exact (absent i (eq ▸ h)).elim
    · exact (absent j m).elim
    · exact M.exclusive h m
  · intro i x y hx hy
    obtain ⟨s,hs,xs⟩ := anchored hx
    obtain ⟨t,ht,yt⟩ := anchored hy
    exact (xs.trans (join (M.connected hs ht))).trans yt.reverse
  · intro i j edge
    obtain ⟨x,y,hx,hy,xy⟩ := M.contact edge
    rcases xy.2.2 with adj|⟨xa,yb⟩|⟨xb,ya⟩
    · exact ⟨x,y,.inl hx,.inl hy,adj⟩
    · exact ⟨v,b,.inr ⟨rfl,(congrArg (M.bag i) xa).mp hx⟩,.inl ((congrArg (M.bag j) yb).mp hy),vb⟩
    · exact ⟨b,v,.inl ((congrArg (M.bag i) xb).mp hx),.inr ⟨rfl,(congrArg (M.bag j) ya).mp hy⟩,vb.symm⟩
  · intro i x hx
    rcases hx with h|⟨rfl,_⟩
    · exact (M.support i x h).imp (fun h => (Finset.mem_erase.mp h).2) id
    · exact .inl hv

/-- The split-off loses five old edges and gains one edge incident to the
smaller side. -/
private theorem splitDensity (hv : v ∈ A) (deg : G.deg v = 5)
    (va : G.graph.Adj v a) (vb : G.graph.Adj v b) (ab : a ≠ b)
    (miss : ¬G.graph.Adj a b) (hit : a ∈ A ∨ b ∈ A) :
    density G A ≤ density (splitGraph G v a b ab) (A.erase v) := by
  classical
  let H := splitGraph G v a b ab
  let I := incidentEdges G.graph A
  let J := incidentEdges H.graph (A.erase v)
  let spokes := (G.neighbours v).image (fun x => s(v,x))
  have fresh : s(a,b) ∉ I := fun h => miss (incidentPair.mp h).1
  have gained : s(a,b) ∈ J := incidentPair.mpr ⟨⟨va.ne.symm,vb.ne.symm,.inr (.inl ⟨rfl,rfl⟩)⟩,
    hit.imp (fun h => Finset.mem_erase.mpr ⟨va.ne.symm,h⟩) (fun h => Finset.mem_erase.mpr ⟨vb.ne.symm,h⟩)⟩
  have spoke {x} (vx : G.graph.Adj v x) : s(v,x) ∈ spokes :=
    Finset.mem_image.mpr ⟨x,(mem_neighbours _ _ _).mpr vx,rfl⟩
  have sub : insert s(a,b) I ⊆ J ∪ spokes := by
    intro e h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact Finset.mem_union_left _ gained
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨xy,either⟩ := incidentPair.mp h
      rcases eq_or_ne x v with rfl|xv
      · exact Finset.mem_union_right _ (spoke xy)
      rcases eq_or_ne y v with rfl|yv
      · exact Finset.mem_union_right _ (Sym2.eq_swap ▸ spoke xy.symm)
      exact Finset.mem_union_left _ (incidentPair.mpr ⟨⟨xv,yv,.inl xy⟩,
        either.imp (fun h => Finset.mem_erase.mpr ⟨xv,h⟩) (fun h => Finset.mem_erase.mpr ⟨yv,h⟩)⟩)
  have counts := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_insert_of_not_mem fresh] at counts
  have cap : spokes.card ≤ (G.neighbours v).card := Finset.card_image_le
  rw [card_neighbours,deg] at cap
  have remove := Finset.card_erase_add_one hv
  change (I.card : ℤ) - 4 * (A.card : ℤ) ≤ (J.card : ℤ) - 4 * ((A.erase v).card : ℤ)
  omega

open Classical in
/-- At most one new edge can increase the incident count of a lifted
subset, while every lost edge from the deleted centre must be restored. -/
private theorem localCount (ab : a ≠ b) (Y : Finset (Fin G.n)) :
    let H := splitGraph G v a b ab
    let N := Y.filter (G.graph.Adj v)
    let c := if a ∈ Y ∨ b ∈ Y then 1 else 0
    H.incident Y + N.card ≤ G.incident Y + c := by
  classical
  let H := splitGraph G v a b ab
  let N := Y.filter (G.graph.Adj v)
  let F := incidentEdges H.graph Y
  let D := N.image (fun x => s(v,x))
  let I := incidentEdges G.graph Y
  have sub : D ⊆ I := by
    intro e he; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨wy,edge⟩ := Finset.mem_filter.mp hw
    exact incidentPair.mpr ⟨edge,.inr wy⟩
  have dis : Disjoint F D := by
    apply Finset.disjoint_left.mpr
    intro e ef ed; obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ed
    exact (incidentPair.mp ef).1.1 rfl
  have options {e} (ef : e ∈ F) : e ∈ I ∨ e = s(a,b) ∧ (a ∈ Y ∨ b ∈ Y) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨edge,hit⟩ := incidentPair.mp ef
      rcases edge.2.2 with xy|⟨xa,yb⟩|⟨xb,ya⟩
      · exact .inl (incidentPair.mpr ⟨xy,hit⟩)
      · exact .inr ⟨by rw [xa,yb]; rfl,by simpa only [xa,yb] using hit⟩
      · exact .inr ⟨by rw [xb,ya,Sym2.eq_swap]; rfl,by simpa only [xb,ya] using hit.symm⟩
  have ci : D.card = N.card := Finset.card_image_of_injective _ (by
    intro x y e
    rcases Sym2.eq_iff.mp e with p|p
    · exact p.2
    · exact p.2.trans p.1)
  have count : (F ∪ D).card = H.incident Y + N.card := by
    rw [Finset.card_union_of_disjoint dis,ci]; rfl
  by_cases hit : a ∈ Y ∨ b ∈ Y
  · have cover : F ∪ D ⊆ insert s(a,b) I := Finset.union_subset
      (fun _ h => (options h).elim Finset.mem_insert_of_mem (fun e => Finset.mem_insert.mpr (.inl e.1)))
      (fun _ h => Finset.mem_insert_of_mem (sub h))
    have le := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
    rw [count] at le
    simpa only [if_pos hit] using le
  · have cover : F ∪ D ⊆ I := Finset.union_subset
      (fun _ h => (options h).resolve_right (fun e => hit e.2)) sub
    have le := Finset.card_le_card cover
    rw [count] at le
    simpa only [if_neg hit,Nat.add_zero] using le

/-- A split-off at two nonadjacent neighbours of a degree-five nonroot
uncovers a proper density-one shore containing exactly one neighbour of the
deleted vertex. The other split end lies on its actual boundary. -/
theorem splitWitness (min : Minimal G r A) (proper : ProperDensity G A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card)
    (hv : v ∈ A) (deg : G.deg v = 5) (va : G.graph.Adj v a) (vb : G.graph.Adj v b)
    (ab : a ≠ b) (miss : ¬(rootCompletion G r).graph.Adj a b) :
    ∃ Y ⊂ A, 2 ≤ Y.card ∧ (G.boundary Y).card = 5 ∧ density G Y = 1 ∧ v ∈ G.boundary Y ∧
      ((a ∈ Y ∧ b ∈ G.boundary Y ∧ ∀ w ∈ Y, G.graph.Adj v w → w = a) ∨
       (b ∈ Y ∧ a ∈ G.boundary Y ∧ ∀ w ∈ Y, G.graph.Adj v w → w = b)) := by
  classical
  let H := splitGraph G v a b ab
  let S := A.erase v
  have root {x} (vx : G.graph.Adj v x) (na : x ∉ A) : x ∈ rootSet r :=
    min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr ⟨na,v,hv,vx⟩)
  have hit : a ∈ A ∨ b ∈ A := by
    by_contra! h
    exact miss (.inr ⟨root va h.1,root vb h.2,ab⟩)
  have side : Side H r S := by
    refine ⟨min.1.1.disjoint.mono_left (Finset.erase_subset _ _),?_⟩
    intro x hx
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    have xa : x ∉ A := fun h => out (Finset.mem_erase.mpr ⟨e.2.1,h⟩)
    rcases e.2.2 with old|⟨_,xb⟩|⟨_,xa'⟩
    · exact min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr ⟨xa,u,(Finset.mem_erase.mp hu).2,old⟩)
    · exact root (xb ▸ vb) xa
    · exact root (xa' ▸ va) xa
  have bad : ¬Light H S := by
    intro good
    apply min.2 H r S (.inl (Finset.card_erase_lt_of_mem hv))
    exact ⟨side,good,min.1.2.2.1.trans (splitDensity hv deg va vb ab (fun h => miss (.inl h)) hit),
      fun h => min.1.2.2.2 (liftHelpers min.1.1 hv va vb ab h)⟩
  unfold Light at bad
  push_neg at bad
  obtain ⟨Y,ys,small,pos⟩ := bad
  have ne : Y.Nonempty := by
    rcases Y.eq_empty_or_nonempty with rfl|yes
    · rw [density_empty] at pos; omega
    · exact yes
  have size := LocalRooted.two_of_positive Y ne small (by unfold density at pos; omega)
  have sub : Y ⊆ A := ys.trans (Finset.erase_subset _ _)
  have strict : Y ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sub,
    fun e => (Finset.mem_erase.mp (ys (e ▸ hv))).1 rfl⟩
  have lower := internal Y sub ne
  have bdsub : G.boundary Y ⊆ insert v (H.boundary Y) := by
    intro x hx
    obtain ⟨out,w,wy,wx⟩ := (mem_vertexBoundary _ _ _).mp hx
    rcases eq_or_ne x v with rfl|nx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((mem_vertexBoundary _ _ _).mpr
        ⟨out,w,wy,⟨(Finset.mem_erase.mp (ys wy)).1,nx,.inl wx⟩⟩)
  have cap := Finset.card_insert_le v (H.boundary Y)
  have bd := Finset.eq_of_subset_of_card_le bdsub (by omega)
  have order : (G.boundary Y).card = 5 := by rw [bd] at lower ⊢; omega
  have vbdy : v ∈ G.boundary Y := bd ▸ Finset.mem_insert_self _ _
  have low := proper Y strict order
  let N := Y.filter (G.graph.Adj v)
  obtain ⟨_,w,wy,wv⟩ := (mem_vertexBoundary _ _ _).mp vbdy
  have positive : 0 < N.card := Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨wy,wv.symm⟩⟩
  have count := localCount (G := G) (v := v) ab Y
  change H.incident Y + N.card ≤ G.incident Y + (if a ∈ Y ∨ b ∈ Y then 1 else 0) at count
  have ends : a ∈ Y ∨ b ∈ Y := by
    apply Classical.byContradiction
    intro missing
    rw [if_neg missing] at count
    unfold density at low pos
    omega
  rw [if_pos ends] at count
  have one : N.card = 1 := by unfold density at low pos; omega
  obtain ⟨k,nk⟩ := Finset.card_eq_one.mp one
  have unique {x} (xy : x ∈ Y) (vx : G.graph.Adj v x) : x=k :=
    Finset.mem_singleton.mp (nk ▸ Finset.mem_filter.mpr ⟨xy,vx⟩)
  refine ⟨Y,strict,size,order,?_,vbdy,?_⟩
  · unfold density at low pos ⊢
    omega
  · have outside {x y : Fin G.n} (xy : H.graph.Adj x y) (xd : x ∈ Y) (yx : y ∉ Y) :
        y ∈ G.boundary Y := bd ▸ Finset.mem_insert_of_mem ((mem_vertexBoundary _ _ _).mpr ⟨yx,x,xd,xy⟩)
    have edge : H.graph.Adj a b := ⟨va.ne.symm,vb.ne.symm,.inr (.inl ⟨rfl,rfl⟩)⟩
    rcases ends with ay|by'
    · exact .inl ⟨ay,outside edge ay (fun by' => ab ((unique ay va).trans (unique by' vb).symm)),
        fun _ hy e => (unique hy e).trans (unique ay va).symm⟩
    · exact .inr ⟨by',outside edge.symm by' (fun ay => ab ((unique ay va).trans (unique by' vb).symm)),
        fun _ hy e => (unique hy e).trans (unique by' vb).symm⟩

end C21.Graph.HelperSplit
#print axioms C21.Graph.HelperSplit.splitWitness
