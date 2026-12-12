import SevenColour.EndLift

/-! Transport prescribed contacts from a nested side to the outer terminals.
Use Paper 1's Menger theorem on the allowed vertices from the outset. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation C21.Linkage Finset

variable {G : Graph} {E A : Finset (Fin G.n)}

private theorem in_closure {x y : Fin G.n} (hx : x ∈ A) (e : G.graph.Adj x y) :
    y ∈ A ∪ G.boundary A := by
  by_cases h : y ∈ A
  · exact mem_union_left _ h
  exact mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨h,x,hx,e⟩)

/-- A cut separating the outer boundary from the inner one in the
allowed region gives a cut in the ambient graph. -/
theorem nested_cut (conn : KConnected 7 G) (sub : E ⊆ A) (ne : E.Nonempty)
    (size : (G.boundary A).card = 7) :
    CutBound G.graph ((A ∪ G.boundary A) \ E) (G.boundary A) (G.boundary E) 7 := by
  intro L R cut
  have withinR : R ⊆ (A ∪ G.boundary A) \ E := by
    rw [← cut.cover]
    exact subset_union_right
  let D := E ∪ (R \ L)
  have inside : D ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with a | m
    · exact sub a
    obtain ⟨r,n⟩ := mem_sdiff.mp m
    exact (mem_union.mp (mem_sdiff.mp (withinR r)).1).resolve_right (fun s => n (cut.source s))
  have cover : G.boundary D ⊆ L ∩ R := by
    intro x hx
    obtain ⟨out,y,hy,adj⟩ := (mem_vertexBoundary _ _ _).mp hx
    have xe : x ∉ E := fun a => out (mem_union_left _ a)
    have w := mem_sdiff.mpr ⟨in_closure (inside hy) adj,xe⟩
    rw [← cut.cover] at w
    have xr : x ∈ R := by
      rcases mem_union.mp hy with ey | ry
      · exact cut.target ((mem_vertexBoundary _ _ _).mpr ⟨xe,y,ey,adj⟩)
      by_contra n
      obtain ⟨r,l⟩ := mem_sdiff.mp ry
      exact cut.noCross x ((mem_union.mp w).resolve_right n) n y r l adj.symm
    have xl : x ∈ L := by
      by_contra n
      exact out (mem_union_right _ (mem_sdiff.mpr ⟨xr,n⟩))
    exact mem_inter.mpr ⟨xl,xr⟩
  by_cases all : G.boundary A ⊆ L ∩ R
  · exact size ▸ card_le_card all
  obtain ⟨x,hx,out⟩ := not_subset.mp all
  have xa := ((mem_vertexBoundary _ _ _).mp hx).1
  have sep : G.Separated D {x} := by
    constructor
    · exact disjoint_singleton_right.mpr (fun h => xa (inside h))
    intro y hy t ht e
    obtain rfl := mem_singleton.mp ht
    exact out (cover ((mem_vertexBoundary _ _ _).mpr ⟨fun h => xa (inside h),y,hy,e⟩))
  exact (conn.2 D {x} (ne.mono subset_union_left) (singleton_nonempty _) sep).trans
    (card_le_card cover)

/-- The paths avoid the inner side and use only the larger side and its
boundary. No extra trimming or rerouting is needed after selection. -/
theorem nested_paths (conn : KConnected 7 G) (sub : E ⊆ A) (ne : E.Nonempty)
    (size : (G.boundary A).card = 7) :
    ∃ P : Packing G.graph ((A ∪ G.boundary A) \ E) (G.boundary A) (G.boundary E) 7,
      ∀ i, Trimmed (P.route i) (G.boundary A) (G.boundary E) := by
  apply menger_paths _ _ _ _ _ _ _ (nested_cut conn sub ne size)
  · intro x h
    exact mem_sdiff.mpr ⟨mem_union_right _ h,fun e => ((mem_vertexBoundary _ _ _).mp h).1 (sub e)⟩
  intro x h
  obtain ⟨out,y,hy,adj⟩ := (mem_vertexBoundary _ _ _).mp h
  exact mem_sdiff.mpr ⟨in_closure (sub hy) adj,out⟩

/-- Extend each labelled bag along its own path to the new terminal.
Every shared vertex of a path and the old model is its designated end. -/
def extendAlong {T : SimpleGraph (Fin 5)} {r s : Fin 5 ↪ Fin G.n}
    (M : RootedModel T G s E id) (sub : E ⊆ A) (p : Fin 5 → Route G.graph)
    (starts : ∀ i, (p i).start = r i) (ends : ∀ i, (p i).finish = s i)
    (outer : ∀ i x, (p i).visits x → x ∈ A ∨ x = r i)
    (inside : ∀ i x, (p i).visits x → x ∉ E)
    (apart : ∀ i j x, (p i).visits x → (p j).visits x → i = j) :
    RootedModel T G r A id := by
  let B := fun i x => M.bag i x ∨ (p i).visits x
  have visit (i) : (p i).visits (s i) := ends i ▸ (p i).walk.end_mem_support
  have meet (i j x) (a : (p i).visits x) (b : M.bag j x) : i = j := by
    have root := (M.support j x b).resolve_left (inside i x a)
    obtain ⟨k,rfl⟩ := (mem_roots s x).mp root
    exact (apart i k _ a (visit k)).trans (M.exclusive (M.rooted k) b)
  have link (i x) (hx : B i x) : Within G.graph (B i) (s i) x := by
    rcases hx with old | path
    · exact (M.connected (M.rooted i) old).mono (fun _ h => Or.inl h)
    · have go := walkWithin (p i).walk
      exact ((go _ (visit i)).reverse.trans (go _ path)).mono (fun _ h => Or.inr h)
  have pathSupport (i x) (h : (p i).visits x) : x ∈ A ∨ x ∈ rootSet r :=
    (outer i x h).imp_right fun eq => (mem_roots _ _).mpr ⟨i,eq.symm⟩
  refine {
    bag := B
    inhabited := fun i => ⟨s i,Or.inl (M.rooted i)⟩
    exclusive := ?_
    connected := ?_
    contact := ?_
    rooted := ?_
    support := ?_ }
  · rintro i j x (a | a) (b | b)
    · exact M.exclusive a b
    · exact (meet j i x b a).symm
    · exact meet i j x a b
    · exact apart i j x a b
  · intro i x y a b
    exact (link i x a).reverse.trans (link i y b)
  · intro i j e
    obtain ⟨x,y,hx,hy,adj⟩ := M.contact e
    exact ⟨x,y,Or.inl hx,Or.inl hy,adj⟩
  · intro i
    exact Or.inr (show (p i).visits (r i) from starts i ▸ (p i).walk.start_mem_support)
  · rintro i x (a | a)
    · rcases M.support i x a with xe | xs
      · exact Or.inl (sub xe)
      obtain ⟨k,rfl⟩ := (mem_roots s x).mp xs
      exact pathSupport k _ (visit k)
    · exact pathSupport i _ a

/-- Any prescribed set of pairs on five outer labels can be transported
if the corresponding labelled target is available on all inner choices. -/
theorem transfer (conn : KConnected 7 G) (sub : E ⊆ A) (ne : E.Nonempty)
    (size : (G.boundary A).card = 7) (r : Fin 5 ↪ Fin G.n) (rs : rootSet r ⊆ G.boundary A)
    (T : SimpleGraph (Fin 5))
    (inner : ∀ s : Fin 5 ↪ Fin G.n, rootSet s ⊆ G.boundary E →
      Nonempty (RootedModel T G s E id)) :
    Nonempty (RootedModel T G r A id) := by
  obtain ⟨P,tr⟩ := nested_paths conn sub ne size
  choose f hf using fun i => P.start_covers size (r i) (rs ((mem_roots _ _).mpr ⟨i,rfl⟩))
  have fi : Function.Injective f := by
    intro i j eq
    apply r.injective
    rw [← hf i,← hf j,eq]
  let p := fun i => P.route (f i)
  have apart (i j x) (a : (p i).visits x) (b : (p j).visits x) : i = j :=
    fi (P.exclusive _ _ x a b)
  let s : Fin 5 ↪ Fin G.n := ⟨fun i => (p i).finish,by
    intro i j eq
    change (p i).finish = (p j).finish at eq
    exact apart i j _ (p i).walk.end_mem_support (eq.symm ▸ (p j).walk.end_mem_support)⟩
  have ss : rootSet s ⊆ G.boundary E := by
    intro x hx
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hx
    exact P.target (f i)
  obtain ⟨M⟩ := inner s ss
  refine ⟨extendAlong M sub p hf (fun _ => rfl) ?_ ?_ apart⟩
  · intro i x hx
    rcases mem_union.mp (mem_sdiff.mp (P.support (f i) x hx)).1 with a | b
    · exact Or.inl a
    exact Or.inr (((tr (f i)).first x hx b).trans (hf i))
  · exact fun i x hx => (mem_sdiff.mp (P.support (f i) x hx)).2

#print axioms transfer

end SevenColour.EndCount
