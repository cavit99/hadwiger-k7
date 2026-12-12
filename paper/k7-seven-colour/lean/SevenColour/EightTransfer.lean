import SevenColour.EightSize
namespace SevenColour.Eight
open C21 C21.Graph C21.Graph.RootedSeparation C21.Linkage EndCount Finset

variable {G : Graph} {A D E : Finset (Fin G.n)}

/-- We permit terminals with no incident edge on the chosen side. -/
structure Shore (G : Graph) (D A : Finset (Fin G.n)) : Prop where
  eight : D.card = 8
  apart : Disjoint A D
  boundary : G.boundary A ⊆ D

structure MaxSide (G : Graph) (A E : Finset (Fin G.n)) : Prop extends SevenSide G E where
  sub : E ⊆ A
  maximal : ∀ F ⊆ A, E ⊆ F → SevenSide G F → F = E

def Supplies (G : Graph) (A R : Finset (Fin G.n)) (k : ℕ) : Prop :=
  ∀ r : Fin 5 ↪ Fin G.n, rootSet r = R → ∀ T : SimpleGraph (Fin 5), edgeCount T ≤ k →
    Nonempty (RootedModel T G r A id)

theorem maximal_side (ex : ∃ B ⊆ A, SevenSide G B) : ∃ E, MaxSide G A E := by
  classical
  let F := A.powerset.filter (SevenSide G)
  have mem (B) : B ∈ F ↔ B ⊆ A ∧ SevenSide G B := by simp [F]
  obtain ⟨B,s,h⟩ := ex
  obtain ⟨E,m,large⟩ := F.exists_max_image card ⟨B,(mem _).mpr ⟨s,h⟩⟩
  obtain ⟨a,b⟩ := (mem E).mp m
  exact ⟨E,b,a,fun T ta et side =>
    (eq_of_subset_of_card_le et (large _ ((mem _).mpr ⟨ta,side⟩))).symm⟩

theorem Shore.closed (h : Shore G D A) {u v} (a : u ∈ A) (e : G.graph.Adj u v) :
    v ∈ A ∪ D := by
  by_cases m : v ∈ A
  · exact mem_union_left _ m
  exact mem_union_right _ (h.boundary ((mem_vertexBoundary _ _ _).mpr ⟨m,u,a,e⟩))

/-- Prescribe any one terminal missing from the boundary of a maximal
seven-cut side. A failed linkage would enlarge that side. -/
theorem avoid_cut (conn : KConnected 7 G) (h : Shore G D A) (s : MaxSide G A E)
    (z) (zd : z ∈ D) (miss : z ∉ G.boundary E) :
    CutBound G.graph ((A ∪ D.erase z) \ E) (D.erase z) (G.boundary E) 7 := by
  intro L R cut
  have allowed : R ⊆ (A ∪ D.erase z) \ E := by rw [← cut.cover]; exact subset_union_right
  let F := E ∪ (R \ L)
  have sub : F ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with a | m
    · exact s.sub a
    obtain ⟨r,l⟩ := mem_sdiff.mp m
    exact (mem_union.mp (mem_sdiff.mp (allowed r)).1).resolve_right (fun d => l (cut.source d))
  have cover : G.boundary F ⊆ insert z (L ∩ R) := by
    intro x hx
    by_cases xz : x = z
    · exact mem_insert.mpr (Or.inl xz)
    apply mem_insert_of_mem
    obtain ⟨out,y,hy,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    have xe : x ∉ E := fun m => out (mem_union_left _ m)
    have w : x ∈ (A ∪ D.erase z) \ E := by
      refine mem_sdiff.mpr ⟨?_,xe⟩
      exact mem_union.mpr ((mem_union.mp (h.closed (sub hy) e)).imp_right fun d =>
        mem_erase.mpr ⟨xz,d⟩)
    rw [← cut.cover] at w
    have xr : x ∈ R := by
      rcases mem_union.mp hy with ey | ry
      · exact cut.target ((mem_vertexBoundary _ _ _).mpr ⟨xe,y,ey,e⟩)
      by_contra n
      obtain ⟨r,l⟩ := mem_sdiff.mp ry
      exact cut.noCross x ((mem_union.mp w).resolve_right n) n y r l e.symm
    exact mem_inter.mpr ⟨Classical.byContradiction fun n =>
      out (mem_union_right _ (mem_sdiff.mpr ⟨xr,n⟩)),xr⟩
  by_contra! few
  have big : 7 ≤ (D.erase z).card := by rw [card_erase_of_mem zd,h.eight]
  obtain ⟨x,hx,out⟩ := not_subset.mp (show ¬ D.erase z ⊆ L ∩ R from
    fun t => by have := card_le_card t; omega)
  have xa := disjoint_right.mp h.apart (mem_erase.mp hx).2
  have sep : G.Separated F {x} := by
    refine ⟨disjoint_singleton_right.mpr (fun m => xa (sub m)),?_⟩
    intro y hy t ht e
    obtain rfl := mem_singleton.mp ht
    have b := cover ((mem_vertexBoundary _ _ _).mpr ⟨fun m => xa (sub m),y,hy,e⟩)
    exact out ((mem_insert.mp b).resolve_left (mem_erase.mp hx).1)
  have nonempty : F.Nonempty := s.nonempty.mono subset_union_left
  have low := conn.2 F {x} nonempty (singleton_nonempty _) sep
  have high := (card_le_card cover).trans (card_insert_le _ _)
  have eq : F = E := s.maximal F sub subset_union_left ⟨nonempty,by omega,_,singleton_nonempty _,sep⟩
  have incl : G.boundary E ⊆ L ∩ R := by
    rw [eq] at cover
    intro v m
    exact (mem_insert.mp (cover m)).resolve_left (fun e => miss (e ▸ m))
  have := card_le_card incl
  rw [s.order] at this
  omega

#print axioms avoid_cut

theorem supply_avoiding (facts : SevenCutFacts G) (h : Shore G D A) (s : MaxSide G A E)
    (z) (zd : z ∈ D) (miss : z ∉ G.boundary E) {R : Finset (Fin G.n)}
    (roots : R ⊆ D.erase z) : Supplies G A R 8 := by
  have size : (D.erase z).card = 7 := by rw [card_erase_of_mem zd,h.eight]
  have left : D.erase z ⊆ (A ∪ D.erase z) \ E := by
    intro a m
    exact mem_sdiff.mpr ⟨mem_union_right _ m,fun e =>
      disjoint_left.mp h.apart (s.sub e) (mem_erase.mp m).2⟩
  have right : G.boundary E ⊆ (A ∪ D.erase z) \ E := by
    intro a m
    obtain ⟨out,x,xe,e⟩ := (mem_vertexBoundary _ _ _).mp m
    refine mem_sdiff.mpr ⟨?_,out⟩
    exact mem_union.mpr ((mem_union.mp (h.closed (s.sub xe) e)).imp_right fun d =>
      mem_erase.mpr ⟨fun eq => miss (eq ▸ m),d⟩)
  obtain ⟨P,tr⟩ := menger_paths _ _ _ _ _ left right (avoid_cut facts.conn h s z zd miss)
  intro r eq T small
  have rs : rootSet r ⊆ D.erase z := eq.symm ▸ roots
  choose f hf using fun i => P.start_covers size (r i) (rs ((mem_roots _ _).mpr ⟨i,rfl⟩))
  have fi : Function.Injective f := by
    intro i j e
    apply r.injective
    rw [← hf i,← hf j,e]
  let p := fun i => P.route (f i)
  have apart (i j x) (a : (p i).visits x) (b : (p j).visits x) : i = j :=
    fi (P.exclusive _ _ x a b)
  let t : Fin 5 ↪ Fin G.n := ⟨fun i => (p i).finish,by
    intro i j eq
    change (p i).finish = (p j).finish at eq
    exact apart i j _ (p i).walk.end_mem_support (eq.symm ▸ (p j).walk.end_mem_support)⟩
  have ts : rootSet t ⊆ G.boundary E := by
    intro x hx
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hx
    exact P.target (f i)
  obtain ⟨M⟩ := facts.contacts E s.toSevenSide t ts T small
  refine ⟨extendAlong M s.sub p hf (fun _ => rfl) ?_ ?_ apart⟩
  · intro i x hx
    rcases mem_union.mp (mem_sdiff.mp (P.support (f i) x hx)).1 with a | b
    · exact Or.inl a
    exact Or.inr (((tr (f i)).first x hx b).trans (hf i))
  exact fun i x hx => (mem_sdiff.mp (P.support (f i) x hx)).2

/-- Either two or more different omissions are available, or the
maximal inner side itself is separated by seven of the terminals. -/
theorem options (facts : SevenCutFacts G) (h : Shore G D A) (s : MaxSide G A E) :
    let U := D \ G.boundary E
    (∀ z ∈ U, ∀ R ⊆ D.erase z, Supplies G A R 8) ∧
    (2 ≤ U.card ∨ ∃ z ∈ D, U = {z} ∧ G.boundary E = D.erase z) := by
  refine ⟨fun z m _ r => supply_avoiding facts h s z (mem_sdiff.mp m).1 (mem_sdiff.mp m).2 r,?_⟩
  let U := D \ G.boundary E
  have total := card_sdiff_add_card_inter D (G.boundary E)
  have le := card_le_card (show D ∩ G.boundary E ⊆ G.boundary E from inter_subset_right)
  rw [h.eight] at total
  rw [s.order] at le
  by_cases big : 2 ≤ U.card
  · exact Or.inl big
  have one : U.card = 1 := by unfold U at *; omega
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have m : z ∈ U := eq.symm ▸ mem_singleton_self z
  obtain ⟨zd,miss⟩ := mem_sdiff.mp m
  have sub : D.erase z ⊆ G.boundary E := by
    intro x a
    obtain ⟨ne,xd⟩ := mem_erase.mp a
    by_contra absent
    have t : x ∈ U := mem_sdiff.mpr ⟨xd,absent⟩
    exact ne (mem_singleton.mp (eq ▸ t))
  exact Or.inr ⟨z,zd,eq,(eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem zd,h.eight,s.order])).symm⟩

#print axioms supply_avoiding
#print axioms options
end SevenColour.Eight
