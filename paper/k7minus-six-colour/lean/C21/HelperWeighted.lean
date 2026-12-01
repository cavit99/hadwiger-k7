import C21.LowSide

/-! Section 4, Lemma 4.8. The five paths are trimmed before their ends
are used as the roots of the star in an interior vertex's neighbourhood. -/

namespace C21.Graph.RootedSeparation

open Finset

variable {G : Graph}

/-- Completing all pairs among the five labelled roots of a rooted host. -/
def rootCompletion (G : Graph) (r : Fin 5 ↪ Fin G.n) : Graph where
  n := G.n
  graph := {
    Adj := fun x y => G.graph.Adj x y ∨ (x ∈ rootSet r ∧ y ∈ rootSet r ∧ x ≠ y)
    symm := by rintro x y (e|⟨hx,hy,ne⟩); exact Or.inl e.symm; exact Or.inr ⟨hy,hx,ne.symm⟩
    loopless := by rintro x (e|h); exact e.ne rfl; exact h.2.2 rfl }

/-- Internal five-connectivity suffices to link the roots to the neighbourhood
inside the closed side with the centre deleted. -/
private theorem internalFanCut {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}
    (side : Side G r A) (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card)
    {v : Fin G.n} (hv : v ∈ A) :
    Linkage.CutBound G.graph ((A ∪ rootSet r).erase v) (rootSet r) (G.neighbours v) 5 := by
  classical
  intro L R cut
  let U := insert v (R \ L)
  have sub : U ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact hv
    obtain ⟨xr,xl⟩ := Finset.mem_sdiff.mp h
    have inside := Finset.mem_erase.mp (cut.cover ▸ Finset.mem_union_right L xr)
    exact (Finset.mem_union.mp inside.2).resolve_right (fun hx => xl (cut.source hx))
  apply (internal U sub ⟨v,Finset.mem_insert_self _ _⟩).trans (Finset.card_le_card ?_)
  intro w hw
  obtain ⟨wu,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp hw
  have wv : w ≠ v := fun eq => wu (eq ▸ Finset.mem_insert_self _ _)
  have ws : w ∈ A ∪ rootSet r := by
    by_cases wa : w ∈ A
    · exact Finset.mem_union_left _ wa
    · exact Finset.mem_union_right _ (side.boundary ((mem_vertexBoundary _ _ _).mpr ⟨wa,x,sub hx,e⟩))
  have wc : w ∈ L ∪ R := cut.cover.symm ▸ Finset.mem_erase.mpr ⟨wv,ws⟩
  have wr : w ∈ R := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact cut.target ((mem_neighbours _ _ _).mpr e)
    · by_contra outside
      exact cut.noCross w ((Finset.mem_union.mp wc).resolve_right outside) outside
        x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2 e.symm
  exact Finset.mem_inter.mpr ⟨by by_contra h; exact wu (Finset.mem_insert_of_mem
    (Finset.mem_sdiff.mpr ⟨wr,h⟩)),wr⟩

/-- Assemble two helpers at a vertex and a connected set in its neighbourhood.
The sole permitted omission is the vertex's contact with root bag `c`. -/
theorem twoHelpersAtVertex (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) (v : Fin G.n)
    (C : Finset (Fin G.n)) (c : Fin 5) (B : Fin 5 → Fin G.n → Prop)
    (rooted : ∀ i, B i (r i)) (exclusive : ∀ {i j x}, B i x → B j x → i = j)
    (connected : ∀ {i x y}, B i x → B i y → Within G.graph (B i) x y)
    (bs : ∀ i x, B i x → x ∈ A ∨ x ∈ rootSet r)
    (vs : v ∈ A) (cs : C ⊆ A)
    (bv : ∀ i, ¬B i v) (bc : ∀ i x, B i x → x ∉ C) (vc : v ∉ C)
    (cc : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (· ∈ C) x y)
    (vr : ∀ i, i ≠ c → ∃ x, B i x ∧ G.graph.Adj x v)
    (cr : ∀ i, ∃ x y, B i x ∧ y ∈ C ∧ G.graph.Adj x y)
    (edge : ∃ x ∈ C, G.graph.Adj v x) :
    Nonempty (RootedModel (helperGraph (rootSlot c) 5) G r A rootSlot) := by
  classical
  let bag (i : Fin 7) (x : Fin G.n) := if h : i.val < 5 then B ⟨i.val,h⟩ x
    else if i = 5 then x = v else x ∈ C
  have rb (j : Fin 5) (x) : bag (rootSlot j) x ↔ B j x := by simp [bag,rootSlot,j.isLt]
  have vb (x) : bag 5 x ↔ x = v := by simp [bag,show ¬(5 : Fin 7).val < 5 by decide]
  have cb (x) : bag 6 x ↔ x ∈ C := by simp [bag,show ¬(6 : Fin 7).val < 5 by decide]
  have cases7 (i : Fin 7) : (∃ j, i = rootSlot j) ∨ i = 5 ∨ i = 6 := by
    by_cases h : i.val < 5
    · exact .inl ⟨⟨_,h⟩,rfl⟩
    · right
      have hi := i.isLt
      rcases (show i.val = 5 ∨ i.val = 6 by omega) with e|e
      · exact .inl (Fin.ext e)
      · exact .inr (Fin.ext e)
  obtain ⟨w,wC,vw⟩ := edge
  let contact (i j : Fin 7) := ∃ x y, bag i x ∧ bag j y ∧ G.graph.Adj x y
  have flip {i j} (h : contact i j) : contact j i := by
    obtain ⟨x,y,hx,hy,e⟩ := h
    exact ⟨y,x,hy,hx,e.symm⟩
  have rootV (j : Fin 5) (h : (helperGraph (rootSlot c) 5).Adj (rootSlot j) 5) :
      contact (rootSlot j) 5 := by
    have ne : j ≠ c := fun eq => h.1.2 (.inl ⟨congrArg rootSlot eq,rfl⟩)
    obtain ⟨x,hx,e⟩ := vr j ne
    exact ⟨x,v,(rb _ _).mpr hx,(vb _).mpr rfl,e⟩
  have rootC (j : Fin 5) : contact (rootSlot j) 6 := by
    obtain ⟨x,y,hx,hy,e⟩ := cr j
    exact ⟨x,y,(rb _ _).mpr hx,(cb _).mpr hy,e⟩
  have aux : contact 5 6 := ⟨v,w,(vb _).mpr rfl,(cb _).mpr wC,vw⟩
  refine ⟨{ toModel := { bag := bag, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ }
            rooted := fun i => (rb _ _).mpr (rooted i)
            support := ?_ }⟩
  · intro i
    rcases cases7 i with ⟨j,rfl⟩|rfl|rfl
    · exact ⟨r j,(rb _ _).mpr (rooted j)⟩
    · exact ⟨v,(vb _).mpr rfl⟩
    · exact ⟨w,(cb _).mpr wC⟩
  · intro i j x hx hy
    rcases cases7 i with ⟨i,rfl⟩|rfl|rfl <;> rcases cases7 j with ⟨j,rfl⟩|rfl|rfl
    · exact congrArg rootSlot (exclusive ((rb _ _).mp hx) ((rb _ _).mp hy))
    · exact (bv i ((vb _).mp hy ▸ (rb _ _).mp hx)).elim
    · exact (bc i _ ((rb _ _).mp hx) ((cb _).mp hy)).elim
    · exact (bv j ((vb _).mp hx ▸ (rb _ _).mp hy)).elim
    · rfl
    · exact (vc ((vb _).mp hx ▸ (cb _).mp hy)).elim
    · exact (bc j _ ((rb _ _).mp hy) ((cb _).mp hx)).elim
    · exact (vc ((vb _).mp hy ▸ (cb _).mp hx)).elim
    · rfl
  · intro i x y hx hy
    rcases cases7 i with ⟨j,rfl⟩|rfl|rfl
    · exact (connected ((rb _ _).mp hx) ((rb _ _).mp hy)).mono (fun _ => (rb _ _).mpr)
    · exact (((vb _).mp hx).trans ((vb _).mp hy).symm) ▸ Within.refl hx
    · exact (cc _ ((cb _).mp hx) _ ((cb _).mp hy)).mono (fun _ => (cb _).mpr)
  · intro i j e
    rcases cases7 i with ⟨i,rfl⟩|rfl|rfl <;> rcases cases7 j with ⟨j,rfl⟩|rfl|rfl
    · have h := e.2
      change 5 ≤ i.val ∨ 5 ≤ j.val at h
      omega
    · exact rootV i e
    · exact rootC i
    · exact flip (rootV j e.symm)
    · exact (e.ne rfl).elim
    · exact aux
    · exact flip (rootC j)
    · exact flip aux
    · exact (e.ne rfl).elim
  · intro i x hx
    rcases cases7 i with ⟨j,rfl⟩|rfl|rfl
    · exact bs _ _ ((rb _ _).mp hx)
    · exact .inl ((vb _).mp hx ▸ vs)
    · exact .inl (cs ((cb _).mp hx))

/-- Five internally trimmed paths from the boundary to the neighbourhood,
together with the local rooted star, give the two helpers. -/
theorem helpersAtWeightedVertex (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (side : Side G r A) (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card) (v : Fin G.n) (hv : v ∈ A)
    (slack : G.deg v + (G.neighbours v ∩ rootSet r).card ≤ 9)
    (tri : ∀ u, G.graph.Adj v u → 4 ≤ (rootCompletion G r).trianglesOn v u) :
    ∃ c : Fin 5, Nonempty (RootedModel (helperGraph (rootSlot c) 5) G r A rootSlot) := by
  classical
  let S := rootSet r
  let N := G.neighbours v
  let X := N \ A
  let W := (A ∪ S).erase v
  have smem (i : Fin 5) : r i ∈ S := (mem_roots _ _).mpr ⟨i,rfl⟩
  have sEq : G.boundary A = S := Finset.eq_of_subset_of_card_le side.boundary (by
    rw [show S.card = 5 from roots_card r]
    exact internal _ (fun _ h => h) ⟨v,hv⟩)
  have sa {x} (h : x ∈ S) : x ∉ A := by
    have h' : x ∈ G.boundary A := by rwa [sEq]
    exact ((mem_vertexBoundary G.graph A x).mp h').1
  have ns : ∀ {x}, x ∈ X → x ∈ S := by
    intro x hx
    obtain ⟨hn,ha⟩ := Finset.mem_sdiff.mp hx
    exact sEq ▸ (mem_vertexBoundary G.graph A x).mpr ⟨ha,v,hv,(mem_neighbours _ _ _).mp hn⟩
  have nw : N ⊆ W := by
    intro x hx
    have adj := (mem_neighbours _ _ _).mp hx
    exact Finset.mem_erase.mpr ⟨adj.ne.symm,by
      by_cases xa : x ∈ A
      · exact Finset.mem_union_left _ xa
      · exact Finset.mem_union_right _ (ns (Finset.mem_sdiff.mpr ⟨hx,xa⟩))⟩
  obtain ⟨P,tr⟩ := Linkage.menger_paths G.graph W S N 5
    (fun x hx => Finset.mem_erase.mpr ⟨fun h => sa hx (h ▸ hv),Finset.mem_union_right _ hx⟩) nw
    (internalFanCut side internal hv)
  choose index start using fun i => P.start_covers (roots_card r) (r i) (smem i)
  let p (i : Fin 5) := P.route (index i)
  have idx : Function.Injective index := by
    intro i j h
    exact r.injective ((start i).symm.trans ((congrArg (fun a => (P.route a).start) h).trans (start j)))
  let t : Fin 5 ↪ Fin G.n :=
    ⟨fun i => (p i).finish,by
      intro i j e
      change (p i).finish = (p j).finish at e
      apply idx (P.exclusive _ _ _ (p i).walk.end_mem_support ?_)
      change (p i).finish ∈ (p j).walk.support
      rw [e]; exact (p j).walk.end_mem_support⟩
  let Z := rootSet t
  have tz (i) : t i ∈ Z := (mem_roots _ _).mpr ⟨i,rfl⟩
  have tN (i) : t i ∈ N := P.target _
  have zN : Z ⊆ N := fun x hx => (mem_roots _ _).mp hx |>.elim fun i eq => eq ▸ tN i
  have xZ : X ⊆ Z := by
    intro x hx
    obtain ⟨i,eq⟩ := (mem_roots _ _).mp (ns hx)
    have sx : (p i).start = x := (start i).trans eq
    have visit : (p i).visits x := sx ▸ (p i).walk.start_mem_support
    exact (mem_roots _ _).mpr ⟨i,((tr _).last x visit (Finset.mem_sdiff.mp hx).1).symm⟩
  let Q := rootCompletion G r
  have vS : v ∉ S := fun vs => sa vs hv
  have qAdj (x) : Q.graph.Adj v x ↔ G.graph.Adj v x :=
    ⟨fun h => h.elim id (fun b => (vS b.1).elim),Or.inl⟩
  have many (u) (hu : u ∈ N) : 4 ≤ (N.filter (Q.graph.Adj u)).card := by
    have eq : N.filter (Q.graph.Adj u) =
        Finset.univ.filter (fun x => Q.graph.Adj v x ∧ Q.graph.Adj u x) := by
      ext x; simp [N,mem_neighbours,qAdj]
    rw [eq]
    exact tri u ((mem_neighbours _ _ _).mp hu)
  have orig {u w} (hu : u ∈ N) (out : u ∉ X) (e : Q.graph.Adj u w) : G.graph.Adj u w := by
    rcases e with e|h
    · exact e
    · exact (out (Finset.mem_sdiff.mpr ⟨hu,sa h.1⟩)).elim
  have cardZ : Z.card = 5 := roots_card _
  have xEq : X = G.neighbours v ∩ rootSet r := by
    ext x
    exact ⟨fun hx => Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,ns hx⟩,
      fun hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1,sa (Finset.mem_inter.mp hx).2⟩⟩
  obtain ⟨z,hz,cc,cr⟩ := LocalRooted.rootedStarOfOutsideDegrees G.graph N Z X zN xZ (by
    rw [cardZ,xEq]; change (G.neighbours v).card + _ < _
    rw [card_neighbours]; omega)
    (by
      intro u hu ux
      have sub : N.filter (Q.graph.Adj u) ⊆ N.filter (G.graph.Adj u) := by
        intro w hw
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,orig hu ux (Finset.mem_filter.mp hw).2⟩
      have := (many u hu).trans (Finset.card_le_card sub)
      omega) (by
      intro x hx
      let F := N.filter (Q.graph.Adj x)
      have adj : 4 ≤ F.card := many _ (Finset.mem_sdiff.mp hx).1
      have subOut : F \ X ⊆ (N \ X).filter (G.graph.Adj x) := by
        intro y hy
        obtain ⟨yf,yx⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨yn,e⟩ := Finset.mem_filter.mp yf
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨yn,yx⟩,(orig yn yx e.symm).symm⟩
      have sub : F ∩ X ⊆ X.erase x := by
        intro y hy
        obtain ⟨yf,yx⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp yf).2.ne.symm,yx⟩
      have count := Finset.card_sdiff_add_card_inter F X
      have cut := Finset.card_le_card sub
      have cap := Finset.card_le_card subOut
      have erase := Finset.card_erase_add_one hx
      omega)
  obtain ⟨zz,zx⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨c,tc⟩ := (mem_roots _ _).mp zz
  let C := insert z (N \ Z)
  have inN : C ⊆ N := Finset.insert_subset_iff.mpr ⟨zN zz,Finset.sdiff_subset⟩
  have inA : C ⊆ A := by
    intro x hx
    apply Classical.byContradiction
    intro ha
    have xx : x ∈ X := Finset.mem_sdiff.mpr ⟨inN hx,ha⟩
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact zx xx
    · exact (Finset.mem_sdiff.mp h).2 (xZ xx)
  have zc : z ∈ C := Finset.mem_insert_self _ _
  have st : (p c).start ≠ (p c).finish := by
    intro h
    exact sa (smem c) ((start c) ▸ (h.trans tc).symm ▸ inA zc)
  obtain ⟨pen,pre⟩ := Linkage.halfPath (p c).walk st (tr _).simple
  let B (i : Fin 5) (x : Fin G.n) :=
    if i = c then x ∈ (p c).walk.dropLast.support else (p i).visits x
  have bs (i x) (h : B i x) : (p i).visits x := by
    by_cases hi : i = c
    · subst i; exact (pre x (by simpa [B] using h)).1
    · simpa [B,hi] using h
  have bc (i x) (h : B i x) : x ∉ C := by
    intro hx
    have endpt : x = t i := (tr _).last _ (bs i x h) (inN hx)
    rcases Finset.mem_insert.mp hx with eq|outside
    · have htc := (endpt.symm.trans eq).trans tc.symm
      obtain rfl : i = c := t.injective htc
      exact (pre x (by simpa [B] using h)).2 endpt
    · exact (Finset.mem_sdiff.mp outside).2 (endpt ▸ tz i)
  have endB (i) (ne : i ≠ c) : B i (t i) := by
    simp [B,ne,t,Linkage.Route.visits]
  refine ⟨c,twoHelpersAtVertex r A v C c B ?_ ?_ ?_ ?_ hv inA ?_ bc ?_ cc ?_ ?_ ?_⟩
  · intro i
    by_cases hi : i = c
    · subst i
      simp [B,← start c,p]
    · simp [B,hi,← start i,p,Linkage.Route.visits]
  · intro i j x h k
    exact idx (P.exclusive _ _ x (bs _ _ h) (bs _ _ k))
  · intro i x y hx hy
    by_cases hi : i = c
    · subst i
      have walk := Linkage.walkWithin (p c).walk.dropLast
      exact ((walk _ (by simpa [B] using hx)).reverse.trans (walk _ (by simpa [B] using hy))).mono
        fun _ h => by simpa [B] using h
    · have walk := Linkage.walkWithin (p i).walk
      exact ((walk _ (bs _ _ hx)).reverse.trans (walk _ (bs _ _ hy))).mono
        fun _ h => by simpa [B,hi,Linkage.Route.visits] using h
  · intro i x hx
    exact Finset.mem_union.mp (Finset.mem_erase.mp (P.support _ x (bs i x hx))).2
  · intro i h
    exact (Finset.mem_erase.mp (P.support _ _ (bs i _ h))).1 rfl
  · exact fun h => G.graph.loopless _ ((mem_neighbours _ _ _).mp (inN h))
  · intro i ne
    exact ⟨t i,endB i ne,((mem_neighbours _ _ _).mp (tN i)).symm⟩
  · intro i
    by_cases hi : i = c
    · subst i
      exact ⟨(p c).walk.penultimate,z,by simp [B],zc,tc ▸ pen⟩
    · obtain ⟨w,hw,e⟩ := cr (t i) (tz i) (fun h => hi (t.injective (h.trans tc.symm)))
      exact ⟨t i,w,endB i hi,hw,e.symm⟩
  · exact ⟨z,zc,(mem_neighbours _ _ _).mp (inN zc)⟩

/-- Lemma 4.8. Codegrees count common neighbours after the five roots have
been completed to a clique. The helper model itself lives in the original graph. -/
theorem weightedIncidentEdge (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (side : Side G r A) (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card)
    (noHelper : ¬ ∃ a b : Fin 7, a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G r A rootSlot))
    {v : Fin G.n} (hv : v ∈ A) (weight : G.deg v + (G.neighbours v ∩ rootSet r).card ≤ 9) :
    ∃ u, G.graph.Adj v u ∧ (rootCompletion G r).trianglesOn v u ≤ 3 := by
  by_contra! high
  obtain ⟨c,model⟩ := helpersAtWeightedVertex r A side internal v hv weight
    (fun u hu => by have := high u hu; omega)
  apply noHelper
  exact ⟨rootSlot c,5,fun eq => by have := congrArg Fin.val eq; change c.val = 5 at this; omega,model⟩

/-- At degree five the same linkage rules out a clique neighbourhood, including
edges supplied by completion of the prescribed roots. -/
theorem degreeFiveNonedge (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (side : Side G r A) (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card)
    (noHelper : ¬ ∃ a b : Fin 7, a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G r A rootSlot))
    {v : Fin G.n} (hv : v ∈ A) (degree : G.deg v = 5)
    (roots : (G.neighbours v ∩ rootSet r).card ≤ 4) :
    ∃ a b, G.graph.Adj v a ∧ G.graph.Adj v b ∧ a ≠ b ∧ ¬(rootCompletion G r).graph.Adj a b := by
  classical
  obtain ⟨a,va,few⟩ := weightedIncidentEdge r A side internal noHelper hv (by omega)
  by_contra! clique
  let Q := rootCompletion G r
  let T := Finset.univ.filter (fun w => Q.graph.Adj v w ∧ Q.graph.Adj a w)
  have sub : (G.neighbours v).erase a ⊆ T := by
    intro w hw
    obtain ⟨ne,hn⟩ := Finset.mem_erase.mp hw
    have vw := (mem_neighbours _ _ _).mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl vw,clique a w va vw ne.symm⟩
  have lower := Finset.card_le_card sub
  have size := Finset.card_erase_add_one ((mem_neighbours _ _ _).mpr va)
  rw [card_neighbours,degree] at size
  change T.card ≤ 3 at few
  omega

/-- With global density two and minimum nonroot degree six, a nonroot of
weight at most nine exists. This supplies the first edge for atom selection. -/
theorem existsWeightedEdge (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (side : Side G r A) (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card)
    (noHelper : ¬ ∃ a b : Fin 7, a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G r A rootSlot))
    (dense : density G A = 2) (degree : ∀ x ∈ A, 6 ≤ G.deg x) :
    ∃ v ∈ A, ∃ u, G.graph.Adj v u ∧ (rootCompletion G r).trianglesOn v u ≤ 3 := by
  classical
  have extN (v) (hv : v ∈ A) : G.neighbours v \ A = G.neighbours v ∩ rootSet r := by
    ext w
    constructor
    · intro h
      obtain ⟨nw,out⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_inter.mpr ⟨nw,side.boundary ((mem_vertexBoundary _ _ _).mpr
        ⟨out,v,hv,(mem_neighbours _ _ _).mp nw⟩)⟩
    · intro h
      obtain ⟨nw,rt⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨nw,fun wa => Finset.disjoint_left.mp side.disjoint wa rt⟩
  suffices h : ∃ v ∈ A, G.deg v + (G.neighbours v \ A).card ≤ 9 by
    obtain ⟨v,hv,slack⟩ := h
    exact ⟨v,hv,weightedIncidentEdge r A side internal noHelper hv (extN v hv ▸ slack)⟩
  by_contra! high
  have count := LowSide.double_incident G A
  have ten : A.card * 10 ≤ 2 * G.incident A := by
    rw [← count]
    simpa using Finset.sum_le_sum (s := A) (f := fun _ => 10)
      (g := fun v => G.deg v + (G.neighbours v \ A).card) (fun v hv => Nat.succ_le_of_lt (high v hv))
  have small : A.card ≤ 2 := by unfold density at dense; omega
  by_cases two : A.card = 2
  · have := LowSide.small_heavy A degree (.inl two)
    omega
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp [density,incidentCount,incidentEdges] at dense
  have pos := Finset.card_pos.mpr ne
  obtain ⟨v,av⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  have hv : v ∈ A := av ▸ Finset.mem_singleton_self _
  have nh : G.neighbours v ⊆ rootSet r := by
    intro x hx
    have vx := (mem_neighbours _ _ _).mp hx
    apply side.boundary ((mem_vertexBoundary _ _ _).mpr ⟨?_,v,hv,vx⟩)
    rw [av,Finset.mem_singleton]
    exact vx.ne.symm
  have bound := Finset.card_le_card nh
  rw [card_neighbours,roots_card] at bound
  have := degree v hv
  omega

end C21.Graph.RootedSeparation

#print axioms C21.Graph.RootedSeparation.helpersAtWeightedVertex
#print axioms C21.Graph.RootedSeparation.weightedIncidentEdge
#print axioms C21.Graph.RootedSeparation.degreeFiveNonedge
#print axioms C21.Graph.RootedSeparation.existsWeightedEdge
