import C21.HelperReductions
import C21.EdgeContraction

/-! The labelled projection of the single-edge quotient used by
`edgeContraction`, together with rooted models of its closed sides. -/

namespace C21.Graph.HelperContraction

open RootedSeparation HelperReductions

variable {G : Graph} {x y : Fin G.n} (e : G.graph.Adj x y)

private noncomputable def labels := Fintype.equivFin {z : Fin G.n // z ≠ x}

noncomputable def proj (z : Fin G.n) : Fin (edgeContraction e).n :=
  if h : z = x then labels (x := x) ⟨y,e.ne.symm⟩ else labels (x := x) ⟨z,h⟩

noncomputable def rep (i : Fin (edgeContraction e).n) : Fin G.n :=
  ((labels (x := x)).symm i).val

theorem rep_ne (i : Fin (edgeContraction e).n) : rep e i ≠ x :=
  ((labels (x := x)).symm i).property

@[simp] theorem proj_rep (i : Fin (edgeContraction e).n) : proj e (rep e i) = i := by
  simp [proj,rep,((labels (x := x)).symm i).property]

theorem rep_proj {v : Fin G.n} (h : v ≠ x) : rep e (proj e v) = v := by
  simp [proj,rep,h]

theorem folded : proj e x = proj e y := by simp [proj,e.ne.symm]

theorem same {a b : Fin G.n} (eq : proj e a = proj e b) :
    a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_cases ax : a = x
  · subst a
    by_cases bx : b = x
    · exact .inl bx.symm
    · exact .inr (.inl ⟨rfl,(rep_proj e bx).symm.trans
        ((congrArg (rep e) (eq.symm.trans (folded e))).trans (rep_proj e e.ne.symm))⟩)
  · by_cases bx : b = x
    · subst b
      exact .inr (.inr ⟨(rep_proj e ax).symm.trans
        ((congrArg (rep e) (eq.trans (folded e))).trans (rep_proj e e.ne.symm)),rfl⟩)
    · exact .inl ((rep_proj e ax).symm.trans ((congrArg (rep e) eq).trans (rep_proj e bx)))

theorem adj (i j : Fin (edgeContraction e).n) :
    (edgeContraction e).graph.Adj i j ↔
      i ≠ j ∧ ∃ a b, proj e a = i ∧ proj e b = j ∧ G.graph.Adj a b := Iff.rfl

noncomputable def pre (Z : Finset (Fin (edgeContraction e).n)) :=
  Finset.univ.filter (fun w => proj e w ∈ Z)

@[simp] theorem mem_pre (Z : Finset (Fin (edgeContraction e).n)) (v : Fin G.n) :
    v ∈ pre e Z ↔ proj e v ∈ Z := by simp [pre]

noncomputable def openSide (A : Finset (Fin G.n)) :
    Finset (Fin (edgeContraction e).n) := Finset.univ.filter (fun i => rep e i ∈ A)

@[simp] theorem mem_openSide (A : Finset (Fin G.n)) (i : Fin (edgeContraction e).n) :
    i ∈ openSide e A ↔ rep e i ∈ A := by simp [openSide]

theorem openSide_card {A : Finset (Fin G.n)} (hx : x ∈ A) :
    (openSide e A).card + 1 = A.card := by
  classical
  have eq : (openSide e A).image (rep e) = A.erase x := by
    ext z
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_erase.mpr ⟨rep_ne e i,(mem_openSide _ _ _).mp hi⟩
    · intro h
      obtain ⟨ne,ha⟩ := Finset.mem_erase.mp h
      exact Finset.mem_image.mpr ⟨proj e z,(mem_openSide _ _ _).mpr (by rwa [rep_proj e ne]),rep_proj e ne⟩
  have count := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg (proj e) h)] at count
  rw [count,Finset.card_erase_add_one hx]

noncomputable def roots (r : Fin 5 ↪ Fin G.n) (nx : x ∉ rootSet r) :
    Fin 5 ↪ Fin (edgeContraction e).n where
  toFun := fun i => proj e (r i)
  inj' := by
    intro i j h
    have off (i : Fin 5) : r i ≠ x := fun eq => nx ((mem_roots _ _).mpr ⟨i,eq⟩)
    exact r.injective ((rep_proj e (off i)).symm.trans ((congrArg (rep e) h).trans (rep_proj e (off j))))

theorem mem_newRoots {r : Fin 5 ↪ Fin G.n} {nx : x ∉ rootSet r}
    (i : Fin (edgeContraction e).n) :
    i ∈ rootSet (roots e r nx) ↔ rep e i ∈ rootSet r := by
  rw [mem_roots,mem_roots]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,(rep_proj e (show r j ≠ x from fun eq => nx ((mem_roots _ _).mpr ⟨j,eq⟩))).symm⟩
  · rintro ⟨j,h⟩
    exact ⟨j,(congrArg (proj e) h).trans (proj_rep e _)⟩

theorem rep_adj {a b : Fin (edgeContraction e).n} (h : (edgeContraction e).graph.Adj a b) :
    G.graph.Adj (rep e a) (rep e b) ∨
    (rep e a = y ∧ G.graph.Adj x (rep e b)) ∨
    (rep e b = y ∧ G.graph.Adj (rep e a) x) := by
  obtain ⟨ne,u,v,rfl,rfl,uv⟩ := (adj e _ _).mp h
  by_cases ux : u = x
  · subst u
    have vx := uv.ne.symm
    rw [folded e,rep_proj e e.ne.symm,rep_proj e vx]
    exact .inr (.inl ⟨rfl,uv⟩)
  by_cases vx : v = x
  · subst v
    rw [rep_proj e ux,folded e,rep_proj e e.ne.symm]
    exact .inr (.inr ⟨rfl,uv⟩)
  exact .inl (by rwa [rep_proj e ux,rep_proj e vx])

theorem rootedSide {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}
    (h : Side G r A) (hx : x ∈ A) :
    Side (edgeContraction e) (roots e r (Finset.disjoint_left.mp h.disjoint hx)) (openSide e A) := by
  have closed {z v : Fin G.n} (va : v ∈ A) (vz : G.graph.Adj v z) (out : z ∉ A) :=
    h.boundary ((mem_vertexBoundary _ _ _).mpr ⟨out,v,va,vz⟩)
  refine ⟨Finset.disjoint_left.mpr (fun _ ha hr => Finset.disjoint_left.mp h.disjoint
    ((mem_openSide _ _ _).mp ha) ((mem_newRoots _ _).mp hr)),?_⟩
  intro b hb
  obtain ⟨out,a,ha,ab⟩ := (mem_vertexBoundary _ _ _).mp hb
  have bn : rep e b ∉ A := fun hb => out ((mem_openSide _ _ _).mpr hb)
  apply (mem_newRoots _ _).mpr
  rcases rep_adj e ab with z | ⟨_,z⟩ | ⟨by',_⟩
  · exact closed ((mem_openSide _ _ _).mp ha) z bn
  · exact closed hx z bn
  · exact closed hx (by rwa [by']) bn

theorem sideMinor {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}
    (h : Side G r A) (hx : x ∈ A) :
    Nonempty (SideMinor (edgeContraction e) (roots e r (Finset.disjoint_left.mp h.disjoint hx))
      (openSide e A) G r A) := by
  refine ⟨{ bag := fun i z => proj e z = i
            inhabited := fun i => ⟨rep e i,proj_rep e i⟩
            exclusive := fun ha hb => ha.symm.trans hb
            connected := ?_
            contact := ?_
            roots := fun _ => rfl
            supported := ?_ }⟩
  · intro i a b ha hb
    rcases same e (ha.trans hb.symm) with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .refl ha
    · exact .step (.refl ha) e hb
    · exact .step (.refl ha) e.symm hb
  · exact fun h => ((adj e _ _).mp h).2
  · intro i hi z hz
    by_cases eq : z = x
    · exact .inl (eq ▸ hx)
    rw [←hz] at hi
    rcases hi with ha | hr
    · exact .inl (rep_proj e eq ▸ (mem_openSide _ _ _).mp ha)
    · exact .inr (rep_proj e eq ▸ (mem_newRoots _ _).mp hr)

/-- The inverse image of a small separator has exactly the additional vertex
forced by internal five-connectivity. Both edge ends must lie in the boundary. -/
theorem liftShore {A : Finset (Fin G.n)} (hx : x ∈ A)
    (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card)
    {Z : Finset (Fin (edgeContraction e).n)} (sub : Z ⊆ openSide e A) (hn : Z.Nonempty)
    (small : ((edgeContraction e).boundary Z).card ≤ 4) :
    pre e Z ⊂ A ∧ (pre e Z).card = Z.card ∧ (G.boundary (pre e Z)).card = 5 ∧
      x ∈ G.boundary (pre e Z) ∧ y ∈ G.boundary (pre e Z) := by
  classical
  let T := G.boundary (pre e Z)
  let B := (edgeContraction e).boundary Z
  have za : pre e Z ⊆ A := by
    intro v hv
    by_cases vx : v = x
    · exact vx ▸ hx
    have h := (mem_openSide _ _ _).mp (sub ((mem_pre _ _ _).mp hv))
    rwa [rep_proj e vx] at h
  have nz : (pre e Z).Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨rep e i,by simpa using hi⟩
  have lo : 5 ≤ T.card := internal _ za nz
  have maps {v} (hv : v ∈ T) : proj e v ∈ B := by
    obtain ⟨out,w,hw,edge⟩ := (mem_vertexBoundary _ _ _).mp hv
    have wi := (mem_pre _ _ _).mp hw
    have no : proj e v ∉ Z := fun h => out ((mem_pre _ _ _).mpr h)
    exact (mem_vertexBoundary _ _ _).mpr ⟨no,proj e w,wi,
      (adj e _ _).mpr ⟨fun eq => no (eq ▸ wi),w,v,rfl,rfl,edge⟩⟩
  have both : x ∈ T ∧ y ∈ T := by
    by_contra h
    have inj : (T : Set (Fin G.n)).InjOn (proj e) := by
      intro a ha b hb eq
      rcases same e eq with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (h ⟨ha,hb⟩).elim
      · exact (h ⟨hb,ha⟩).elim
    have upper := Finset.card_le_card_of_injOn (proj e) (fun _ h => maps h) inj
    change B.card ≤ 4 at small
    omega
  have xout := ((mem_vertexBoundary _ _ _).mp both.1).1
  have bound : (T.erase x).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (proj e) (fun _ h => maps (Finset.mem_of_mem_erase h))
    intro a ha b hb eq
    exact (rep_proj e (Finset.mem_erase.mp ha).1).symm.trans
      ((congrArg (rep e) eq).trans (rep_proj e (Finset.mem_erase.mp hb).1))
  have size := Finset.card_erase_add_one both.1
  have count : (pre e Z).card = Z.card := by
    have im : (pre e Z).image (proj e) = Z := by
      ext i
      constructor
      · intro h
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
        exact (mem_pre _ _ _).mp hw
      · intro h
        exact Finset.mem_image.mpr ⟨rep e i,by simpa using h,proj_rep e i⟩
    have inj : ((pre e Z) : Set (Fin G.n)).InjOn (proj e) := by
      intro a ha b hb eq
      rcases same e eq with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (xout ha).elim
      · exact (xout hb).elim
    exact (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card im)
  have strict : pre e Z ⊂ A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨za,fun eq => xout (eq ▸ hx)⟩
  change B.card ≤ 4 at small
  exact ⟨strict,count,by change T.card = 5; omega,both⟩

/-- Lifting incident edges from a quotient shore, with strict inequality if
the shore contains a common neighbour of the two contracted vertices. -/
theorem incidentLift
    (A : Finset (Fin (edgeContraction e).n)) : (edgeContraction e).incident A ≤ G.incident (pre e A) ∧
    ∀ w ∈ pre e A, G.graph.Adj x w → G.graph.Adj y w →
      (edgeContraction e).incident A < G.incident (pre e A) := by
  classical
  let I := incidentEdges G.graph (pre e A)
  let J := incidentEdges (edgeContraction e).graph A
  have image_le (K : Finset (Sym2 (Fin G.n)))
      (surj : ∀ i j, (edgeContraction e).graph.Adj i j → i ∈ A ∨ j ∈ A →
        ∃ f ∈ K, Sym2.map (proj e) f = s(i,j)) : J.card ≤ K.card := by
    have sub : J ⊆ K.image (Sym2.map (proj e)) := by
      intro e
      induction e using Sym2.inductionOn with
      | _ i j =>
        intro he
        obtain ⟨edge,z,hz,hit⟩ := (mem_incidentEdges _ _ _).mp he
        rcases Sym2.mem_iff.mp hit with rfl | rfl
        · exact Finset.mem_image.mpr (surj _ _ edge (.inl hz))
        · exact Finset.mem_image.mpr (surj _ _ edge (.inr hz))
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have lifted {i j : Fin (edgeContraction e).n} (h : (edgeContraction e).graph.Adj i j) (touch : i ∈ A ∨ j ∈ A) :
      ∃ f ∈ I, Sym2.map (proj e) f = s(i,j) := by
    obtain ⟨_,a,b,rfl,rfl,edge⟩ := h
    refine ⟨s(a,b),(mem_incidentEdges _ _ _).mpr ⟨edge,?_⟩,rfl⟩
    rcases touch with h | h
    · exact ⟨a,by simpa [pre] using h,Sym2.mem_mk_left _ _⟩
    · exact ⟨b,by simpa [pre] using h,Sym2.mem_mk_right _ _⟩
  refine ⟨image_le I (fun _ _ => lifted),?_⟩
  intro w hw xw yw
  have present : s(x,w) ∈ I := (mem_incidentEdges _ _ _).mpr ⟨xw,w,hw,Sym2.mem_mk_right _ _⟩
  have bound := image_le (I.erase s(x,w)) (by
    intro i j edge touch
    obtain ⟨f,hf,eq⟩ := lifted edge touch
    by_cases erased : f = s(x,w)
    · subst f
      have different : s(y,w) ≠ s(x,w) := by
        intro h
        rcases Sym2.eq_iff.mp h with h | h
        · exact e.ne h.1.symm
        · exact yw.ne h.1
      have inside : s(y,w) ∈ I := (mem_incidentEdges _ _ _).mpr ⟨yw,w,hw,Sym2.mem_mk_right _ _⟩
      exact ⟨s(y,w),Finset.mem_erase.mpr ⟨different,inside⟩,
        (show s(proj e y,proj e w) = s(proj e x,proj e w) by rw [folded e]).trans eq⟩
    · exact ⟨f,Finset.mem_erase.mpr ⟨erased,hf⟩,eq⟩)
  have card := Finset.card_erase_add_one present
  change J.card < I.card
  omega

end C21.Graph.HelperContraction
