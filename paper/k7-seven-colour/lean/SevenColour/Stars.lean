import SevenColour.Bridge

/-! Contracting disjoint stars and extending the resulting partial colouring. -/
namespace SevenColour
open C21 C21.Graph
variable {G : Graph}

def Independent (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.graph.Adj x y

/-- A retraction that moves each point only along an edge gives a star minor.
Every nontrivial one has a proper colouring in a critical graph. -/
theorem fold_colour {k : ℕ} (crit : CriticalAt k G) (f : Fin G.n → Fin G.n)
    (ret : ∀ x, f (f x) = f x) (step : ∀ x, x = f x ∨ G.graph.Adj x (f x))
    (move : ∃ x, x ≠ f x) :
    ∃ c : Fin G.n → Fin k, (∀ x y, f x = f y → c x = c y) ∧
      ∀ x y, G.graph.Adj x y → f x ≠ f y → c x ≠ c y := by
  classical
  let S := Finset.univ.image f
  let e : (↥S) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let q (x : Fin G.n) := e ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have eq (x y) : q x = q y ↔ f x = f y := by
    constructor
    · intro h
      exact congrArg Subtype.val (e.injective h)
    · intro h
      exact congrArg e (Subtype.ext h)
  have onto (i : Fin S.card) : ∃ x, q x = i := by
    obtain ⟨⟨v,hv⟩, rfl⟩ := e.surjective i
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hv
    exact ⟨x, congrArg e (Subtype.ext hx)⟩
  let J : SimpleGraph (Fin S.card) :=
    { Adj := fun i j => i ≠ j ∧ ∃ x y, q x = i ∧ q y = j ∧ G.graph.Adj x y
      symm := by rintro i j ⟨ne,x,y,hx,hy,a⟩; exact ⟨ne.symm,y,x,hy,hx,a.symm⟩
      loopless := fun _ h => h.1 rfl }
  let H : Graph := ⟨S.card,J⟩
  have minor : H.Minor G := by
    refine ⟨{ bag := fun i x => q x = i
              inhabited := onto
              exclusive := fun a b => a.symm.trans b
              connected := ?_
              contact := fun a => a.2 }⟩
    intro i x y hx hy
    have path (z) (hz : q z = i) : Within G.graph (fun w => q w = i) z (f z) := by
      rcases step z with h | h
      · rw [← h]; exact .refl hz
      · exact .step (.refl hz) h (((eq _ _).mpr (ret z)).trans hz)
    have same := (eq _ _).mp (hx.trans hy.symm)
    have p := path x hx
    rw [same] at p
    exact p.trans (path y hy).reverse
  have proper : H.ProperMinor G := by
    refine ⟨minor, ?_⟩
    rintro ⟨iso⟩
    have size : S.card = G.n := by
      have h := Fintype.card_congr iso.toEquiv
      simpa [H] using h
    have inj : Set.InjOn f (↑(Finset.univ : Finset (Fin G.n))) :=
      Finset.card_image_iff.mp (by simpa [S] using size)
    obtain ⟨x,hx⟩ := move
    exact hx (inj (Finset.mem_univ _) (Finset.mem_univ _) (ret x).symm)
  obtain ⟨colour⟩ := crit.2 H proper
  exact ⟨fun x => colour (q x), fun x y h => congrArg colour ((eq x y).mpr h),
    fun x y a ne => colour.valid ⟨mt (eq _ _).mp ne,x,y,rfl,rfl,a⟩⟩

private theorem spare {k : ℕ} {U : Finset (Fin k)} (h : U.card < k) : ∃ a, a ∉ U := by
  by_contra! full
  have le := Finset.card_le_card (show Finset.univ ⊆ U from fun x _ => full x)
  simp at le
  omega

private theorem mono_bound {V : Type} [DecidableEq V] {k : ℕ} (c : V → Fin k)
    {T U : Finset V} (_sub : T ⊆ U) (mono : ∀ x ∈ T, ∀ y ∈ T, c x = c y) :
    (U.image c).card ≤ ((U \ T).image c).card + 1 := by
  rcases T.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · simp [h]
  refine (Finset.card_le_card ?_).trans (Finset.card_insert_le (c a) ((U \ T).image c))
  intro b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  by_cases h : x ∈ T
  · exact Finset.mem_insert.mpr (.inl (mono x h a ha))
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,h⟩,rfl⟩))

/-- Dirac's neighbourhood inequality for the palette used in this paper. -/
theorem dirac (crit : CriticalAt 7 G) (u : Fin G.n) (S : Finset (Fin G.n))
    (sub : S ⊆ G.neighbours u) (ind : Independent G S) (nonempty : S.Nonempty) :
    S.card + 6 ≤ G.deg u := by
  classical
  let f (x : Fin G.n) := if x ∈ S then u else x
  have hu : u ∉ S := fun h => G.graph.loopless u ((G.mem_neighbours u u).mp (sub h))
  have ret (x) : f (f x) = f x := by by_cases h : x ∈ S <;> simp [f,h,hu]
  have step (x) : x = f x ∨ G.graph.Adj x (f x) := by
    by_cases h : x ∈ S
    · right; simpa [f,h] using ((G.mem_neighbours u x).mp (sub h)).symm
    · left; simp [f,h]
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨c,eq,diff⟩ := fold_colour crit f ret step ⟨a,by simp [f,ha]; exact fun h => hu (h ▸ ha)⟩
  have count := mono_bound c sub (fun x hx y hy => eq x y (by simp [f,hx,hy]))
  have bound := count.trans (Nat.add_le_add_right Finset.card_image_le 1)
  have size := Finset.card_sdiff_add_card_eq_card sub
  rw [G.card_neighbours] at size
  by_contra fail
  obtain ⟨b,hb⟩ := spare (U := (G.neighbours u).image c) (by omega)
  apply crit.1
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x = u then b else c x) ?_⟩
  intro x y xy
  dsimp only
  split_ifs with hx hy hy
  · exact (xy.ne (hx.trans hy.symm)).elim
  · exact fun h => hb (Finset.mem_image.mpr ⟨y,(G.mem_neighbours _ _).mpr (hx ▸ xy),h.symm⟩)
  · exact fun h => hb (Finset.mem_image.mpr ⟨x,(G.mem_neighbours _ _).mpr (hy ▸ xy.symm),h⟩)
  · apply diff x y xy
    by_cases xs : x ∈ S <;> by_cases ys : y ∈ S
    · exact (ind x xs y ys xy).elim
    · simp [f,xs,ys,Ne.symm hy]
    · simp [f,xs,ys,hx]
    · simp [f,xs,ys,xy.ne]


private theorem extend_one (u : Fin G.n) (V : Fin G.n → Prop) (c : Fin G.n → Fin 7)
    (good : ∀ x y, V x → V y → G.graph.Adj x y → c x ≠ c y)
    (b : Fin 7) (avail : ∀ x, V x → G.graph.Adj u x → c x ≠ b) :
    let d := fun x => if x = u then b else c x
    ∀ x y, (x = u ∨ V x) → (y = u ∨ V y) → G.graph.Adj x y → d x ≠ d y := by
  intro d x y hx hy xy
  dsimp [d]
  split_ifs with h k k
  · exact (xy.ne (h.trans k.symm)).elim
  · exact Ne.symm (avail y (hy.resolve_left k) (h ▸ xy))
  · exact avail x (hx.resolve_left h) (k ▸ xy.symm)
  · exact good x y (hx.resolve_left h) (hy.resolve_left k) xy

/-- Part VII. Two triples can be folded in the same minor. The first includes
at least two neighbours of the second centre. -/
theorem two_stars (crit : CriticalAt 7 G) {u v : Fin G.n} (uv : G.graph.Adj u v)
    (du : G.deg u = 9) (dv : G.deg v = 9)
    (I J : Finset (Fin G.n)) (ci : I.card = 3) (cj : J.card = 3)
    (si : I ⊆ (G.neighbours u).erase v) (sj : J ⊆ (G.neighbours v).erase u)
    (ii : Independent G I) (ij : Independent G J) (dis : Disjoint I J)
    (pair : 2 ≤ (I ∩ G.neighbours v).card) : False := by
  classical
  have vi : v ∉ I := fun h => (Finset.mem_erase.mp (si h)).1 rfl
  have uj : u ∉ J := fun h => (Finset.mem_erase.mp (sj h)).1 rfl
  have ni (x) (h : x ∈ I) := (G.mem_neighbours u x).mp (Finset.mem_erase.mp (si h)).2
  have nj (x) (h : x ∈ J) := (G.mem_neighbours v x).mp (Finset.mem_erase.mp (sj h)).2
  have ui : u ∉ I := fun h => (ni u h).ne rfl
  have vj : v ∉ J := fun h => (nj v h).ne rfl
  let f (x : Fin G.n) := if x ∈ I then u else if x ∈ J then v else x
  have fi (x) (h : x ∈ I) : f x = u := by simp [f,h]
  have fj (x) (h : x ∈ J) : f x = v := by
    have h' : x ∉ I := fun g => Finset.disjoint_left.mp dis g h
    simp [f,h,h']
  have ret (x) : f (f x) = f x := by
    by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;> simp [f,hi,hj,ui,uj,vi,vj]
  have step (x) : x = f x ∨ G.graph.Adj x (f x) := by
    by_cases hi : x ∈ I
    · rw [fi _ hi]; exact .inr (ni _ hi).symm
    by_cases hj : x ∈ J
    · rw [fj _ hj]; exact .inr (nj _ hj).symm
    left; simp [f,hi,hj]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have move : a ≠ f a := by rw [fi _ ha]; exact (ni _ ha).ne.symm
  obtain ⟨c,eq,diff⟩ := fold_colour crit f ret step ⟨a,move⟩
  have mi (x) (h : x ∈ I) (y) (g : y ∈ I) := eq x y ((fi _ h).trans (fi _ g).symm)
  have mj (x) (h : x ∈ J) (y) (g : y ∈ J) := eq x y ((fj _ h).trans (fj _ g).symm)
  let V (x : Fin G.n) := x ≠ u ∧ x ≠ v
  have good : ∀ x y, V x → V y → G.graph.Adj x y → c x ≠ c y := by
    rintro x y ⟨xu,xv⟩ ⟨yu,yv⟩ xy
    apply diff x y xy
    have h1 : x ∈ I → y ∉ I := fun h g => ii x h y g xy
    have h2 : x ∈ J → y ∉ J := fun h g => ij x h y g xy
    by_cases xi : x ∈ I
    · rw [fi _ xi]
      by_cases yj : y ∈ J
      · rw [fj _ yj]; exact uv.ne
      simp [f,h1 xi,yj,Ne.symm yu]
    by_cases xj : x ∈ J
    · rw [fj _ xj]
      by_cases yi : y ∈ I
      · rw [fi _ yi]; exact uv.ne.symm
      simp [f,h2 xj,yi,Ne.symm yv]
    by_cases yi : y ∈ I
    · rw [fi _ yi]; simp [f,xi,xj,xu]
    by_cases yj : y ∈ J
    · rw [fj _ yj]; simp [f,xi,xj,xv]
    simp [f,xi,xj,yi,yj,xy.ne]
  let U := (G.neighbours u).erase v
  let W := (G.neighbours v).erase u
  have cu : U.card = 8 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighbours _ _).mpr uv),G.card_neighbours,du]
  have cv : W.card = 8 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighbours _ _).mpr uv.symm),G.card_neighbours,dv]
  have lu : (U.image c).card ≤ 6 := by
    have h : (U.image c).card ≤ (U \ I).card + 1 :=
      (mono_bound c si mi).trans (Nat.add_le_add_right Finset.card_image_le 1)
    rw [Finset.card_sdiff si,cu,ci] at h
    exact h
  have lv : (W.image c).card ≤ 5 := by
    let T := I ∩ G.neighbours v
    have sub : T ⊆ W \ J := by
      intro x hx
      obtain ⟨hi,hv⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(ni _ hi).ne.symm,hv⟩,
        fun g => Finset.disjoint_left.mp dis hi g⟩
    have h := mono_bound c sub (fun x hx y hy =>
      mi x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1)
    have bound : (W.image c).card ≤ ((W \ J) \ T).card + 1 + 1 :=
      (mono_bound c sj mj).trans (Nat.add_le_add_right
        (h.trans (Nat.add_le_add_right Finset.card_image_le 1)) 1)
    rw [Finset.card_sdiff sub,Finset.card_sdiff sj,cv,cj] at bound
    change 2 ≤ T.card at pair
    omega
  obtain ⟨p,hp⟩ := spare (U := U.image c) (by omega)
  obtain ⟨q,hq⟩ := spare (U := insert p (W.image c))
    ((Finset.card_insert_le _ _).trans_lt (by omega))
  let d (x : Fin G.n) := if x = u then p else c x
  have one := extend_one u V c good p (by
    intro x vx ux e
    exact hp (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr
      ⟨vx.2,(G.mem_neighbours _ _).mpr ux⟩,e⟩))
  have two := extend_one v (fun x => x = u ∨ V x) d one q (by
    intro x hx vx e
    apply hq
    by_cases h : x = u
    · exact Finset.mem_insert.mpr (.inl (by simpa [d,h] using e.symm))
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨x,
      Finset.mem_erase.mpr ⟨h,(G.mem_neighbours _ _).mpr vx⟩,by simpa [d,h] using e⟩)))
  have all (x) : x = v ∨ x = u ∨ V x := by unfold V; tauto
  exact crit.1 ⟨SimpleGraph.Coloring.mk (fun x => if x = v then q else d x)
    (fun {x y} => two x y (all x) (all y))⟩

end SevenColour
