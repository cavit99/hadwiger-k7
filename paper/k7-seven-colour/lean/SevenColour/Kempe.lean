import SevenColour.Stars

/-! Section 4. The six roots share a single colouring. Removing the
contracted colour also removes the centre and all three assigned vertices. -/
namespace SevenColour.Kempe
open C21 C21.Graph Finset

variable {G : Graph} {u : Fin G.n} {T : Finset (Fin G.n)} {r : Fin 6 ↪ Fin G.n}

def ProperOff (G : Graph) (u : Fin G.n) (c : Fin G.n → Fin 7) : Prop :=
  ∀ x y, x ≠ u → y ≠ u → G.graph.Adj x y → c x ≠ c y

theorem sees_all (crit : CriticalAt 7 G) {c : Fin G.n → Fin 7} (good : ProperOff G u c)
    (b : Fin 7) : ∃ x ∈ G.neighbours u, c x = b := by
  by_contra! miss
  apply crit.1
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x = u then b else c x) ?_⟩
  intro x y xy
  dsimp only
  split_ifs with hx hy hy
  · exact (xy.ne (hx.trans hy.symm)).elim
  · exact (miss y ((mem_neighbours _ _ _).mpr (hx ▸ xy))).symm
  · exact miss x ((mem_neighbours _ _ _).mpr (hy ▸ xy.symm))
  exact good x y hx hy xy

theorem contract_independent (crit : CriticalAt 7 G) (sub : T ⊆ G.neighbours u)
    (ind : Independent G T) (nonempty : T.Nonempty) :
    ∃ c, ProperOff G u c ∧ ∀ x ∈ T, c x = c u := by
  let f (x : Fin G.n) := if x ∈ T then u else x
  have hu : u ∉ T := fun h => G.graph.loopless u ((G.mem_neighbours u u).mp (sub h))
  have ret (x) : f (f x) = f x := by by_cases h : x ∈ T <;> simp [f,h,hu]
  have step (x) : x = f x ∨ G.graph.Adj x (f x) := by
    by_cases h : x ∈ T
    · right; simpa [f,h] using ((G.mem_neighbours u x).mp (sub h)).symm
    · left; simp [f,h]
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨c,eq,diff⟩ := fold_colour crit f ret step ⟨a,by simp [f,ha]; exact fun h => hu (h ▸ ha)⟩
  refine ⟨c,?_,fun x hx => eq x u (by simp [f,hx,hu])⟩
  intro x y hx hy xy
  apply diff x y xy
  by_cases xs : x ∈ T <;> by_cases ys : y ∈ T
  · exact (ind x xs y ys xy).elim
  · simp [f,xs,ys,Ne.symm hy]
  · simp [f,xs,ys,hx]
  · simp [f,xs,ys,xy.ne]

/-- If two colours occur just once each in the neighbourhood, the two
corresponding vertices lie in the same two-colour component away from u. -/
theorem chain (crit : CriticalAt 7 G) {c : Fin G.n → Fin 7} (good : ProperOff G u c)
    (a b : Fin G.n) (an : a ∈ G.neighbours u)
    (ua : ∀ x ∈ G.neighbours u, c x = c a → x = a)
    (ub : ∀ x ∈ G.neighbours u, c x = c b → x = b) :
    Within G.graph (fun x => x ≠ u ∧ (c x = c a ∨ c x = c b)) a b := by
  classical
  let S (x) := x ≠ u ∧ (c x = c a ∨ c x = c b)
  let R (x) := Within G.graph S a x
  let e := Equiv.swap (c a) (c b)
  let d (x) := if R x then e (c x) else c x
  have cross (x y) (rx : R x) (ry : ¬R y) (yu : y ≠ u) (edge : G.graph.Adj x y) :
      e (c x) ≠ c y := by
    intro eq
    apply ry
    apply Within.step rx edge
    refine ⟨yu,?_⟩
    rw [← eq]
    rcases rx.finish.2 with h | h <;> simp [e,h]
  have proper : ProperOff G u d := by
    intro x y xu yu edge
    unfold d
    split_ifs with rx ry ry
    · exact e.injective.ne (good x y xu yu edge)
    · exact cross x y rx ry yu edge
    · exact (cross y x ry rx xu edge.symm).symm
    exact good x y xu yu edge
  obtain ⟨x,hx,col⟩ := sees_all crit proper (c a)
  unfold d at col
  split_ifs at col with rx
  · have eq : c x = c b := e.injective (col.trans (by simp [e]))
    have rb : R b := (ub x hx eq) ▸ rx
    exact rb
  have ra : R a := .refl ⟨((mem_neighbours _ _ _).mp an).ne.symm,Or.inl rfl⟩
  exact (rx ((ua x hx col).symm ▸ ra)).elim

#print axioms chain

structure Web (G : Graph) (r : Fin 6 ↪ Fin G.n) (c : Fin G.n → Option (Fin 6)) : Prop where
  roots : ∀ i, c (r i) = some i
  proper : ∀ x y i, G.graph.Adj x y → c x = some i → c y ≠ some i
  paths : ∀ i j, Within G.graph (fun x => c x = some i ∨ c x = some j) (r i) (r j)

/-- The deleted class is labelled none. The other classes are labelled
by their own unique neighbour of the centre. -/
theorem six_roots (crit : CriticalAt 7 G) (sub : T ⊆ G.neighbours u)
    (ind : Independent G T) (nonempty : T.Nonempty)
    (labels : ∀ x, x ∈ G.neighbours u \ T ↔ ∃ i, r i = x) :
    ∃ d : Fin G.n → Option (Fin 6), Web G r d ∧ d u = none ∧ ∀ x ∈ T, d x = none := by
  obtain ⟨c,good,mono⟩ := contract_independent crit sub ind nonempty
  let f : Option (Fin 6) → Fin 7 := fun i => i.elim (c u) (fun j => c (r j))
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨x,hx,rfl⟩ := sees_all crit good b
    by_cases xt : x ∈ T
    · exact ⟨none,(mono x xt).symm⟩
    obtain ⟨i,rfl⟩ := (labels x).mp (mem_sdiff.mpr ⟨hx,xt⟩)
    exact ⟨some i,rfl⟩
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simp⟩
  let e := Equiv.ofBijective f bij
  let d (x) := e.symm (c x)
  have du : d u = none := e.symm_apply_apply none
  have dr (i) : d (r i) = some i := e.symm_apply_apply (some i)
  have dt (x) (m : x ∈ T) : d x = none := by unfold d; rw [mono x m]; exact du
  have unique (i) (x) (m : x ∈ G.neighbours u) (eq : c x = c (r i)) : x = r i := by
    have di : d x = some i := (congrArg e.symm eq).trans (dr i)
    have xt : x ∉ T := fun t => by rw [dt x t] at di; contradiction
    obtain ⟨j,rfl⟩ := (labels x).mp (mem_sdiff.mpr ⟨m,xt⟩)
    exact congrArg r (Option.some.inj ((dr j).symm.trans di))
  refine ⟨d,⟨dr,?_,?_⟩,du,dt⟩
  · intro x y i xy a b
    have xu : x ≠ u := fun h => by rw [h,du] at a; contradiction
    have yu : y ≠ u := fun h => by rw [h,du] at b; contradiction
    exact good x y xu yu xy (e.symm.injective (a.trans b.symm))
  · intro i j
    have m := (mem_sdiff.mp ((labels _).mpr ⟨i,rfl⟩)).1
    have p := chain crit good (r i) (r j) m (unique i) (unique j)
    apply p.mono
    intro a ha
    exact ha.2.imp (fun h => (congrArg e.symm h).trans (dr i))
      (fun h => (congrArg e.symm h).trans (dr j))

#check six_roots
#print axioms six_roots

end SevenColour.Kempe
