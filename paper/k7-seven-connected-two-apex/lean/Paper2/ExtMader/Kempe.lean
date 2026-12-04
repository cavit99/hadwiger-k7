module

public import Paper2.ExtMader.CriticalColouring

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- Exchange two colours on a set with no crossing edge using just those colours. -/
noncomputable def swapOn (c : G.Coloring (Fin k)) (i j : Fin k) (U : Set V)
    (hU : ∀ ⦃x y⦄, x ∈ U → y ∉ U → G.Adj x y →
      c x ∈ ({i, j} : Set (Fin k)) → c y ∉ ({i, j} : Set (Fin k))) :
    G.Coloring (Fin k) := by
  classical
  let f (v : V) := if v ∈ U then Equiv.swap i j (c v) else c v
  have cross {x y} (hx : x ∈ U) (hy : y ∉ U) (hxy : G.Adj x y) : f x ≠ f y := by
    simp only [f, hx, hy, ite_true, ite_false]
    by_cases hi : c x = i
    · have hj := hU hx hy hxy (Or.inl hi)
      rw [hi, Equiv.swap_apply_left]
      exact fun h => hj (Or.inr h.symm)
    by_cases hj : c x = j
    · have hi' := hU hx hy hxy (Or.inr hj)
      rw [hj, Equiv.swap_apply_right]
      exact fun h => hi' (Or.inl h.symm)
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    exact c.valid hxy
  refine ⟨f, ?_⟩
  intro x y hxy
  change f x ≠ f y
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simpa [f, hx, hy] using c.valid hxy
  · exact cross hx hy hxy
  · exact (cross hy hx hxy.symm).symm
  · simpa [f, hx, hy] using c.valid hxy

theorem swapOn_of_mem (c : G.Coloring (Fin k)) (i j : Fin k) {U : Set V} {v : V}
    (hU) (hv : v ∈ U) : swapOn c i j U hU v = Equiv.swap i j (c v) := by
  simp [swapOn, hv]

theorem swapOn_of_notMem (c : G.Coloring (Fin k)) (i j : Fin k) {U : Set V} {v : V}
    (hU) (hv : v ∉ U) : swapOn c i j U hU v = c v := by
  simp [swapOn, hv]

/-- In a colouring using as many colours as possible on `S`, any two vertices
of `S` of colour `i` lie in one component of the graph on colours `i` and `j`
whenever `j` is absent from `S`. -/
theorem reachable_of_max_colors (c : G.Coloring (Fin k)) (S : Set V)
    (hmax : ∀ c' : G.Coloring (Fin k), (c' '' S).ncard ≤ (c '' S).ncard)
    {i j : Fin k} (hj : j ∉ c '' S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxi : c x = i) (hyi : c y = i) :
    let T := c ⁻¹' ({i, j} : Set (Fin k))
    (G.induce T).Reachable ⟨x, Or.inl hxi⟩ ⟨y, Or.inl hyi⟩ := by
  classical
  dsimp only
  let T := c ⁻¹' ({i, j} : Set (Fin k))
  let x' : T := ⟨x, Or.inl hxi⟩
  change (G.induce T).Reachable x' ⟨y, Or.inl hyi⟩
  by_contra hxy
  let U : Set V := {z | ∃ hz : z ∈ T, (G.induce T).Reachable x' ⟨z, hz⟩}
  have hxU : x ∈ U := ⟨x'.2, Reachable.rfl⟩
  have hyU : y ∉ U := fun ⟨_, hreach⟩ => hxy hreach
  have hU : ∀ ⦃a b⦄, a ∈ U → b ∉ U → G.Adj a b →
      c a ∈ ({i, j} : Set (Fin k)) → c b ∉ ({i, j} : Set (Fin k)) := by
    rintro a b ⟨ha, hra⟩ hb hab _ hb'
    exact hb ⟨hb', hra.trans (show (G.induce T).Adj ⟨a, ha⟩ ⟨b, hb'⟩ from hab).reachable⟩
  let c' := swapOn c i j U hU
  have hcx : c' x = j := by rw [swapOn_of_mem c i j hU hxU, hxi, Equiv.swap_apply_left]
  have hcy : c' y = i := (swapOn_of_notMem c i j hU hyU).trans hyi
  have hsub : c '' S ⊆ c' '' S := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases hi : c v = i
    · exact ⟨y, hy, hcy.trans hi.symm⟩
    have hj' : c v ≠ j := fun h => hj ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    by_cases hvU : v ∈ U
    · rw [swapOn_of_mem c i j hU hvU, Equiv.swap_apply_of_ne_of_ne hi hj']
    · exact swapOn_of_notMem c i j hU hvU
  have hssub : c '' S ⊂ c' '' S := ssubset_iff_subset_ne.mpr ⟨hsub,
    fun he => hj (he ▸ ⟨x, hx, hcx⟩)⟩
  exact (Set.ncard_lt_ncard hssub).not_ge (hmax c')

/-- Take the component containing the root in an induced subgraph and
express its vertex set and closure in the original graph. -/
theorem closed_component_on (Q : Set V) {a : V} (ha : a ∈ Q) :
    ∃ D : Set V, a ∈ D ∧ D ⊆ Q ∧ (G.induce D).Connected ∧
      ∀ ⦃x y⦄, x ∈ D → y ∈ Q → G.Adj x y → y ∈ D := by
  let a' : Q := ⟨a,ha⟩
  let D := (G.induce Q).connectedComponentMk a'
  let C : Set V := Subtype.val '' D.supp
  refine ⟨C,⟨a',rfl,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.2
  · let lift : D.toSimpleGraph →g G.induce C :=
      ⟨fun x => ⟨x.1.1,⟨x.1,x.2,rfl⟩⟩, fun h => h⟩
    exact D.connected_toSimpleGraph.map lift (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  · rintro _ y ⟨x,hx,rfl⟩ hy h
    exact ⟨⟨y,hy⟩, (D.mem_supp_congr_adj
      (show (G.induce Q).Adj x ⟨y,hy⟩ from h)).1 hx, rfl⟩

/-- If two roots must retain equal colours while a protected set is fixed,
a two-colour component joins them whenever the two colours avoid that set. -/
theorem kempe_component_of_forced_equality (c : G.Coloring (Fin k)) (P : Set V)
    {a b : V} {i j : Fin k} (hij : i ≠ j) (ha : c a = i) (hb : c b = i)
    (hP : ∀ x ∈ P, c x ∉ ({i,j} : Set (Fin k)))
    (hforce : ∀ c' : G.Coloring (Fin k), Set.EqOn c' c P → c' a = c' b) :
    ∃ C : Set V, a ∈ C ∧ b ∈ C ∧ (G.induce C).Connected ∧
      ∀ x ∈ C, c x ∈ ({i,j} : Set (Fin k)) := by
  classical
  let T := c ⁻¹' ({i,j} : Set (Fin k))
  obtain ⟨C,haC,hCt,hconn,hcl⟩ := closed_component_on (G := G) T (show a ∈ T from Or.inl ha)
  refine ⟨C,haC,?_,hconn,hCt⟩
  by_contra hbc
  have hC : ∀ ⦃x y⦄, x ∈ C → y ∉ C → G.Adj x y →
      c x ∈ ({i,j} : Set (Fin k)) → c y ∉ ({i,j} : Set (Fin k)) :=
    fun _ _ hx hy hxy _ hyT => hy (hcl hx hyT hxy)
  let c' := swapOn c i j C hC
  have hp : Set.EqOn c' c P := fun v hv => swapOn_of_notMem c i j hC (fun h => hP v hv (hCt h))
  have he := hforce c' hp
  change swapOn c i j C hC a = swapOn c i j C hC b at he
  rw [swapOn_of_mem c i j hC haC, swapOn_of_notMem c i j hC hbc, ha, hb, Equiv.swap_apply_left] at he
  exact hij he.symm

end Paper2.ExtMader
