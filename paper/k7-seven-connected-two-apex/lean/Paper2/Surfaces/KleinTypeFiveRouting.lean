module

public import Paper2.Surfaces.DoubleSplit
public import Paper2.Surfaces.KleinLattice
public import Paper2.Surfaces.KleinRays

/-! Lattice charts and reserved paths for the double conforming split. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

def axialSideDirection (d : Fin 6) (reflected : Bool) : Fin 6 :=
  if reflected then d - 1 else d + 1

def axialOffset (d : Fin 6) (reflected : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  let e := axialDirection d
  let f := axialDirection (axialSideDirection d reflected)
  (p.1 * e.1 + p.2 * f.1, p.1 * e.2 + p.2 * f.2)

/-- Coordinates based on a chosen lattice direction and either choice of
the adjacent direction. -/
def axialChart (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  u + axialOffset d reflected p

theorem axialChart_zero (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) :
    axialChart u d reflected (0, 0) = u := by
  apply Prod.ext <;> simp [axialChart, axialOffset]

private theorem axialChart_first (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) :
    axialChart u d reflected (1, 0) = u + axialDirection d := by
  apply Prod.ext <;> simp [axialChart, axialOffset]

private theorem axialChart_second (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) :
    axialChart u d reflected (0, 1) = u + axialDirection (axialSideDirection d reflected) := by
  apply Prod.ext <;> simp [axialChart, axialOffset]

private theorem axialChart_other_side (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) :
    axialChart u d reflected (1, -1) = u + axialDirection (axialSideDirection d (!reflected)) := by
  have h : ∀ (d : Fin 6) (reflected : Bool),
      axialOffset d reflected (1,-1) = axialDirection (axialSideDirection d (!reflected)) := by decide
  simp only [axialChart, h]

private theorem axialChart_injective (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) :
    Function.Injective (axialChart u d reflected) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext
  all_goals
    fin_cases d <;> cases reflected <;>
      simp [axialChart, axialOffset, axialSideDirection, axialDirection] at h₁ h₂ <;> omega

theorem axialChart_step {j : ℕ} (hj : 4 ≤ j)
    (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) (p : ℤ × ℤ) (i : Fin 6) :
    (kleinMesh j).Adj (axialProjection (by omega) (axialChart u d reflected p))
      (axialProjection (by omega) (axialChart u d reflected (p + axialDirection i))) := by
  have unit_step : ∀ (d : Fin 6) (reflected : Bool) (i : Fin 6),
      ∃ k : Fin 6, axialOffset d reflected (axialDirection i) = axialDirection k := by decide
  obtain ⟨k,hk⟩ := unit_step d reflected i
  have linear : axialOffset d reflected (p + axialDirection i) =
        axialOffset d reflected p + axialOffset d reflected (axialDirection i) := by
    apply Prod.ext <;> simp [axialOffset] <;> ring
  have he : axialChart u d reflected (p + axialDirection i) =
      axialChart u d reflected p + axialDirection k := by
    simp only [axialChart, linear, hk, add_assoc]
  rw [he]
  exact axialProjection_step hj _ _

private theorem axialChart_box (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool)
    (p : ℤ × ℤ) {r : ℤ}
    (hx₀ : -r ≤ p.1) (hx₁ : p.1 ≤ r) (hy₀ : -r ≤ p.2) (hy₁ : p.2 ≤ r) :
    axialChart u d reflected p ∈
      {q | u.1-2*r ≤ q.1 ∧ q.1 ≤ u.1+2*r ∧ u.2-2*r ≤ q.2 ∧ q.2 ≤ u.2+2*r} := by
  fin_cases d <;> cases reflected <;>
    simp [axialChart, axialOffset, axialSideDirection, axialDirection] <;> omega

private theorem chart_projection_inj {j : ℕ} (hj : 0 < j)
    (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) {r : ℤ} (hr : 8*r < j) :
    InjOn (axialProjection hj ∘ axialChart u d reflected)
      {p | -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r} := by
  intro p hp q hq he
  refine axialChart_injective u d reflected
    (axialProjection_injectiveOn_box hj u (r := 2*r) (by omega)
      (axialChart_box u d reflected p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
      (axialChart_box u d reflected q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2) he)

private theorem ray_box (i : Fin 4) {k r : ℤ} (hk : 0 ≤ k) (hr : k+2 ≤ r) :
    doubleSplitRay i k ∈ {p | -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r} := by
  fin_cases i <;> simp [doubleSplitRay] <;> omega

private theorem ray_step (i : Fin 4) (k : ℤ) :
    doubleSplitRay i (k+1) = doubleSplitRay i k + axialDirection (![1,2,5,0] i) := by
  fin_cases i <;> apply Prod.ext <;> simp [doubleSplitRay, axialDirection] <;> omega

private theorem walk_along {V : Type} {G : SimpleGraph V} (f : ℕ → V)
    (m : ℕ) (step : ∀ k < m, G.Adj (f k) (f (k+1))) :
    ∃ w : G.Walk (f 0) (f m), ∀ x ∈ w.support, ∃ k ≤ m, x = f k := by
  induction m with
  | zero =>
    exact ⟨.nil, fun x hx => ⟨0, le_rfl, by simpa using hx⟩⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih (fun k hk => step k (hk.trans m.lt_succ_self))
    refine ⟨w.append (step m m.lt_succ_self).toWalk, ?_⟩
    intro x hx
    rw [Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · obtain ⟨k,hk,h⟩ := hw x hx
      exact ⟨k, hk.trans (Nat.le_succ m), h⟩
    · change x ∈ [f m, f (m+1)] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.elim (fun h => ⟨m,(Nat.le_succ m),h⟩) (fun h => ⟨m+1,le_rfl,h⟩)

private instance : DecidableRel LinkAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private theorem link_sides : ∀ d p q : Fin 6, LinkAdj d p → LinkAdj d q → p ≠ q →
    ∃ reflected : Bool, p = axialSideDirection d reflected ∧ q = axialSideDirection d (!reflected) := by decide

/-- A choice of the first cut triangle specifies the orientation of the
axial chart. The second cut triangle then has the other third vertex. -/
theorem double_split_cut_chart {j : ℕ} (hj : 5 ≤ j) (u : ℤ × ℤ) {v : (Fin j × Fin (2*j))}
    (C D : (kleinMesh j).Subgraph)
    (hC : C ∈ TriangularDisks (kleinMesh j)) (hD : D ∈ TriangularDisks (kleinMesh j))
    (hne : C ≠ D)
    (hCv : C.Adj (axialProjection (by omega) u) v)
    (hDv : D.Adj (axialProjection (by omega) u) v) :
    ∃ (d : Fin 6) (reflected : Bool),
      let project := axialProjection (j := j) (show 0 < j by omega) ∘ axialChart u d reflected
      v = project (1,0) ∧
      C = inducedSubgraph (kleinMesh j) {project (0,0), v, project (0,1)} ∧
      D = inducedSubgraph (kleinMesh j) {project (0,0), v, project (1,-1)} := by
  let U := axialProjection (j := j) (show 0 < j by omega) u
  obtain ⟨p,hup,hvp,hCp⟩ := triangle_disk_with_edge hC hCv
  obtain ⟨q,huq,hvq,hDq⟩ := triangle_disk_with_edge hD hDv
  have hpq : p ≠ q := fun h => hne (hCp.trans (h.symm ▸ hDq.symm))
  have htri (B : (kleinMesh j).Subgraph) (w : (Fin j × Fin (2*j)))
      (hB : B ∈ TriangularDisks (kleinMesh j)) (hw : U ≠ w) (hw' : v ≠ w)
      (he : B = inducedSubgraph (kleinMesh j) {U,v,w}) :
      (kleinMesh j).Adj U w ∧ (kleinMesh j).Adj v w := by
    subst B
    exact ⟨hB.2.2 (Or.inl rfl) (Or.inr (Or.inr rfl)) hw,
      hB.2.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hw'⟩
  obtain ⟨hup',hvp'⟩ := htri C p hC hup hvp hCp
  obtain ⟨huq',hvq'⟩ := htri D q hD huq hvq hDq
  obtain ⟨link,hLink,hAdj⟩ := axialProjection_link hj u
  let d := link.symm ⟨v,C.adj_sub hCv⟩
  let a := link.symm ⟨p,hup'⟩
  let b := link.symm ⟨q,huq'⟩
  have hd : (link d).val = v := congrArg Subtype.val (link.apply_symm_apply _)
  have ha : (link a).val = p := congrArg Subtype.val (link.apply_symm_apply _)
  have hb : (link b).val = q := congrArg Subtype.val (link.apply_symm_apply _)
  obtain ⟨reflected,hr,hs⟩ := link_sides d a b ((hAdj d a).mp (by rwa [hd,ha]))
    ((hAdj d b).mp (by rwa [hd,hb])) (fun h => hpq (ha.symm.trans (h ▸ hb)))
  refine ⟨d,reflected,?_,?_,?_⟩
  · simpa only [Function.comp_apply, axialChart_first] using (hd.symm.trans (hLink d))
  · have hp := ha.symm.trans (hLink a)
    rw [hr] at hp
    simpa only [Function.comp_apply, axialChart_zero, axialChart_second, ← hp] using hCp
  · have hq := hb.symm.trans (hLink b)
    rw [hs] at hq
    simpa only [Function.comp_apply, axialChart_zero, axialChart_other_side, ← hq] using hDq

private def splitMark : Fin 6 → ℤ × ℤ :=
  ![(0,0), (1,0), (0,1), (1,-1), (-1,1), (2,-1)]

/-- The first route joins the rays at \(p,q\) and the second the rays at
\(a,b\). Outside their respective split vertices each route stays on
its two designated arms. -/
theorem double_split_paths_in_axial_chart {j : ℕ} (hj : 5 ≤ j)
    (u : ℤ × ℤ) (d : Fin 6) (reflected : Bool) (m : ℕ) (hm : 8*((m : ℤ)+2) < j) :
    let P := axialProjection (j := j) (show 0 < j by omega) ∘ axialChart u d reflected
    ∀ (S : Split (kleinMesh j) (P (0,0))) (T : Split S.graph (some (P (1,0)))),
     S.Along (TriangularDisks (kleinMesh j)) (inducedSubgraph (kleinMesh j) {P (0,0),P (1,0),P (0,1)}) →
     T.Along (S.disks (TriangularDisks (kleinMesh j)))
       (S.lift (inducedSubgraph (kleinMesh j) {P (0,0),P (1,0),P (1,-1)})) →
     T.graph.Adj (some (some (P (0,0)))) (some (some (P (1,0)))) →
     let F := addEdge T.graph (some none) none
     let arm (i : Fin 4) (k : ℕ) := some (some (P (doubleSplitRay i k)))
     let ray (i : Fin 4) : Set (Option (Option ((Fin j × Fin (2*j))))) :=
       {x | ∃ k ≤ m, x = arm i k}
     ∃ (p : F.Walk (arm 0 m) (arm 2 m)) (q : F.Walk (arm 1 m) (arm 3 m)),
       p.IsPath ∧ q.IsPath ∧ Disjoint {x | x ∈ p.support} {x | x ∈ q.support} ∧
       {x | x ∈ p.support} ⊆ ({some (some (P (0,0))), some (some (P (1,0)))} ∪ ray 0 ∪ ray 2) ∧
       {x | x ∈ q.support} ⊆ ({some none, none} ∪ ray 1 ∪ ray 3) := by
  classical
  dsimp only
  let P := axialProjection (j := j) (show 0 < j by omega) ∘ axialChart u d reflected
  intro S T hC hD hKeep
  let F := addEdge T.graph (some none) none
  let arm (i : Fin 4) (k : ℕ) := some (some (P (doubleSplitRay i k)))
  let ray (i : Fin 4) : Set (Option (Option ((Fin j × Fin (2*j))))) := {x | ∃ k ≤ m, x = arm i k}
  let first : Set (Option (Option ((Fin j × Fin (2*j))))) := {some (some (P (0,0))), some (some (P (1,0)))}
  let second : Set (Option (Option ((Fin j × Fin (2*j))))) := {some none, none}
  change ∃ (p : F.Walk (arm 0 m) (arm 2 m)) (q : F.Walk (arm 1 m) (arm 3 m)),
    p.IsPath ∧ q.IsPath ∧ Disjoint {x | x ∈ p.support} {x | x ∈ q.support} ∧
      {x | x ∈ p.support} ⊆ first ∪ ray 0 ∪ ray 2 ∧ {x | x ∈ q.support} ⊆ second ∪ ray 1 ∪ ray 3
  let box : Set (ℤ × ℤ) := {p | -((m : ℤ)+2) ≤ p.1 ∧ p.1 ≤ (m : ℤ)+2 ∧
    -((m : ℤ)+2) ≤ p.2 ∧ p.2 ≤ (m : ℤ)+2}
  have hinj : InjOn P box := chart_projection_inj (by omega) u d reflected hm
  have hmark (i : Fin 6) : splitMark i ∈ box := by
    fin_cases i <;> simp [box, splitMark] <;> omega
  have hmarkInj : Function.Injective splitMark := by decide
  let pts : Fin 6 ↪ (Fin j × Fin (2*j)) :=
    ⟨P ∘ splitMark, fun i k h => hmarkInj (hinj (hmark i) (hmark k) h)⟩
  have edge (p : ℤ × ℤ) (i : Fin 6) :
      (kleinMesh j).Adj (P p) (P (p + axialDirection i)) := axialChart_step (by omega) u d reflected p i
  have hDface : inducedSubgraph (kleinMesh j) {pts 0,pts 1,pts 3} ∈ TriangularDisks (kleinMesh j) :=
    triangle_on (edge (0,0) 0) (edge (1,0) 4) (edge (1,-1) 2)
  have hAface : inducedSubgraph (kleinMesh j) {pts 0,pts 2,pts 4} ∈ TriangularDisks (kleinMesh j) :=
    triangle_on (edge (0,0) 1) (edge (0,1) 3) (edge (-1,1) 5)
  have hBface : inducedSubgraph (kleinMesh j) {pts 1,pts 3,pts 5} ∈ TriangularDisks (kleinMesh j) :=
    triangle_on (edge (1,0) 4) (edge (1,-1) 0) (edge (2,-1) 2)
  obtain ⟨hpv,hvu,huq,hau,huv,hvb⟩ := double_split_contacts pts S T hC hDface hD hAface hBface hKeep
  have rayInBox (i : Fin 4) {k : ℕ} (hk : k ≤ m) : doubleSplitRay i k ∈ box :=
    ray_box i (by positivity) (by omega)
  have off (i : Fin 4) {k : ℕ} (hk : k ≤ m) :
      P (doubleSplitRay i k) ≠ P (0,0) ∧ P (doubleSplitRay i k) ≠ P (1,0) := by
    obtain ⟨h₀,h₁⟩ := doubleSplitRay_misses_split_vertices i k (by positivity)
    exact ⟨fun h => h₀ (hinj (rayInBox i hk) (hmark 0) h),
      fun h => h₁ (hinj (rayInBox i hk) (hmark 1) h)⟩
  have step (i : Fin 4) (k : ℕ) (hk : k < m) : F.Adj (arm i k) (arm i (k+1)) := by
    obtain ⟨hxu,hxv⟩ := off i hk.le
    obtain ⟨hyu,hyv⟩ := off i (Nat.succ_le_of_lt hk)
    have h₀ : (kleinMesh j).Adj (P (doubleSplitRay i k)) (P (doubleSplitRay i (k+1 : ℕ))) := by
      rw [Nat.cast_add,Nat.cast_one,ray_step]
      exact edge _ _
    have h₁ : S.graph.Adj (some (P (doubleSplitRay i k))) (some (P (doubleSplitRay i (k+1 : ℕ)))) := by
      simpa only [S.endpoint_of_ne hxu,S.endpoint_of_ne hyu] using S.adj_endpoint h₀
    exact Or.inl (by
      simpa only [arm,
        T.endpoint_of_ne (fun h => hxv (Option.some.inj h)),
        T.endpoint_of_ne (fun h => hyv (Option.some.inj h))] using T.adj_endpoint h₁)
  choose w hw using fun i : Fin 4 => walk_along (arm i) m (step i)
  have w_ray (i : Fin 4) : {x | x ∈ (w i).support} ⊆ ray i := hw i
  have join (i k : Fin 4) (B : Set (Option (Option ((Fin j × Fin (2*j))))))
      (c : F.Walk (arm i 0) (arm k 0))
      (hc : ∀ x ∈ c.support, x ∈ B ∪ ray i ∪ ray k) :
      ∃ p : F.Walk (arm i m) (arm k m), p.IsPath ∧ {x | x ∈ p.support} ⊆ B ∪ ray i ∪ ray k := by
    let W := ((w i).reverse.append c).append (w k)
    refine ⟨W.toPath, W.toPath.property, ?_⟩
    intro x hx
    have hx' := W.support_toPath_subset_support hx
    change x ∈ (((w i).reverse.append c).append (w k)).support at hx'
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.support_reverse, List.mem_reverse] at hx'
    rcases hx' with (hx' | hx') | hx'
    · exact Or.inl (Or.inr (w_ray i hx'))
    · exact hc x hx'
    · exact Or.inr (w_ray k hx')
  let c₁ : F.Walk (arm 0 0) (arm 2 0) := .cons hpv (.cons hvu (.cons huq .nil))
  let c₂ : F.Walk (arm 1 0) (arm 3 0) := .cons hau (.cons huv (.cons hvb .nil))
  have forward (i : Fin 4) : arm i 0 ∈ ray i := ⟨0,Nat.zero_le _,rfl⟩
  have h₁ : ∀ x ∈ c₁.support, x ∈ first ∪ ray 0 ∪ ray 2 := by
    intro x hx
    change x ∈ [arm 0 0, some (some (P (1,0))), some (some (P (0,0))), arm 2 0] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inr (forward 0))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inr (forward 2)
  have h₂ : ∀ x ∈ c₂.support, x ∈ second ∪ ray 1 ∪ ray 3 := by
    intro x hx
    change x ∈ [arm 1 0, some none, none, arm 3 0] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inr (forward 1))
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr (forward 3)
  obtain ⟨p,hp,hps⟩ := join 0 2 first c₁ h₁
  obtain ⟨q,hq,hqs⟩ := join 1 3 second c₂ h₂
  have sep : Pairwise fun i k => Disjoint (ray i) (ray k) := by
    intro i k hik
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨l,hl,rfl⟩ ⟨t,ht,he⟩
    exact doubleSplitRay_nonintersecting i k hik l t (by positivity) (by positivity)
      (hinj (rayInBox i hl) (rayInBox k ht) (Option.some.inj (Option.some.inj he)))
  have firstOff (i : Fin 4) : Disjoint first (ray i) := by
    refine Set.disjoint_left.mpr ?_
    rintro x (rfl | rfl) ⟨k,hk,he⟩
    · exact (off i hk).1 (Option.some.inj (Option.some.inj he.symm))
    · exact (off i hk).2 (Option.some.inj (Option.some.inj he.symm))
  have secondOff (i : Fin 4) : Disjoint (ray i) second := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨k,_,rfl⟩ (he | he) <;> simp [arm] at he
  have splitOff : Disjoint first second := by
    simp [first,second]
  have apart : Disjoint (first ∪ ray 0 ∪ ray 2) (second ∪ ray 1 ∪ ray 3) := by
    simp only [Set.disjoint_union_left]
    simp only [Set.disjoint_union_right]
    exact ⟨⟨⟨⟨splitOff, firstOff 1⟩, firstOff 3⟩,
        ⟨⟨secondOff 0, sep (by decide)⟩, sep (by decide)⟩⟩,
      ⟨⟨secondOff 2, sep (by decide)⟩, sep (by decide)⟩⟩
  exact ⟨p,q,hp,hq,apart.mono hps hqs,hps,hqs⟩

/-- Every type 5 enlargement of the Klein mesh admits the prescribed two
routes in an axial chart, through any finite length fitting in that chart. -/
theorem double_split_paths {j : ℕ} (hj : 5 ≤ j) {u v : (Fin j × Fin (2*j))}
    (C D : (kleinMesh j).Subgraph) (S : Split (kleinMesh j) u)
    (T : Split S.graph (some v)) (hD₀ : D ∈ TriangularDisks (kleinMesh j))
    (hne : C ≠ D) (hCv : C.Adj u v) (hDv : D.Adj u v)
    (hC : S.Along (TriangularDisks (kleinMesh j)) C)
    (hD : T.Along (S.disks (TriangularDisks (kleinMesh j))) (S.lift D))
    (hKeep : T.graph.Adj (some (some u)) (some (some v))) (m : ℕ) (hm : 8*((m : ℤ)+2) < j) :
    ∃ (centre : ℤ × ℤ) (d : Fin 6) (reflected : Bool),
      let P := axialProjection (j := j) (show 0 < j by omega) ∘ axialChart centre d reflected
      let F := addEdge T.graph (some none) none
      let arm (i : Fin 4) (k : ℕ) := some (some (P (doubleSplitRay i k)))
      let ray (i : Fin 4) : Set (Option (Option ((Fin j × Fin (2*j))))) :=
        {x | ∃ k ≤ m, x = arm i k}
      P (0,0) = u ∧ P (1,0) = v ∧
      ∃ (p : F.Walk (arm 0 m) (arm 2 m)) (q : F.Walk (arm 1 m) (arm 3 m)),
        p.IsPath ∧ q.IsPath ∧ Disjoint {x | x ∈ p.support} {x | x ∈ q.support} ∧
        {x | x ∈ p.support} ⊆ ({some (some u), some (some v)} ∪ ray 0 ∪ ray 2) ∧
        {x | x ∈ q.support} ⊆ ({some none, none} ∪ ray 1 ∪ ray 3) := by
  obtain ⟨centre,rfl⟩ := axialProjection_surjective (by omega : 0 < j) u
  obtain ⟨d,reflected,hv,hC',hD'⟩ := double_split_cut_chart hj centre C D hC.2.1 hD₀ hne hCv hDv
  let P := axialProjection (j := j) (show 0 < j by omega) ∘ axialChart centre d reflected
  change v = P (1,0) at hv
  subst v
  have hu : P (0,0) = axialProjection (by omega) centre := by simp [P,axialChart_zero]
  refine ⟨centre,d,reflected,hu,rfl,?_⟩
  simp only [Function.comp_apply, axialChart_zero] at hC' hD'
  subst C
  subst D
  have route := double_split_paths_in_axial_chart hj centre d reflected m hm
  dsimp only [Function.comp_apply] at route
  rw [axialChart_zero] at route
  exact route S T hC hD hKeep

end Paper2.Surfaces.KleinSquareMesh
