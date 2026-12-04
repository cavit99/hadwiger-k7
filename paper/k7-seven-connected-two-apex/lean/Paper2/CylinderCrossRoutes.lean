module

public import Paper2.CylinderManyRoutes
public import Paper2.CylinderExteriorReturn

/-! Four disjoint marked routes from an alternating cross at a cylinder rim. -/

@[expose] public section

namespace Paper2.CylinderContact

open SimpleGraph Set
open CylinderRotation

variable {V : Type} {G : SimpleGraph V} {A S : Set V} {n t : ℕ}

private def arcLo (ends : Fin 4 → Fin t) (i : Fin 4) : ℕ :=
  if i = 0 then 0 else (ends i).val

private def arcHi (ends : Fin 4 → Fin t) (i : Fin 4) : ℕ :=
  if h : i.val + 1 < 4 then (ends ⟨i.val + 1, h⟩).val else t

private def initialArc (a : Fin n) (ends : Fin 4 → Fin t) (i : Fin 4) :
    Set (CylinderCoordinate n t) :=
  {x | (ofLex x).1 = a ∧ arcLo ends i ≤ (ofLex x).2.val ∧ (ofLex x).2.val < arcHi ends i}

private theorem arc_root (a : Fin n) (ends : Fin 4 → Fin t) (h : StrictMono ends) (i : Fin 4) :
    cell a (ends i) ∈ initialArc a ends i := by
  refine ⟨rfl, ?_, ?_⟩
  · change arcLo ends i ≤ (ends i).val
    unfold arcLo
    split <;> omega
  · unfold arcHi
    split
    · exact h (show i.val < i.val + 1 by omega)
    · exact (ends i).isLt

private theorem arc_before {ends : Fin 4 → Fin t} (h : StrictMono ends) {i j : Fin 4} (hij : i < j) :
    arcHi ends i ≤ arcLo ends j := by
  have hi : i.val < j.val := hij
  have hj := j.isLt
  have hj' : j ≠ 0 := fun eq => by have := congrArg Fin.val eq; omega
  rw [arcHi, dite_eq_left (show i.val + 1 < 4 by omega), arcLo, ite_eq_right hj']
  exact h.monotone (show i.val + 1 ≤ j.val by omega)

private theorem arc_disjoint (a : Fin n) {ends : Fin 4 → Fin t} (h : StrictMono ends)
    {i j : Fin 4} (hij : i ≠ j) : Disjoint (initialArc a ends i) (initialArc a ends j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_, hil, hiu⟩ ⟨_, hjl, hju⟩
  rcases lt_or_gt_of_ne hij with he | he
  · exact (hiu.trans_le ((arc_before h he).trans hjl)).false
  · exact (hju.trans_le ((arc_before h he).trans hil)).false

private theorem arc_connected (a : Fin n) {ends : Fin 4 → Fin t} (hends : StrictMono ends)
    (i : Fin 4) : ((ringGrid n t).induce (initialArc a ends i)).Connected := by
  let lo := arcLo ends i
  let hi := arcHi ends i
  have hroot := arc_root a ends hends i
  have hlo : lo < t := hroot.2.1.trans_lt (ends i).isLt
  have hlhi : lo < hi := hroot.2.1.trans_lt hroot.2.2
  let E := (ringGrid n t).induce (initialArc a ends i)
  let point (k : ℕ) (ht : k < t) (hlo : lo ≤ k) (hhi : k < hi) : initialArc a ends i :=
    ⟨cell a ⟨k, ht⟩, rfl, hlo, hhi⟩
  let start := point lo hlo le_rfl hlhi
  refine (connected_iff_exists_forall_reachable (G := E)).mpr ⟨start, ?_⟩
  have route (k : ℕ) (ht : k < t) (hl : lo ≤ k) (hh : k < hi) : E.Reachable start (point k ht hl hh) := by
    induction k with
    | zero =>
      have he : lo = 0 := Nat.eq_zero_of_le_zero hl
      have eq : start = point 0 ht hl hh := Subtype.ext (congrArg (cell a) (Fin.ext he))
      exact eq ▸ Reachable.rfl
    | succ k ih =>
      by_cases he : lo ≤ k
      · apply (ih (by omega) he (by omega)).trans
        apply Adj.reachable
        refine Or.inl ⟨rfl, ⟨?_, Or.inl (Or.inl rfl)⟩⟩
        intro h
        have he := congrArg Fin.val h
        change k = k + 1 at he
        omega
      · have qe : start = point (k + 1) ht hl hh := Subtype.ext (congrArg (cell a) (Fin.ext (by
          change lo = k + 1
          omega)))
        exact qe ▸ Reachable.rfl
  rintro ⟨x, hx, hl, hh⟩
  have he : point (ofLex x).2.val (ofLex x).2.isLt hl hh = ⟨x, hx, hl, hh⟩ :=
    Subtype.ext (ofLex.injective (Prod.ext hx.symm rfl))
  exact he ▸ route (ofLex x).2.val (ofLex x).2.isLt hl hh

private theorem arc_contact_consecutive (a : Fin n) {ends : Fin 4 → Fin t} (hends : StrictMono ends)
    {i j : Fin 4} (hij : i.val + 1 = j.val) :
    ∃ x ∈ initialArc a ends i, ∃ y ∈ initialArc a ends j, (ringGrid n t).Adj x y := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i < j := by change i.val < j.val; omega
  have hendslt : (ends i).val < (ends j).val := hends hlt
  let x : Fin t := ⟨(ends j).val - 1, (Nat.sub_le ..).trans_lt (ends j).isLt⟩
  refine ⟨cell a x, ⟨rfl, ?_, ?_⟩, cell a (ends j), arc_root a ends hends j, Or.inl ⟨rfl, ?_⟩⟩
  · change arcLo ends i ≤ (ends j).val - 1
    unfold arcLo
    split <;> omega
  · rw [arcHi, dite_eq_left (show i.val + 1 < 4 by omega)]
    have e : (⟨i.val + 1, by omega⟩ : Fin 4) = j := Fin.ext hij
    rw [e]
    change (ends j).val - 1 < (ends j).val
    omega
  · refine ⟨?_, Or.inl (Or.inl ?_)⟩
    · intro he
      have he := congrArg Fin.val he
      change (ends j).val - 1 = (ends j).val at he
      omega
    · change (ends j).val - 1 + 1 = (ends j).val
      omega

private theorem arc_contact_seam (a : Fin n) {ends : Fin 4 → Fin t} (hends : StrictMono ends) :
    ∃ x ∈ initialArc a ends 0, ∃ y ∈ initialArc a ends 3, (ringGrid n t).Adj x y := by
  have hpos : 0 < t := (ends 3).isLt.pos
  have hfirst : (ends 0).val < (ends 1).val := hends (by decide : (0 : Fin 4) < 1)
  have hthird : (ends 1).val < (ends 3).val := hends (by decide : (1 : Fin 4) < 3)
  let x : Fin t := ⟨0, hpos⟩
  let y : Fin t := ⟨t - 1, by omega⟩
  refine ⟨cell a x, ⟨rfl, Nat.zero_le _, ?_⟩, cell a y, ⟨rfl, ?_, ?_⟩, Or.inl ⟨rfl, ?_⟩⟩
  · change 0 < (ends 1).val
    omega
  · change (ends 3).val ≤ t - 1
    have := (ends 3).isLt
    omega
  · change t - 1 < t
    omega
  · refine ⟨?_, Or.inr (Or.inr ⟨?_, rfl⟩)⟩
    · intro he
      have he := congrArg Fin.val he
      change 0 = t - 1 at he
      have := (ends 3).isLt
      omega
    · change t - 1 + 1 = t
      omega

variable {portal : Fin t ↪ V} (cross : RimCrossIn G portal A) {a b : Fin n} {finish : Fin 4 ↪ Fin t}

private def routedArc (routes : GridRoutes a b (OrderEmbedding.ofStrictMono cross.ends cross.ordered).toEmbedding finish)
    (i : Fin 4) : Set (CylinderCoordinate n t) := initialArc a cross.ends i ∪ walkVertices (routes.walk i)

private theorem routedArc_connected
    (routes : GridRoutes a b (OrderEmbedding.ofStrictMono cross.ends cross.ordered).toEmbedding finish)
    (i : Fin 4) : ((ringGrid n t).induce (routedArc cross routes i)).Connected :=
  connected_overlap (arc_connected a cross.ordered i) (routes.walk i).connected_induce_support
    ⟨cell a (cross.ends i), arc_root a cross.ends cross.ordered i, (routes.walk i).start_mem_support⟩

private theorem routedArc_disjoint
    (routes : GridRoutes a b (OrderEmbedding.ofStrictMono cross.ends cross.ordered).toEmbedding finish)
    {i j : Fin 4} (hne : i ≠ j) : Disjoint (routedArc cross routes i) (routedArc cross routes j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have mixed {l r : Fin 4} (hne : l ≠ r) (hx : x ∈ initialArc a cross.ends l)
      (hy : x ∈ walkVertices (routes.walk r)) : False := by
    have he := routes.first r x hy hx.1
    exact Set.disjoint_left.mp (arc_disjoint a cross.ordered hne) hx
      (he.symm ▸ arc_root a cross.ends cross.ordered r)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp (arc_disjoint a cross.ordered hne) hx hy
  · exact mixed hne hx hy
  · exact mixed hne.symm hy hx
  · exact Set.disjoint_left.mp (routes.disjoint hne) hx hy

/-- The four consecutive rim arcs and the two cross paths form a
four-clique model and preserve the marked routes attached to the arcs. -/
theorem cross_route_clique (M : MinorModel (ringGrid n t) G)
    (rooted : ∀ j, portal j ∈ M.bag (cell a j))
    (clean : ∀ q x, x ∈ (cross.path q).support →
      x ≠ portal (cross.ends (firstCrossEnd q)) → x ≠ portal (cross.ends (secondCrossEnd q)) →
      ∀ k, x ∉ M.bag k)
    (routes : GridRoutes a b (OrderEmbedding.ofStrictMono cross.ends cross.ordered).toEmbedding finish) :
    ∃ C : MinorModel (clique 4) G,
      (∀ i, M.liftSet (walkVertices (routes.walk i)) ⊆ C.bag i) ∧
      ∀ i, C.bag i ⊆ M.liftSet {x | (ofLex x).1 ≤ b} ∪ (A \ range portal) := by
  classical
  let B i := M.liftSet (routedArc cross routes i)
  have simple {i j : Fin 4}
      (hs : ∃ x ∈ initialArc a cross.ends i, ∃ y ∈ initialArc a cross.ends j,
        (ringGrid n t).Adj x y) :
      ∃ p : ConnectingPath G (B i) (B j), p.interior = ∅ := by
    obtain ⟨x, hx, y, hy, he⟩ := hs
    obtain ⟨u, hu, v, hv, ha⟩ := M.contact he
    refine ⟨⟨u, v, ⟨x, Or.inl hx, hu⟩, ⟨y, Or.inl hy, hv⟩, ha.toWalk,
      by simp [Adj.toWalk, Walk.isPath_def, ha.ne]⟩, ?_⟩
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, hu, hv⟩
    change x ∈ ha.toWalk.support at hx
    simp [Adj.toWalk, hu, hv] at hx
  have chord (q : Fin 2) :
      ∃ p : ConnectingPath G (B (firstCrossEnd q)) (B (secondCrossEnd q)),
        p.interior ⊆ walkVertices (cross.path q) ∧ p.interior ⊆ A \ range portal ∧
        ∀ x ∈ p.interior, ∀ k, x ∉ M.bag k := by
    refine ⟨⟨_, _, ⟨_, Or.inl (arc_root a cross.ends cross.ordered _), rooted _⟩,
      ⟨_, Or.inl (arc_root a cross.ends cross.ordered _), rooted _⟩, cross.path q, cross.isPath q⟩,
      fun _ h => h.1, ?_, ?_⟩
    · exact fun x hx => ⟨cross.inside q hx.1, cross.avoids q x hx.1 hx.2.1 hx.2.2⟩
    · exact fun x hx => clean q x hx.1 hx.2.1 hx.2.2
  have path (i j : Fin 4) (h : i < j) :
      ∃ p : ConnectingPath G (B i) (B j), p.interior = ∅ ∨
        ∃ q : Fin 2, i = firstCrossEnd q ∧ p.interior ⊆ walkVertices (cross.path q) ∧
          p.interior ⊆ A \ range portal ∧ ∀ x ∈ p.interior, ∀ k, x ∉ M.bag k := by
    have eo {i j : Fin 4} (he : i.val + 1 = j.val) := simple (arc_contact_consecutive a cross.ordered he)
    have step {i j : Fin 4} (he : i.val + 1 = j.val) :
        ∃ p : ConnectingPath G (B i) (B j), p.interior = ∅ ∨
          ∃ q : Fin 2, i = firstCrossEnd q ∧ p.interior ⊆ walkVertices (cross.path q) ∧
            p.interior ⊆ A \ range portal ∧ ∀ x ∈ p.interior, ∀ k, x ∉ M.bag k :=
      let ⟨p, hp⟩ := eo he
      ⟨p, Or.inl hp⟩
    fin_cases i <;> fin_cases j <;> norm_num at h
    · exact step rfl
    · obtain ⟨p, hp⟩ := chord 0
      exact ⟨p, Or.inr ⟨0, rfl, hp⟩⟩
    · obtain ⟨p, hp⟩ := simple (arc_contact_seam a cross.ordered)
      exact ⟨p, Or.inl hp⟩
    · exact step rfl
    · obtain ⟨p, hp⟩ := chord 1
      exact ⟨p, Or.inr ⟨1, rfl, hp⟩⟩
    · exact step rfl
  let R : RoutedModel (clique 4) G := {
    region := B
    connected := fun i => lift_connected M _ (routedArc_connected cross routes i)
    disjoint := fun i j h => lift_disjoint M (routedArc_disjoint cross routes h)
    path := fun i j h _ => (path i j h).choose
    clean := by
      intro i j h _ k
      rcases (path i j h).choose_spec with he | ⟨q, -, -, -, hc⟩
      · rw [he]
        simp
      · apply Set.disjoint_left.mpr
        rintro x hx ⟨l, -, hl⟩
        exact hc x hx l hl
    independent := by
      intro i j k l hij hkl _ _ hne
      rcases (path i j hij).choose_spec with he | ⟨q, hq, ha, -, -⟩
      · rw [he]
        simp
      rcases (path k l hkl).choose_spec with he | ⟨v, hv, hb, -, -⟩
      · rw [he]
        simp
      have hqv : q ≠ v := fun he => hne (hq.trans (he ▸ hv.symm))
      have hdisj : Disjoint (walkVertices (cross.path q)) (walkVertices (cross.path v)) := by
        fin_cases q <;> fin_cases v
        · exact (hqv rfl).elim
        · exact cross.disjoint
        · exact cross.disjoint.symm
        · exact (hqv rfl).elim
      exact hdisj.mono ha hb }
  refine ⟨R.toMinorModel, ?_, ?_⟩
  · rintro i x ⟨v, hv, hx⟩
    exact Or.inl ⟨v, Or.inr hv, hx⟩
  · rintro i x (hx | ⟨j, h, he, hx⟩)
    · obtain ⟨v, hv, hx⟩ := hx
      refine Or.inl ⟨v, ?_, hx⟩
      change (ofLex v).1 ≤ b
      rcases hv with ⟨hrow, -, -⟩ | hv
      · rw [hrow]
        exact (routes.confined i _ (routes.walk i).start_mem_support).2
      · exact (routes.confined i v hv).2
    · rcases (path i j h).choose_spec with he | ⟨q, -, -, hq, -⟩
      · exact (show x ∈ (∅ : Set V) from he ▸ hx).elim
      · exact Or.inr (hq hx)

/-- A cross against a sufficiently long cylinder with two contacts on
every ring gives a seven-clique model. The last two rings serve distinct
purposes, supplying a fifth moving bag and the stationary adjacency. -/
theorem hasK7Minor_of_marked_cross (cross : RimCrossIn G portal A) {T : Set V} {n : ℕ}
    (ht : 5 ≤ t) (hlen : 2 * t ^ 2 + 8 * (4 * (t - 1)) + 3 ≤ n)
    (M : MinorModel (ringGrid n t) G)
    (rooted : ∀ j, portal j ∈ M.bag (cell (⟨0, by omega⟩ : Fin n) j))
    (hCore : ∀ i, M.bag i ⊆ T) (hMeet : A ∩ T ⊆ range portal)
    (hTA : Disjoint T S) (hAA : Disjoint A S)
    (apex : Fin 2 ↪ V) (hA : ∀ i, apex i ∈ S)
    (sees : ∀ i : Fin n, ∀ j : Fin 2, ∃ k : Fin t, ∃ x ∈ M.bag (cell i k), G.Adj (apex j) x) :
    HasK7Minor G := by
  classical
  let d := 4 * (t - 1)
  let first : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨2 * t ^ 2, by change 2 * t ^ 2 + 8 * d + 3 ≤ n at hlen; omega⟩
  let b : Fin n := ⟨a.val + 8 * d, by change 2 * t ^ 2 + 8 * d + 3 ≤ n at hlen; dsimp [a]; omega⟩
  let c : Fin n := ⟨b.val + 1, by dsimp [b, a, d]; omega⟩
  let e : Fin n := ⟨b.val + 2, by dsimp [b, a, d]; omega⟩
  let s : PathRailShifts.Positions 4 t := OrderEmbedding.ofStrictMono cross.ends cross.ordered
  obtain ⟨P⟩ := pack_ordered ht s first (by simpa only [first, Nat.zero_add] using a.isLt)
  have eqA : (⟨first.val + 2 * t ^ 2, by simpa only [first, Nat.zero_add] using a.isLt⟩ : Fin n) = a :=
    Fin.ext (Nat.zero_add _)
  let label (i : Fin 8) : Fin 4 := ⟨i.val / 2, by have := i.isLt; omega⟩
  let which (i : Fin 8) : Fin 2 := ⟨i.val % 2, by omega⟩
  let markRow (i : Fin 8) : Fin n := ⟨a.val + (i.val + 1) * d,
    (Nat.add_le_add_left (Nat.mul_le_mul_right d i.isLt) _).trans_lt b.isLt⟩
  choose mark x hx hax using fun i : Fin 8 => sees (markRow i) (which i)
  obtain ⟨last, Q, route_mark⟩ := four_route_marks ht a ⟨0, by omega⟩ b.isLt label mark
  let routes := (eqA ▸ P).append Q
  obtain ⟨C, hTaken, hC⟩ := cross_route_clique cross M rooted (by
    intro q x hx h₁ h₂ k hb
    exact cross.avoids q x hx h₁ h₂ (hMeet ⟨cross.inside q hx, hCore k hb⟩)) routes
  let whole := M.liftSet (ringVertices c)
  let reserve := M.liftSet (ringVertices e)
  have inWhole (k : Fin t) : M.bag (cell c k) ⊆ whole := fun x hx => ⟨_, rfl, hx⟩
  have inReserve (k : Fin t) : M.bag (cell e k) ⊆ reserve := fun x hx => ⟨_, rfl, hx⟩
  have later_disjoint (f : Fin n) (hbf : b < f) (i : Fin 4) :
      Disjoint (C.bag i) (M.liftSet (ringVertices f)) := by
    apply (Set.disjoint_left.mpr (fun x hx hy => ?_) : Disjoint (C.bag i) (M.liftSet (ringVertices f)))
    rcases hC i hx with hx | hx
    · apply Set.disjoint_left.mp (lift_disjoint M (X := {z | (ofLex z).1 ≤ b})
        (Y := ringVertices f) (Set.disjoint_left.mpr ?_)) hx hy
      intro z hl hf
      change (ofLex z).1 ≤ b at hl
      change (ofLex z).1 = f at hf
      exact hbf.not_ge (hf ▸ hl)
    · obtain ⟨k, -, hk⟩ := hy
      exact hx.2 (hMeet ⟨hx.1, hCore k hk⟩)
  have adj (i : Fin 4) : ∃ u ∈ C.bag i, ∃ v ∈ whole, G.Adj u v := by
    obtain ⟨u, hu, v, hv, he⟩ := M.contact (hop (a := b) (b := c) rfl (packed ht last i))
    exact ⟨u, hTaken i ⟨_, (routes.walk i).end_mem_support, hu⟩, v, inWhole _ hv, he⟩
  let F := complete_fifth C whole (lift_connected M _ (ringVertices_connected (by omega) c))
    (later_disjoint c (by change b.val < b.val + 1; omega)) adj
  have fbLast : F.bag (Fin.last 4) = whole := fifthBag_last C whole
  have fbCast (i : Fin 4) : F.bag i.castSucc = C.bag i := fifthBag_castSucc C whole i
  have pair_points (p : StationaryPair 2) : p.val.1 = 0 ∧ p.val.2 = 1 := by
    have ho : p.val.1.val < p.val.2.val := p.property
    have h₀ := p.val.1.isLt
    have h₁ := p.val.2.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  let done : StationaryCompletion G 2 F := {
    root := apex
    support := fun _ => reserve
    connected := fun _ => lift_connected M _ (ringVertices_connected (by omega) e)
    disjoint := by
      intro p q h
      exact (h (Subtype.ext (Prod.ext ((pair_points p).1.trans (pair_points q).1.symm)
        ((pair_points p).2.trans (pair_points q).2.symm)))).elim
    avoids_roots := by
      rintro p i ⟨k, -, hk⟩
      exact Set.disjoint_left.mp hTA (hCore k hk) (hA i)
    avoids_core := by
      intro p i
      cases i using Fin.lastCases with
      | last =>
        rw [fbLast]
        apply lift_disjoint M
        apply Set.disjoint_left.mpr
        rintro z (hz : (ofLex z).1 = e) (hz' : (ofLex z).1 = c)
        have he := congrArg Fin.val (hz.symm.trans hz')
        change b.val + 2 = b.val + 1 at he
        omega
      | cast i =>
        rw [fbCast]
        exact (later_disjoint e (by change b.val < b.val + 2; omega) i).symm
    root_avoids_core := by
      intro i j
      cases j using Fin.lastCases with
      | last =>
        rw [fbLast]
        rintro ⟨k, -, hk⟩
        exact Set.disjoint_left.mp hTA (hCore k hk) (hA i)
      | cast j =>
        rw [fbCast]
        intro hj
        rcases hC j hj with ⟨k, -, hk⟩ | h
        · exact Set.disjoint_left.mp hTA (hCore k hk) (hA i)
        · exact Set.disjoint_left.mp hAA h.1 (hA i)
    left_contact := by
      intro p
      obtain ⟨k, x, hx, hadj⟩ := sees e p.val.1
      exact ⟨x, inReserve k hx, hadj⟩
    right_contact := by
      intro p
      obtain ⟨k, x, hx, hadj⟩ := sees e p.val.2
      exact ⟨x, inReserve k hx, hadj⟩
    sees_core := by
      intro i j
      cases j using Fin.lastCases with
      | last =>
        rw [fbLast]
        obtain ⟨k, x, hx, hadj⟩ := sees c i
        exact ⟨x, inWhole k hx, hadj⟩
      | cast j =>
        rw [fbCast]
        let q : Fin 8 := ⟨2 * j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
        have hl : label q = j := Fin.ext (by change (2 * j.val + i.val) / 2 = j.val; have := i.isLt; omega)
        have hi : which q = i := Fin.ext (by change (2 * j.val + i.val) % 2 = i.val; have := i.isLt; omega)
        have hmem := route_mark q
        rw [hl] at hmem
        exact ⟨x q, hTaken j ⟨_, (Walk.mem_support_append_iff _ _).mpr (Or.inr hmem), hx q⟩,
          hi ▸ hax q⟩ }
  exact ⟨done.model⟩

end Paper2.CylinderContact
