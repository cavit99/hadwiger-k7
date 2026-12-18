import PaperFour.BagModel
import PaperFour.ConnectedBags

namespace PaperFour.FiveRimDeletePinWheelCertificate
open C21 C21.Graph Finset
open scoped Classical
private def retainedPinRim {G : Graph} (r : Fin 5 → Fin G.n) : Fin 4 → Fin G.n :=
  fun i => ([r 1, r 2, r 3, r 4] : List (Fin G.n)).getD i.val (r 1)

private def pinWheelRel (G : Graph) (E : Finset (Fin G.n))
    {k : ℕ} [NeZero k] (t : Fin k → Fin G.n)
    (u v : Option (Fin G.n)) : Prop :=
  let S := (univ : Finset (Fin k)).image t
  let U := E ∪ S
  (∃ x y, u = some x ∧ v = some y ∧ x ∈ U ∧ y ∈ U ∧
    G.graph.Adj x y ∧ (x ∈ E ∨ y ∈ E)) ∨
  (∃ i : Fin k, u = some (t i) ∧ v = some (t (i + 1))) ∨
  (u = none ∧ ∃ x ∈ S, v = some x)

private def pinWheel (G : Graph) (E : Finset (Fin G.n))
    {k : ℕ} [NeZero k] (t : Fin k → Fin G.n) : SimpleGraph (Option (Fin G.n)) :=
  SimpleGraph.fromRel (pinWheelRel G E t)

private theorem pinWheel_adj_iff {G : Graph} {E : Finset (Fin G.n)}
    {k : ℕ} [NeZero k] {t : Fin k → Fin G.n} {u v : Option (Fin G.n)} :
    (pinWheel G E t).Adj u v ↔
      u ≠ v ∧ (pinWheelRel G E t u v ∨ pinWheelRel G E t v u) := by
  first
  | rfl
  | simp only [pinWheel, SimpleGraph.fromRel, ne_comm] <;> tauto
  | simp only [pinWheel, SimpleGraph.fromRel_adj, ne_comm] <;> tauto

private theorem retainedPinRim_subset {G : Graph} (r : Fin 5 → Fin G.n) :
    (univ : Finset (Fin 4)).image (retainedPinRim r) ⊆
      (univ : Finset (Fin 5)).image r := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  rw [← hi]
  fin_cases i
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩

private theorem pinWheelRel_four_to_five {G : Graph} {E : Finset (Fin G.n)}
    {r : Fin 5 → Fin G.n} {u v : Option (Fin G.n)}
    (h : pinWheelRel G E (retainedPinRim r) u v) :
    pinWheelRel G E r u v ∨ (u = some (r 4) ∧ v = some (r 1)) := by
  have hU : E ∪ (univ : Finset (Fin 4)).image (retainedPinRim r) ⊆
      E ∪ (univ : Finset (Fin 5)).image r := by
    intro x hx
    rcases Finset.mem_union.mp hx with he | hs
    · exact Finset.mem_union.mpr (Or.inl he)
    · exact Finset.mem_union.mpr (Or.inr (retainedPinRim_subset r hs))
  unfold pinWheelRel at h ⊢
  rcases h with h | h | h
  · obtain ⟨x, y, hu, hv, hx, hy, hxy, he⟩ := h
    exact Or.inl (Or.inl ⟨x, y, hu, hv, hU hx, hU hy, hxy, he⟩)
  · obtain ⟨i, hu, hv⟩ := h
    fin_cases i
    · exact Or.inl (Or.inr (Or.inl ⟨1, hu, hv⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨2, hu, hv⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨3, hu, hv⟩))
    · exact Or.inr ⟨hu, hv⟩
  · obtain ⟨hu, x, hx, hv⟩ := h
    exact Or.inl (Or.inr (Or.inr ⟨hu, x, retainedPinRim_subset r hx, hv⟩))

private theorem pinWheel_four_to_five {G : Graph} {E : Finset (Fin G.n)}
    {r : Fin 5 → Fin G.n} {u v : Option (Fin G.n)}
    (h : (pinWheel G E (retainedPinRim r)).Adj u v) :
    (pinWheel G E r).Adj u v ∨
      (u = some (r 4) ∧ v = some (r 1)) ∨
      (u = some (r 1) ∧ v = some (r 4)) := by
  obtain ⟨hne, huv | hvu⟩ := pinWheel_adj_iff.mp h
  · rcases pinWheelRel_four_to_five huv with hold | hnew
    · exact Or.inl (pinWheel_adj_iff.mpr ⟨hne, Or.inl hold⟩)
    · exact Or.inr (Or.inl hnew)
  · rcases pinWheelRel_four_to_five hvu with hold | ⟨hv, hu⟩
    · exact Or.inl (pinWheel_adj_iff.mpr ⟨hne, Or.inr hold⟩)
    · exact Or.inr (Or.inr ⟨hu, hv⟩)

private theorem pinWheel_shortcut_edges {G : Graph} (E : Finset (Fin G.n))
    (r : Fin 5 → Fin G.n) (hr : Function.Injective r) :
    (pinWheel G E r).Adj (some (r 4)) (some (r 0)) ∧
      (pinWheel G E r).Adj (some (r 0)) (some (r 1)) := by
  have edge (i : Fin 5) (hi : i ≠ i + 1) :
      (pinWheel G E r).Adj (some (r i)) (some (r (i + 1))) := by
    apply pinWheel_adj_iff.mpr
    refine ⟨fun h => hi (hr (Option.some.inj h)), Or.inl ?_⟩
    exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
  exact ⟨edge 4 (by decide), edge 0 (by decide)⟩

private def pinWheelActive {G : Graph} (E : Finset (Fin G.n))
    {k : ℕ} (t : Fin k → Fin G.n) (u : Option (Fin G.n)) : Prop :=
  u = none ∨ ∃ x ∈ E ∪ (univ : Finset (Fin k)).image t, u = some x

private theorem pinWheel_adj_active {G : Graph} {E : Finset (Fin G.n)}
    {k : ℕ} [NeZero k] {t : Fin k → Fin G.n} {u v : Option (Fin G.n)}
    (h : (pinWheel G E t).Adj u v) :
    pinWheelActive E t u ∧ pinWheelActive E t v := by
  have rim (i : Fin k) : t i ∈ E ∪ (univ : Finset (Fin k)).image t :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have ends (a b : Option (Fin G.n)) (hab : pinWheelRel G E t a b) :
      pinWheelActive E t a ∧ pinWheelActive E t b := by
    unfold pinWheelRel at hab
    unfold pinWheelActive
    rcases hab with hE | hR | hH
    · obtain ⟨x, y, ha, hb, hx, hy, _, _⟩ := hE
      exact ⟨Or.inr ⟨x, hx, ha⟩, Or.inr ⟨y, hy, hb⟩⟩
    · obtain ⟨i, ha, hb⟩ := hR
      exact ⟨Or.inr ⟨t i, rim i, ha⟩, Or.inr ⟨t (i + 1), rim (i + 1), hb⟩⟩
    · obtain ⟨ha, x, hx, hb⟩ := hH
      exact ⟨Or.inl ha, Or.inr ⟨x, Finset.mem_union.mpr (Or.inr hx), hb⟩⟩
  rcases (pinWheel_adj_iff.mp h).2 with huv | hvu
  · exact ends u v huv
  · exact (ends v u hvu).symm

private theorem erasedPin_inactive {G : Graph} {E : Finset (Fin G.n)}
    {r : Fin 5 → Fin G.n} (hr : Function.Injective r) (hE : r 0 ∉ E) :
    ¬ pinWheelActive E (retainedPinRim r) (some (r 0)) := by
  intro h
  unfold pinWheelActive at h
  rcases h with h | ⟨x, hx, heq⟩
  · cases h
  · have he : r 0 = x := Option.some.inj heq
    rw [← he] at hx
    rcases Finset.mem_union.mp hx with hmem | hmem
    · exact hE hmem
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      fin_cases i
      · exact (by decide : (1 : Fin 5) ≠ 0) (hr hi)
      · exact (by decide : (2 : Fin 5) ≠ 0) (hr hi)
      · exact (by decide : (3 : Fin 5) ≠ 0) (hr hi)
      · exact (by decide : (4 : Fin 5) ≠ 0) (hr hi)
private theorem pinWheel_lift_bags {I : Type*} {G : Graph}
    {E : Finset (Fin G.n)} {r : Fin 5 → Fin G.n}
    (hr : Function.Injective r) (hE : r 0 ∉ E)
    (H : SimpleGraph I) (incident : ∀ i, ∃ j, H.Adj i j)
    (B : I → Set (Option (Fin G.n)))
    (conn : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i,
      Within (pinWheel G E (retainedPinRim r)) (fun v => v ∈ B i) x y)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (meet : ∀ ⦃i j⦄, H.Adj i j →
      ∃ a ∈ B i, ∃ b ∈ B j, (pinWheel G E (retainedPinRim r)).Adj a b) :
    ∃ D : I → Set (Option (Fin G.n)),
      (∀ i, (D i).Nonempty) ∧
      (∀ i, ∀ x ∈ D i, ∀ y ∈ D i,
        Within (pinWheel G E r) (fun v => v ∈ D i) x y) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      (∀ ⦃i j⦄, H.Adj i j → ∃ a ∈ D i, ∃ b ∈ D j, (pinWheel G E r).Adj a b) := by
  let D : I → Set (Option (Fin G.n)) :=
    fun i => {x | x ∈ B i ∨ (x = some (r 0) ∧ some (r 4) ∈ B i)}
  have anchors (i : I) : ∃ a ∈ B i, ∀ x ∈ B i, pinWheelActive E (retainedPinRim r) x := by
    obtain ⟨j, hij⟩ := incident i
    obtain ⟨a, ha, b, _, hab⟩ := meet hij
    refine ⟨a, ha, ?_⟩
    intro x hx
    have p := conn i a ha x hx
    cases p with
    | refl _ => exact (pinWheel_adj_active hab).1
    | step _ e _ => exact (pinWheel_adj_active e).2
  have hzero (i : I) : some (r 0) ∉ B i := by
    intro hz
    obtain ⟨a, ha, hactive⟩ := anchors i
    exact erasedPin_inactive hr hE (hactive _ hz)
  have short := pinWheel_shortcut_edges E r hr
  have liftPath (i : I) {x y : Option (Fin G.n)}
      (p : Within (pinWheel G E (retainedPinRim r)) (fun v => v ∈ B i) x y) :
      Within (pinWheel G E r) (fun v => v ∈ D i) x y := by
    induction p with
    | refl hx => exact .refl (Or.inl hx)
    | step q adj hz ih =>
      rcases pinWheel_four_to_five adj with hold | ⟨h4, h1⟩ | ⟨h1, h4⟩
      · exact .step ih hold (Or.inl hz)
      · have hy := q.finish
        rw [h4] at hy ih
        rw [h1] at hz ⊢
        exact .step (.step ih short.1 (Or.inr ⟨rfl, hy⟩)) short.2 (Or.inl hz)
      · rw [h1] at ih
        rw [h4] at hz ⊢
        exact .step (.step ih short.2.symm (Or.inr ⟨rfl, hz⟩)) short.1.symm (Or.inl hz)
  have toVertex (i : I) (a : Option (Fin G.n)) (ha : a ∈ B i)
      (x : Option (Fin G.n)) (hx : x ∈ D i) :
      Within (pinWheel G E r) (fun v => v ∈ D i) a x := by
    change x ∈ B i ∨ (x = some (r 0) ∧ some (r 4) ∈ B i) at hx
    rcases hx with hx | ⟨he, h4⟩
    · exact liftPath i (conn i a ha x hx)
    · rw [he]
      exact .step (liftPath i (conn i a ha _ h4)) short.1 (Or.inr ⟨rfl, h4⟩)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha, _⟩ := anchors i
    exact ⟨a, Or.inl ha⟩
  · intro i x hx y hy
    obtain ⟨a, ha, _⟩ := anchors i
    exact (toVertex i a ha x hx).reverse.trans (toVertex i a ha y hy)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    change x ∈ B i ∨ (x = some (r 0) ∧ some (r 4) ∈ B i) at hxi
    change x ∈ B j ∨ (x = some (r 0) ∧ some (r 4) ∈ B j) at hxj
    rcases hxi with hi | ⟨he, hi⟩
    · rcases hxj with hj | ⟨he, hj⟩
      · exact Set.disjoint_left.mp (sep i j hij) hi hj
      · rw [he] at hi
        exact hzero i hi
    · rcases hxj with hj | ⟨_, hj⟩
      · rw [he] at hj
        exact hzero j hj
      · exact Set.disjoint_left.mp (sep i j hij) hi hj
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := meet hij
    rcases pinWheel_four_to_five hab with hold | ⟨h4, h1⟩ | ⟨h1, h4⟩
    · exact ⟨a, Or.inl ha, b, Or.inl hb, hold⟩
    · rw [h4] at ha
      exact ⟨some (r 0), Or.inr ⟨rfl, ha⟩, b, Or.inl hb, h1.symm ▸ short.2⟩
    · rw [h4] at hb
      exact ⟨a, Or.inl ha, some (r 0), Or.inr ⟨rfl, hb⟩, h1.symm ▸ short.2.symm⟩
private theorem pinWheel_within_induce_reachable {V : Type*}
    {F : SimpleGraph V} {S : Set V} {x y : V}
    (p : Within F (fun v => v ∈ S) x y) :
    (F.induce S).Reachable ⟨x, p.start⟩ ⟨y, p.finish⟩ := by
  induction p with
  | refl _ => exact ⟨SimpleGraph.Walk.nil⟩
  | step q adj hz ih =>
    obtain ⟨w⟩ := ih
    have e : (F.induce S).Adj ⟨_, q.finish⟩ ⟨_, hz⟩ := adj
    exact ⟨w.append (SimpleGraph.Walk.cons e SimpleGraph.Walk.nil)⟩
private theorem pinWheel_within_of_walk {V : Type*}
    {F : SimpleGraph V} {S : Set V} {x y : V} (w : F.Walk x y)
    (hw : ∀ z ∈ w.support, z ∈ S) : Within F (fun v => v ∈ S) x y := by
  induction w with
  | nil => exact .refl (hw _ (by simp))
  | cons e w ih =>
    have htail : ∀ z ∈ w.support, z ∈ S := by
      intro z hz
      exact hw z (by simp [SimpleGraph.Walk.support, hz])
    have p := ih htail
    exact ((Within.refl (hw _ (by simp [SimpleGraph.Walk.support]))).step e p.start).trans p

private theorem pinWheel_lift_minor {I : Type} {G : Graph}
    {E : Finset (Fin G.n)} {r : Fin 5 → Fin G.n}
    (hr : Function.Injective r) (hE : r 0 ∉ E)
    (H : SimpleGraph I) (incident : ∀ i, ∃ j, H.Adj i j)
    (h : C21.IsMinor H (pinWheel G E (retainedPinRim r))) :
    C21.IsMinor H (pinWheel G E r) := by
  let F := pinWheel G E (retainedPinRim r)
  have fromConnected (B : I → Set (Option (Fin G.n)))
      (hc : ∀ i, (F.induce (B i)).Connected) :
      ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within F (fun v => v ∈ B i) x y := by
    intro i x hx y hy
    exact ConnectedBags.induce_reachable_within ((hc i).preconnected ⟨x, hx⟩ ⟨y, hy⟩)
  have bags : ∃ B : I → Set (Option (Fin G.n)),
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within F (fun v => v ∈ B i) x y) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ ⦃i j⦄, H.Adj i j → ∃ a ∈ B i, ∃ b ∈ B j, F.Adj a b) := by
    unfold C21.IsMinor at h
    first
    | change Nonempty _ at h
      obtain ⟨h⟩ := h
    | skip
    first
    | obtain ⟨B, h₁, h₂, h₃, h₄⟩ := h
      refine ⟨B, ?_, ?_, ?_⟩
    | obtain ⟨B, h₁, h₂, h₃⟩ := h
      refine ⟨B, ?_, ?_, ?_⟩
    · intro i x hx y hy
      change B i x at hx
      change B i y at hy
      first
      | solve_by_elim
      | exact h₃ i x y hx hy
      | exact h₃ i x hx y hy
      | exact fromConnected _ (by assumption) i x hx y hy
      | have p : C21.Within F (B i) x y := by
          first
          | solve_by_elim
          | exact h₃ i x y hx hy
          | exact h₃ i x hx y hy
        obtain ⟨w, hwalk⟩ := C21.Within.asWalk p
        exact pinWheel_within_of_walk w hwalk
      | have p : ∃ w : F.Walk x y, ∀ z ∈ w.support, B i z := by
          first
          | solve_by_elim
          | exact h₃ i x y hx hy
          | exact h₃ i x hx y hy
        obtain ⟨w, hwalk⟩ := p
        exact pinWheel_within_of_walk w hwalk
      | have p : (F.induce (B i : Set (Option (Fin G.n)))).Reachable
            ⟨x, hx⟩ ⟨y, hy⟩ := by solve_by_elim
        exact ConnectedBags.induce_reachable_within p
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro x hi hj
      change B i x at hi
      change B j x at hj
      apply hij
      solve_by_elim
    · intro i j hij
      first
      | solve_by_elim
      | have hm : ∃ a b, B i a ∧ B j b ∧ F.Adj a b := by solve_by_elim
        obtain ⟨a, b, ha, hb, hab⟩ := hm
        exact ⟨a, ha, b, hb, hab⟩
      | have hm : ∃ a b, F.Adj a b ∧ B i a ∧ B j b := by solve_by_elim
        obtain ⟨a, b, hab, ha, hb⟩ := hm
        exact ⟨a, ha, b, hb, hab⟩
  obtain ⟨B, hc, hd, hm⟩ := bags
  obtain ⟨D, hn, hw, hs, he⟩ := pinWheel_lift_bags hr hE H incident B hc hd hm
  have unique (i j : I) (x : Option (Fin G.n)) (hi : x ∈ D i) (hj : x ∈ D j) :
      i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (hs i j hij) hi hj
  unfold C21.IsMinor
  first
  | change Nonempty _
    constructor
  | skip
  first
  | refine ⟨D, ?_, ?_, ?_, ?_⟩
  | refine ⟨D, ?_, ?_, ?_⟩
  | refine ⟨D, ?_⟩
  all_goals
    repeat' apply And.intro
    first
    | assumption
    | intro i j x hi hj
      exact unique i j x hi hj
    | intro x i j hi hj
      exact unique i j x hi hj
    | intro i j hij
      solve_by_elim
    | intro i j hij
      obtain ⟨a, ha, b, hb, hab⟩ := he hij
      first | exact ⟨a, b, ha, hb, hab⟩ | exact ⟨a, b, hab, ha, hb⟩
    | intro i x hx y hy
      first
      | exact hw i x hx y hy
      | exact C21.Within.asWalk (hw i x hx y hy)
      | have p := hw i x hx y hy
        apply C21.Within.asWalk
        induction p with
        | refl hx => exact .refl hx
        | step _ adj hz ih => exact .step ih adj hz
    | intro i x y hx hy
      exact hw i x hx y hy
    | intro i
      have hp : ((pinWheel G E r).induce (D i)).Preconnected := by
        intro x y
        exact pinWheel_within_induce_reachable (hw i x.val x.property y.val y.property)
      have hne : Nonempty (D i) := by
        obtain ⟨a, ha⟩ := hn i
        exact ⟨⟨a, ha⟩⟩
      constructor <;> first | exact hp | exact hne
theorem five_rim_delete_pin_wheel_certificate : ∀ (G : Graph) (E : Finset (Fin G.n)) (r : Fin 5 → Fin G.n), Function.Injective r → (∀ i, r i ∉ E) → let s : Fin 4 → Fin G.n := fun i => ([r 1,r 2,r 3,r 4] : List (Fin G.n)).getD i.val (r 1); let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (H : SimpleGraph (Option (Fin G.n))) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) H ∧ ¬ C21.IsMinor K33 H; let wheel := fun (k : ℕ) [NeZero k] (t : Fin k → Fin G.n) => let S := (univ : Finset (Fin k)).image t; let U := E ∪ S; SimpleGraph.fromRel (fun u v : Option (Fin G.n) => (∃ x y, u = some x ∧ v = some y ∧ x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ E ∨ y ∈ E)) ∨ (∃ i : Fin k, u = some (t i) ∧ v = some (t (i + 1))) ∨ (u = none ∧ ∃ x ∈ S, v = some x)); planar (wheel 5 r) → planar (wheel 4 s) := by
  intro G E r hr hE
  let K33 : SimpleGraph (Fin 6) :=
    SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val)
  change
    (¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) (pinWheel G E r) ∧
      ¬ C21.IsMinor K33 (pinWheel G E r)) →
    (¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) (pinWheel G E (retainedPinRim r)) ∧
      ¬ C21.IsMinor K33 (pinWheel G E (retainedPinRim r)))
  intro hp
  have i5 : ∀ i, ∃ j, (⊤ : SimpleGraph (Fin 5)).Adj i j := by
    intro i
    by_cases hi : i = 0
    · refine ⟨1, ?_⟩
      change i ≠ 1
      rw [hi]
      decide
    · exact ⟨0, hi⟩
  have h33 (a b : Fin 6) : K33.Adj a b ↔
      a ≠ b ∧ ((a.val < 3 ∧ 3 ≤ b.val) ∨ (b.val < 3 ∧ 3 ≤ a.val)) := by
    first
    | rfl
    | simp only [K33, SimpleGraph.fromRel, ne_comm] <;> tauto
    | simp only [K33, SimpleGraph.fromRel_adj, ne_comm] <;> tauto
  have i33 : ∀ i, ∃ j, K33.Adj i j := by
    intro i
    fin_cases i
    · exact ⟨3, (h33 _ _).mpr (by decide)⟩
    · exact ⟨3, (h33 _ _).mpr (by decide)⟩
    · exact ⟨3, (h33 _ _).mpr (by decide)⟩
    · exact ⟨0, (h33 _ _).mpr (by decide)⟩
    · exact ⟨0, (h33 _ _).mpr (by decide)⟩
    · exact ⟨0, (h33 _ _).mpr (by decide)⟩
  exact ⟨fun h => hp.1 (pinWheel_lift_minor hr (hE 0) _ i5 h),
    fun h => hp.2 (pinWheel_lift_minor hr (hE 0) K33 i33 h)⟩

end PaperFour.FiveRimDeletePinWheelCertificate

#print axioms PaperFour.FiveRimDeletePinWheelCertificate.five_rim_delete_pin_wheel_certificate
