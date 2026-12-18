import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.ReachBlock

namespace PaperFour.PairRuleReroutedResidualPrescription
open C21 C21.Graph Finset
open scoped Classical
private theorem extend_colour_names (D : Finset (Fin 6)) (n : Fin 6 → Fin 6)
    (hn : ∀ x ∈ D, ∀ y ∈ D, n x = n y → x = y) :
    ∃ φ : Fin 6 → Fin 6, Function.Injective φ ∧ ∀ x ∈ D, φ x = n x := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      exact ⟨id, fun _ _ h => h, by simp⟩
  | @insert a D ha ih =>
      obtain ⟨ψ, hinj, hψ⟩ := ih (by
        intro x hx y hy h
        exact hn x (by simp [hx]) y (by simp [hy]) h)
      let σ (v : Fin 6) := if v = ψ a then n a else if v = n a then ψ a else v
      have hσ : Function.Involutive σ := by
        intro v
        by_cases h : ψ a = n a
        · have hid (w : Fin 6) : σ w = w := by
            by_cases hw : w = n a <;> simp [σ, h, hw]
          simp only [hid]
        · have hr : n a ≠ ψ a := fun e => h e.symm
          by_cases h₁ : v = ψ a
          · subst v
            simp [σ, hr]
          · by_cases h₂ : v = n a
            · subst v
              simp [σ, hr]
            · simp [σ, h₁, h₂]
      refine ⟨fun v => σ (ψ v), fun _ _ h => hinj (hσ.injective h), ?_⟩
      intro x hx
      rcases mem_insert.mp hx with h | hx
      · subst x
        simp [σ]
      · have hxa : x ≠ a := fun h => ha (h ▸ hx)
        have h₁ : ψ x ≠ ψ a := fun h => hxa (hinj h)
        have h₂ : ψ x ≠ n a := by
          intro h
          apply hxa
          apply hn x (by simp [hx]) a (by simp)
          exact (hψ x hx).symm.trans h
        change σ (ψ x) = n x
        simpa only [σ, ite_eq_right h₁, ite_eq_right h₂] using hψ x hx
private theorem residual_route_facts
    (G : Graph) (H X U : Finset (Fin G.n)) (p z t : Fin G.n)
    (f : Fin G.n → Fin 6) :
    let N := H \ (X ∪ {z,t})
    let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
    let S := fun u => (H \ ({z,t} : Finset (Fin G.n))).filter
      (fun w => Within G.graph
        (fun a => a ∈ H \ ({z,t} : Finset (Fin G.n)) ∧
          (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w)
    U ⊆ N → p ∈ X →
    (∀ u ∈ U, Within G.graph (fun a => a ∈ H \ ({z,t} : Finset (Fin G.n))) u p) →
    X ⊆ H \ (({z,t} : Finset (Fin G.n)) ∪ U.biUnion S) →
    (∀ u ∈ U, S u ⊆ C u) ∧
      (∀ u ∈ U, ∃ a ∈ C u, ∃ b ∈ X, G.graph.Adj a b) := by
  classical
  intro N C S hUN hpX hroute hX
  have toN {a} (ha : a ∈ H \ ({z,t} : Finset (Fin G.n))) (hx : a ∉ X) :
      a ∈ N :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,
      fun h => (mem_union.mp h).elim hx (mem_sdiff.mp ha).2⟩
  have inC {u a} (ha : Within G.graph (fun v => v ∈ N) u a) : a ∈ C u :=
    mem_filter.mpr ⟨ha.finish, ha⟩
  constructor
  · intro u hu
    let P (a : Fin G.n) := a ∈ H \ ({z,t} : Finset (Fin G.n)) ∧
      (f a = 0 ∨ f a = 2 ∨ f a = 3)
    have safe {a} (ha : Within G.graph P u a) : a ∈ N := by
      have hPa : P a := ha.finish
      apply toN hPa.1
      intro hx
      have hs : a ∈ S u := mem_filter.mpr ⟨hPa.1, ha⟩
      exact (mem_sdiff.mp (hX hx)).2
        (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨u, hu, hs⟩)))
    have lift {a} (ha : Within G.graph P u a) : Within G.graph (fun v => v ∈ N) u a := by
      induction ha with
      | refl _ => exact .refl (hUN hu)
      | step h e hb ih => exact .step ih e (safe (.step h e hb))
    intro a ha
    exact inC (lift (mem_filter.mp ha).2)
  · intro u hu
    let Q : Prop := ∃ a ∈ C u, ∃ b ∈ X, G.graph.Adj a b
    have advance {a b} (e : G.graph.Adj a b)
        (hb : b ∈ H \ ({z,t} : Finset (Fin G.n)))
        (ih : Within G.graph (fun v => v ∈ N) u a ∨ Q) :
        Within G.graph (fun v => v ∈ N) u b ∨ Q := by
      rcases ih with h | h
      · by_cases hx : b ∈ X
        · exact Or.inr ⟨a, inC h, b, hx, e⟩
        · exact Or.inl (.step h e (toN hb hx))
      · exact Or.inr h
    have walk {a}
        (ha : Within G.graph (fun v => v ∈ H \ ({z,t} : Finset (Fin G.n))) u a) :
        Within G.graph (fun v => v ∈ N) u a ∨ Q := by
      induction ha with
      | refl _ => exact Or.inl (.refl (hUN hu))
      | step _ e hb ih => exact advance e hb ih
    exact (walk (hroute u hu)).resolve_left fun h =>
      (mem_sdiff.mp h.finish).2 (mem_union.mpr (Or.inl hpX))
private theorem normalize_pair_colours {V : Type*} (U : Finset V)
    (p q z t : V) (c : V → Fin 6)
    (hU : U.Nonempty) (htwo : (U.image c).card ≤ 2)
    (hq : c q = c p) (hzt : ¬ (c z = c p ∧ c t = c p))
    (hu : ∀ u ∈ U, c u ≠ c p) :
    ∃ φ : Fin 6 → Fin 6, Function.Injective φ ∧
      φ (c p) = 1 ∧ φ (c q) = 1 ∧
      ((φ (c z) = 2 ∧ φ (c t) = 3) ∨ (φ (c z) = 1 ∧ φ (c t) = 3) ∨
        (φ (c z) = 2 ∧ φ (c t) = 1) ∨ (φ (c z) = 2 ∧ φ (c t) = 2)) ∧
      (∀ u ∈ U, φ (c u) ≠ 1 ∧
        (φ (c u) = 0 ∨ φ (c u) = 5 ∨ φ (c u) = φ (c z) ∨ φ (c u) = φ (c t))) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU
  let d := c u₀
  let D := insert (c p) (insert (c z) (insert (c t) (U.image c)))
  let name (v : Fin 6) : Fin 6 :=
    if v = c p then 1 else if v = c z then 2 else if v = c t then 3 else
      if v = d then 0 else 5
  have hdU : d ∈ U.image c := mem_image_of_mem c hu₀
  have tail {x y} (hx : x ∈ D) (hy : y ∈ D)
      (hx₁ : x ≠ c p) (hx₂ : x ≠ c z) (hx₃ : x ≠ c t) (hx₄ : x ≠ d)
      (hy₁ : y ≠ c p) (hy₂ : y ≠ c z) (hy₃ : y ≠ c t) (hy₄ : y ≠ d) : x = y := by
    simp only [D, mem_insert, hx₁, hx₂, hx₃, false_or] at hx
    simp only [D, mem_insert, hy₁, hy₂, hy₃, false_or] at hy
    by_contra hxy
    have hsub : ({x,y,d} : Finset (Fin 6)) ⊆ U.image c := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with e | e | e
      · exact e.symm ▸ hx
      · exact e.symm ▸ hy
      · exact e.symm ▸ hdU
    have h₁ : x ∉ ({y,d} : Finset (Fin 6)) := by simp [hxy, hx₄]
    have h₂ : y ∉ ({d} : Finset (Fin 6)) := by simp [hy₄]
    have h₃ : ({x,y,d} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂] <;> simp
    have hle := (card_le_card hsub).trans htwo
    rw [h₃] at hle
    omega
  obtain ⟨φ, hinj, hφ⟩ := extend_colour_names D name (by
    intro x hx y hy he
    dsimp only [name] at he
    split_ifs at he <;> first
      | (exfalso; revert he; decide)
      | (subst x; subst y; rfl)
      | (apply tail hx hy <;> assumption))
  have hp : φ (c p) = 1 := (hφ _ (by simp [D])).trans (by simp [name])
  have hzφ : φ (c z) = name (c z) := hφ _ (by simp [D])
  have htφ : φ (c t) = name (c t) := hφ _ (by simp [D])
  refine ⟨φ, hinj, hp, by simpa only [hq] using hp, ?_, ?_⟩
  · rw [hzφ, htφ]
    by_cases hz : c z = c p
    · have ht : c t ≠ c p := fun h => hzt ⟨hz, h⟩
      have htz : c t ≠ c z := fun h => ht (h.trans hz)
      exact Or.inr (Or.inl ⟨by simp [name, hz], by simp [name, ht, htz]⟩)
    · by_cases ht : c t = c p
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [name, hz], by simp [name, ht]⟩))
      · by_cases htz : c t = c z
        · exact Or.inr (Or.inr (Or.inr ⟨by simp [name, hz], by simp [htz, name, hz]⟩))
        · exact Or.inl ⟨by simp [name, hz], by simp [name, ht, htz]⟩
  · intro u hum
    refine ⟨fun h => hu u hum (hinj (h.trans hp.symm)), ?_⟩
    by_cases huz : c u = c z
    · exact Or.inr (Or.inr (Or.inl (congrArg φ huz)))
    by_cases hut : c u = c t
    · exact Or.inr (Or.inr (Or.inr (congrArg φ hut)))
    have hmem : c u ∈ D := by simp [D, mem_image_of_mem c hum]
    have he : φ (c u) = (if c u = d then 0 else 5) := by
      simpa only [name, ite_eq_right (hu u hum), ite_eq_right huz, ite_eq_right hut]
        using hφ _ hmem
    by_cases h : c u = d
    · exact Or.inl (he.trans (ite_eq_left h))
    · exact Or.inr (Or.inl (he.trans (ite_eq_right h)))
private theorem residual_owned_bags
    (G : Graph) (H T X U : Finset (Fin G.n)) (p q z t : Fin G.n) :
    let N := H \ (X ∪ {z,t})
    let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
    T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} →
    U ⊆ N → p ∈ X → q ∈ X → z ∉ X → t ∉ X → p ≠ z → p ≠ t →
    ∃ (R : Finset (Fin G.n)) (r : Fin G.n → Fin G.n)
        (M : Fin G.n → Finset (Fin G.n)) (k : Finset (Fin G.n) → Fin G.n),
      R ⊆ T ∧
      (∀ a ∈ T, r a ∈ R) ∧
      (∀ i ∈ R, r i = i) ∧
      (∀ i ∈ R, (i ∈ U ∧ M i = C i) ∨ (i = p ∧ M i = X) ∨
        (i = z ∧ M i = {z}) ∨ (i = t ∧ M i = {t})) ∧
      (∀ i ∈ R, ∀ a ∈ T, a ∈ M i ↔ r a = i) ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j)) ∧
      r p = p ∧ r q = p ∧ M p = X ∧
      (∀ s ∈ ({z,t} : Finset (Fin G.n)), r s = s ∧ M (r s) = {s}) ∧
      (∀ u ∈ U, r u ∈ U ∧ r u = k (C u) ∧ M (r u) = C u) := by
  classical
  intro N C hT hdis hUN hpX hqX hzX htX hpz hpt
  have notU {a} (ha : a ∈ ({p,q,z,t} : Finset (Fin G.n))) : a ∉ U :=
    fun hu => (Finset.disjoint_left.mp hdis) hu ha
  have coreT {a} (ha : a ∈ ({p,q,z,t} : Finset (Fin G.n))) : a ∈ T := by
    rw [hT]
    exact mem_union.mpr (Or.inr ha)
  have casesT {a} (ha : a ∈ T) : a ∈ U ∨ a = p ∨ a = q ∨ a = z ∨ a = t := by
    simpa only [hT, mem_union, mem_insert, mem_singleton] using ha
  have outN {a} (ha : a ∈ N) : a ∉ X ∧ ¬ (a = z ∨ a = t) := by
    simpa only [mem_union, mem_insert, mem_singleton, not_or] using
      (mem_sdiff.mp ha).2
  have memC {u a} : a ∈ C u ↔ Within G.graph (fun v => v ∈ N) u a :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.finish, h⟩⟩
  have sameC {u a} (ha : a ∈ C u) : C a = C u := by
    ext b
    simp only [memC]
    exact ⟨fun h => (memC.mp ha).trans h, fun h => (memC.mp ha).reverse.trans h⟩
  let k (D : Finset (Fin G.n)) : Fin G.n :=
    if h : ∃ u ∈ U, C u = D then Classical.choose h else p
  have hk {D} (hD : D ∈ U.image C) : k D ∈ U ∧ C (k D) = D := by
    have he : ∃ u ∈ U, C u = D := mem_image.mp hD
    simpa only [k, dif_pos he] using Classical.choose_spec he
  let R := U.filter (fun u => k (C u) = u) ∪ {p,z,t}
  let r (a : Fin G.n) := if a ∈ X then p else if a = z ∨ a = t then a else k (C a)
  let M (i : Fin G.n) := if i ∈ U then C i else if i = p then X else {i}
  have rU {u} (hu : u ∈ U) : r u = k (C u) := by
    obtain ⟨hx, hs⟩ := outN (hUN hu)
    simp only [r, ite_eq_right hx, ite_eq_right hs]
  have rp : r p = p := by simp [r, hpX]
  have rq : r q = p := by simp [r, hqX]
  have rz : r z = z := by simp [r, hzX]
  have rt : r t = t := by simp [r, htX]
  have MU {i} (hi : i ∈ U) : M i = C i := by simp [M, hi]
  have Mp : M p = X := by simp [M, notU (a := p) (by simp)]
  have Mz : M z = {z} := by
    simp [M, notU (a := z) (by simp), show z ≠ p from fun h => hpz h.symm]
  have Mt : M t = {t} := by
    simp [M, notU (a := t) (by simp), show t ≠ p from fun h => hpt h.symm]
  have rUC {u} (hu : u ∈ U) : r u ∈ U ∧ C (r u) = C u := by
    rw [rU hu]
    exact hk (mem_image_of_mem C hu)
  have MrU {u} (hu : u ∈ U) : M (r u) = C u :=
    (MU (rUC hu).1).trans (rUC hu).2
  have casesR {i} (hi : i ∈ R) :
      (i ∈ U ∧ k (C i) = i) ∨ i = p ∨ i = z ∨ i = t := by
    simpa only [R, mem_union, mem_filter, mem_insert, mem_singleton] using hi
  have owns {i a} (hi : i ∈ R) (ha : a ∈ M i) : r a = i := by
    rcases casesR hi with ⟨hu, hki⟩ | e | e | e
    · have hc : a ∈ C i := by simpa only [MU hu] using ha
      obtain ⟨hx, hs⟩ := outN (memC.mp hc).finish
      simp only [r, ite_eq_right hx, ite_eq_right hs, sameC hc, hki]
    · subst i
      rw [Mp] at ha
      simp [r, ha]
    · subst i
      rw [Mz, mem_singleton] at ha
      simpa only [ha] using rz
    · subst i
      rw [Mt, mem_singleton] at ha
      simpa only [ha] using rt
  have inOwn {a} (ha : a ∈ T) : a ∈ M (r a) := by
    rcases casesT ha with hu | e | e | e | e
    · rw [MrU hu]
      exact memC.mpr (.refl (hUN hu))
    · simpa only [e, rp, Mp] using hpX
    · simpa only [e, rq, Mp] using hqX
    · simp [e, rz, Mz]
    · simp [e, rt, Mt]
  refine ⟨R, r, M, k, ?_, ?_, ?_, ?_, ?_, ?_, rp, rq, Mp, ?_, ?_⟩
  · intro i hi
    rcases casesR hi with ⟨hu, _⟩ | e | e | e
    · rw [hT]
      exact mem_union.mpr (Or.inl hu)
    · exact coreT (by simp [e])
    · exact coreT (by simp [e])
    · exact coreT (by simp [e])
  · intro a ha
    rcases casesT ha with hu | e | e | e | e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨(rUC hu).1, (congrArg k (rUC hu).2).trans (rU hu).symm⟩))
    · simp [e, rp, R]
    · simp [e, rq, R]
    · simp [e, rz, R]
    · simp [e, rt, R]
  · intro i hi
    rcases casesR hi with ⟨hu, he⟩ | e | e | e
    · exact (rU hu).trans he
    · simpa only [e] using rp
    · simpa only [e] using rz
    · simpa only [e] using rt
  · intro i hi
    rcases casesR hi with ⟨hu, _⟩ | e | e | e
    · exact Or.inl ⟨hu, MU hu⟩
    · exact Or.inr (Or.inl ⟨e, by rw [e, Mp]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, by rw [e, Mz]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, by rw [e, Mt]⟩))
  · intro i hi a ha
    refine ⟨owns hi, ?_⟩
    intro e
    rw [← e]
    exact inOwn ha
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr (fun {_} ha hb =>
      hij ((owns hi ha).symm.trans (owns hj hb)))
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with e | e
    · simp [e, rz, Mz]
    · simp [e, rt, Mt]
  · exact fun _ hu => ⟨(rUC hu).1, rU hu, MrU hu⟩
theorem pair_rule_rerouted_residual_prescription : ∀ (G : Graph) (T A B U X : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let H := A ∪ T; let N := H \ (X ∪ {z,t}); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let S := fun u => (H \ ({z,t} : Finset (Fin G.n))).filter (fun w => Within G.graph (fun a => a ∈ H \ ({z,t} : Finset (Fin G.n)) ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → ¬ G.graph.Adj p q → (∀ a b : Fin G.n, a ∈ U → b ∈ U → ¬ G.graph.Adj a b) → (∃ a ∈ ({p,q,z,t} : Finset (Fin G.n)), ∃ b ∈ ({p,q,z,t} : Finset (Fin G.n)), G.graph.Adj a b) → (∀ u ∈ U, Within G.graph (fun a => a ∈ H \ ({z,t} : Finset (Fin G.n))) u p) → X ⊆ H \ (({z,t} : Finset (Fin G.n)) ∪ U.biUnion S) → X ∩ T = {p,q} → (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) → (∀ u ∈ U, f u = 0) → (U.image C).card ≤ 2 → ∃ g : Fin G.n → Fin 6, (∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b) ∧ g p = 1 ∧ g q = 1 ∧ ((g z = 2 ∧ g t = 3) ∨ (g z = 1 ∧ g t = 3) ∨ (g z = 2 ∧ g t = 1) ∨ (g z = 2 ∧ g t = 2)) ∧ (∀ u ∈ U, g u ≠ 1 ∧ (g u = 0 ∨ g u = 5 ∨ g u = g z ∨ g u = g t)) ∧ (∀ u ∈ U, ∀ s ∈ ({z,t} : Finset (Fin G.n)), g u = g s → ∀ a ∈ S u, ¬ G.graph.Adj a s) := by
  classical
  intro G T A B U X p q z t f H N C S hcrit hsep hcompl hA hnd hT hdis hcard
    hpq hU hedge hroute hX hXT hXconn _ htwo
  have hpz : p ≠ z := by intro e; simpa [e] using hnd
  have hpt : p ≠ t := by intro e; simpa [e] using hnd
  have hUT {u} (hu : u ∈ U) : u ∈ T := by
    rw [hT]
    exact mem_union.mpr (Or.inl hu)
  have hcore {a} (ha : a ∈ ({p,q,z,t} : Finset (Fin G.n))) : a ∈ T := by
    rw [hT]
    exact mem_union.mpr (Or.inr ha)
  have hpT : p ∈ T := hcore (by simp)
  have hqT : q ∈ T := hcore (by simp)
  have hzT : z ∈ T := hcore (by simp)
  have htT : t ∈ T := hcore (by simp)
  have hnotU {a} (ha : a ∈ ({p,q,z,t} : Finset (Fin G.n))) : a ∉ U :=
    fun hu => (Finset.disjoint_left.mp hdis) hu ha
  have hcases {a} (ha : a ∈ T) : a ∈ U ∨ a = p ∨ a = q ∨ a = z ∨ a = t := by
    simpa only [hT, mem_union, mem_insert, mem_singleton] using ha
  have hsing {a} (ha : a ∈ ({z,t} : Finset (Fin G.n))) : a = z ∨ a = t := by
    simpa only [mem_insert, mem_singleton] using ha
  have hpair {a} (ha : a ∈ X) (ht : a ∈ T) : a = p ∨ a = q := by
    have hm : a ∈ X ∩ T := mem_inter.mpr ⟨ha, ht⟩
    simpa only [hXT, mem_insert, mem_singleton] using hm
  have hpX : p ∈ X := (mem_inter.mp (show p ∈ X ∩ T by rw [hXT]; simp)).1
  have hqX : q ∈ X := (mem_inter.mp (show q ∈ X ∩ T by rw [hXT]; simp)).1
  have hXout {a} (ha : a ∈ X) : a ∉ ({z,t} : Finset (Fin G.n)) :=
    fun hs => (mem_sdiff.mp (hX ha)).2 (mem_union.mpr (Or.inl hs))
  have hzX : z ∉ X := fun h => hXout h (by simp)
  have htX : t ∉ X := fun h => hXout h (by simp)
  have fromN {a} (ha : a ∈ N) :
      a ∈ H ∧ a ∉ X ∧ a ∉ ({z,t} : Finset (Fin G.n)) := by
    simpa only [N, mem_sdiff, mem_union, not_or] using ha
  have hUN : U ⊆ N := by
    intro u hu
    refine mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (hUT hu)), ?_⟩
    intro h
    rcases mem_union.mp h with hx | hs
    · rcases hpair hx (hUT hu) with e | e
      · exact hnotU (by simp [e]) hu
      · exact hnotU (by simp [e]) hu
    · rcases hsing hs with e | e
      · exact hnotU (by simp [e]) hu
      · exact hnotU (by simp [e]) hu
  have hNU {a} (hn : a ∈ N) (ha : a ∈ T) : a ∈ U := by
    rcases hcases ha with hu | e | e | e | e
    · exact hu
    · exact ((fromN hn).2.1 (e.symm ▸ hpX)).elim
    · exact ((fromN hn).2.1 (e.symm ▸ hqX)).elim
    · exact ((fromN hn).2.2 (by simp [e])).elim
    · exact ((fromN hn).2.2 (by simp [e])).elim
  obtain ⟨hSC, hcontact⟩ := residual_route_facts G H X U p z t f hUN hpX hroute hX
  obtain ⟨R, r, M, k, Rsub, rmem, rfix, Mshape, hfibre, hdisj, rp, rq, Mp, rS, rU⟩ :=
    residual_owned_bags G H T X U p q z t hT hdis hUN hpX hqX hzX htX hpz hpt
  have pathC {u a} (ha : a ∈ C u) : Within G.graph (fun v => v ∈ N) u a :=
    (mem_filter.mp ha).2
  have liftC {u a} (ha : Within G.graph (fun v => v ∈ N) u a) :
      Within G.graph (fun v => v ∈ C u) u a := by
    induction ha with
    | refl h => exact .refl (mem_filter.mpr ⟨h, .refl h⟩)
    | step h e hb ih => exact .step ih e (mem_filter.mpr ⟨hb, .step h e hb⟩)
  let Good (L : Finset (Fin G.n)) :=
    L ⊆ H ∧ (∀ a ∈ L, ∀ b ∈ L, Within G.graph (fun v => v ∈ L) a b) ∧
      G.graph.IsIndepSet ↑(L ∩ T)
  have goodOne (v) (hv : v ∈ T) : Good {v} := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rw [mem_singleton.mp ha]
      exact mem_union.mpr (Or.inr hv)
    · intro a ha b hb
      rw [mem_singleton.mp ha, mem_singleton.mp hb]
      exact .refl (by simp)
    · intro a ha b hb hab
      change a ∈ ({v} : Finset (Fin G.n)) ∩ T at ha
      change b ∈ ({v} : Finset (Fin G.n)) ∩ T at hb
      have ea : a = v := mem_singleton.mp (mem_inter.mp ha).1
      have eb : b = v := mem_singleton.mp (mem_inter.mp hb).1
      exact (hab (ea.trans eb.symm)).elim
  have goodM {i} (hi : i ∈ R) : Good (M i) := by
    rcases Mshape i hi with ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨_, hm⟩
    · rw [hm]
      refine ⟨fun _ ha => (fromN (pathC ha).finish).1, ?_, ?_⟩
      · intro a ha b hb
        exact (liftC (pathC ha)).reverse.trans (liftC (pathC hb))
      · intro a ha b hb _
        change a ∈ C i ∩ T at ha
        change b ∈ C i ∩ T at hb
        obtain ⟨haC, haT⟩ := mem_inter.mp ha
        obtain ⟨hbC, hbT⟩ := mem_inter.mp hb
        exact hU a b (hNU (pathC haC).finish haT) (hNU (pathC hbC).finish hbT)
    · rw [hm]
      refine ⟨fun _ ha => (mem_sdiff.mp (hX ha)).1, hXconn, ?_⟩
      intro a ha b hb hab
      change a ∈ X ∩ T at ha
      change b ∈ X ∩ T at hb
      obtain ⟨haX, haT⟩ := mem_inter.mp ha
      obtain ⟨hbX, hbT⟩ := mem_inter.mp hb
      rcases hpair haX haT with ea | ea <;> rcases hpair hbX hbT with eb | eb
      · exact (hab (ea.trans eb.symm)).elim
      · simpa only [ea, eb] using hpq
      · rw [ea, eb]
        exact fun h => hpq h.symm
      · exact (hab (ea.trans eb.symm)).elim
    · simpa only [hm] using goodOne z hzT
    · simpa only [hm] using goodOne t htT
  have hABT : Disjoint A (B ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha h
    rcases mem_union.mp h with hb | ht
    · exact (Finset.disjoint_left.mp hsep.1) ha hb
    · exact ((hcompl a).mp ht).1 ha
  have hBT : Disjoint B T :=
    Finset.disjoint_left.mpr (fun {a} hb ht => ((hcompl a).mp ht).2 hb)
  obtain ⟨c, hproper, hequal, hne⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R r M hcrit hABT hBT hA Rsub rmem rfix (by
        intro i hi
        obtain ⟨hsub, hconn, hind⟩ := goodM hi
        exact ⟨hsub, hfibre i hi, hconn, hind⟩) hdisj
  have cq : c q = c p := hequal q hqT p hpT (rq.trans rp.symm)
  have diff (u) (hu : u ∈ U) : c u ≠ c p := by
    obtain ⟨a, ha, b, hb, e⟩ := hcontact u hu
    apply hne u (hUT hu) p hpT
    · intro h
      have hr : r u = p := h.trans rp
      exact hnotU (a := p) (by simp) (hr ▸ (rU u hu).1)
    · refine ⟨a, ?_, b, ?_, e⟩
      · simpa only [(rU u hu).2.2] using ha
      · simpa only [rp, Mp] using hb
  have protect {u s} (hu : u ∈ U) (hs : s ∈ ({z,t} : Finset (Fin G.n)))
      (he : c u = c s) : ∀ a ∈ S u, ¬ G.graph.Adj a s := by
    have hsCore : s ∈ ({p,q,z,t} : Finset (Fin G.n)) := by
      rcases hsing hs with e | e <;> simp [e]
    obtain ⟨hrs, hMs⟩ := rS s hs
    have hdiff : r u ≠ r s := by
      intro h
      have hr : r u = s := h.trans hrs
      exact hnotU hsCore (hr ▸ (rU u hu).1)
    intro a ha e
    apply (hne u (hUT hu) s (hcore hsCore) hdiff ?_) he
    refine ⟨a, ?_, s, ?_, e⟩
    · simpa only [(rU u hu).2.2] using hSC u hu ha
    · simp [hMs]
  have hcolourCard : (U.image c).card ≤ 2 := by
    have hsub : U.image c ⊆ (U.image C).image (fun L => c (k L)) := by
      intro v hv
      obtain ⟨u, hu, e⟩ := mem_image.mp hv
      have hr := rmem u (hUT hu)
      have hc := hequal u (hUT hu) (r u) (Rsub hr) (rfix (r u) hr).symm
      exact mem_image.mpr ⟨C u, mem_image_of_mem C hu,
        (congrArg c (rU u hu).2.1.symm).trans (hc.symm.trans e)⟩
    calc
      (U.image c).card ≤ ((U.image C).image (fun L => c (k L))).card := card_le_card hsub
      _ ≤ (U.image C).card := card_image_le
      _ ≤ 2 := htwo
  have hnotboth : ¬ (c z = c p ∧ c t = c p) := by
    rintro ⟨hz, ht⟩
    obtain ⟨a, ha, b, hb, e⟩ := hedge
    have hall (v) (hv : v ∈ ({p,q,z,t} : Finset (Fin G.n))) : c v = c p := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h | h <;> simp [h, cq, hz, ht]
    exact (hproper a (mem_union.mpr (Or.inr (hcore ha)))
      b (mem_union.mpr (Or.inr (hcore hb))) e) ((hall a ha).trans (hall b hb).symm)
  have hUn : U.Nonempty := card_pos.mp (by rw [hcard]; decide)
  obtain ⟨φ, hinj, hφp, hφq, hpattern, hprescribe⟩ :=
    normalize_pair_colours U p q z t c hUn hcolourCard cq hnotboth diff
  refine ⟨fun a => φ (c a), ?_, hφp, hφq, hpattern, hprescribe, ?_⟩
  · intro a ha b hb e he
    exact (hproper a ha b hb e) (hinj he)
  · intro u hu s hs he
    exact protect hu hs (hinj he)

end PaperFour.PairRuleReroutedResidualPrescription

#print axioms PaperFour.PairRuleReroutedResidualPrescription.pair_rule_rerouted_residual_prescription
