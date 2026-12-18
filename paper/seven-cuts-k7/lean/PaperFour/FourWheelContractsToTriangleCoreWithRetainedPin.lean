import PaperFour.BagModel
import PaperFour.ConnectedBags

namespace PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin
open C21 C21.Graph Finset
open scoped Classical
def retainedPinBag {V : Type*} (a v : V) : Set (Option V) :=
  {z | z = some v ∨ (v = a ∧ z = none)}

theorem retainedPin_fromRel_adj {V : Type*} (P : V → V → Prop) (u v : V) :
    (SimpleGraph.fromRel P).Adj u v ↔ u ≠ v ∧ (P u v ∨ P v u) := by
  first
  | rfl
  | simp [SimpleGraph.fromRel, and_comm, or_comm, ne_comm]

theorem retainedPin_fromRel_forward {V : Type*} {P : V → V → Prop} {u v : V}
    (hne : u ≠ v) (h : P u v) : (SimpleGraph.fromRel P).Adj u v :=
  (retainedPin_fromRel_adj P u v).2 ⟨hne, Or.inl h⟩

theorem retainedPin_edge_witnesses
    (G : Graph) (E : Finset (Fin G.n)) (a b c x : Fin G.n)
    (J : SimpleGraph (Fin G.n)) (hd : [a,b,c,x].Nodup) :
    let C : Finset (Fin G.n) := {a,b,c}
    let U := E ∪ C
    (∀ u v : Fin G.n, J.Adj u v ↔ u ∈ U ∧ v ∈ U ∧
        (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))) →
    let r : Fin 4 → Fin G.n := fun i => ([a,c,b,x] : List (Fin G.n)).get i
    let R := insert x U
    let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n =>
      (u ∈ R ∧ v ∈ R ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨
        ∃ i : Fin 4, u = r i ∧ v = r (i + 1))
    let K := SimpleGraph.fromRel (fun u v : Option (Fin G.n) =>
      (∃ y z : Fin G.n, u = some y ∧ v = some z ∧ H.Adj y z) ∨
        (u = none ∧ ∃ y ∈ ({a,b,c,x} : Finset (Fin G.n)), v = some y))
    let S := insert a (insert b (E.filter (fun v => G.graph.Adj v x)))
    ∀ u v : Fin G.n,
      (SimpleGraph.fromRel (fun p q : Fin G.n => J.Adj p q ∨ (p = x ∧ q ∈ S))).Adj u v →
        ∃ p ∈ retainedPinBag a u, ∃ q ∈ retainedPinBag a v, K.Adj p q := by
  intro C U hJ r R H K S
  let L (u v : Fin G.n) : Prop :=
    ∃ p ∈ retainedPinBag a u, ∃ q ∈ retainedPinBag a v, K.Adj p q
  have reverse {u v : Fin G.n} (h : L u v) : L v u := by
    rcases h with ⟨p, hp, q, hq, hpq⟩
    exact ⟨q, hq, p, hp, hpq.symm⟩
  have liftH {u v : Fin G.n} (h : H.Adj u v) : L u v := by
    refine ⟨some u, Or.inl rfl, some v, Or.inl rfl, ?_⟩
    apply retainedPin_fromRel_forward
    · intro e
      exact h.ne (Option.some.inj e)
    · exact Or.inl ⟨u, v, rfl, rfl, h⟩
  have contact {u v : Fin G.n} (hu : u ∈ R) (hv : v ∈ R)
      (h : G.graph.Adj u v) (he : u ∈ E ∨ v ∈ E) : L u v := by
    apply liftH
    apply retainedPin_fromRel_forward h.ne
    exact Or.inl ⟨hu, hv, h, he⟩
  have rim (i : Fin 4) (hne : r i ≠ r (i + 1)) : L (r i) (r (i + 1)) := by
    apply liftH
    apply retainedPin_fromRel_forward hne
    exact Or.inr ⟨i, rfl, rfl⟩
  have hac : a ≠ c := by
    intro h
    subst c
    simp at hd
  have hcb : c ≠ b := by
    intro h
    subst b
    simp at hd
  have hbx : b ≠ x := by
    intro h
    subst x
    simp at hd
  have hxa : x ≠ a := by
    intro h
    subst x
    simp at hd
  have ac : L a c := rim 0 hac
  have cb : L c b := rim 1 hcb
  have bx : L b x := rim 2 hbx
  have xa : L x a := rim 3 hxa
  have ab : L a b := by
    refine ⟨none, Or.inr ⟨rfl, rfl⟩, some b, Or.inl rfl, ?_⟩
    apply retainedPin_fromRel_forward
    · simp
    · exact Or.inr ⟨rfl, b, by simp, rfl⟩
  have triangle {u v : Fin G.n} (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) :
      L u v := by
    have hu' : u = a ∨ u = b ∨ u = c := by simpa [C] using hu
    have hv' : v = a ∨ v = b ∨ v = c := by simpa [C] using hv
    rcases hu' with hu' | hu' | hu' <;>
      rcases hv' with hv' | hv' | hv' <;> subst u <;> subst v
    all_goals
      first
      | exact (hne rfl).elim
      | exact ab
      | exact reverse ab
      | exact ac
      | exact reverse ac
      | exact cb
      | exact reverse cb
  have liftJ {u v : Fin G.n} (h : J.Adj u v) : L u v := by
    rcases (hJ u v).1 h with ⟨hu, hv, hh⟩
    rcases hh with ⟨he, hg⟩ | ⟨hu', hv', hne⟩
    · exact contact (Finset.mem_insert.mpr (Or.inr hu))
        (Finset.mem_insert.mpr (Or.inr hv)) hg he
    · exact triangle hu' hv' hne
  have liftPin {v : Fin G.n} (hv : v ∈ S) : L x v := by
    have hv' : v = a ∨ v = b ∨ v ∈ E.filter (fun w => G.graph.Adj w x) := by
      simpa only [S, Finset.mem_insert] using hv
    rcases hv' with h | h | h
    · rw [h]
      exact xa
    · rw [h]
      exact reverse bx
    · have he := Finset.mem_filter.mp h
      exact contact (by simp [R])
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl he.1))))
        he.2.symm (Or.inr he.1)
  intro u v h
  change L u v
  rcases (retainedPin_fromRel_adj _ u v).1 h with ⟨_, hh⟩
  rcases hh with hh | hh
  · rcases hh with hj | ⟨hx, hs⟩
    · exact liftJ hj
    · rw [hx]
      exact liftPin hs
  · rcases hh with hj | ⟨hx, hs⟩
    · exact reverse (liftJ hj)
    · rw [hx]
      exact reverse (liftPin hs)
theorem retainedPinBag_nonempty {V : Type*} (a v : V) :
    (retainedPinBag a v).Nonempty :=
  ⟨some v, Or.inl rfl⟩

theorem retainedPinBag_disjoint {V : Type*} (a : V) {u v : V} (hne : u ≠ v) :
    Disjoint (retainedPinBag a u) (retainedPinBag a v) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  change p = some u ∨ (u = a ∧ p = none) at hp
  change p = some v ∨ (v = a ∧ p = none) at hq
  rcases hp with hp | ⟨hu, hp⟩
  · rcases hq with hq | ⟨_, hq⟩
    · exact hne (Option.some.inj (hp.symm.trans hq))
    · have e : some u = (none : Option V) := hp.symm.trans hq
      simp at e
  · rcases hq with hq | ⟨hv, _⟩
    · have e : some v = (none : Option V) := hq.symm.trans hp
      simp at e
    · exact hne (hu.trans hv.symm)

theorem retainedPinBag_connected {V : Type*} {K : SimpleGraph (Option V)}
    {a : V} (ha : K.Adj none (some a)) (v : V) :
    (SimpleGraph.induce (retainedPinBag a v) K).Connected := by
  let root : {p // p ∈ retainedPinBag a v} := ⟨some v, Or.inl rfl⟩
  have reach (p : {p // p ∈ retainedPinBag a v}) :
      (SimpleGraph.induce (retainedPinBag a v) K).Reachable root p := by
    have hp : p.val = some v ∨ (v = a ∧ p.val = none) := p.property
    rcases hp with hp | ⟨hv, hp⟩
    · have e : root = p := Subtype.ext hp.symm
      rw [← e] <;> exact ⟨SimpleGraph.Walk.nil⟩
    · have e : (SimpleGraph.induce (retainedPinBag a v) K).Adj root p := by
        change K.Adj (some v) p.val
        rw [hp, hv]
        exact ha.symm
      exact ⟨SimpleGraph.Walk.cons e SimpleGraph.Walk.nil⟩
  have hpre : (SimpleGraph.induce (retainedPinBag a v) K).Preconnected :=
    fun p q => (reach p).symm.trans (reach q)
  have hn : Nonempty {p // p ∈ retainedPinBag a v} := ⟨root⟩
  constructor <;> assumption
theorem retainedPin_minor {V : Type} {J : SimpleGraph V}
    {K : SimpleGraph (Option V)} {a : V} (ha : K.Adj none (some a))
    (hedge : ∀ u v, J.Adj u v →
      ∃ p ∈ retainedPinBag a u, ∃ q ∈ retainedPinBag a v, K.Adj p q) :
    C21.IsMinor J K := by
  have hwithin (v : V) (p q : Option V)
      (hp : p ∈ retainedPinBag a v) (hq : q ∈ retainedPinBag a v) :=
    PaperFour.ConnectedBags.induce_reachable_within
      (G := K) (S := retainedPinBag a v) (a := ⟨p, hp⟩) (b := ⟨q, hq⟩)
      ((retainedPinBag_connected ha v).preconnected _ _)
  first
  | refine ⟨⟨retainedPinBag a, ?_, ?_, ?_, ?_⟩⟩
  | refine ⟨retainedPinBag a, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact retainedPinBag_nonempty a
    | intro u v p hu hv
      by_contra hne
      exact Set.disjoint_left.mp (retainedPinBag_disjoint a hne) hu hv
    | intro v p q hp hq
      exact hwithin v p q hp hq
    | intro v p hp q hq
      exact hwithin v p q hp hq
    | intro u v h
      obtain ⟨p, hp, q, hq, hpq⟩ := hedge u v h
      exact ⟨p, q, hp, hq, hpq⟩
theorem four_wheel_contracts_to_triangle_core_with_retained_pin : ∀ (G : Graph) (E : Finset (Fin G.n)) (a b c x : Fin G.n) (J : SimpleGraph (Fin G.n)), [a,b,c,x].Nodup → Disjoint E ({a,b,c,x} : Finset (Fin G.n)) → let C : Finset (Fin G.n) := {a,b,c}; let U := E ∪ C; (∀ u v : Fin G.n, J.Adj u v ↔ u ∈ U ∧ v ∈ U ∧ (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun u v : Fin 6 => u.val < 3 ∧ 3 ≤ v.val); let planar := fun (Z : Type) (H : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) H ∧ ¬ C21.IsMinor K33 H; let r : Fin 4 → Fin G.n := fun i => ([a,c,b,x] : List (Fin G.n)).get i; let R := insert x U; let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n => (u ∈ R ∧ v ∈ R ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨ ∃ i : Fin 4, u = r i ∧ v = r (i + 1)); let K := SimpleGraph.fromRel (fun u v : Option (Fin G.n) => (∃ y z : Fin G.n, u = some y ∧ v = some z ∧ H.Adj y z) ∨ (u = none ∧ ∃ y ∈ ({a,b,c,x} : Finset (Fin G.n)), v = some y)); planar (Option (Fin G.n)) K → let S := insert a (insert b (E.filter (fun v => G.graph.Adj v x))); planar (Fin G.n) (SimpleGraph.fromRel (fun u v : Fin G.n => J.Adj u v ∨ (u = x ∧ v ∈ S))) := by
  intro G E a b c x J hd _ C U hJ K33 planar r R H K hp S
  let F : SimpleGraph (Fin G.n) :=
    SimpleGraph.fromRel (fun u v : Fin G.n => J.Adj u v ∨ (u = x ∧ v ∈ S))
  have ha : K.Adj none (some a) := by
    apply retainedPin_fromRel_forward
    · simp
    · exact Or.inr ⟨rfl, a, by simp, rfl⟩
  have hFK : C21.IsMinor F K :=
    retainedPin_minor ha (retainedPin_edge_witnesses G E a b c x J hd hJ)
  have lift {W : Type} {L : SimpleGraph W} (h : C21.IsMinor L F) : C21.IsMinor L K := by
    first
    | exact C21.IsMinor.trans h hFK
    | exact C21.isMinor_trans h hFK
    | exact C21.minor_trans h hFK
    | exact?
  change (¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) K) ∧ ¬ C21.IsMinor K33 K at hp
  change (¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) F) ∧ ¬ C21.IsMinor K33 F
  exact ⟨fun h => hp.1 (lift h), fun h => hp.2 (lift h)⟩

end PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin

#print axioms PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin.four_wheel_contracts_to_triangle_core_with_retained_pin
