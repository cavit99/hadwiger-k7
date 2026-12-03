import BipartiteContractibility.Minor
import Mathlib.Data.Finite.Card

/-! Lemma 1.2 and the equivalence with property (*). -/

namespace BipartiteContractibility

open SimpleGraph

universe u v
variable {T : Type u} {V : Type v}

/-- Retain a walk in the induced graph on a set containing its support. -/
private theorem restrictWalk {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ S) :
    ∃ q : (G.induce S).Walk ⟨x, hp x p.start_mem_support⟩ ⟨y, hp y p.end_mem_support⟩,
      ∀ z ∈ q.support, z.val ∈ p.support := by
  induction p with
  | nil =>
    refine ⟨Walk.nil, ?_⟩
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz ⊢
    exact congrArg Subtype.val hz
  | @cons a b c hab p ih =>
    obtain ⟨q, hq⟩ := ih (fun z hz => hp z (by simp [hz]))
    refine ⟨Walk.cons (show (G.induce S).Adj ⟨a, _⟩ ⟨b, _⟩ from hab) q, ?_⟩
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz ⊢
    exact hz.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (hq z h))

/-- Contract each monochromatic component on the vertices of the scheme and
the prescribed roots. The quotient has at most the original order. -/
theorem Scheme.normalise [Finite V] {H : SimpleGraph T} {G : SimpleGraph V}
    {r : T ↪ V} (s : Scheme H G r) :
    ∃ (W : Type v) (_ : Finite W) (Q : SimpleGraph W) (q : T ↪ W),
      Nonempty (RootPreservingMinor G Q r q) ∧ Nonempty (EndpointColouring H Q q) ∧
        Nat.card W ≤ Nat.card V := by
  classical
  let S : Set V := {x | x ∈ Set.range r ∨
    ∃ (i j : T) (h : H.Adj i j), x ∈ (s.path h).support}
  obtain ⟨f, hfroot, hfpath⟩ := s.exists_colourOn
  let inc : T → S := fun i => ⟨r i, Or.inl ⟨i, rfl⟩⟩
  let M : SimpleGraph S := {
    Adj := fun x y => G.Adj x.val y.val ∧ f x = f y
    symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
    loopless := fun _ h => G.loopless _ h.1 }
  have mono {x y : S} (p : M.Walk x y) : f x = f y := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  let W := M.ConnectedComponent
  let π : S → W := M.connectedComponentMk
  have hπ : Function.Surjective π := fun x => x.ind (fun y => ⟨y, rfl⟩)
  letI : Finite W := Finite.of_surjective π hπ
  let C : W → T := fun x => x.lift f (fun _ _ p _ => mono p)
  have hc (x : S) : C (π x) = f x := rfl
  let q : T ↪ W := ⟨fun i => π (inc i), fun {i j} h => by
    have eq := congrArg C h
    change C (π (inc i)) = C (π (inc j)) at eq
    simpa only [hc, inc, hfroot] using eq⟩
  let Q : SimpleGraph W := {
    Adj := fun i j => C i ≠ C j ∧ ∃ x y : S, π x = i ∧ π y = j ∧ G.Adj x.val y.val
    symm := fun _ _ ⟨hne, x, y, hx, hy, hxy⟩ => ⟨hne.symm, y, x, hy, hx, hxy.symm⟩
    loopless := fun _ h => h.1 rfl }
  refine ⟨W, inferInstance, Q, q, ?_, ?_, ?_⟩
  · let bag : W → Set V := fun i => {x | ∃ h : x ∈ S, π ⟨x, h⟩ = i}
    refine ⟨{
      bag := bag
      nonempty := fun i => by obtain ⟨x, hx⟩ := hπ i; exact ⟨x.val, x.property, hx⟩
      connected := ?_
      disjoint := ?_
      adjacent := ?_
      root_mem := fun i => ⟨(inc i).property, rfl⟩ }⟩
    · intro i x y
      rintro ⟨hx, hix⟩ ⟨hy, hiy⟩
      have hxy : M.Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
        ConnectedComponent.exact (hix.trans hiy.symm)
      obtain ⟨p⟩ := hxy
      let m : M →g G := ⟨Subtype.val, fun h => h.1⟩
      refine ⟨p.map m, ?_⟩
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      refine ⟨z'.property, ?_⟩
      have hreach := (p.takeUntil z' hz').reachable
      exact (ConnectedComponent.sound hreach).symm.trans hix
    · intro i j hij
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨hx, hi⟩ ⟨_, hj⟩
      exact hij (hi.symm.trans hj)
    · rintro i j ⟨_, x, y, hx, hy, hxy⟩
      exact ⟨x, ⟨x.property, hx⟩, y, ⟨y.property, hy⟩, hxy⟩
  · refine ⟨{
      colour := C
      proper := fun {_ _} h => h.1
      root_colour := fun i => (hc _).trans (hfroot i)
      joins := ?_ }⟩
    intro i j h
    have supports (z : V) (hz : z ∈ (s.path h).support) : z ∈ S :=
      Or.inr ⟨i, j, h, hz⟩
    obtain ⟨p, hp⟩ := restrictWalk (s.path h) supports
    obtain ⟨q', hq'⟩ := walk_map_or_collapse π p (C := Set.univ)
      (fun _ _ => Set.mem_univ _) (Q := Q) (fun {x y} _ _ hxy => by
        by_cases hf : f x = f y
        · exact Or.inl (ConnectedComponent.connectedComponentMk_eq_of_adj ⟨hxy, hf⟩)
        · exact Or.inr ⟨by simpa only [hc] using hf, x, y, rfl, rfl, hxy⟩)
    refine ⟨q', ?_⟩
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hq' z hz
    exact (hc a ▸ hfpath i j h a (hp a ha))
  · exact (Nat.card_le_card_of_surjective π hπ).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem contractible_iff_propertyStar (H : SimpleGraph T) :
    Contractible.{u,v} H ↔ PropertyStar.{u,v} H := by
  constructor
  · intro h _ _ _ _ c
    exact h c.scheme
  · intro h _ _ _ _ s
    obtain ⟨W, inst, Q, q, ⟨m⟩, ⟨c⟩, _⟩ := s.normalise
    exact (h c).map m.lift

end BipartiteContractibility
