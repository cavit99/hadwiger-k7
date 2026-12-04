module

public import Paper2.HighTangle.ReceiverCompactCut
import GraphMinor.GM16.AnnulusPresentation
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor GraphMinor.GM09 GraphMinor.Surface

/-- The original truncation boundary keeps its cyclic order in the
plane coordinates of the compact shore. -/
theorem receiver_transport_toe_circle {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {Ω : CyclicPerm V} {A D : Set X} {B : Set Y} {ν : V → X} {φ : Circle ≃ₜ A}
    (order : AgreesWithOArcHomeo ν Ω A φ) {e : X → Y} {g : Y → X}
    (cont : Continuous e) (invCont : ContinuousOn g (e '' D)) (inv : LeftInvOn g e D)
    (sub : A ⊆ D) (boundary : B = e '' A) :
    ∃ φ' : Circle ≃ₜ B, AgreesWithOArcHomeo (e ∘ ν) Ω B φ' := by
  obtain ⟨φ', agrees⟩ := GM16.transport_circle_parametrization cont.continuousOn invCont inv sub boundary φ
  refine ⟨φ', fun x hx => boundary.symm ▸ mem_image_of_mem e (order.1 x hx), ?_⟩
  intro x y z cw
  obtain ⟨i, j, k, hij, hjk, hki, hx, hy, hz⟩ := order.2 x y z cw
  exact ⟨i, j, k, hij, hjk, hki, (agrees (Circle.exp i)).trans (congrArg e hx),
    (agrees (Circle.exp j)).trans (congrArg e hy), (agrees (Circle.exp k)).trans (congrArg e hz)⟩

/-- Alternating toe pairs on the old truncation rim alternate on the
registered cap as well. -/
theorem receiver_registered_toe_crosses {V X : Type} [TopologicalSpace X]
    {Ω : CyclicPerm V} {B : Set X} {ν : V → X} {φ : Circle ≃ₜ B}
    (order : AgreesWithOArcHomeo ν Ω B φ) (injective : InjOn ν Ω.bar)
    {n : ℕ} (t : Fin (n + 3) ↪ V)
    (bar : ∀ i, t i ∈ Ω.bar)
    (ordered : ∀ i j k, i < j → j < k → Ω.IsClockwise3 (t i) (t j) (t k)) :
    ∀ i j k, 0 < i → i < j → j < k →
      PairsCrossOn B (ν (t 0)) (ν (t j)) (ν (t i)) (ν (t k)) := by
  classical
  let μ (v : V) : Set X := if v ∈ Ω.bar then {ν v} else ∅
  have mem (v : V) (p : X) : p ∈ μ v ↔ v ∈ Ω.bar ∧ p = ν v := by
    by_cases h : v ∈ Ω.bar <;> simp [μ, h]
  have singletonPts : ∀ {v p q}, p ∈ μ v → q ∈ μ v → p = q := fun {_ _ _} x y =>
    ((mem _ _).1 x).2.trans ((mem _ _).1 y).2.symm
  have inj : ∀ {u v p}, p ∈ μ u → p ∈ μ v → u = v := fun {_ _ _} x y =>
    injective ((mem _ _).1 x).1 ((mem _ _).1 y).1
      (((mem _ _).1 x).2.symm.trans ((mem _ _).1 y).2)
  have agree : SetAgreesWithOArcHomeo μ Ω B φ := by
    refine ⟨?_, ?_⟩
    · intro v hv p hp
      exact ((mem _ _).1 hp).2.symm ▸ order.1 v hv
    · intro x y z cw
      obtain ⟨i, j, k, hij, hjk, hki, hx, hy, hz⟩ := order.2 x y z cw
      obtain ⟨_, _, _, bx, by', bz, _, _, _⟩ := Ω.isClockwise3_iff.1 cw
      exact ⟨i, j, k, hij, hjk, hki, (mem _ _).2 ⟨bx, hx⟩,
        (mem _ _).2 ⟨by', hy⟩, (mem _ _).2 ⟨bz, hz⟩⟩
  intro i j k hi hij hjk
  have inInterval {x y z : V} (h : Ω.IsClockwise3 x y z) : y ∈ Ω.interval x z := by
    obtain ⟨hne, _, hne', _, hy, _, _, _, _⟩ := Ω.isClockwise3_iff.1 h
    exact ⟨⟨hy, fun eq => eq.elim hne.symm hne'⟩, h⟩
  have crosses := Ω.crosses_iff_interval.2 (Or.inl
    ⟨inInterval (ordered 0 i j hi hij),
      inInterval (Ω.isClockwise3_rotate (ordered 0 j k (hi.trans hij) hjk))⟩)
  exact pairsCrossOn_of_crosses_set singletonPts inj agree crosses
    ((mem _ _).2 ⟨bar 0, rfl⟩) ((mem _ _).2 ⟨bar j, rfl⟩)
    ((mem _ _).2 ⟨bar i, rfl⟩) ((mem _ _).2 ⟨bar k, rfl⟩)

end Paper2.HighTangle
