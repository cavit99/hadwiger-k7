module

public import Paper2.HandoffRouting

public section

namespace Paper2.Handoff

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- The two crossing connections of a twist, with early and late ends on
each rail. The rail passages and any other reserved vertices can be put
in the protected set. -/
structure CrossedPaths (G : SimpleGraph V) (reserved : Set V)
    (earlyX lateX earlyY lateY : V) where
  forward : G.Walk earlyX lateY
  backward : G.Walk lateX earlyY
  forward_isPath : forward.IsPath
  backward_isPath : backward.IsPath
  disjoint : Disjoint {v | v ∈ forward.support} {v | v ∈ backward.support}
  forward_clean : ∀ v ∈ forward.support, v ∈ reserved → v = earlyX ∨ v = lateY
  backward_clean : ∀ v ∈ backward.support, v ∈ reserved → v = lateX ∨ v = earlyY

private theorem map_support_mem {A : Set V} {a b : ↥A} (p : (G.induce A).Walk a b)
    {z : V} (hz : z ∈ (p.map (Embedding.induce A).toHom).support) : z ∈ A := by
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, _, hy⟩ := hz
  change y.val = z at hy
  exact hy ▸ y.2

/-- Two walks routed in disjoint regions give clean paths with the same
ends. Repeated vertices inside either route can be trimmed independently. -/
noncomputable def CrossedPaths.ofRegions {D M P : Set V} (hDM : Disjoint D M)
    {x₀ y₁ : ↥D} {x₁ y₀ : ↥M}
    (p : (G.induce D).Walk x₀ y₁) (q : (G.induce M).Walk x₁ y₀)
    (hD : ∀ v ∈ D, v ∈ P → v = x₀.1 ∨ v = y₁.1)
    (hM : ∀ v ∈ M, v ∈ P → v = x₁.1 ∨ v = y₀.1) :
    CrossedPaths G P x₀.1 x₁.1 y₀.1 y₁.1 := by
  classical
  let first := p.map (Embedding.induce D).toHom
  let second := q.map (Embedding.induce M).toHom
  have first_mem (z : V) (hz : z ∈ first.bypass.support) : z ∈ D :=
    map_support_mem p (first.support_bypass_subset_support hz)
  have second_mem (z : V) (hz : z ∈ second.bypass.support) : z ∈ M :=
    map_support_mem q (second.support_bypass_subset_support hz)
  exact {
    forward := first.bypass
    backward := second.bypass
    forward_isPath := first.bypass_isPath
    backward_isPath := second.bypass_isPath
    disjoint := Set.disjoint_left.mpr fun z hz hw =>
      Set.disjoint_left.mp hDM (first_mem z hz) (second_mem z hw)
    forward_clean := fun z hz => hD z (first_mem z hz)
    backward_clean := fun z hz => hM z (second_mem z hz) }

/-- In three spaced occurrences on three rails the first bridge goes
from (X) to (Z), the middle bridge goes from (X) to (Y), and the
last goes from (Z) to (Y). The (Z)-interval is used only for
the detour. -/
noncomputable def threeRailCross {D M P : Set V} (hDM : Disjoint D M)
    {x₀ z₀ z₁ y₁ : ↥D} {x₁ y₀ : ↥M}
    (firstBridge : (G.induce D).Walk x₀ z₀)
    (thirdRail : (G.induce D).Walk z₀ z₁)
    (lastBridge : (G.induce D).Walk z₁ y₁)
    (middleBridge : (G.induce M).Walk x₁ y₀)
    (hD : ∀ v ∈ D, v ∈ P → v = x₀.1 ∨ v = y₁.1)
    (hM : ∀ v ∈ M, v ∈ P → v = x₁.1 ∨ v = y₀.1) :
    CrossedPaths G P x₀.1 x₁.1 y₀.1 y₁.1 :=
  CrossedPaths.ofRegions hDM ((firstBridge.append thirdRail).append lastBridge)
    middleBridge hD hM

/-- In four consecutive claw levels, the first cross path travels through
the third leaf from level 1 to level 4. The second travels through the
spine from level 2 to level 3. The reserved set keeps the other rail
and bridge pieces available to the later handoff or swap. -/
noncomputable def clawCross {D M P : Set V} (hDM : Disjoint D M)
    {x₀ o₀ z₀ z₁ o₁ y₁ : ↥D} {x₁ p₀ p₁ y₀ : ↥M}
    (firstSpoke : (G.induce D).Walk x₀ o₀)
    (toThirdLeaf : (G.induce D).Walk o₀ z₀)
    (thirdLeaf : (G.induce D).Walk z₀ z₁)
    (fromThirdLeaf : (G.induce D).Walk z₁ o₁)
    (lastSpoke : (G.induce D).Walk o₁ y₁)
    (middleFirst : (G.induce M).Walk x₁ p₀)
    (spine : (G.induce M).Walk p₀ p₁)
    (middleLast : (G.induce M).Walk p₁ y₀)
    (hD : ∀ v ∈ D, v ∈ P → v = x₀.1 ∨ v = y₁.1)
    (hM : ∀ v ∈ M, v ∈ P → v = x₁.1 ∨ v = y₀.1) :
    CrossedPaths G P x₀.1 x₁.1 y₀.1 y₁.1 :=
  CrossedPaths.ofRegions hDM
    (((firstSpoke.append toThirdLeaf).append thirdLeaf).append
      (fromThirdLeaf.append lastSpoke))
    ((middleFirst.append spine).append middleLast) hD hM

end Paper2.Handoff
