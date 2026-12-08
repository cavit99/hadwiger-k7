import Paper2.ExtBridges.FourColorGraphBridge
import Paper2.Integration.MainTheorems

namespace Paper2.Integration

open SimpleGraph

theorem corollary_1_3 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      ¬ HasK7Minor G → MinorMinimalNonSixColourable G → n < N₇ :=
  corollary_1_3_of_kntw18 kntwlarge_1_8_unconditional fourColor_of_isPlanar

end Paper2.Integration
