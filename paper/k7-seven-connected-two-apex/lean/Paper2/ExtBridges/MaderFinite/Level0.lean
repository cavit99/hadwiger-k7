module

public import Paper2.ExtBridges.MaderFinite.Representatives

public section

namespace Paper2.ExtBridges.MaderFinite

set_option maxRecDepth 8192

def level0Rows0 : List ExtensionRow := [
  (0, [(0, 0x0)])]

set_option maxHeartbeats 0 in
private theorem checked0 : checkRows 0 (representatives 1) level0Rows0 = true := by
  decide

def level0 : List ExtensionRow :=
  level0Rows0

theorem level0_checked : checkRows 0 (representatives 1) level0 = true := by
  simp only [level0, checked0]

theorem level0_parents : level0.map Prod.fst = (representatives 0).toList := by
  rfl

end Paper2.ExtBridges.MaderFinite
