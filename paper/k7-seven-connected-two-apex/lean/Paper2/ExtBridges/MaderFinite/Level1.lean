module

public import Paper2.ExtBridges.MaderFinite.Representatives

public section

namespace Paper2.ExtBridges.MaderFinite

set_option maxRecDepth 8192

def level1Rows0 : List ExtensionRow := [
  (0, [(0, 0x10), (1, 0x10)])]

set_option maxHeartbeats 0 in
private theorem checked0 : checkRows 1 (representatives 2) level1Rows0 = true := by
  decide

def level1 : List ExtensionRow :=
  level1Rows0

theorem level1_checked : checkRows 1 (representatives 2) level1 = true := by
  simp only [level1, checked0]

theorem level1_parents : level1.map Prod.fst = (representatives 1).toList := by
  rfl

end Paper2.ExtBridges.MaderFinite
