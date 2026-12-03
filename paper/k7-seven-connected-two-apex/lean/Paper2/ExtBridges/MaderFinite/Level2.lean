module

public import Paper2.ExtBridges.MaderFinite.Representatives

public section

namespace Paper2.ExtBridges.MaderFinite

set_option maxRecDepth 8192

def level2Rows0 : List ExtensionRow := [
  (0, [(0, 0x210), (1, 0x201), (1, 0x210), (2, 0x210)]),
  (512, [(1, 0x21), (2, 0x102), (2, 0x120), (3, 0x210)])]

set_option maxHeartbeats 0 in
private theorem checked0 : checkRows 2 (representatives 3) level2Rows0 = true := by
  decide

def level2 : List ExtensionRow :=
  level2Rows0

theorem level2_checked : checkRows 2 (representatives 3) level2 = true := by
  simp only [level2, checked0]

theorem level2_parents : level2.map Prod.fst = (representatives 2).toList := by
  rfl

end Paper2.ExtBridges.MaderFinite
