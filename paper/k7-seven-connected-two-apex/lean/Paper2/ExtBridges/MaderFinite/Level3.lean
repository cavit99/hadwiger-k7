module

public import Paper2.ExtBridges.MaderFinite.Representatives

public section

namespace Paper2.ExtBridges.MaderFinite

set_option maxRecDepth 8192

def level3Rows0 : List ExtensionRow := [
  (0, [(0, 0x3210), (1, 0x3102), (1, 0x3120), (3, 0x3021), (1, 0x3210), (3, 0x3201), (3, 0x3210), (7, 0x3210)]),
  (524288, [(1, 0x1320), (2, 0x1320), (3, 0x2130), (4, 0x2130), (3, 0x2310), (4, 0x2310), (6, 0x3210), (8, 0x3210)]),
  (786432, [(3, 0x321), (4, 0x1203), (4, 0x1230), (5, 0x2130), (7, 0x2310), (8, 0x2301), (8, 0x2310), (9, 0x3210)]),
  (786944, [(6, 0x321), (8, 0x213), (8, 0x231), (9, 0x1032), (8, 0x321), (9, 0x1302), (9, 0x1320), (10, 0x3210)])]

set_option maxHeartbeats 0 in
private theorem checked0 : checkRows 3 (representatives 4) level3Rows0 = true := by
  decide

def level3 : List ExtensionRow :=
  level3Rows0

theorem level3_checked : checkRows 3 (representatives 4) level3 = true := by
  simp only [level3, checked0]

theorem level3_parents : level3.map Prod.fst = (representatives 3).toList := by
  rfl

end Paper2.ExtBridges.MaderFinite
