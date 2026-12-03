module

public import Paper2.ExtBridges.MaderFinite.Representatives

public section

namespace Paper2.ExtBridges.MaderFinite

set_option maxRecDepth 8192

def level4Rows0 : List ExtensionRow := [
  (0, [(0, 0x43210), (5, 0x42103), (5, 0x42130), (8, 0x41032), (5, 0x42310), (8, 0x41302), (8, 0x41320), (15, 0x40321), (5, 0x43210), (8, 0x43102), (8, 0x43120), (15, 0x43021), (8, 0x43210), (15, 0x43201), (15, 0x43210)]),
  (536870912, [(5, 0x24310), (6, 0x24301), (6, 0x24310), (1, 0x43210), (8, 0x32410), (9, 0x32401), (9, 0x32410), (7, 0x42310), (8, 0x34210), (9, 0x34201), (9, 0x34210), (7, 0x43210), (12, 0x43210), (16, 0x43201), (16, 0x43210)]),
  (536871424, [(6, 0x4321), (1, 0x13204), (1, 0x13240), (13, 0x41032), (1, 0x10432), (2, 0x21403), (2, 0x21430), (17, 0x40132), (1, 0x14032), (2, 0x24103), (2, 0x24130), (17, 0x41032), (13, 0x43210), (17, 0x43201), (17, 0x43210)]),
  (805306368, [(8, 0x14320), (1, 0x34102), (9, 0x23140), (2, 0x34120), (9, 0x23410), (2, 0x34210), (11, 0x32410), (3, 0x43210), (15, 0x34210), (7, 0x34102), (16, 0x34120), (18, 0x34120), (16, 0x34210), (18, 0x34210), (20, 0x43210)]),
  (805568512, [(9, 0x4321), (2, 0x13204), (2, 0x12340), (10, 0x23140), (7, 0x13420), (17, 0x31402), (3, 0x21430), (19, 0x31402), (7, 0x14302), (3, 0x24103), (17, 0x34120), (19, 0x34120), (18, 0x24310), (14, 0x34201), (14, 0x32410)]),
  (805569024, [(11, 0x4321), (3, 0x3214), (3, 0x2341), (19, 0x21043), (3, 0x2431), (19, 0x21403), (4, 0x21430), (21, 0x40213), (3, 0x4213), (4, 0x24103), (19, 0x24130), (21, 0x42031), (19, 0x24310), (21, 0x42301), (21, 0x43210)]),
  (805830656, [(12, 0x14320), (13, 0x14320), (16, 0x13240), (17, 0x13240), (16, 0x13420), (17, 0x13420), (20, 0x21430), (14, 0x41320), (16, 0x14320), (17, 0x14320), (20, 0x24130), (14, 0x43120), (20, 0x24310), (14, 0x43210), (22, 0x43210)]),
  (939524096, [(15, 0x4321), (7, 0x24103), (7, 0x24130), (3, 0x34021), (7, 0x24310), (3, 0x34201), (3, 0x34210), (4, 0x43210)])]

set_option maxHeartbeats 0 in
private theorem checked0 : checkRows 4 (representatives 5) level4Rows0 = true := by
  decide

def level4Rows1 : List ExtensionRow := [
  (940048384, [(16, 0x4321), (17, 0x4321), (18, 0x13240), (19, 0x13240), (18, 0x13420), (19, 0x13420), (14, 0x14320), (21, 0x21430)]),
  (940310528, [(20, 0x4321), (14, 0x3214), (14, 0x3241), (21, 0x4321)]),
  (940311040, [(22, 0x4321)])]

set_option maxHeartbeats 0 in
private theorem checked1 : checkRows 4 (representatives 5) level4Rows1 = true := by
  decide

def level4 : List ExtensionRow :=
  level4Rows0 ++ level4Rows1

theorem level4_checked : checkRows 4 (representatives 5) level4 = true := by
  simp only [level4, checkRows_append, checked0, checked1, Bool.and_self]

theorem level4_parents : level4.map Prod.fst = (representatives 4).toList := by
  rfl

end Paper2.ExtBridges.MaderFinite
