module

public import Paper2.ExtBridges.MaderFinite.LocalChecks

public section

namespace Paper2.ExtBridges.MaderFinite

set_option maxRecDepth 8192

def local7Rows0 : List LocalRow := [
  (0x0, some 0x543210f, []),
  (0xc2000020000000, none, []),
  (0xc3004020000000, none, []),
  (0x183008000000000, none, []),
  (0x1c180a000000000, none, []),
  (0x1c3000000000000, none, []),
  (0x1c3008000000000, none, []),
  (0x1c3008000080000, none, []),
  (0x1c3808000000000, none, []),
  (0x1c380a008000000, none, []),
  (0x2c3004000000000, none, []),
  (0x2c320c000080000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked0 : checkLocalRows 7 local7Rows0 = true := by
  decide

def local7Rows1 : List LocalRow := [
  (0x302000000000000, none, []),
  (0x302400000000000, none, []),
  (0x343802000000000, none, []),
  (0x380c09000000000, none, []),
  (0x381a0b000000000, none, []),
  (0x382000000000000, none, []),
  (0x382401020000000, none, []),
  (0x382a0a008000000, none, []),
  (0x383004000000000, none, []),
  (0x383004000000200, none, []),
  (0x383209000080000, none, []),
  (0x383803000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked1 : checkLocalRows 7 local7Rows1 = true := by
  decide

def local7Rows2 : List LocalRow := [
  (0x38380a000000000, none, []),
  (0x38380a000040200, none, []),
  (0x481204020000000, none, []),
  (0x4c3808000000000, none, []),
  (0x501408000000000, none, []),
  (0x501408000040200, none, []),
  (0x581a0a008000000, none, []),
  (0x581c09008000000, none, []),
  (0x583000000000000, none, []),
  (0x583200000000000, none, []),
  (0x583200020000200, none, []),
  (0x602800000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked2 : checkLocalRows 7 local7Rows2 = true := by
  decide

def local7Rows3 : List LocalRow := [
  (0x602800010080000, none, []),
  (0x640c08000000000, none, []),
  (0x641404000000000, none, []),
  (0x643000000080000, none, []),
  (0x682a00020000000, none, []),
  (0x683204020000000, none, []),
  (0x6832080000c0000, none, []),
  (0x700c08000000000, none, []),
  (0x701802000000000, none, []),
  (0x702600020000200, none, []),
  (0x702a08010080000, none, []),
  (0x703000000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked3 : checkLocalRows 7 local7Rows3 = true := by
  decide

def local7Rows4 : List LocalRow := [
  (0x703400000000000, none, []),
  (0x703400000040200, none, []),
  (0x703400000080000, none, []),
  (0x703401000080000, none, []),
  (0x703401008080000, none, []),
  (0x703408000000000, none, []),
  (0x703408000080000, none, []),
  (0x7034080000c0200, none, []),
  (0x703800000000000, none, []),
  (0x703800000000200, none, []),
  (0x703801010080000, none, []),
  (0x703802000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked4 : checkLocalRows 7 local7Rows4 = true := by
  decide

def local7Rows5 : List LocalRow := [
  (0x703802000000200, none, []),
  (0x703802010000000, none, []),
  (0x703802010040200, none, []),
  (0x703802010080000, none, []),
  (0x800000000000000, some 0x5f43210, []),
  (0x800008000000000, some 0x5343210, []),
  (0x800008000080000, none, [0x365143210, 0x635143210, 0x465431210, 0x645431210, 0x465431210, 0x645431210, 0x465431210, 0x645431210]),
  (0x88020c020000000, none, []),
  (0x8c0808000000000, none, []),
  (0x8c180c000000000, none, []),
  (0x8c300c020000000, none, []),
  (0x94180a000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked5 : checkLocalRows 7 local7Rows5 = true := by
  decide

def local7Rows6 : List LocalRow := [
  (0x943002020000000, none, []),
  (0x983001000000000, none, []),
  (0x983003020000000, none, []),
  (0xa00803000000000, none, []),
  (0xb01407000000000, none, []),
  (0xb01803000000000, none, []),
  (0xb02000000000000, none, []),
  (0xb02400000000000, none, []),
  (0xb02403020000000, none, []),
  (0xb02408000080000, none, []),
  (0xb03003000080000, none, []),
  (0xb03006000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked6 : checkLocalRows 7 local7Rows6 = true := by
  decide

def local7Rows7 : List LocalRow := [
  (0xb03006000000200, none, []),
  (0xc00000000000000, none, []),
  (0xc01000000000000, none, []),
  (0xc01000000080000, none, []),
  (0xc01004000000200, none, []),
  (0xc01004020000000, none, []),
  (0xc01004020000200, none, []),
  (0xc01008000000000, none, []),
  (0xc01008000080000, none, []),
  (0xc010080000c0200, none, []),
  (0xc02000000000000, none, []),
  (0xc02000020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked7 : checkLocalRows 7 local7Rows7 = true := by
  decide

def local7Rows8 : List LocalRow := [
  (0xc02000020000200, none, []),
  (0xc02000030080000, none, []),
  (0xc41802020000000, none, []),
  (0xc4180a000000000, none, []),
  (0xc43008000080000, none, []),
  (0xc81004000000000, none, []),
  (0xc81204020000000, none, []),
  (0xc8120c020000000, none, []),
  (0xc82000020000000, none, []),
  (0xc83008020040000, none, []),
  (0xd01408000000000, none, []),
  (0xd01408000040200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked8 : checkLocalRows 7 local7Rows8 = true := by
  decide

def local7Rows9 : List LocalRow := [
  (0xd01409008080000, none, []),
  (0xd01802008000000, none, []),
  (0xd0180a010000000, none, []),
  (0xd0180a010040200, none, []),
  (0xd02408008000000, none, []),
  (0xd03008000000000, none, []),
  (0xd03008000080000, none, []),
  (0xd03008000080200, none, []),
  (0xd030080100c0000, none, []),
  (0xe00000000000000, none, []),
  (0xe00802008000000, none, []),
  (0xe00c08000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked9 : checkLocalRows 7 local7Rows9 = true := by
  decide

def local7Rows10 : List LocalRow := [
  (0xe00c08000040200, none, []),
  (0xe00c08000080000, none, []),
  (0xe02000000000000, none, []),
  (0xe02000020000000, none, []),
  (0xe02000020000200, none, []),
  (0xe02400020000000, none, []),
  (0xe02404028000000, none, []),
  (0xe02800000000000, none, []),
  (0xe02800000000200, none, []),
  (0xe02800010040200, none, []),
  (0xe02800010080000, none, []),
  (0xe02800020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked10 : checkLocalRows 7 local7Rows10 = true := by
  decide

def local7Rows11 : List LocalRow := [
  (0xe02800020000200, none, []),
  (0xe02801010080000, none, []),
  (0xe02801030080000, none, []),
  (0xe02802000000000, none, []),
  (0xe02802020000000, none, []),
  (0xe02802020000200, none, []),
  (0xe02802030080000, none, []),
  (0xe03000000000000, none, []),
  (0xe03000000080000, none, []),
  (0xe030000000c0200, none, []),
  (0xe03004020000000, none, []),
  (0xe03004020000200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked11 : checkLocalRows 7 local7Rows11 = true := by
  decide

def local7Rows12 : List LocalRow := [
  (0xe03004020080000, none, []),
  (0xe03004020080200, none, []),
  (0xe03008000000000, none, []),
  (0xe03008000080000, none, []),
  (0xe030080000c0000, none, []),
  (0xe030080000c0200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked12 : checkLocalRows 7 local7Rows12 = true := by
  decide

def local7 : List LocalRow :=
  local7Rows0 ++ local7Rows1 ++ local7Rows2 ++ local7Rows3 ++ local7Rows4 ++ local7Rows5 ++ local7Rows6 ++ local7Rows7 ++ local7Rows8 ++ local7Rows9 ++ local7Rows10 ++ local7Rows11 ++ local7Rows12

theorem local7_checked : checkLocalRows 7 local7 = true := by
  simp only [local7, checkLocalRows_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, Bool.and_self]

theorem local7_codes : local7.map Prod.fst = (representatives 7).toList := by
  rfl

end Paper2.ExtBridges.MaderFinite
