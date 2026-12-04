module

public import Paper2.ExtBridges.MaderFinite.LocalChecks

public section

namespace Paper2.ExtBridges.MaderFinite

set_option maxRecDepth 8192

def local8Rows0 : List LocalRow := [
  (0x0, some 0x543210ff, []),
  (0x18c01004020000000, none, [0x2655432f10, 0x3645432f10, 0x4635432f10, 0x5625432f10, 0x6525432f10, 0x5625432f10, 0x5625432f10, 0x5625432f10, 0x6525432f10, 0x265543f210, 0x2655432f10, 0x625543f210, 0x6255432f10, 0x2655432f10, 0x2655432f10, 0x6255432f10, 0x62454f3210, 0x3645432f10, 0x6345432f10, 0x3645432f10, 0x3645432f10, 0x6345432f10, 0x643543f210, 0x6435432f10, 0x4635432f10, 0x4635432f10, 0x6435432f10, 0x6525432f10, 0x5625432f10, 0x5625432f10, 0x6525432f10, 0x5625432f10, 0x5625432f10, 0x6525432f10, 0x5625432f10, 0x5625432f10, 0x5625432f10, 0x6525432f10]),
  (0x30800008000000000, some 0x4543f210, []),
  (0x30c01008000000000, some 0x5543f210, []),
  (0x30c01008000040200, some 0x55430210, []),
  (0x38183008000000000, none, []),
  (0x38501408000000000, none, []),
  (0x38642c08020000000, none, []),
  (0x38683204020000000, none, []),
  (0x38703000000000000, none, []),
  (0x38800008000000000, none, []),
  (0x38c01000000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked0 : checkLocalRows 8 local8Rows0 = true := by
  decide

def local8Rows1 : List LocalRow := [
  (0x38c01008000000000, none, []),
  (0x38c01008000080000, none, []),
  (0x38c8120c020000000, none, []),
  (0x38d03008000000000, none, []),
  (0x38e02000020000000, none, []),
  (0x38e03004020000000, none, []),
  (0x38e03004020000200, none, []),
  (0x38e03008000000000, none, []),
  (0x58902008000000000, none, []),
  (0x58c02000020000000, none, []),
  (0x58d03008000000000, none, []),
  (0x60c02000000000000, some 0x454f3210, [])]

set_option maxHeartbeats 0 in
private theorem checked1 : checkLocalRows 8 local8Rows1 = true := by
  decide

def local8Rows2 : List LocalRow := [
  (0x60c02000010080000, some 0x45413210, []),
  (0x68543402020000000, none, []),
  (0x68682c01020000000, none, []),
  (0x68702400000000000, none, []),
  (0x68c83004000000000, none, []),
  (0x68e00404000000000, none, []),
  (0x70183001000000000, none, []),
  (0x70342c09000000000, none, []),
  (0x70383205000000000, none, []),
  (0x70602800000000000, none, []),
  (0x70882001020000000, none, []),
  (0x70a00803000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked2 : checkLocalRows 8 local8Rows2 = true := by
  decide

def local8Rows3 : List LocalRow := [
  (0x70c00000000000000, none, []),
  (0x70c01004000000200, none, []),
  (0x70c02000000000000, none, []),
  (0x70c02000020000000, none, []),
  (0x70c02000020000200, none, []),
  (0x70c40000000000000, none, []),
  (0x70c41004000000200, none, []),
  (0x70c42000020000200, none, []),
  (0x70e00604000000000, none, []),
  (0x70e02000000000000, none, []),
  (0x70e02802000000000, none, []),
  (0x98703800000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked3 : checkLocalRows 8 local8Rows3 = true := by
  decide

def local8Rows4 : List LocalRow := [
  (0x98b03004000000000, none, []),
  (0x98e02800020000000, none, []),
  (0xa8c81808000000000, none, []),
  (0xa8c83000020000000, none, []),
  (0xa8e02800010000000, none, []),
  (0xb0c01000000000000, none, []),
  (0xb0c83000020000000, none, []),
  (0xc0800000000000000, some 0x4543210f, []),
  (0xc0900000000000000, some 0x5543210f, []),
  (0xc0900000000000200, some 0x5543210f, []),
  (0xc8183000000000000, none, []),
  (0xc8501400000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked4 : checkLocalRows 8 local8Rows4 = true := by
  decide

def local8Rows5 : List LocalRow := [
  (0xc8881004000000000, none, []),
  (0xc8900408000000000, none, []),
  (0xc8c01000000080000, none, []),
  (0xc8d01400000000000, none, []),
  (0xc8d01408000000000, none, []),
  (0xc8d02800010000000, none, []),
  (0xc8e03000000080000, none, []),
  (0xd0543800000000000, none, []),
  (0xd0e00800000000000, none, []),
  (0xe0302400000000000, none, []),
  (0xe0680e00000000000, none, []),
  (0xe0682c00000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked5 : checkLocalRows 8 local8Rows5 = true := by
  decide

def local8Rows6 : List LocalRow := [
  (0xe0682c00008040200, none, []),
  (0xe0683200000000000, none, []),
  (0xe0700600000000000, none, []),
  (0xe0800000000000000, none, []),
  (0xe0900408000000000, none, []),
  (0xe0980608000000000, none, []),
  (0xe0a80a03000000000, none, []),
  (0xe0a82802000000000, none, []),
  (0xe0a82802008040200, none, []),
  (0xe0c01000000000000, none, []),
  (0xe0c01000000080000, none, []),
  (0xe0c82400020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked6 : checkLocalRows 8 local8Rows6 = true := by
  decide

def local8Rows7 : List LocalRow := [
  (0xe0e00600000000000, none, []),
  (0xe0e00600000080000, none, []),
  (0xe0e00c00000000000, none, []),
  (0xe0e00c00000000200, none, []),
  (0xe0e02800000000000, none, []),
  (0xe0e02800000000200, none, []),
  (0xe0e02800010080000, none, []),
  (0xe0e02800010080200, none, []),
  (0x108481004020000000, some 0x54432010, []),
  (0x11084000c020000000, some 0x32543210, []),
  (0x118302000000000000, none, []),
  (0x11834240c020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked7 : checkLocalRows 8 local8Rows7 = true := by
  decide

def local8Rows8 : List LocalRow := [
  (0x1184c180c020000000, none, []),
  (0x118900008000000000, none, []),
  (0x120481008000000000, some 0x5543f210, []),
  (0x120481008000040200, some 0x55430210, []),
  (0x128700408000000000, none, []),
  (0x130583008008000000, none, []),
  (0x130d02008018000000, none, []),
  (0x130e02000000000000, none, []),
  (0x140502000000000000, some 0x254f3210, []),
  (0x140502000010080000, some 0x25413210, []),
  (0x148c82000020000000, none, []),
  (0x150542808000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked8 : checkLocalRows 8 local8Rows8 = true := by
  decide

def local8Rows9 : List LocalRow := [
  (0x150543004000000000, none, []),
  (0x150642804000000000, none, []),
  (0x1604c2000000000000, none, []),
  (0x160680a03000000000, none, []),
  (0x160682802000000000, none, []),
  (0x160700401000000000, none, []),
  (0x160700603000000000, none, []),
  (0x160702402000000000, none, []),
  (0x160c00000000000000, none, []),
  (0x160c80000000000000, none, []),
  (0x160c80008000080000, none, []),
  (0x160c80208000080000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked9 : checkLocalRows 8 local8Rows9 = true := by
  decide

def local8Rows10 : List LocalRow := [
  (0x180a00000000000000, some 0x54f33210, []),
  (0x180a00004020000000, some 0x54233210, []),
  (0x180a00004020000200, none, [0x620f543210, 0x36540f3210, 0x5605432f10, 0x4625432010, 0x6505432f10, 0x5605432f10, 0x5605432f10, 0x5605432f10, 0x6505432f10, 0x365403f210, 0x4653432010, 0x5650432f10, 0x6550432f10, 0x5650432f10, 0x5650432f10, 0x5650432f10, 0x6550432f10, 0x63540f3210, 0x635403f210, 0x3654230210, 0x365403f210, 0x365403f210, 0x365403f210, 0x635403f210, 0x635430f210, 0x5605432f10, 0x5605432f10, 0x5605432f10, 0x5605432f10, 0x5605432f10, 0x5650432f10, 0x5650432f10, 0x5650432f10, 0x5650432f10, 0x5650432f10, 0x5650432f10, 0x5650432f10, 0x6550432f10, 0x6550432f10, 0x5650432f10, 0x5650432f10, 0x6550432f10, 0x6550432f10]),
  (0x188382000000000000, none, []),
  (0x188702800010000000, none, []),
  (0x188980008000000000, none, []),
  (0x188d01004010000000, none, []),
  (0x188d02000030000000, none, []),
  (0x188e00804010000000, none, []),
  (0x190302000000000000, none, []),
  (0x190341004000000000, none, []),
  (0x19034180c000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked10 : checkLocalRows 8 local8Rows10 = true := by
  decide

def local8Rows11 : List LocalRow := [
  (0x19034180c000000200, none, []),
  (0x190342000020000000, none, []),
  (0x190343004020000000, none, []),
  (0x190343004020000200, none, []),
  (0x190501000000000000, none, []),
  (0x190a40004020000000, none, []),
  (0x190a4080c020000000, none, []),
  (0x190a4080c020000200, none, []),
  (0x190c00000020000000, none, []),
  (0x190c41004020000000, none, []),
  (0x1a098100a008000000, none, []),
  (0x1a0a80008000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked11 : checkLocalRows 8 local8Rows11 = true := by
  decide

def local8Rows12 : List LocalRow := [
  (0x1a0a80008000040200, none, []),
  (0x1a0a80208000000000, none, []),
  (0x1a0c81008000000000, none, []),
  (0x1a0c81008000040200, none, []),
  (0x1a0c81008008080000, none, []),
  (0x1a0c82000030000000, none, []),
  (0x1a0c82000038000000, none, []),
  (0x1a0c82000038040200, none, []),
  (0x1c00c2000020000000, none, []),
  (0x1c0240802000000000, none, []),
  (0x1c0242000000080000, none, []),
  (0x1c02c2800000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked12 : checkLocalRows 8 local8Rows12 = true := by
  decide

def local8Rows13 : List LocalRow := [
  (0x1c0302000000000000, none, []),
  (0x1c0600200000080000, none, []),
  (0x1c0600800000000000, none, []),
  (0x1c08c0808000000000, none, []),
  (0x1c0980008000040200, none, []),
  (0x1c0980008000080000, none, []),
  (0x1c0980208000080000, none, []),
  (0x1c0a42000000080000, none, []),
  (0x1c0a82004020000000, none, []),
  (0x1c0a82004020000200, none, []),
  (0x1c0c00000000000000, none, []),
  (0x1c0c80200020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked13 : checkLocalRows 8 local8Rows13 = true := by
  decide

def local8Rows14 : List LocalRow := [
  (0x1c0d00000000000000, none, []),
  (0x1c0d00000000000200, none, []),
  (0x1c0d00000010040200, none, []),
  (0x1c0d00000010080000, none, []),
  (0x1c0d00000020000000, none, []),
  (0x1c0d00000020000200, none, []),
  (0x1c0d00200010080000, none, []),
  (0x1c0d00400020000000, none, []),
  (0x1c0d00400020000200, none, []),
  (0x1c0d00402020000000, none, []),
  (0x1c0d00402028040200, none, []),
  (0x1c0d02000000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked14 : checkLocalRows 8 local8Rows14 = true := by
  decide

def local8Rows15 : List LocalRow := [
  (0x1c0d02000010040000, none, []),
  (0x1c0d02000020000000, none, []),
  (0x1c0d02000020000200, none, []),
  (0x1c0d02000030080000, none, []),
  (0x1c0d02000030080200, none, []),
  (0x1c0e00000000000000, none, []),
  (0x1c0e00000000080000, none, []),
  (0x1c0e000000000c0200, none, []),
  (0x1c0e00200000080000, none, []),
  (0x1c0e00404020000000, none, []),
  (0x1c0e00404020000200, none, []),
  (0x1c0e00800000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked15 : checkLocalRows 8 local8Rows15 = true := by
  decide

def local8Rows16 : List LocalRow := [
  (0x1c0e00800000080000, none, []),
  (0x1c0e00800000080200, none, []),
  (0x1c0e00804000000000, none, []),
  (0x1c0e00804000000200, none, []),
  (0x1c0e00804010080000, none, []),
  (0x1c0e00804010080200, none, []),
  (0x1c0e00804020000000, none, []),
  (0x1c0e00804020000200, none, []),
  (0x200000000000000000, some 0x5f43210f, []),
  (0x200002000000000000, some 0x5343210f, []),
  (0x200002000020000000, some 0x53432f10, []),
  (0x200002000020000200, some 0x53432010, [])]

set_option maxHeartbeats 0 in
private theorem checked16 : checkLocalRows 8 local8Rows16 = true := by
  decide

def local8Rows17 : List LocalRow := [
  (0x210043004020000000, some 0x45432010, []),
  (0x2180c380c020000000, none, []),
  (0x218303004000000000, none, []),
  (0x220083008000000000, some 0x35431210, []),
  (0x228283405020000000, none, []),
  (0x228483808000000000, none, []),
  (0x228501408000000000, none, []),
  (0x228600c08000000000, none, []),
  (0x228602400020000000, none, []),
  (0x228c00408020000000, none, []),
  (0x230202000000000000, none, []),
  (0x230283205020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked17 : checkLocalRows 8 local8Rows17 = true := by
  decide

def local8Rows18 : List LocalRow := [
  (0x230603000000000000, none, []),
  (0x23090300a008000000, none, []),
  (0x230c00608020000000, none, []),
  (0x230c0180a008000000, none, []),
  (0x230c03008000000000, none, []),
  (0x230c03008008080000, none, []),
  (0x240102401000000000, some 0x45432010, []),
  (0x248183405020000000, none, []),
  (0x248282c05020000000, none, []),
  (0x250282a05020000000, none, []),
  (0x250602800000000000, none, []),
  (0x250c00808000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked18 : checkLocalRows 8 local8Rows18 = true := by
  decide

def local8Rows19 : List LocalRow := [
  (0x260302401000000000, none, []),
  (0x260302603000000000, none, []),
  (0x26088060c000000000, none, []),
  (0x260a00606000000000, none, []),
  (0x260c00400000000000, none, []),
  (0x260c00602020000000, none, []),
  (0x260c00604010000000, none, []),
  (0x260c00608000000000, none, []),
  (0x260c00c08000000000, none, []),
  (0x260c00c08000000200, none, []),
  (0x260c02000000000000, none, []),
  (0x280200c00000000000, some 0x4543f210, [])]

set_option maxHeartbeats 0 in
private theorem checked19 : checkLocalRows 8 local8Rows19 = true := by
  decide

def local8Rows20 : List LocalRow := [
  (0x288183000000000000, none, []),
  (0x290441800000000000, none, []),
  (0x290443800020000000, none, []),
  (0x2a0280e08000000000, none, []),
  (0x2a0301202000000000, none, []),
  (0x2a084180a000000200, none, []),
  (0x2a088180a008000000, none, []),
  (0x2a0a01803000000200, none, []),
  (0x2a0c01000000000000, none, []),
  (0x2c0180e08000000000, none, []),
  (0x2c0480e00020000000, none, []),
  (0x2c0500600020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked20 : checkLocalRows 8 local8Rows20 = true := by
  decide

def local8Rows21 : List LocalRow := [
  (0x2c0501c00000000000, none, []),
  (0x2c0501c00000000200, none, []),
  (0x2c0600c00000000000, none, []),
  (0x2c0600e00000000000, none, []),
  (0x2c0600e00000080000, none, []),
  (0x2c0800000000000000, none, []),
  (0x2c0900000000000000, none, []),
  (0x2c0900000000000200, none, []),
  (0x2c0900202010040000, none, []),
  (0x2c0900401010040000, none, []),
  (0x2c0900c08000000000, none, []),
  (0x2c0900c08000000200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked21 : checkLocalRows 8 local8Rows21 = true := by
  decide

def local8Rows22 : List LocalRow := [
  (0x2c0902000020000000, none, []),
  (0x2c0902000020000200, none, []),
  (0x2c0c00600020000000, none, []),
  (0x2c0c00c00020000000, none, []),
  (0x2c0c00c00020000200, none, []),
  (0x2c0c01800000000000, none, []),
  (0x2c0c01800000080000, none, []),
  (0x2c0c01800000080200, none, []),
  (0x300000000000000000, some 0xf543210f, []),
  (0x300200803000000000, some 0x54f43210, []),
  (0x300400000000000000, some 0xf54f3210, []),
  (0x300400000020000000, some 0x254f3210, [])]

set_option maxHeartbeats 0 in
private theorem checked22 : checkLocalRows 8 local8Rows22 = true := by
  decide

def local8Rows23 : List LocalRow := [
  (0x300400000020000200, some 0x25403210, []),
  (0x300401000000080000, some 0x51f43210, []),
  (0x300401004000000200, some 0x5433210, []),
  (0x300401008000000000, some 0x53443210, []),
  (0x300401008000080000, none, [0x36154f3210, 0x361543f210, 0x63154f3210, 0x631543f210, 0x361543f210, 0x361543f210, 0x361543f210, 0x631543f210, 0x6351f43210, 0x465143f210, 0x645143f210, 0x465143f210, 0x465143f210, 0x465143f210, 0x645143f210, 0x64541f3210, 0x645413f210, 0x465413f210, 0x465413f210, 0x465413f210, 0x645413f210, 0x655431f210, 0x565431f210, 0x565431f210, 0x565431f210, 0x655431f210, 0x565431f210, 0x655431f210, 0x565431f210, 0x655431f210, 0x565431f210, 0x565431f210, 0x565431f210, 0x565431f210, 0x565431f210, 0x655431f210, 0x565431f210, 0x655431f210]),
  (0x3004010080000c0200, none, [0x3651043210, 0x3615403210, 0x3615403210, 0x3615430210, 0x3615430210, 0x6315403210, 0x6315430210, 0x3615430210, 0x3615430210, 0x6315430210, 0x6315430210, 0x6351043210, 0x4651430210, 0x4651430210, 0x6451430210, 0x4651430210, 0x4651430210, 0x6451430210, 0x6451430210, 0x4654103210, 0x6454103210, 0x6454130210, 0x4654130210, 0x4654130210, 0x6454130210, 0x6454130210, 0x6554310210, 0x5654310210, 0x5654310210, 0x6554310210, 0x6554310210, 0x5654310210, 0x6554310210, 0x5654310210, 0x6554310210, 0x5654310210, 0x5654310210, 0x5654310210, 0x5654310210, 0x6554310210, 0x6554310210, 0x6554310210, 0x6554310210]),
  (0x300402000000000000, some 0xf54f3210, []),
  (0x300402000020000000, some 0x254f3210, []),
  (0x300402000020000200, some 0x25403210, []),
  (0x300800000000000000, some 0x5ff43210, []),
  (0x300800008000000000, some 0x53f43210, []),
  (0x300800008000080000, some 0x53143210, [])]

set_option maxHeartbeats 0 in
private theorem checked23 : checkLocalRows 8 local8Rows23 = true := by
  decide

def local8Rows24 : List LocalRow := [
  (0x30080000c000000200, some 0x54043210, []),
  (0x30080000c020000000, some 0x53243210, []),
  (0x30080000c020000200, none, [0x3652043210, 0x3652043210, 0x3652043210, 0x4625432010, 0x4625432010, 0x6425432010, 0x4625432010, 0x4625432010, 0x6425432010, 0x6425432010, 0x6352043210, 0x4652432010, 0x4652432010, 0x6452432010, 0x4652432010, 0x4652432010, 0x6452432010, 0x6452432010, 0x4654232010, 0x4654232010, 0x6454232010, 0x4654232010, 0x4654232010, 0x6454232010, 0x6454232010, 0x4654232010, 0x4654232010, 0x4654232010, 0x4654232010, 0x4654232010, 0x4654232010, 0x4654232010, 0x6454232010, 0x4654232010, 0x4654232010, 0x6454232010, 0x6454232010, 0x4654232010, 0x4654232010, 0x4654232010, 0x6454232010, 0x4654232010, 0x4654232010, 0x6454232010, 0x6454232010]),
  (0x30818120e000000000, none, []),
  (0x30830040c000000000, none, []),
  (0x308301407000000000, none, []),
  (0x308302400000000000, none, []),
  (0x308401000000080000, none, []),
  (0x308481004000000000, none, []),
  (0x308481004020000000, none, []),
  (0x308483004020000000, none, []),
  (0x308800008000080000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked24 : checkLocalRows 8 local8Rows24 = true := by
  decide

def local8Rows25 : List LocalRow := [
  (0x31044180c000000000, none, []),
  (0x31044180c000000200, none, []),
  (0x31044180c020000000, none, []),
  (0x31044180c020000200, none, []),
  (0x310502808018000000, none, []),
  (0x310600808000000000, none, []),
  (0x310602800000000000, none, []),
  (0x310602801000000000, none, []),
  (0x310602801020000200, none, []),
  (0x31084000c020000000, none, []),
  (0x310c02000020000000, none, []),
  (0x320401000000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked25 : checkLocalRows 8 local8Rows25 = true := by
  decide

def local8Rows26 : List LocalRow := [
  (0x32044180a000000200, none, []),
  (0x320481008000000000, none, []),
  (0x32048180a008000000, none, []),
  (0x320483001020000200, none, []),
  (0x320483008000000000, none, []),
  (0x320483008000040200, none, []),
  (0x320483008008080000, none, []),
  (0x32050140a008000000, none, []),
  (0x320502408018000000, none, []),
  (0x320600401020000000, none, []),
  (0x320600401020000200, none, []),
  (0x320601405000000200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked26 : checkLocalRows 8 local8Rows26 = true := by
  decide

def local8Rows27 : List LocalRow := [
  (0x320800008000000000, none, []),
  (0x32088100e008000000, none, []),
  (0x32088200c018000000, none, []),
  (0x32090200a018000000, none, []),
  (0x320a01007000000200, none, []),
  (0x320c02008010000000, none, []),
  (0x320c02008018080000, none, []),
  (0x340482200020000000, none, []),
  (0x340501405000000200, none, []),
  (0x340502000000000000, none, []),
  (0x340502000000000200, none, []),
  (0x340502000010080000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked27 : checkLocalRows 8 local8Rows27 = true := by
  decide

def local8Rows28 : List LocalRow := [
  (0x340502402020000000, none, []),
  (0x340502402028040200, none, []),
  (0x340600802000000000, none, []),
  (0x340600c05000000200, none, []),
  (0x340602000000000000, none, []),
  (0x340602804000000000, none, []),
  (0x340602804000000200, none, []),
  (0x340602804010080000, none, []),
  (0x340602804010080200, none, []),
  (0x34088020c000000000, none, []),
  (0x34090040d000000200, none, []),
  (0x340902002000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked28 : checkLocalRows 8 local8Rows28 = true := by
  decide

def local8Rows29 : List LocalRow := [
  (0x340c02000000000000, none, []),
  (0x340c02000020000000, none, []),
  (0x340c02000020000200, none, []),
  (0x340c02000020080000, none, []),
  (0x340c02000020080200, none, []),
  (0x340c02004030000000, none, []),
  (0x340c02004030000200, none, []),
  (0x380000000000000000, none, []),
  (0x3800c1004000000000, none, []),
  (0x3800c2000020000000, none, []),
  (0x380200802000000000, none, []),
  (0x380300401020000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked29 : checkLocalRows 8 local8Rows29 = true := by
  decide

def local8Rows30 : List LocalRow := [
  (0x380300401020000200, none, []),
  (0x380301405000000200, none, []),
  (0x380301803000000200, none, []),
  (0x380302000010080000, none, []),
  (0x380302000020000000, none, []),
  (0x380302000020000200, none, []),
  (0x380800000000000000, none, []),
  (0x380800008000000000, none, []),
  (0x380800008000080000, none, []),
  (0x380840008000080000, none, []),
  (0x38088100c000040200, none, []),
  (0x38090100a000000000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked30 : checkLocalRows 8 local8Rows30 = true := by
  decide

def local8Rows31 : List LocalRow := [
  (0x38090100a008080000, none, []),
  (0x380a00000000000000, none, []),
  (0x380a00000000080000, none, []),
  (0x380a00004010040200, none, []),
  (0x380a00004010080000, none, []),
  (0x380a00004020000000, none, []),
  (0x380a00004020000200, none, []),
  (0x380a00008000080000, none, []),
  (0x380a000080000c0200, none, []),
  (0x380a00204010000000, none, []),
  (0x380a00204010080000, none, []),
  (0x380a00208000080000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked31 : checkLocalRows 8 local8Rows31 = true := by
  decide

def local8Rows32 : List LocalRow := [
  (0x380a00404020000000, none, []),
  (0x380a00404020000200, none, []),
  (0x380a0040c020000000, none, []),
  (0x380a0040c020000200, none, []),
  (0x380a00800000000000, none, []),
  (0x380a00800000000200, none, []),
  (0x380a00803000000000, none, []),
  (0x380a00803010040000, none, []),
  (0x380a00803020000200, none, []),
  (0x380a00808000000000, none, []),
  (0x380a00808000080000, none, []),
  (0x380a00808000080200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked32 : checkLocalRows 8 local8Rows32 = true := by
  decide

def local8Rows33 : List LocalRow := [
  (0x380a0080c020000000, none, []),
  (0x380a0080c020000200, none, []),
  (0x380a01006000040200, none, []),
  (0x380c00000000000000, none, []),
  (0x380c00000020000000, none, []),
  (0x380c00000020000200, none, []),
  (0x380c00000030040200, none, []),
  (0x380c00000030080000, none, []),
  (0x380c00200030000000, none, []),
  (0x380c00200030080000, none, []),
  (0x380c00804018000000, none, []),
  (0x380c01004000000200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked33 : checkLocalRows 8 local8Rows33 = true := by
  decide

def local8Rows34 : List LocalRow := [
  (0x380c01004010040200, none, []),
  (0x380c01008000000000, none, []),
  (0x380c01008000080000, none, []),
  (0x380c010080000c0200, none, []),
  (0x380c01008020000000, none, []),
  (0x380c01008020080000, none, []),
  (0x380c01008020080200, none, []),
  (0x380c02000000000000, none, []),
  (0x380c02000020000000, none, []),
  (0x380c02000020000200, none, []),
  (0x380c02000030000000, none, []),
  (0x380c02000030040000, none, [])]

set_option maxHeartbeats 0 in
private theorem checked34 : checkLocalRows 8 local8Rows34 = true := by
  decide

def local8Rows35 : List LocalRow := [
  (0x380c02000030040200, none, []),
  (0x380c02000030080000, none, []),
  (0x380c02000038080000, none, []),
  (0x380c020000380c0200, none, [])]

set_option maxHeartbeats 0 in
private theorem checked35 : checkLocalRows 8 local8Rows35 = true := by
  decide

def local8 : List LocalRow :=
  local8Rows0 ++ local8Rows1 ++ local8Rows2 ++ local8Rows3 ++ local8Rows4 ++ local8Rows5 ++ local8Rows6 ++ local8Rows7 ++ local8Rows8 ++ local8Rows9 ++ local8Rows10 ++ local8Rows11 ++ local8Rows12 ++ local8Rows13 ++ local8Rows14 ++ local8Rows15 ++ local8Rows16 ++ local8Rows17 ++ local8Rows18 ++ local8Rows19 ++ local8Rows20 ++ local8Rows21 ++ local8Rows22 ++ local8Rows23 ++ local8Rows24 ++ local8Rows25 ++ local8Rows26 ++ local8Rows27 ++ local8Rows28 ++ local8Rows29 ++ local8Rows30 ++ local8Rows31 ++ local8Rows32 ++ local8Rows33 ++ local8Rows34 ++ local8Rows35

theorem local8_checked : checkLocalRows 8 local8 = true := by
  simp only [local8, checkLocalRows_append, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, Bool.and_self]

theorem local8_codes : local8.map Prod.fst = (representatives 8).toList := by
  rfl

end Paper2.ExtBridges.MaderFinite
