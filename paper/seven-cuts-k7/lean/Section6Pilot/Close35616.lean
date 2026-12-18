import Section6Pilot.Attach35616
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch18
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble35616
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask35616 Attach35616 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 965 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩
  | 983 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩
  | 986 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩
  | 992 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,5⟩
  | 1064 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,0⟩
  | 1065 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,0⟩ 1
  | 1066 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,0⟩ 3
  | 1082 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,1⟩
  | 1097 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,1⟩
  | 1100 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,0⟩
  | 1103 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,1⟩
  | 1115 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,6⟩
  | 1118 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,1⟩
  | 1127 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩
  | 1133 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,1⟩
  | 1134 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 0
  | 1135 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 3
  | 1139 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,1⟩
  | 1151 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,6⟩
  | 1163 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩
  | 1166 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩
  | 1172 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,0⟩
  | 1181 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,6⟩
  | 1187 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,6⟩
  | 1208 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩
  | 1214 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩
  | 1244 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩
  | 1253 => endFull t A B {0,1,2} {3,5,6} 4 3
  | 1260 => ordFull t A {0,1,2} {3,5,6} 4 5
  | 1261 => ordFull t A {0,1,2} {3,5,6} 4 6
  | 1271 => ordFull t A {3,5,6} {0,1,2} 4 0
  | 1272 => ordFull t A {3,5,6} {0,1,2} 4 1
  | 1273 => endFull t A B {3,5,6} {0,1,2} 4 2
  | 1289 => endFull t A B {0,1,2} {4,5,6} 3 4
  | 1296 => ordFull t A {0,1,2} {4,5,6} 3 5
  | 1297 => ordFull t A {0,1,2} {4,5,6} 3 6
  | 1298 => endFull t B A {0,1,2} {4,5,6} 3 4
  | 1305 => ordFull t B {0,1,2} {4,5,6} 3 5
  | 1306 => ordFull t B {0,1,2} {4,5,6} 3 6
  | 1316 => ordFull t B {4,5,6} {0,1,2} 3 0
  | 1317 => ordFull t B {4,5,6} {0,1,2} 3 1
  | 1318 => endFull t B A {4,5,6} {0,1,2} 3 2
  | 1343 => ordFull t A {2,5,6} {0,1,3} 4 0
  | 1344 => ordFull t A {2,5,6} {0,1,3} 4 1
  | 1345 => endFull t A B {2,5,6} {0,1,3} 4 3
  | 1352 => ordFull t B {2,5,6} {0,1,3} 4 0
  | 1353 => ordFull t B {2,5,6} {0,1,3} 4 1
  | 1354 => endFull t B A {2,5,6} {0,1,3} 4 3
  | 1361 => endFull t A B {0,1,3} {4,5,6} 2 4
  | 1368 => ordFull t A {0,1,3} {4,5,6} 2 5
  | 1369 => ordFull t A {0,1,3} {4,5,6} 2 6
  | 1370 => endFull t B A {0,1,3} {4,5,6} 2 4
  | 1377 => ordFull t B {0,1,3} {4,5,6} 2 5
  | 1378 => ordFull t B {0,1,3} {4,5,6} 2 6
  | 1397 => endFull t A B {0,1,4} {2,5,6} 3 2
  | 1404 => ordFull t A {0,1,4} {2,5,6} 3 5
  | 1405 => ordFull t A {0,1,4} {2,5,6} 3 6
  | 1415 => ordFull t A {2,5,6} {0,1,4} 3 0
  | 1416 => ordFull t A {2,5,6} {0,1,4} 3 1
  | 1417 => endFull t A B {2,5,6} {0,1,4} 3 4
  | 1541 => ordFull t A {0,3,5} {1,2,6} 4 1
  | 1542 => endFull t A B {0,3,5} {1,2,6} 4 2
  | 1549 => ordFull t A {0,3,5} {1,2,6} 4 6
  | 1550 => ordFull t B {0,3,5} {1,2,6} 4 1
  | 1551 => endFull t B A {0,3,5} {1,2,6} 4 2
  | 1558 => ordFull t B {0,3,5} {1,2,6} 4 6
  | 1559 => ordFull t A {1,2,6} {0,3,5} 4 0
  | 1560 => endFull t A B {1,2,6} {0,3,5} 4 3
  | 1567 => ordFull t A {1,2,6} {0,3,5} 4 5
  | 1568 => ordFull t B {1,2,6} {0,3,5} 4 0
  | 1569 => endFull t B A {1,2,6} {0,3,5} 4 3
  | 1576 => ordFull t B {1,2,6} {0,3,5} 4 5
  | 1586 => ordFull t B {0,4,5} {1,2,6} 3 1
  | 1587 => endFull t B A {0,4,5} {1,2,6} 3 2
  | 1594 => ordFull t B {0,4,5} {1,2,6} 3 6
  | 1640 => ordFull t B {1,4,6} {0,3,5} 2 0
  | 1641 => endFull t B A {1,4,6} {0,3,5} 2 3
  | 1648 => ordFull t B {1,4,6} {0,3,5} 2 5
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach35616.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach35616.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach35616.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach35616.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupTriple (ws := ws) hi w hw X P Z ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupTriple (ws := ws) hi w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (w : Word) (P : Partition) (hi : i < ps.length)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ P ∈ (if rev then family G t B else family G t A) :=
  RawIndex.literalWord rev i w P hi hw eq

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (ps.length + k + 1) :=
  (Membership.right k hk).mpr hm

private theorem aux965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 965 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 965 (by decide)]
  rfl

private theorem aux983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 983 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 983 (by decide)]
  rfl

private theorem aux986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 986 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 986 (by decide)]
  rfl

private theorem aux992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 992 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,5⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 992 (by decide)]
  rfl

private theorem aux1064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1064 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,0⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1064 (by decide)]
  rfl

private theorem aux1065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1065 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,0⟩ 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1065 (by decide)]
  rfl

private theorem aux1066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1066 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,0⟩ 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1066 (by decide)]
  rfl

private theorem aux1082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1082 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,1⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1082 (by decide)]
  rfl

private theorem aux1097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1097 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,1⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1097 (by decide)]
  rfl

private theorem aux1100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1100 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,0⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1100 (by decide)]
  rfl

private theorem aux1103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1103 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,1⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1103 (by decide)]
  rfl

private theorem aux1115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1115 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,6⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1115 (by decide)]
  rfl

private theorem aux1118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1118 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,1⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1118 (by decide)]
  rfl

private theorem aux1127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1127 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1127 (by decide)]
  rfl

private theorem aux1133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1133 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,1⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1133 (by decide)]
  rfl

private theorem aux1134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1134 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1134 (by decide)]
  rfl

private theorem aux1135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1135 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1135 (by decide)]
  rfl

private theorem aux1139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1139 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,1⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1139 (by decide)]
  rfl

private theorem aux1151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1151 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,6⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1151 (by decide)]
  rfl

private theorem aux1163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1163 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1163 (by decide)]
  rfl

private theorem aux1166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1166 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1166 (by decide)]
  rfl

private theorem aux1172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1172 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,0⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1172 (by decide)]
  rfl

private theorem aux1181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1181 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,6⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1181 (by decide)]
  rfl

private theorem aux1187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1187 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,6⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1187 (by decide)]
  rfl

private theorem aux1208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1208 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1208 (by decide)]
  rfl

private theorem aux1214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1214 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1214 (by decide)]
  rfl

private theorem aux1244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1244 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩ := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1244 (by decide)]
  rfl

private theorem aux1253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1253 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1253 (by decide)]
  rfl

private theorem aux1260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1260 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1260 (by decide)]
  rfl

private theorem aux1261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1261 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1261 (by decide)]
  rfl

private theorem aux1271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1271 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1271 (by decide)]
  rfl

private theorem aux1272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1272 ↔ ordFull t A {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1272 (by decide)]
  rfl

private theorem aux1273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1273 ↔ endFull t A B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1273 (by decide)]
  rfl

private theorem aux1289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1289 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1289 (by decide)]
  rfl

private theorem aux1296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1296 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1296 (by decide)]
  rfl

private theorem aux1297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1297 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1297 (by decide)]
  rfl

private theorem aux1298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1298 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1298 (by decide)]
  rfl

private theorem aux1305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1305 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1305 (by decide)]
  rfl

private theorem aux1306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1306 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1306 (by decide)]
  rfl

private theorem aux1316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1316 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1316 (by decide)]
  rfl

private theorem aux1317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1317 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1317 (by decide)]
  rfl

private theorem aux1318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1318 ↔ endFull t B A {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1318 (by decide)]
  rfl

private theorem aux1343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1343 ↔ ordFull t A {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1343 (by decide)]
  rfl

private theorem aux1344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1344 ↔ ordFull t A {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1344 (by decide)]
  rfl

private theorem aux1345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1345 ↔ endFull t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1345 (by decide)]
  rfl

private theorem aux1352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1352 ↔ ordFull t B {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1352 (by decide)]
  rfl

private theorem aux1353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1353 ↔ ordFull t B {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1353 (by decide)]
  rfl

private theorem aux1354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1354 ↔ endFull t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1354 (by decide)]
  rfl

private theorem aux1361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1361 ↔ endFull t A B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1361 (by decide)]
  rfl

private theorem aux1368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1368 ↔ ordFull t A {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1368 (by decide)]
  rfl

private theorem aux1369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1369 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1369 (by decide)]
  rfl

private theorem aux1370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1370 ↔ endFull t B A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1370 (by decide)]
  rfl

private theorem aux1377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1377 ↔ ordFull t B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1377 (by decide)]
  rfl

private theorem aux1378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1378 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1378 (by decide)]
  rfl

private theorem aux1397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1397 ↔ endFull t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1397 (by decide)]
  rfl

private theorem aux1404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1404 ↔ ordFull t A {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1404 (by decide)]
  rfl

private theorem aux1405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1405 ↔ ordFull t A {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1405 (by decide)]
  rfl

private theorem aux1415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1415 ↔ ordFull t A {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1415 (by decide)]
  rfl

private theorem aux1416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1416 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1416 (by decide)]
  rfl

private theorem aux1417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1417 ↔ endFull t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1417 (by decide)]
  rfl

private theorem aux1541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1541 ↔ ordFull t A {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1541 (by decide)]
  rfl

private theorem aux1542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1542 ↔ endFull t A B {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1542 (by decide)]
  rfl

private theorem aux1549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1549 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1549 (by decide)]
  rfl

private theorem aux1550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1550 ↔ ordFull t B {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1550 (by decide)]
  rfl

private theorem aux1551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1551 ↔ endFull t B A {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1551 (by decide)]
  rfl

private theorem aux1558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1558 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1558 (by decide)]
  rfl

private theorem aux1559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1559 ↔ ordFull t A {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1559 (by decide)]
  rfl

private theorem aux1560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1560 ↔ endFull t A B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1560 (by decide)]
  rfl

private theorem aux1567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1567 ↔ ordFull t A {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1567 (by decide)]
  rfl

private theorem aux1568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1568 ↔ ordFull t B {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1568 (by decide)]
  rfl

private theorem aux1569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1569 ↔ endFull t B A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1569 (by decide)]
  rfl

private theorem aux1576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1576 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1576 (by decide)]
  rfl

private theorem aux1586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1586 ↔ ordFull t B {0,4,5} {1,2,6} 3 1 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1586 (by decide)]
  rfl

private theorem aux1587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1587 ↔ endFull t B A {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1587 (by decide)]
  rfl

private theorem aux1594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1594 ↔ ordFull t B {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1594 (by decide)]
  rfl

private theorem aux1640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1640 ↔ ordFull t B {1,4,6} {0,3,5} 2 0 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1640 (by decide)]
  rfl

private theorem aux1641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1641 ↔ endFull t B A {1,4,6} {0,3,5} 2 3 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1641 (by decide)]
  rfl

private theorem aux1648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1648 ↔ ordFull t B {1,4,6} {0,3,5} 2 5 := by
  unfold v Attach35616.val Selector.valuation
  rw [Membership.selector 1648 (by decide)]
  rfl

private theorem c50666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h (by decide) (by decide)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c50667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 2 → ¬ v t A B 8 → ¬ v t A B 1 → ¬ v t A B 965 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux965.mpr h3)

private theorem c50668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 965 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat false 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.paint ⟨3,5,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux965.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c50697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 236 → ¬ v t A B 242 → ¬ v t A B 237 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,5,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 1 [0, 0, 0, 1, 2, 1, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 7 [0, 0, 0, 1, 2, 3, 2] (TradeIndex.face ⟨3,5,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 2 [0, 0, 0, 1, 2, 1, 3] (TradeIndex.face (TradeIndex.rev ⟨3,5,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c50728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 4 → ¬ v t A B 6 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h (by decide) (by decide)
    ((litPat false 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c50759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 238 → ¬ v t A B 240 → ¬ v t A B 241 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨3,6,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c50760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 238 → ¬ v t A B 240 → ¬ v t A B 235 → ¬ v t A B 983 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.face ⟨3,6,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨3,6,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux983.mpr h3)

private theorem c50761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 241 → False := by
  intro p deny
  exact deny ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux983.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c50765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 238 → False := by
  intro p deny
  exact deny ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨3,6,4,5⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux983.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c50775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 238 → ¬ v t A B 241 → ¬ v t A B 239 → ¬ v t A B 986 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 3 [0, 0, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 6 [0, 0, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 4 [0, 0, 0, 1, 2, 2, 2] (TradeIndex.face ⟨4,5,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux986.mpr h3)

private theorem c50776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 986 → ¬ v t A B 240 → False := by
  intro p deny
  exact deny ((litPat true 5 [0, 0, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux986.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c50806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 12 → ¬ v t A B 13 → ¬ v t A B 15 → ¬ v t A B 992 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat false 11 [0, 0, 1, 0, 2, 1, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 12 [0, 0, 1, 0, 2, 1, 3] (TradeIndex.face ⟨4,6,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨4,6,2,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux992.mpr h3)

private theorem c50809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat false 145 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,5⟩ {1} 3) (by decide) rfl (by decide +kernel)).mpr ((aux992.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c51038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 49 → ¬ v t A B 70 → ¬ v t A B 50 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,4,6⟩) h (by decide) (by decide)
    ((litPat false 48 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 69 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 49 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 283 → ¬ v t A B 304 → ¬ v t A B 284 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 48 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 69 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 49 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 51 → ¬ v t A B 167 → ¬ v t A B 54 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide)
    ((litPat false 50 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 166 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 53 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 285 → ¬ v t A B 401 → ¬ v t A B 288 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 50 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 166 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 53 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 52 → ¬ v t A B 169 → ¬ v t A B 78 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,3⟩) h (by decide) (by decide)
    ((litPat false 51 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 168 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 77 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 52 → ¬ v t A B 78 → ¬ v t A B 15 → ¬ v t A B 1064 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 51 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 77 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨3,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1064.mpr h3)

private theorem c51188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat false 141 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.armFace ⟨3,1,2,0⟩ 1) (by decide) rfl (by decide +kernel)).mpr (aux1065.mp p).1)

private theorem c51190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1066 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 0, 1, 2, 3, 3, 3] (TradeIndex.armFace ⟨3,1,2,0⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux1066.mp p).1)

private theorem c51192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1064 → ¬ v t A B 1065 → ¬ v t A B 1066 → ¬ v t A B 249 → False := by
  intro p n0 n1 nb
  rcases (aux1064.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux1066.mpr hp)
  · exact n0 (aux1065.mpr hq)

private theorem c51193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 286 → ¬ v t A B 403 → ¬ v t A B 312 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 51 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 168 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 77 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 59 → ¬ v t A B 69 → ¬ v t A B 60 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,3,6⟩) h (by decide) (by decide)
    ((litPat false 58 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 68 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 59 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 293 → ¬ v t A B 303 → ¬ v t A B 294 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 58 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 68 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 59 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 293 → ¬ v t A B 294 → ¬ v t A B 282 → ¬ v t A B 1082 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 58 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 59 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face ⟨3,6,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 47 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1082.mpr h3)

private theorem c51272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1082 → ¬ v t A B 303 → False := by
  intro p deny
  exact deny ((litPat true 68 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.paint ⟨3,6,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1082.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 62 → ¬ v t A B 203 → ¬ v t A B 73 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,4⟩) h (by decide) (by decide)
    ((litPat false 61 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 202 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 72 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 62 → ¬ v t A B 203 → ¬ v t A B 1 → ¬ v t A B 1097 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 61 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 202 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨2,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1097.mpr h3)

private theorem c51350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1097 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat false 72 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.paint ⟨2,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1097.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 62 → ¬ v t A B 73 → ¬ v t A B 25 → ¬ v t A B 1100 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 61 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 72 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 24 [0, 0, 1, 2, 0, 2, 2] (TradeIndex.face ⟨4,1,2,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1100.mpr h3)

private theorem c51365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1100 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat false 202 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.paint ⟨4,1,2,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1100.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1100 → ¬ v t A B 204 → False := by
  intro p deny
  exact deny ((litPat false 203 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨4,1,2,0⟩ {6} 3) (by decide) rfl (by decide +kernel)).mpr ((aux1100.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c51369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1100 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat false 61 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.paint ⟨4,1,2,0⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux1100.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c51379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 296 → ¬ v t A B 437 → ¬ v t A B 307 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide)
    ((litPat true 61 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 202 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 72 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,2,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 296 → ¬ v t A B 437 → ¬ v t A B 235 → ¬ v t A B 1103 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 61 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 202 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨2,0,4,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,0,4,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1103.mpr h3)

private theorem c51381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1103 → ¬ v t A B 307 → False := by
  intro p deny
  exact deny ((litPat true 72 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.paint ⟨2,0,4,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1103.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 86 → ¬ v t A B 134 → ¬ v t A B 87 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide)
    ((litPat false 85 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 133 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 86 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 320 → ¬ v t A B 368 → ¬ v t A B 321 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat true 85 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 133 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 86 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 320 → ¬ v t A B 368 → ¬ v t A B 319 → ¬ v t A B 1115 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 85 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 133 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨2,1,4,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 84 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1115.mpr h3)

private theorem c51443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1115 → ¬ v t A B 321 → False := by
  intro p deny
  exact deny ((litPat true 86 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.paint ⟨2,1,4,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1115.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1115 → ¬ v t A B 326 → False := by
  intro p deny
  exact deny ((litPat true 91 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨2,1,4,6⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux1115.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c51457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 320 → ¬ v t A B 321 → ¬ v t A B 356 → ¬ v t A B 1118 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 85 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 86 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 121 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1118.mpr h3)

private theorem c51458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1118 → ¬ v t A B 368 → False := by
  intro p deny
  exact deny ((litPat true 133 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.paint ⟨4,6,2,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1118.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1118 → ¬ v t A B 380 → False := by
  intro p deny
  exact deny ((litPat true 145 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux1118.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c51462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1118 → ¬ v t A B 320 → False := by
  intro p deny
  exact deny ((litPat true 85 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.paint ⟨4,6,2,1⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux1118.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c51472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 88 → ¬ v t A B 113 → ¬ v t A B 91 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide)
    ((litPat false 87 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 112 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 90 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 322 → ¬ v t A B 347 → ¬ v t A B 325 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide)
    ((litPat true 87 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 112 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 90 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 322 → ¬ v t A B 347 → ¬ v t A B 319 → ¬ v t A B 1127 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 87 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 112 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 84 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1127.mpr h3)

private theorem c51505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1127 → ¬ v t A B 325 → False := by
  intro p deny
  exact deny ((litPat true 90 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1127.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 89 → ¬ v t A B 115 → ¬ v t A B 142 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,2⟩) h (by decide) (by decide)
    ((litPat false 88 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 114 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 141 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 89 → ¬ v t A B 115 → ¬ v t A B 15 → ¬ v t A B 1133 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat false 88 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 114 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨3,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1133.mpr h3)

private theorem c51536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat false 141 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.paint ⟨3,0,2,1⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1133.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat false 146 [0, 1, 2, 0, 3, 4, 4] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 3) (by decide) rfl (by decide +kernel)).mpr ((aux1133.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c51538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat false 145 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux1133.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c51541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 93 → False := by
  intro p deny
  exact deny ((litPat false 92 [0, 1, 1, 0, 2, 3, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {4} 2) (by decide) rfl (by decide +kernel)).mpr ((aux1133.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c51542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 92 → False := by
  intro p deny
  exact deny ((litPat false 91 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 2) (by decide) rfl (by decide +kernel)).mpr ((aux1133.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c51545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1134 → ¬ v t A B 169 → False := by
  intro p deny
  exact deny ((litPat false 168 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.armFace ⟨3,0,2,1⟩ 0) (by decide) rfl (by decide +kernel)).mpr (aux1134.mp p).1)

private theorem c51547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1135 → ¬ v t A B 41 → False := by
  intro p deny
  exact deny ((litPat false 40 [0, 0, 1, 2, 3, 3, 3] (TradeIndex.armFace ⟨3,0,2,1⟩ 3) (by decide) rfl (by decide +kernel)).mpr (aux1135.mp p).1)

private theorem c51549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 1134 → ¬ v t A B 1135 → ¬ v t A B 249 → False := by
  intro p n0 n1 nb
  rcases (aux1133.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr hb)
  · exact n1 (aux1135.mpr hp)
  · exact n0 (aux1134.mpr hq)

private theorem c51565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 323 → ¬ v t A B 349 → ¬ v t A B 376 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide)
    ((litPat true 88 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 114 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 141 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 323 → ¬ v t A B 349 → ¬ v t A B 249 → ¬ v t A B 1139 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 88 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 114 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨3,0,2,1⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 14 [0, 0, 1, 0, 2, 2, 2] (TradeIndex.face ⟨3,0,2,1⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1139.mpr h3)

private theorem c51569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1139 → ¬ v t A B 380 → False := by
  intro p deny
  exact deny ((litPat true 145 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,1⟩ {5} 3) (by decide) rfl (by decide +kernel)).mpr ((aux1139.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c51596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 96 → ¬ v t A B 178 → ¬ v t A B 97 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 95 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 177 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 96 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 330 → ¬ v t A B 412 → ¬ v t A B 331 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 95 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 177 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 96 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 330 → ¬ v t A B 412 → ¬ v t A B 329 → ¬ v t A B 1151 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 95 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 177 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨2,1,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 94 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1151.mpr h3)

private theorem c51629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1151 → ¬ v t A B 331 → False := by
  intro p deny
  exact deny ((litPat true 96 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1151.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 98 → ¬ v t A B 109 → ¬ v t A B 101 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide)
    ((litPat false 97 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 108 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 100 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 332 → ¬ v t A B 343 → ¬ v t A B 335 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide)
    ((litPat true 97 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 108 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 100 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 332 → ¬ v t A B 343 → ¬ v t A B 329 → ¬ v t A B 1163 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 97 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 108 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 94 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1163.mpr h3)

private theorem c51691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1163 → ¬ v t A B 335 → False := by
  intro p deny
  exact deny ((litPat true 100 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1163.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1163 → ¬ v t A B 334 → False := by
  intro p deny
  exact deny ((litPat true 99 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨4,0,3,5⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux1163.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c51705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 332 → ¬ v t A B 335 → ¬ v t A B 319 → ¬ v t A B 1166 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 97 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 100 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 84 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1166.mpr h3)

private theorem c51706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 343 → False := by
  intro p deny
  exact deny ((litPat true 108 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1166.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 99 → ¬ v t A B 110 → ¬ v t A B 186 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,2⟩) h (by decide) (by decide)
    ((litPat false 98 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 109 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 185 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 99 → ¬ v t A B 186 → ¬ v t A B 1 → ¬ v t A B 1172 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 98 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 185 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨2,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 0 [0, 0, 0, 1, 2, 1, 1] (TradeIndex.face ⟨2,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1172.mpr h3)

private theorem c51744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1172 → ¬ v t A B 100 → False := by
  intro p deny
  exact deny ((litPat false 99 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨2,1,4,0⟩ {6} 2) (by decide) rfl (by decide +kernel)).mpr ((aux1172.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c51751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 333 → ¬ v t A B 344 → ¬ v t A B 420 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide)
    ((litPat true 98 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 109 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 185 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,2⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 123 → ¬ v t A B 133 → ¬ v t A B 124 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,2,6⟩) h (by decide) (by decide)
    ((litPat false 122 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 132 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 123 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 123 → ¬ v t A B 133 → ¬ v t A B 122 → ¬ v t A B 1181 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat false 122 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 132 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 121 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1181.mpr h3)

private theorem c51784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1181 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat false 123 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.paint ⟨4,1,2,6⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1181.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1181 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat false 122 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.paint ⟨4,1,2,6⟩ ∅ 2) (by decide) rfl (by decide +kernel)).mpr ((aux1181.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c51813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 357 → ¬ v t A B 367 → ¬ v t A B 358 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 122 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 132 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 123 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 357 → ¬ v t A B 367 → ¬ v t A B 356 → ¬ v t A B 1187 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 122 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 132 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 121 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1187.mpr h3)

private theorem c51816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1187 → ¬ v t A B 438 → False := by
  intro p deny
  exact deny ((litPat true 203 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨4,1,2,6⟩ {0} 3) (by decide) rfl (by decide +kernel)).mpr ((aux1187.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c51906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 126 → ¬ v t A B 198 → ¬ v t A B 137 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h (by decide) (by decide)
    ((litPat false 125 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 197 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 136 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 126 → ¬ v t A B 137 → ¬ v t A B 21 → ¬ v t A B 1208 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 125 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 136 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 20 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1208.mpr h3)

private theorem c51923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1208 → ¬ v t A B 198 → False := by
  intro p deny
  exact deny ((litPat false 197 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.paint ⟨4,1,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1208.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1208 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat false 129 [0, 1, 2, 0, 1, 3, 3] (TradeIndex.paint ⟨4,1,3,0⟩ {2} 2) (by decide) rfl (by decide +kernel)).mpr ((aux1208.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c51937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 360 → ¬ v t A B 432 → ¬ v t A B 371 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide)
    ((litPat true 125 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 197 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 136 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,3,1,4⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 360 → ¬ v t A B 371 → ¬ v t A B 255 → ¬ v t A B 1214 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat true 125 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat true 136 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨4,1,3,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 20 [0, 0, 1, 2, 0, 1, 1] (TradeIndex.face ⟨4,1,3,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1214.mpr h3)

private theorem c51954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1214 → ¬ v t A B 432 → False := by
  intro p deny
  exact deny ((litPat true 197 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.paint ⟨4,1,3,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1214.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c51968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 150 → ¬ v t A B 177 → ¬ v t A B 151 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 149 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 176 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 150 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c51999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 384 → ¬ v t A B 411 → ¬ v t A B 385 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 149 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 176 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 150 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c52030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 152 → ¬ v t A B 163 → ¬ v t A B 155 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide)
    ((litPat false 151 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 162 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 154 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c52092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 153 → ¬ v t A B 164 → ¬ v t A B 181 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h (by decide) (by decide)
    ((litPat false 152 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 163 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 180 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c52108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 153 → ¬ v t A B 181 → ¬ v t A B 11 → ¬ v t A B 1244 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat false 152 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat false 180 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face ⟨3,1,4,0⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 10 [0, 0, 1, 0, 2, 1, 1] (TradeIndex.face ⟨3,1,4,0⟩ 1 1 2 1) (by decide) rfl (by decide +kernel)).mpr h2)
  · exact n3 (aux1244.mpr h3)

private theorem c52109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1244 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat false 163 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.paint ⟨3,1,4,0⟩ ∅ 3) (by decide) rfl (by decide +kernel)).mpr ((aux1244.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c52123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 387 → ¬ v t A B 398 → ¬ v t A B 415 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,1,3⟩) h.flip (by decide) (by decide)
    ((litPat true 152 [0, 1, 2, 1, 0, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 163 [0, 1, 2, 1, 3, 2, 2] (TradeIndex.face ⟨0,4,1,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 180 [0, 1, 2, 3, 0, 2, 2] (TradeIndex.face (TradeIndex.rev ⟨0,4,1,3⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c52154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 1 → ¬ v t A B 7 → ¬ v t A B 3 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c52155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 235 → ¬ v t A B 241 → ¬ v t A B 237 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 6 2 {0,1,2} {3,5,6} 4 3 5 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 3] rfl (by decide +kernel))

private theorem c52156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 1 → ¬ v t A B 110 → ¬ v t A B 73 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 109 72 {3,5,6} {0,1,2} 4 2 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 2, 2] rfl (by decide +kernel))

private theorem c52157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 235 → ¬ v t A B 344 → ¬ v t A B 307 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 0 109 72 {3,5,6} {0,1,2} 4 2 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 2, 2] rfl (by decide +kernel))

private theorem c52158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 5 → ¬ v t A B 8 → ¬ v t A B 6 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 7 5 {0,1,2} {4,5,6} 3 4 5 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 3, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 3] rfl (by decide +kernel))

private theorem c52160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 5 → ¬ v t A B 115 → ¬ v t A B 78 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 4 114 77 {4,5,6} {0,1,2} 3 2 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 3, 3] rfl (by decide +kernel))

private theorem c52161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 239 → ¬ v t A B 349 → ¬ v t A B 312 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 4 114 77 {4,5,6} {0,1,2} 3 2 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 0, 1, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 3, 3] rfl (by decide +kernel))

private theorem c52164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 11 → ¬ v t A B 164 → ¬ v t A B 137 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 163 136 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c52165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 245 → ¬ v t A B 398 → ¬ v t A B 371 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 163 136 {2,5,6} {0,1,3} 4 3 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 2, 2] rfl (by decide +kernel))

private theorem c52168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 15 → ¬ v t A B 169 → ¬ v t A B 142 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 14 168 141 {4,5,6} {0,1,3} 2 3 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 3, 3] rfl (by decide +kernel))

private theorem c52169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 249 → ¬ v t A B 403 → ¬ v t A B 376 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 14 168 141 {4,5,6} {0,1,3} 2 3 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 0, 2, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 3, 3] rfl (by decide +kernel))

private theorem c52172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 21 → ¬ v t A B 198 → ¬ v t A B 181 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 20 197 180 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c52173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 255 → ¬ v t A B 432 → ¬ v t A B 415 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 20 197 180 {2,5,6} {0,1,4} 3 4 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 1, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 2, 2] rfl (by decide +kernel))

private theorem c52177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 259 → ¬ v t A B 437 → ¬ v t A B 420 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 24 202 185 {3,5,6} {0,1,4} 2 4 0 1
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 0, 1, 2, 0, 2, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 3, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 3, 3] rfl (by decide +kernel))

private theorem c52178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 48 → ¬ v t A B 69 → ¬ v t A B 50 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 47 68 49 {0,2,5} {1,3,6} 4 3 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 3] rfl (by decide +kernel))

private theorem c52181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 282 → ¬ v t A B 397 → ¬ v t A B 288 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 47 162 53 {1,3,6} {0,2,5} 4 2 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c52186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 85 → ¬ v t A B 133 → ¬ v t A B 87 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 84 132 86 {0,3,5} {1,2,6} 4 2 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c52187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 319 → ¬ v t A B 367 → ¬ v t A B 321 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 84 132 86 {0,3,5} {1,2,6} 4 2 1 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c52188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 85 → ¬ v t A B 109 → ¬ v t A B 91 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 84 108 90 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c52189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 319 → ¬ v t A B 343 → ¬ v t A B 325 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 84 108 90 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c52190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 95 → ¬ v t A B 177 → ¬ v t A B 97 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 94 176 96 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c52192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 95 → ¬ v t A B 113 → ¬ v t A B 101 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 94 112 100 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c52194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 122 → ¬ v t A B 134 → ¬ v t A B 124 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 121 133 123 {0,3,5} {1,4,6} 2 4 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 3] rfl (by decide +kernel))

private theorem c52195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 356 → ¬ v t A B 368 → ¬ v t A B 358 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 121 133 123 {0,3,5} {1,4,6} 2 4 1 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 3] rfl (by decide +kernel))

private theorem c52201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 383 → ¬ v t A B 401 → ¬ v t A B 389 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 148 166 154 {1,3,6} {0,4,5} 2 4 0 5
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 3, 1] rfl (by decide +kernel))

private theorem c52202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1253 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux1253.mp p).1
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1260 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux1260.mp p).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {0,1,2} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1260 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux1260.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1260 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := ((aux1260.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1261 → ¬ v t A B 73 → False := by
  intro p deny
  have mem := ((aux1261.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth false 72 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1261 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := ((aux1261.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 1 → ¬ v t A B 1253 → ¬ v t A B 1260 → ¬ v t A B 1261 → ¬ v t A B 9 → False := by
  intro p na1253 na1260 na1261 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1253 (aux1253.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 35616 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1260 (aux1260.mpr hand)
    · exact na1261 (aux1261.mpr hand)

private theorem c52247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 1 → ¬ v t A B 1253 → ¬ v t A B 1260 → ¬ v t A B 1261 → ¬ v t A B 7 → False := by
  intro p na1253 na1260 na1261 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {3,5,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {0,1,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {0,1,2} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1253 (aux1253.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 35616 4 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1260 (aux1260.mpr hand)
    · exact na1261 (aux1261.mpr hand)

private theorem c52297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1271 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux1271.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1271 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux1271.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1271 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux1271.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1272 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := ((aux1272.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1272 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux1272.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth false 6 (by decide) [0, 0, 0, 1, 2, 3, 1] rfl {3,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1272 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux1272.mp p).2.1 6 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
  exact deny ((litBoth false 2 (by decide) [0, 0, 0, 1, 2, 1, 3] rfl {3,5} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1273 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := (aux1273.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 35 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 1 → ¬ v t A B 1271 → ¬ v t A B 1272 → ¬ v t A B 1273 → ¬ v t A B 36 → False := by
  intro p na1271 na1272 na1273 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,1,2} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 0 (by decide) [0, 0, 0, 1, 2, 1, 1] rfl {3,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth false 35 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {3,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1273 (aux1273.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 35616 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1271 (aux1271.mpr hand)
    · exact na1272 (aux1272.mpr hand)

private theorem c52390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1289 → ¬ v t A B 9 → False := by
  intro p deny
  have mem := (aux1289.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1296 → ¬ v t A B 8 → False := by
  intro p deny
  have mem := (aux1296.mp p).1
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {0,1,2} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1296 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1296.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 114 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1296 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux1296.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1297 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1297.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth false 114 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1297 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux1297.mp p).2.1 2 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 5 → ¬ v t A B 1289 → ¬ v t A B 1296 → ¬ v t A B 1297 → ¬ v t A B 9 → False := by
  intro p na1289 na1296 na1297 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 35616 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1289 (aux1289.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1296 (aux1296.mpr hand)
    · exact na1297 (aux1297.mpr hand)

private theorem c52435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 5 → ¬ v t A B 1289 → ¬ v t A B 1296 → ¬ v t A B 1297 → ¬ v t A B 8 → False := by
  intro p na1289 na1296 na1297 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth false 7 (by decide) [0, 0, 0, 1, 2, 3, 2] rfl {0,1,2} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 35616 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1289 (aux1289.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1296 (aux1296.mpr hand)
    · exact na1297 (aux1297.mpr hand)

private theorem c52437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1298 → ¬ v t A B 243 → False := by
  intro p deny
  have mem := (aux1298.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1305 → ¬ v t A B 349 → False := by
  intro p deny
  have mem := ((aux1305.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 114 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1305 → ¬ v t A B 312 → False := by
  intro p deny
  have mem := ((aux1305.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1306 → ¬ v t A B 349 → False := by
  intro p deny
  have mem := ((aux1306.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 0 = {1,2} by decide] at mem
  exact deny ((litBoth true 114 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1306 → ¬ v t A B 312 → False := by
  intro p deny
  have mem := ((aux1306.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,2} : Finset V).erase 1 = {0,2} by decide] at mem
  exact deny ((litBoth true 77 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 239 → ¬ v t A B 1298 → ¬ v t A B 1305 → ¬ v t A B 1306 → ¬ v t A B 243 → False := by
  intro p na1298 na1305 na1306 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,2} {4,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {0,1,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {0,1,2} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 3 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 35616 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1298 (aux1298.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1305 (aux1305.mpr hand)
    · exact na1306 (aux1306.mpr hand)

private theorem c52532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1316 → ¬ v t A B 243 → False := by
  intro p deny
  have mem := ((aux1316.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1317 → ¬ v t A B 243 → False := by
  intro p deny
  have mem := ((aux1317.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 8 (by decide) [0, 0, 0, 1, 2, 3, 3] rfl {5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1318 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := (aux1318.mp p).1
  rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
  exact deny ((litBoth true 40 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 239 → ¬ v t A B 1316 → ¬ v t A B 1317 → ¬ v t A B 1318 → ¬ v t A B 275 → False := by
  intro p na1316 na1317 na1318 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,2} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 4 (by decide) [0, 0, 0, 1, 2, 2, 2] rfl {4,5,6} {0,1,2} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,1,2} : Finset V).erase 2 = {0,1} by decide] at mem
    exact deny ((litBoth true 40 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 35616 3 j = true → (∀ u ∈ ({0,1,2} : Finset V).erase j, Census.bit 35616 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1318 (aux1318.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,2} : Finset V), Census.bit 35616 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1316 (aux1316.mpr hand)
    · exact na1317 (aux1317.mpr hand)

private theorem c52673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1343 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux1343.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1344 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux1344.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1345 → ¬ v t A B 31 → False := by
  intro p deny
  have mem := (aux1345.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 30 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 11 → ¬ v t A B 1343 → ¬ v t A B 1344 → ¬ v t A B 1345 → ¬ v t A B 31 → False := by
  intro p na1343 na1344 na1345 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 10 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1345 (aux1345.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 35616 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1343 (aux1343.mpr hand)
    · exact na1344 (aux1344.mpr hand)

private theorem c52719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1352 → ¬ v t A B 398 → False := by
  intro p deny
  have mem := (aux1352.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 163 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1353 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := ((aux1353.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1353 → ¬ v t A B 381 → False := by
  intro p deny
  have mem := ((aux1353.mp p).2.1 2 (by decide)).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide,
      show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 146 (by decide) [0, 1, 2, 0, 3, 4, 4] rfl {5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1353 → ¬ v t A B 247 → False := by
  intro p deny
  have mem := ((aux1353.mp p).2.1 6 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 6 = {2,5} by decide] at mem
  exact deny ((litBoth true 12 (by decide) [0, 0, 1, 0, 2, 1, 3] rfl {2,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1354 → ¬ v t A B 265 → False := by
  intro p deny
  have mem := (aux1354.mp p).1
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth true 30 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 245 → ¬ v t A B 1352 → ¬ v t A B 1353 → ¬ v t A B 1354 → ¬ v t A B 398 → False := by
  intro p na1352 na1353 na1354 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth true 163 (by decide) [0, 1, 2, 1, 3, 2, 2] rfl {2,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1354 (aux1354.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 35616 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1352 (aux1352.mpr hand)
    · exact na1353 (aux1353.mpr hand)

private theorem c52765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 245 → ¬ v t A B 1352 → ¬ v t A B 1353 → ¬ v t A B 1354 → ¬ v t A B 265 → False := by
  intro p na1352 na1353 na1354 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,5,6} {0,1,3} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 10 (by decide) [0, 0, 1, 0, 2, 1, 1] rfl {2,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth true 30 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1354 (aux1354.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 35616 4 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1352 (aux1352.mpr hand)
    · exact na1353 (aux1353.mpr hand)

private theorem c52766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1361 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := (aux1361.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1368 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux1368.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 141 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1368 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux1368.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1369 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := ((aux1369.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth false 141 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1369 → ¬ v t A B 41 → False := by
  intro p deny
  have mem := ((aux1369.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth false 40 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 15 → ¬ v t A B 1361 → ¬ v t A B 1368 → ¬ v t A B 1369 → ¬ v t A B 19 → False := by
  intro p na1361 na1368 na1369 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth false 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 35616 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1361 (aux1361.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 2 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1368 (aux1368.mpr hand)
    · exact na1369 (aux1369.mpr hand)

private theorem c52813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1370 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := (aux1370.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth true 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1377 → ¬ v t A B 403 → False := by
  intro p deny
  have mem := ((aux1377.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 168 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1377 → ¬ v t A B 376 → False := by
  intro p deny
  have mem := ((aux1377.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 141 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1378 → ¬ v t A B 403 → False := by
  intro p deny
  have mem := ((aux1378.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth true 168 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1378 → ¬ v t A B 376 → False := by
  intro p deny
  have mem := ((aux1378.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth true 141 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 249 → ¬ v t A B 1370 → ¬ v t A B 1377 → ¬ v t A B 1378 → ¬ v t A B 253 → False := by
  intro p na1370 na1377 na1378 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 14 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth true 18 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 2 j = true → (∀ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 35616 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1370 (aux1370.mpr bnd)
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 35616 2 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1377 (aux1377.mpr hand)
    · exact na1378 (aux1378.mpr hand)

private theorem c52954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1397 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := (aux1397.mp p).1
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1404 → ¬ v t A B 181 → False := by
  intro p deny
  have mem := ((aux1404.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 180 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1405 → ¬ v t A B 181 → False := by
  intro p deny
  have mem := ((aux1405.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
  exact deny ((litBoth false 180 (by decide) [0, 1, 2, 3, 0, 2, 2] rfl {0,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c52998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 21 → ¬ v t A B 1397 → ¬ v t A B 1404 → ¬ v t A B 1405 → ¬ v t A B 29 → False := by
  intro p na1397 na1404 na1405 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,1,4} {2,5,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {0,1,4} {2,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
    exact deny ((litBoth false 28 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {0,1,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 35616 3 j = true → (∀ u ∈ ({2,5,6} : Finset V).erase j, Census.bit 35616 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1397 (aux1397.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,5,6} : Finset V), Census.bit 35616 3 j ≠ true → j = 5 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1404 (aux1404.mpr hand)
    · exact na1405 (aux1405.mpr hand)

private theorem c53049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1415 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := ((aux1415.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1416 → ¬ v t A B 29 → False := by
  intro p deny
  have mem := ((aux1416.mp p).2.1 2 (by decide)).2
  rw [show ({2,5,6} : Finset V).erase 2 = {5,6} by decide] at mem
  exact deny ((litBoth false 28 (by decide) [0, 0, 1, 2, 0, 3, 3] rfl {5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1417 → ¬ v t A B 31 → False := by
  intro p deny
  have mem := (aux1417.mp p).1
  rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
  exact deny ((litBoth false 30 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 21 → ¬ v t A B 1415 → ¬ v t A B 1416 → ¬ v t A B 1417 → ¬ v t A B 31 → False := by
  intro p na1415 na1416 na1417 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,5,6} {0,1,4} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 20 (by decide) [0, 0, 1, 2, 0, 1, 1] rfl {2,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,1,4} : Finset V).erase 4 = {0,1} by decide] at mem
    exact deny ((litBoth false 30 (by decide) [0, 0, 1, 2, 3, 1, 1] rfl {2,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35616 3 j = true → (∀ u ∈ ({0,1,4} : Finset V).erase j, Census.bit 35616 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1417 (aux1417.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 35616 3 j ≠ true → j = 0 ∨ j = 1 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1415 (aux1415.mpr hand)
    · exact na1416 (aux1416.mpr hand)

private theorem c53707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1541 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux1541.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 108 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1541 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux1541.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 90 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1542 → ¬ v t A B 132 → False := by
  intro p deny
  have mem := (aux1542.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth false 131 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1549 → ¬ v t A B 109 → False := by
  intro p deny
  have mem := ((aux1549.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth false 108 (by decide) [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1549 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux1549.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 90 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 85 → ¬ v t A B 1541 → ¬ v t A B 1542 → ¬ v t A B 1549 → ¬ v t A B 132 → False := by
  intro p na1541 na1542 na1549 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 84 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth false 131 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1542 (aux1542.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1541 (aux1541.mpr hand)
    · exact na1549 (aux1549.mpr hand)

private theorem c53752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 85 → ¬ v t A B 1541 → ¬ v t A B 1542 → ¬ v t A B 1549 → ¬ v t A B 87 → False := by
  intro p na1541 na1542 na1549 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 84 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth false 86 (by decide) [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1542 (aux1542.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1541 (aux1541.mpr hand)
    · exact na1549 (aux1549.mpr hand)

private theorem c53756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1550 → ¬ v t A B 339 → False := by
  intro p deny
  have mem := ((aux1550.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 104 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1551 → ¬ v t A B 366 → False := by
  intro p deny
  have mem := (aux1551.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 131 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1558 → ¬ v t A B 339 → False := by
  intro p deny
  have mem := ((aux1558.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 104 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 319 → ¬ v t A B 1550 → ¬ v t A B 1551 → ¬ v t A B 1558 → ¬ v t A B 366 → False := by
  intro p na1550 na1551 na1558 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 84 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 131 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1551 (aux1551.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1550 (aux1550.mpr hand)
    · exact na1558 (aux1558.mpr hand)

private theorem c53801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1559 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux1559.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 132 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1560 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := (aux1560.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth false 104 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1567 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := (aux1567.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth false 90 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1567 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux1567.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth false 132 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 85 → ¬ v t A B 1559 → ¬ v t A B 1560 → ¬ v t A B 1567 → ¬ v t A B 105 → False := by
  intro p na1559 na1560 na1567 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 84 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth false 104 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1560 (aux1560.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35616 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1559 (aux1559.mpr hand)
    · exact na1567 (aux1567.mpr hand)

private theorem c53850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1568 → ¬ v t A B 366 → False := by
  intro p deny
  have mem := ((aux1568.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 131 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1569 → ¬ v t A B 339 → False := by
  intro p deny
  have mem := (aux1569.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 104 (by decide) [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1576 → ¬ v t A B 325 → False := by
  intro p deny
  have mem := (aux1576.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 90 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 319 → ¬ v t A B 1568 → ¬ v t A B 1569 → ¬ v t A B 1576 → ¬ v t A B 325 → False := by
  intro p na1568 na1569 na1576 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 84 (by decide) [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth true 90 (by decide) [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35616 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35616 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1569 (aux1569.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35616 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1568 (aux1568.mpr hand)
    · exact na1576 (aux1576.mpr hand)

private theorem c53942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1586 → ¬ v t A B 347 → False := by
  intro p deny
  have mem := ((aux1586.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 112 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1587 → ¬ v t A B 410 → False := by
  intro p deny
  have mem := (aux1587.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth true 175 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1594 → ¬ v t A B 347 → False := by
  intro p deny
  have mem := ((aux1594.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth true 112 (by decide) [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c53986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 329 → ¬ v t A B 1586 → ¬ v t A B 1587 → ¬ v t A B 1594 → ¬ v t A B 410 → False := by
  intro p na1586 na1587 na1594 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 94 (by decide) [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth true 175 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35616 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1587 (aux1587.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35616 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1586 (aux1586.mpr hand)
    · exact na1594 (aux1594.mpr hand)

private theorem c54226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1640 → ¬ v t A B 366 → False := by
  intro p deny
  have mem := ((aux1640.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth true 131 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c54231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1641 → ¬ v t A B 427 → False := by
  intro p deny
  have mem := (aux1641.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth true 192 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c54262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1648 → ¬ v t A B 366 → False := by
  intro p deny
  have mem := ((aux1648.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth true 131 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c54268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35616) : v t A B 356 → ¬ v t A B 1640 → ¬ v t A B 1641 → ¬ v t A B 1648 → ¬ v t A B 427 → False := by
  intro p na1640 na1641 na1648 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 121 (by decide) [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth true 192 (by decide) [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35616 2 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35616 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1641 (aux1641.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35616 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1640 (aux1640.mpr hand)
    · exact na1648 (aux1648.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 35616 i j = true) : False := by
  have agree : Realizes G t 35616 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 35616 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R35616.unsat (v t A B) (show R35616.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 4 (by decide), no 5 (by decide)⟩, ⟨no 6 (by decide), no 7 (by decide)⟩⟩⟩, ⟨⟨⟨no 8 (by decide), no 9 (by decide)⟩, ⟨no 10 (by decide), no 12 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 18 (by decide)⟩, ⟨no 20 (by decide), no 24 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 28 (by decide), no 30 (by decide)⟩, ⟨no 35 (by decide), no 40 (by decide)⟩⟩, ⟨⟨no 47 (by decide), no 48 (by decide)⟩, ⟨no 49 (by decide), no 50 (by decide)⟩⟩⟩, ⟨⟨⟨no 51 (by decide), no 53 (by decide)⟩, ⟨no 57 (by decide), no 58 (by decide)⟩⟩, ⟨⟨no 59 (by decide), no 61 (by decide)⟩, ⟨no 67 (by decide), no 68 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 69 (by decide), no 70 (by decide)⟩, ⟨no 72 (by decide), no 77 (by decide)⟩⟩, ⟨⟨no 84 (by decide), no 85 (by decide)⟩, ⟨no 86 (by decide), no 87 (by decide)⟩⟩⟩, ⟨⟨⟨no 88 (by decide), no 90 (by decide)⟩, ⟨no 91 (by decide), no 92 (by decide)⟩⟩, ⟨⟨no 94 (by decide), no 95 (by decide)⟩, ⟨no 96 (by decide), no 97 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 98 (by decide), no 99 (by decide)⟩, ⟨no 100 (by decide), no 104 (by decide)⟩⟩, ⟨⟨no 108 (by decide), no 109 (by decide)⟩, ⟨no 112 (by decide), no 114 (by decide)⟩⟩⟩, ⟨⟨⟨no 116 (by decide), no 121 (by decide)⟩, ⟨no 122 (by decide), no 123 (by decide)⟩⟩, ⟨⟨no 125 (by decide), no 129 (by decide)⟩, ⟨no 131 (by decide), no 132 (by decide)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨no 133 (by decide), no 134 (by decide)⟩, ⟨no 136 (by decide), no 141 (by decide)⟩⟩, ⟨⟨no 145 (by decide), no 146 (by decide)⟩, ⟨no 148 (by decide), no 149 (by decide)⟩⟩⟩, ⟨⟨⟨no 150 (by decide), no 151 (by decide)⟩, ⟨no 152 (by decide), no 154 (by decide)⟩⟩, ⟨⟨no 158 (by decide), no 162 (by decide)⟩, ⟨no 163 (by decide), no 166 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 168 (by decide), no 170 (by decide)⟩, ⟨no 175 (by decide), no 176 (by decide)⟩⟩, ⟨⟨no 177 (by decide), no 178 (by decide)⟩, ⟨no 180 (by decide), no 185 (by decide)⟩⟩⟩, ⟨⟨⟨no 192 (by decide), no 197 (by decide)⟩, ⟨no 202 (by decide), no 203 (by decide)⟩⟩, ⟨⟨no 215 (by decide), no 221 (by decide)⟩, ⟨no 227 (by decide), row1058 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1059 h.agree (rest t A B), row1060 h.agree (rest t A B)⟩, ⟨row1068 h.agree (rest t A B), row1078 h.agree (rest t A B)⟩⟩, ⟨⟨row1080 h.agree (rest t A B), row1082 h.agree (rest t A B)⟩, ⟨row1084 h.agree (rest t A B), row1241 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1242 h.agree (rest t A B), row1244 h.agree (rest t A B)⟩, ⟨row1248 h.agree (rest t A B), row1250 h.agree (rest t A B)⟩⟩, ⟨⟨row1251 h.agree (rest t A B), row1262 h.agree (rest t A B)⟩, ⟨row1404 h.agree (rest t A B), row1405 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1406 h.agree (rest t A B), row1410 h.agree (rest t A B)⟩, ⟨row1411 h.agree (rest t A B), row1413 h.agree (rest t A B)⟩⟩, ⟨⟨row1428 h.agree (rest t A B), row1429 h.agree (rest t A B)⟩, ⟨row1431 h.agree (rest t A B), row1432 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1436 h.agree (rest t A B), row1441 h.agree (rest t A B)⟩, ⟨row1469 h.agree (rest t A B), row1622 h.agree (rest t A B)⟩⟩, ⟨⟨row1624 h.agree (rest t A B), row1626 h.agree (rest t A B)⟩, ⟨row1628 h.agree (rest t A B), row1630 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1644 h.agree (rest t A B), row1648 h.agree (rest t A B)⟩, ⟨row1664 h.agree (rest t A B), row1670 h.agree (rest t A B)⟩⟩, ⟨⟨row1676 h.agree (rest t A B), row1681 h.agree (rest t A B)⟩, ⟨row1683 h.agree (rest t A B), row1695 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1858 h.agree (rest t A B), row1859 h.agree (rest t A B)⟩, ⟨row1860 h.agree (rest t A B), row1861 h.agree (rest t A B)⟩⟩, ⟨⟨row1862 h.agree (rest t A B), row1868 h.agree (rest t A B)⟩, ⟨row1870 h.agree (rest t A B), row1880 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1882 h.agree (rest t A B), row1890 h.agree (rest t A B)⟩, ⟨row2076 h.agree (rest t A B), row2077 h.agree (rest t A B)⟩⟩, ⟨⟨row2078 h.agree (rest t A B), row2080 h.agree (rest t A B)⟩, ⟨row2082 h.agree (rest t A B), row2084 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2088 h.agree (rest t A B), row2100 h.agree (rest t A B)⟩, ⟨row2102 h.agree (rest t A B), row2104 h.agree (rest t A B)⟩⟩, ⟨⟨row2119 h.agree (rest t A B), row2120 h.agree (rest t A B)⟩, ⟨row2126 h.agree (rest t A B), row2128 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2130 h.agree (rest t A B), row2132 h.agree (rest t A B)⟩, ⟨row2136 h.agree (rest t A B), row2148 h.agree (rest t A B)⟩⟩, ⟨⟨row2312 h.agree (rest t A B), row2315 h.agree (rest t A B)⟩, ⟨row2326 h.agree (rest t A B), row2327 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2328 h.agree (rest t A B), row2330 h.agree (rest t A B)⟩, ⟨row2342 h.agree (rest t A B), row2504 h.agree (rest t A B)⟩⟩, ⟨⟨row2517 h.agree (rest t A B), row2522 h.agree (rest t A B)⟩, ⟨row2523 h.agree (rest t A B), row2530 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2532 h.agree (rest t A B), row2533 h.agree (rest t A B)⟩, ⟨row2540 h.agree (rest t A B), row2552 h.agree (rest t A B)⟩⟩, ⟨⟨row2694 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2695 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2696 h.agree (rest t A B), row2697 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2698 h.agree (rest t A B), row2699 h.agree (rest t A B)⟩, ⟨row2700 h.agree (rest t A B), row2701 h.agree (rest t A B)⟩⟩, ⟨⟨row2702 h.agree (rest t A B), row2703 h.agree (rest t A B)⟩, ⟨row2705 h.agree (rest t A B), row2706 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2712 h.agree (rest t A B), row2718 h.agree (rest t A B)⟩, ⟨row2720 h.agree (rest t A B), row2722 h.agree (rest t A B)⟩⟩, ⟨⟨row2732 h.agree (rest t A B), row2738 h.agree (rest t A B)⟩, ⟨row2852 h.agree (rest t A B), row2853 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2854 h.agree (rest t A B), row2856 h.agree (rest t A B)⟩, ⟨row2859 h.agree (rest t A B), row2865 h.agree (rest t A B)⟩⟩, ⟨⟨row2874 h.agree (rest t A B), row2875 h.agree (rest t A B)⟩, ⟨row2879 h.agree (rest t A B), row2880 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2881 h.agree (rest t A B), row2885 h.agree (rest t A B)⟩, ⟨row2893 h.agree (rest t A B), row2900 h.agree (rest t A B)⟩⟩, ⟨⟨row3042 h.agree (rest t A B), row3043 h.agree (rest t A B)⟩, ⟨row3044 h.agree (rest t A B), row3045 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3047 h.agree (rest t A B), row3050 h.agree (rest t A B)⟩, ⟨row3051 h.agree (rest t A B), row3056 h.agree (rest t A B)⟩⟩, ⟨⟨row3066 h.agree (rest t A B), row3068 h.agree (rest t A B)⟩, ⟨row3069 h.agree (rest t A B), row3070 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3072 h.agree (rest t A B), row3076 h.agree (rest t A B)⟩, ⟨row3077 h.agree (rest t A B), row3078 h.agree (rest t A B)⟩⟩, ⟨⟨row3088 h.agree (rest t A B), row3104 h.agree (rest t A B)⟩, ⟨row3107 h.agree (rest t A B), row3260 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3261 h.agree (rest t A B), row3262 h.agree (rest t A B)⟩, ⟨row3263 h.agree (rest t A B), row3265 h.agree (rest t A B)⟩⟩, ⟨⟨row3266 h.agree (rest t A B), row3267 h.agree (rest t A B)⟩, ⟨row3268 h.agree (rest t A B), row3269 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3273 h.agree (rest t A B), row3277 h.agree (rest t A B)⟩, ⟨row3279 h.agree (rest t A B), row3281 h.agree (rest t A B)⟩⟩, ⟨⟨row3283 h.agree (rest t A B), row3285 h.agree (rest t A B)⟩, ⟨row3290 h.agree (rest t A B), row3291 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3300 h.agree (rest t A B), row3301 h.agree (rest t A B)⟩, ⟨row3302 h.agree (rest t A B), row3305 h.agree (rest t A B)⟩⟩, ⟨⟨row3307 h.agree (rest t A B), row3311 h.agree (rest t A B)⟩, ⟨row3317 h.agree (rest t A B), row3319 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row3496 h.agree (rest t A B), row3497 h.agree (rest t A B)⟩, ⟨row3498 h.agree (rest t A B), row3499 h.agree (rest t A B)⟩⟩, ⟨⟨row3500 h.agree (rest t A B), row3502 h.agree (rest t A B)⟩, ⟨row3504 h.agree (rest t A B), row3518 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3526 h.agree (rest t A B), row3528 h.agree (rest t A B)⟩, ⟨row3530 h.agree (rest t A B), row3532 h.agree (rest t A B)⟩⟩, ⟨⟨row3548 h.agree (rest t A B), row3554 h.agree (rest t A B)⟩, ⟨row3557 h.agree (rest t A B), row3566 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3714 h.agree (rest t A B), row3715 h.agree (rest t A B)⟩, ⟨row3716 h.agree (rest t A B), row3717 h.agree (rest t A B)⟩⟩, ⟨⟨row3720 h.agree (rest t A B), row3721 h.agree (rest t A B)⟩, ⟨row3722 h.agree (rest t A B), row3725 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3735 h.agree (rest t A B), row3740 h.agree (rest t A B)⟩, ⟨row3741 h.agree (rest t A B), row3743 h.agree (rest t A B)⟩⟩, ⟨⟨row3745 h.agree (rest t A B), row3762 h.agree (rest t A B)⟩, ⟨row3765 h.agree (rest t A B), row3770 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3950 h.agree (rest t A B), row3951 h.agree (rest t A B)⟩, ⟨row3952 h.agree (rest t A B), row3955 h.agree (rest t A B)⟩⟩, ⟨⟨row3964 h.agree (rest t A B), row3966 h.agree (rest t A B)⟩, ⟨row3967 h.agree (rest t A B), row3970 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3972 h.agree (rest t A B), row3974 h.agree (rest t A B)⟩, ⟨row3980 h.agree (rest t A B), row3984 h.agree (rest t A B)⟩⟩, ⟨⟨row3993 h.agree (rest t A B), row4142 h.agree (rest t A B)⟩, ⟨row4143 h.agree (rest t A B), row4144 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4145 h.agree (rest t A B), row4146 h.agree (rest t A B)⟩, ⟨row4147 h.agree (rest t A B), row4154 h.agree (rest t A B)⟩⟩, ⟨⟨row4157 h.agree (rest t A B), row4161 h.agree (rest t A B)⟩, ⟨row4163 h.agree (rest t A B), row4164 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4165 h.agree (rest t A B), row4173 h.agree (rest t A B)⟩, ⟨row4175 h.agree (rest t A B), row4176 h.agree (rest t A B)⟩⟩, ⟨⟨row4180 h.agree (rest t A B), row4181 h.agree (rest t A B)⟩, ⟨row4182 h.agree (rest t A B), row4332 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4333 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4334 h.agree (rest t A B)⟩, ⟨row4335 h.agree (rest t A B), row4336 h.agree (rest t A B)⟩⟩, ⟨⟨row4337 h.agree (rest t A B), row4338 h.agree (rest t A B)⟩, ⟨row4339 h.agree (rest t A B), row4344 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4350 h.agree (rest t A B), row4354 h.agree (rest t A B)⟩, ⟨row4355 h.agree (rest t A B), row4356 h.agree (rest t A B)⟩⟩, ⟨⟨row4357 h.agree (rest t A B), row4368 h.agree (rest t A B)⟩, ⟨row4372 h.agree (rest t A B), row4376 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4377 h.agree (rest t A B), row4379 h.agree (rest t A B)⟩, ⟨row4490 h.agree (rest t A B), row4491 h.agree (rest t A B)⟩⟩, ⟨⟨row4492 h.agree (rest t A B), row4493 h.agree (rest t A B)⟩, ⟨row4494 h.agree (rest t A B), row4495 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4499 h.agree (rest t A B), row4502 h.agree (rest t A B)⟩, ⟨row4503 h.agree (rest t A B), row4504 h.agree (rest t A B)⟩⟩, ⟨⟨row4505 h.agree (rest t A B), row4507 h.agree (rest t A B)⟩, ⟨row4509 h.agree (rest t A B), row4511 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4513 h.agree (rest t A B), row4517 h.agree (rest t A B)⟩, ⟨row4522 h.agree (rest t A B), row4523 h.agree (rest t A B)⟩⟩, ⟨⟨row4525 h.agree (rest t A B), row4527 h.agree (rest t A B)⟩, ⟨row4528 h.agree (rest t A B), row4529 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4530 h.agree (rest t A B), row4531 h.agree (rest t A B)⟩, ⟨row4538 h.agree (rest t A B), row4539 h.agree (rest t A B)⟩⟩, ⟨⟨row4680 h.agree (rest t A B), row4681 h.agree (rest t A B)⟩, ⟨row4682 h.agree (rest t A B), row4683 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4685 h.agree (rest t A B), row4687 h.agree (rest t A B)⟩, ⟨row4689 h.agree (rest t A B), row4690 h.agree (rest t A B)⟩⟩, ⟨⟨row4691 h.agree (rest t A B), row4693 h.agree (rest t A B)⟩, ⟨row4694 h.agree (rest t A B), row4695 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4704 h.agree (rest t A B), row4705 h.agree (rest t A B)⟩, ⟨row4707 h.agree (rest t A B), row4709 h.agree (rest t A B)⟩⟩, ⟨⟨row4710 h.agree (rest t A B), row4711 h.agree (rest t A B)⟩, ⟨row4713 h.agree (rest t A B), row4716 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4717 h.agree (rest t A B), row4728 h.agree (rest t A B)⟩, ⟨row4729 h.agree (rest t A B), row4730 h.agree (rest t A B)⟩⟩, ⟨⟨row4743 h.agree (rest t A B), row4898 h.agree (rest t A B)⟩, ⟨row4899 h.agree (rest t A B), row4900 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4901 h.agree (rest t A B), row4903 h.agree (rest t A B)⟩, ⟨row4905 h.agree (rest t A B), row4907 h.agree (rest t A B)⟩⟩, ⟨⟨row4912 h.agree (rest t A B), row4913 h.agree (rest t A B)⟩, ⟨row4919 h.agree (rest t A B), row4920 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4921 h.agree (rest t A B), row4923 h.agree (rest t A B)⟩, ⟨row4925 h.agree (rest t A B), row4933 h.agree (rest t A B)⟩⟩, ⟨⟨row4936 h.agree (rest t A B), row4937 h.agree (rest t A B)⟩, ⟨row4938 h.agree (rest t A B), row4939 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4942 h.agree (rest t A B), row4943 h.agree (rest t A B)⟩, ⟨row4945 h.agree (rest t A B), row4953 h.agree (rest t A B)⟩⟩, ⟨⟨row4954 h.agree (rest t A B), row4955 h.agree (rest t A B)⟩, ⟨row4957 h.agree (rest t A B), row4971 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5134 h.agree (rest t A B), row5135 h.agree (rest t A B)⟩, ⟨row5136 h.agree (rest t A B), row5137 h.agree (rest t A B)⟩⟩, ⟨⟨row5138 h.agree (rest t A B), row5139 h.agree (rest t A B)⟩, ⟨row5142 h.agree (rest t A B), row5143 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5145 h.agree (rest t A B), row5147 h.agree (rest t A B)⟩, ⟨row5148 h.agree (rest t A B), row5149 h.agree (rest t A B)⟩⟩, ⟨⟨row5161 h.agree (rest t A B), row5162 h.agree (rest t A B)⟩, ⟨row5163 h.agree (rest t A B), row5166 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5167 h.agree (rest t A B), row5169 h.agree (rest t A B)⟩, ⟨row5170 h.agree (rest t A B), row5171 h.agree (rest t A B)⟩⟩, ⟨⟨row5182 h.agree (rest t A B), row5197 h.agree (rest t A B)⟩, ⟨row5199 h.agree (rest t A B), row5352 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5353 h.agree (rest t A B), row5354 h.agree (rest t A B)⟩, ⟨row5355 h.agree (rest t A B), row5356 h.agree (rest t A B)⟩⟩, ⟨⟨row5357 h.agree (rest t A B), row5358 h.agree (rest t A B)⟩, ⟨row5359 h.agree (rest t A B), row5361 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5367 h.agree (rest t A B), row5370 h.agree (rest t A B)⟩, ⟨row5371 h.agree (rest t A B), row5373 h.agree (rest t A B)⟩⟩, ⟨⟨row5374 h.agree (rest t A B), row5378 h.agree (rest t A B)⟩, ⟨row5379 h.agree (rest t A B), row5382 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5383 h.agree (rest t A B), row5384 h.agree (rest t A B)⟩, ⟨row5385 h.agree (rest t A B), row5394 h.agree (rest t A B)⟩⟩, ⟨⟨row5395 h.agree (rest t A B), row5396 h.agree (rest t A B)⟩, ⟨row5397 h.agree (rest t A B), row5398 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5399 h.agree (rest t A B), row5407 h.agree (rest t A B)⟩, ⟨row5409 h.agree (rest t A B), row5588 h.agree (rest t A B)⟩⟩, ⟨⟨row5589 h.agree (rest t A B), row5590 h.agree (rest t A B)⟩, ⟨row5591 h.agree (rest t A B), row5592 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5593 h.agree (rest t A B), row5594 h.agree (rest t A B)⟩, ⟨row5595 h.agree (rest t A B), row5596 h.agree (rest t A B)⟩⟩, ⟨⟨row5597 h.agree (rest t A B), row5598 h.agree (rest t A B)⟩, ⟨row5599 h.agree (rest t A B), row5600 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5601 h.agree (rest t A B), row5604 h.agree (rest t A B)⟩, ⟨row5610 h.agree (rest t A B), row5612 h.agree (rest t A B)⟩⟩, ⟨⟨row5614 h.agree (rest t A B), row5615 h.agree (rest t A B)⟩, ⟨row5617 h.agree (rest t A B), row5618 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5619 h.agree (rest t A B), row5780 h.agree (rest t A B)⟩, ⟨row5781 h.agree (rest t A B), row5782 h.agree (rest t A B)⟩⟩, ⟨⟨row5783 h.agree (rest t A B), row5785 h.agree (rest t A B)⟩, ⟨row5787 h.agree (rest t A B), row5788 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5791 h.agree (rest t A B), row5795 h.agree (rest t A B)⟩, ⟨row5797 h.agree (rest t A B), row5807 h.agree (rest t A B)⟩⟩, ⟨⟨row5809 h.agree (rest t A B), row5810 h.agree (rest t A B)⟩, ⟨row5812 h.agree (rest t A B), row5816 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5818 h.agree (rest t A B), row5820 h.agree (rest t A B)⟩, ⟨row5828 h.agree (rest t A B), row5970 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5971 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5972 h.agree (rest t A B)⟩, ⟨row6110 h.agree (rest t A B), row6116 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row6334 h.agree (rest t A B), row6464 h.agree (rest t A B)⟩, ⟨row6470 h.agree (rest t A B), row6502 h.agree (rest t A B)⟩⟩, ⟨⟨row6688 h.agree (rest t A B), row6694 h.agree (rest t A B)⟩, ⟨row6912 h.agree (rest t A B), row7110 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7146 h.agree (rest t A B), row7340 h.agree (rest t A B)⟩, ⟨row7520 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9072 h.agree (rest t A B)⟩⟩, ⟨⟨row9074 h.agree (rest t A B), row9083 h.agree (rest t A B)⟩, ⟨row9090 h.agree (rest t A B), row9098 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9102 h.agree (rest t A B), row9229 h.agree (rest t A B)⟩, ⟨row9232 h.agree (rest t A B), row9234 h.agree (rest t A B)⟩⟩, ⟨⟨row9235 h.agree (rest t A B), row9237 h.agree (rest t A B)⟩, ⟨row9240 h.agree (rest t A B), row9276 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9446 h.agree (rest t A B), row9447 h.agree (rest t A B)⟩, ⟨row9448 h.agree (rest t A B), row9450 h.agree (rest t A B)⟩⟩, ⟨⟨row9476 h.agree (rest t A B), row9486 h.agree (rest t A B)⟩, ⟨row9664 h.agree (rest t A B), row9667 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9674 h.agree (rest t A B), row9676 h.agree (rest t A B)⟩, ⟨row9694 h.agree (rest t A B), row9856 h.agree (rest t A B)⟩⟩, ⟨⟨row9876 h.agree (rest t A B), row9878 h.agree (rest t A B)⟩, ⟨row9892 h.agree (rest t A B), row9897 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10046 h.agree (rest t A B), row10070 h.agree (rest t A B)⟩, ⟨row10074 h.agree (rest t A B), row10092 h.agree (rest t A B)⟩⟩, ⟨⟨row10094 h.agree (rest t A B), row10103 h.agree (rest t A B)⟩, ⟨row10114 h.agree (rest t A B), row10282 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10290 h.agree (rest t A B), row10304 h.agree (rest t A B)⟩, ⟨row10312 h.agree (rest t A B), row10314 h.agree (rest t A B)⟩⟩, ⟨⟨row10316 h.agree (rest t A B), row10334 h.agree (rest t A B)⟩, ⟨row10341 h.agree (rest t A B), row10534 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10538 h.agree (rest t A B), row10548 h.agree (rest t A B)⟩, ⟨row10552 h.agree (rest t A B), row10555 h.agree (rest t A B)⟩⟩, ⟨⟨row10708 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10709 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row13932 h.agree (rest t A B), row13933 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13941 h.agree (rest t A B), row13954 h.agree (rest t A B)⟩, ⟨row13958 h.agree (rest t A B), row13962 h.agree (rest t A B)⟩⟩, ⟨⟨row14088 h.agree (rest t A B), row14092 h.agree (rest t A B)⟩, ⟨row14104 h.agree (rest t A B), row14119 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14306 h.agree (rest t A B), row14307 h.agree (rest t A B)⟩, ⟨row14308 h.agree (rest t A B), row14312 h.agree (rest t A B)⟩⟩, ⟨⟨row14319 h.agree (rest t A B), row14332 h.agree (rest t A B)⟩, ⟨row14344 h.agree (rest t A B), row14524 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14534 h.agree (rest t A B), row14563 h.agree (rest t A B)⟩, ⟨row14716 h.agree (rest t A B), row14732 h.agree (rest t A B)⟩⟩, ⟨⟨row14738 h.agree (rest t A B), row14740 h.agree (rest t A B)⟩, ⟨row14751 h.agree (rest t A B), row14752 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14763 h.agree (rest t A B), row14930 h.agree (rest t A B)⟩, ⟨row14938 h.agree (rest t A B), row14942 h.agree (rest t A B)⟩⟩, ⟨⟨row14954 h.agree (rest t A B), row14957 h.agree (rest t A B)⟩, ⟨row14959 h.agree (rest t A B), row15142 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15172 h.agree (rest t A B), row15189 h.agree (rest t A B)⟩, ⟨row15194 h.agree (rest t A B), row15203 h.agree (rest t A B)⟩⟩, ⟨⟨row15212 h.agree (rest t A B), row15408 h.agree (rest t A B)⟩, ⟨row15412 h.agree (rest t A B), row15419 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15421 h.agree (rest t A B), row15427 h.agree (rest t A B)⟩, ⟨row15568 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15569 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17242 h.agree (rest t A B), row17244 h.agree (rest t A B)⟩, ⟨row17246 h.agree (rest t A B), row17254 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17258 h.agree (rest t A B), row17273 h.agree (rest t A B)⟩, ⟨row17398 h.agree (rest t A B), row17400 h.agree (rest t A B)⟩⟩, ⟨⟨row17418 h.agree (rest t A B), row17420 h.agree (rest t A B)⟩, ⟨row17422 h.agree (rest t A B), row17431 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17436 h.agree (rest t A B), row17618 h.agree (rest t A B)⟩, ⟨row17631 h.agree (rest t A B), row17638 h.agree (rest t A B)⟩⟩, ⟨⟨row17640 h.agree (rest t A B), row17654 h.agree (rest t A B)⟩, ⟨row17834 h.agree (rest t A B), row17843 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row17860 h.agree (rest t A B), row17870 h.agree (rest t A B)⟩, ⟨row18026 h.agree (rest t A B), row18027 h.agree (rest t A B)⟩⟩, ⟨⟨row18028 h.agree (rest t A B), row18030 h.agree (rest t A B)⟩, ⟨row18031 h.agree (rest t A B), row18047 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18049 h.agree (rest t A B), row18060 h.agree (rest t A B)⟩, ⟨row18062 h.agree (rest t A B), row18068 h.agree (rest t A B)⟩⟩, ⟨⟨row18071 h.agree (rest t A B), row18072 h.agree (rest t A B)⟩, ⟨row18080 h.agree (rest t A B), row18216 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18218 h.agree (rest t A B), row18226 h.agree (rest t A B)⟩, ⟨row18228 h.agree (rest t A B), row18244 h.agree (rest t A B)⟩⟩, ⟨⟨row18248 h.agree (rest t A B), row18252 h.agree (rest t A B)⟩, ⟨row18263 h.agree (rest t A B), row18264 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18266 h.agree (rest t A B), row18452 h.agree (rest t A B)⟩, ⟨row18466 h.agree (rest t A B), row18480 h.agree (rest t A B)⟩⟩, ⟨⟨row18500 h.agree (rest t A B), row18502 h.agree (rest t A B)⟩, ⟨row18511 h.agree (rest t A B), row18688 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18690 h.agree (rest t A B), row18694 h.agree (rest t A B)⟩, ⟨row18698 h.agree (rest t A B), row18710 h.agree (rest t A B)⟩⟩, ⟨⟨row18723 h.agree (rest t A B), row18728 h.agree (rest t A B)⟩, ⟨row18730 h.agree (rest t A B), row18736 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18878 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18879 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row25324 h.agree (rest t A B), row25325 h.agree (rest t A B)⟩⟩, ⟨⟨row25327 h.agree (rest t A B), row25329 h.agree (rest t A B)⟩, ⟨row25331 h.agree (rest t A B), row25334 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25338 h.agree (rest t A B), row25339 h.agree (rest t A B)⟩, ⟨row25342 h.agree (rest t A B), row25347 h.agree (rest t A B)⟩⟩, ⟨⟨row25348 h.agree (rest t A B), row25349 h.agree (rest t A B)⟩, ⟨row25355 h.agree (rest t A B), row25357 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25480 h.agree (rest t A B), row25481 h.agree (rest t A B)⟩, ⟨row25482 h.agree (rest t A B), row25483 h.agree (rest t A B)⟩⟩, ⟨⟨row25485 h.agree (rest t A B), row25491 h.agree (rest t A B)⟩, ⟨row25501 h.agree (rest t A B), row25502 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row25510 h.agree (rest t A B), row25512 h.agree (rest t A B)⟩, ⟨row25515 h.agree (rest t A B), row25525 h.agree (rest t A B)⟩⟩, ⟨⟨row25531 h.agree (rest t A B), row25699 h.agree (rest t A B)⟩, ⟨row25700 h.agree (rest t A B), row25703 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25704 h.agree (rest t A B), row25705 h.agree (rest t A B)⟩, ⟨row25707 h.agree (rest t A B), row25711 h.agree (rest t A B)⟩⟩, ⟨⟨row25721 h.agree (rest t A B), row25725 h.agree (rest t A B)⟩, ⟨row25727 h.agree (rest t A B), row25736 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25739 h.agree (rest t A B), row25745 h.agree (rest t A B)⟩, ⟨row25751 h.agree (rest t A B), row25754 h.agree (rest t A B)⟩⟩, ⟨⟨row25755 h.agree (rest t A B), row25916 h.agree (rest t A B)⟩, ⟨row25917 h.agree (rest t A B), row25918 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25919 h.agree (rest t A B), row25921 h.agree (rest t A B)⟩, ⟨row25929 h.agree (rest t A B), row25931 h.agree (rest t A B)⟩⟩, ⟨⟨row25934 h.agree (rest t A B), row25935 h.agree (rest t A B)⟩, ⟨row25937 h.agree (rest t A B), row25947 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25948 h.agree (rest t A B), row25949 h.agree (rest t A B)⟩, ⟨row25950 h.agree (rest t A B), row26108 h.agree (rest t A B)⟩⟩, ⟨⟨row26109 h.agree (rest t A B), row26110 h.agree (rest t A B)⟩, ⟨row26111 h.agree (rest t A B), row26113 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26118 h.agree (rest t A B), row26125 h.agree (rest t A B)⟩, ⟨row26128 h.agree (rest t A B), row26130 h.agree (rest t A B)⟩⟩, ⟨⟨row26132 h.agree (rest t A B), row26144 h.agree (rest t A B)⟩, ⟨row26148 h.agree (rest t A B), row26154 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26298 h.agree (rest t A B), row26299 h.agree (rest t A B)⟩, ⟨row26300 h.agree (rest t A B), row26301 h.agree (rest t A B)⟩⟩, ⟨⟨row26303 h.agree (rest t A B), row26323 h.agree (rest t A B)⟩, ⟨row26326 h.agree (rest t A B), row26328 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26330 h.agree (rest t A B), row26350 h.agree (rest t A B)⟩, ⟨row26354 h.agree (rest t A B), row26358 h.agree (rest t A B)⟩⟩, ⟨⟨row26368 h.agree (rest t A B), row26534 h.agree (rest t A B)⟩, ⟨row26535 h.agree (rest t A B), row26536 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row26537 h.agree (rest t A B), row26541 h.agree (rest t A B)⟩, ⟨row26543 h.agree (rest t A B), row26544 h.agree (rest t A B)⟩⟩, ⟨⟨row26550 h.agree (rest t A B), row26572 h.agree (rest t A B)⟩, ⟨row26588 h.agree (rest t A B), row26594 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26770 h.agree (rest t A B), row26771 h.agree (rest t A B)⟩, ⟨row26773 h.agree (rest t A B), row26775 h.agree (rest t A B)⟩⟩, ⟨⟨row26784 h.agree (rest t A B), row26785 h.agree (rest t A B)⟩, ⟨row26788 h.agree (rest t A B), row26789 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26801 h.agree (rest t A B), row26804 h.agree (rest t A B)⟩, ⟨row26806 h.agree (rest t A B), row26808 h.agree (rest t A B)⟩⟩, ⟨⟨row26810 h.agree (rest t A B), row26816 h.agree (rest t A B)⟩, ⟨row26960 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26961 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row26962 h.agree (rest t A B), row26970 h.agree (rest t A B)⟩, ⟨row27102 h.agree (rest t A B), row27114 h.agree (rest t A B)⟩⟩, ⟨⟨row27288 h.agree (rest t A B), row27296 h.agree (rest t A B)⟩, ⟨row27432 h.agree (rest t A B), row27634 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27684 h.agree (rest t A B), row27850 h.agree (rest t A B)⟩, ⟨row27852 h.agree (rest t A B), row27870 h.agree (rest t A B)⟩⟩, ⟨⟨row28080 h.agree (rest t A B), row28112 h.agree (rest t A B)⟩, ⟨row28302 h.agree (rest t A B), row28510 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row28512 h.agree (rest t A B), row28518 h.agree (rest t A B)⟩, ⟨row28656 h.agree (rest t A B), row28856 h.agree (rest t A B)⟩⟩, ⟨⟨row28870 h.agree (rest t A B), row29066 h.agree (rest t A B)⟩, ⟨row29070 h.agree (rest t A B), row29262 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29268 h.agree (rest t A B), row29306 h.agree (rest t A B)⟩, ⟨row29474 h.agree (rest t A B), row29500 h.agree (rest t A B)⟩⟩, ⟨⟨row29722 h.agree (rest t A B), row29732 h.agree (rest t A B)⟩, ⟨row29734 h.agree (rest t A B), row30004 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30028 h.agree (rest t A B), row30182 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row30191 h.agree (rest t A B), row30193 h.agree (rest t A B)⟩⟩, ⟨⟨row30198 h.agree (rest t A B), row30199 h.agree (rest t A B)⟩, ⟨row30203 h.agree (rest t A B), row30205 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row30206 h.agree (rest t A B), row30210 h.agree (rest t A B)⟩, ⟨row30224 h.agree (rest t A B), row30340 h.agree (rest t A B)⟩⟩, ⟨⟨row30342 h.agree (rest t A B), row30343 h.agree (rest t A B)⟩, ⟨row30362 h.agree (rest t A B), row30363 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30369 h.agree (rest t A B), row30558 h.agree (rest t A B)⟩, ⟨row30559 h.agree (rest t A B), row30560 h.agree (rest t A B)⟩⟩, ⟨⟨row30561 h.agree (rest t A B), row30563 h.agree (rest t A B)⟩, ⟨row30569 h.agree (rest t A B), row30571 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30583 h.agree (rest t A B), row30588 h.agree (rest t A B)⟩, ⟨row30596 h.agree (rest t A B), row30599 h.agree (rest t A B)⟩⟩, ⟨⟨row30605 h.agree (rest t A B), row30776 h.agree (rest t A B)⟩, ⟨row30777 h.agree (rest t A B), row30783 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30808 h.agree (rest t A B), row30809 h.agree (rest t A B)⟩, ⟨row30968 h.agree (rest t A B), row30971 h.agree (rest t A B)⟩⟩, ⟨⟨row30972 h.agree (rest t A B), row30976 h.agree (rest t A B)⟩, ⟨row30985 h.agree (rest t A B), row30990 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row30994 h.agree (rest t A B), row31004 h.agree (rest t A B)⟩, ⟨row31005 h.agree (rest t A B), row31006 h.agree (rest t A B)⟩⟩, ⟨⟨row31007 h.agree (rest t A B), row31010 h.agree (rest t A B)⟩, ⟨row31014 h.agree (rest t A B), row31015 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31158 h.agree (rest t A B), row31159 h.agree (rest t A B)⟩, ⟨row31160 h.agree (rest t A B), row31163 h.agree (rest t A B)⟩⟩, ⟨⟨row31182 h.agree (rest t A B), row31186 h.agree (rest t A B)⟩, ⟨row31204 h.agree (rest t A B), row31208 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row31209 h.agree (rest t A B), row31210 h.agree (rest t A B)⟩, ⟨row31211 h.agree (rest t A B), row31226 h.agree (rest t A B)⟩⟩, ⟨⟨row31394 h.agree (rest t A B), row31396 h.agree (rest t A B)⟩, ⟨row31397 h.agree (rest t A B), row31400 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31402 h.agree (rest t A B), row31417 h.agree (rest t A B)⟩, ⟨row31424 h.agree (rest t A B), row31426 h.agree (rest t A B)⟩⟩, ⟨⟨row31428 h.agree (rest t A B), row31430 h.agree (rest t A B)⟩, ⟨row31446 h.agree (rest t A B), row31447 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row31452 h.agree (rest t A B), row31453 h.agree (rest t A B)⟩, ⟨row31630 h.agree (rest t A B), row31631 h.agree (rest t A B)⟩⟩, ⟨⟨row31632 h.agree (rest t A B), row31647 h.agree (rest t A B)⟩, ⟨row31650 h.agree (rest t A B), row31652 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31654 h.agree (rest t A B), row31660 h.agree (rest t A B)⟩, ⟨row31666 h.agree (rest t A B), row31667 h.agree (rest t A B)⟩⟩, ⟨⟨row31668 h.agree (rest t A B), row31669 h.agree (rest t A B)⟩, ⟨row31676 h.agree (rest t A B), row31677 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row31820 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row31821 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row31830 h.agree (rest t A B), row31832 h.agree (rest t A B)⟩⟩, ⟨⟨row31960 h.agree (rest t A B), row32166 h.agree (rest t A B)⟩, ⟨row32372 h.agree (rest t A B), row32374 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32572 h.agree (rest t A B), row32774 h.agree (rest t A B)⟩, ⟨row32794 h.agree (rest t A B), row33032 h.agree (rest t A B)⟩⟩, ⟨⟨row33034 h.agree (rest t A B), row33052 h.agree (rest t A B)⟩, ⟨row33292 h.agree (rest t A B), row33302 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row33304 h.agree (rest t A B), row33492 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row33494 h.agree (rest t A B), row33496 h.agree (rest t A B)⟩⟩, ⟨⟨row33498 h.agree (rest t A B), row33510 h.agree (rest t A B)⟩, ⟨row33528 h.agree (rest t A B), row33530 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33534 h.agree (rest t A B), row33650 h.agree (rest t A B)⟩, ⟨row33652 h.agree (rest t A B), row33664 h.agree (rest t A B)⟩⟩, ⟨⟨row33688 h.agree (rest t A B), row33702 h.agree (rest t A B)⟩, ⟨row33868 h.agree (rest t A B), row33870 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row33871 h.agree (rest t A B), row33890 h.agree (rest t A B)⟩, ⟨row33891 h.agree (rest t A B), row33906 h.agree (rest t A B)⟩⟩, ⟨⟨row34086 h.agree (rest t A B), row34088 h.agree (rest t A B)⟩, ⟨row34112 h.agree (rest t A B), row34114 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34116 h.agree (rest t A B), row34278 h.agree (rest t A B)⟩, ⟨row34280 h.agree (rest t A B), row34282 h.agree (rest t A B)⟩⟩, ⟨⟨row34298 h.agree (rest t A B), row34304 h.agree (rest t A B)⟩, ⟨row34312 h.agree (rest t A B), row34314 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row34324 h.agree (rest t A B), row34468 h.agree (rest t A B)⟩, ⟨row34470 h.agree (rest t A B), row34472 h.agree (rest t A B)⟩⟩, ⟨⟨row34476 h.agree (rest t A B), row34478 h.agree (rest t A B)⟩, ⟨row34494 h.agree (rest t A B), row34496 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34500 h.agree (rest t A B), row34504 h.agree (rest t A B)⟩, ⟨row34514 h.agree (rest t A B), row34516 h.agree (rest t A B)⟩⟩, ⟨⟨row34704 h.agree (rest t A B), row34706 h.agree (rest t A B)⟩, ⟨row34708 h.agree (rest t A B), row34710 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row34712 h.agree (rest t A B), row34714 h.agree (rest t A B)⟩, ⟨row34718 h.agree (rest t A B), row34732 h.agree (rest t A B)⟩⟩, ⟨⟨row34736 h.agree (rest t A B), row34750 h.agree (rest t A B)⟩, ⟨row34752 h.agree (rest t A B), row34756 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34758 h.agree (rest t A B), row34772 h.agree (rest t A B)⟩, ⟨row34940 h.agree (rest t A B), row34942 h.agree (rest t A B)⟩⟩, ⟨⟨row34944 h.agree (rest t A B), row34946 h.agree (rest t A B)⟩, ⟨row34948 h.agree (rest t A B), row34950 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row34952 h.agree (rest t A B), row34956 h.agree (rest t A B)⟩, ⟨row34964 h.agree (rest t A B), row34966 h.agree (rest t A B)⟩⟩, ⟨⟨row34968 h.agree (rest t A B), row34974 h.agree (rest t A B)⟩, ⟨row34976 h.agree (rest t A B), row34986 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35130 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row42652 h.agree (rest t A B)⟩, ⟨row42653 h.agree (rest t A B), row42666 h.agree (rest t A B)⟩⟩, ⟨⟨row42668 h.agree (rest t A B), row42670 h.agree (rest t A B)⟩, ⟨row42688 h.agree (rest t A B), row42690 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row42808 h.agree (rest t A B), row42810 h.agree (rest t A B)⟩, ⟨row42815 h.agree (rest t A B), row42836 h.agree (rest t A B)⟩⟩, ⟨⟨row42838 h.agree (rest t A B), row42840 h.agree (rest t A B)⟩, ⟨row42842 h.agree (rest t A B), row42858 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row42860 h.agree (rest t A B), row42878 h.agree (rest t A B)⟩, ⟨row43026 h.agree (rest t A B), row43036 h.agree (rest t A B)⟩⟩, ⟨⟨row43044 h.agree (rest t A B), row43053 h.agree (rest t A B)⟩, ⟨row43216 h.agree (rest t A B), row43218 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row43254 h.agree (rest t A B), row43255 h.agree (rest t A B)⟩, ⟨row43454 h.agree (rest t A B), row43470 h.agree (rest t A B)⟩⟩, ⟨⟨row43479 h.agree (rest t A B), row43486 h.agree (rest t A B)⟩, ⟨row43642 h.agree (rest t A B), row43644 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row43646 h.agree (rest t A B), row43683 h.agree (rest t A B)⟩, ⟨row43878 h.agree (rest t A B), row43879 h.agree (rest t A B)⟩⟩, ⟨⟨row43880 h.agree (rest t A B), row43882 h.agree (rest t A B)⟩, ⟨row43884 h.agree (rest t A B), row43886 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row43888 h.agree (rest t A B), row43898 h.agree (rest t A B)⟩, ⟨row43900 h.agree (rest t A B), row43902 h.agree (rest t A B)⟩⟩, ⟨⟨row44070 h.agree (rest t A B), row44071 h.agree (rest t A B)⟩, ⟨row44072 h.agree (rest t A B), row44074 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row44078 h.agree (rest t A B), row44092 h.agree (rest t A B)⟩, ⟨row44102 h.agree (rest t A B), row44110 h.agree (rest t A B)⟩⟩, ⟨⟨row44288 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row44289 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row47391 h.agree (rest t A B), row47393 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row47406 h.agree (rest t A B), row47407 h.agree (rest t A B)⟩, ⟨row47420 h.agree (rest t A B), row47421 h.agree (rest t A B)⟩⟩, ⟨⟨row47426 h.agree (rest t A B), row47547 h.agree (rest t A B)⟩, ⟨row47549 h.agree (rest t A B), row47551 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row47555 h.agree (rest t A B), row47570 h.agree (rest t A B)⟩, ⟨row47578 h.agree (rest t A B), row47582 h.agree (rest t A B)⟩⟩, ⟨⟨row47764 h.agree (rest t A B), row47790 h.agree (rest t A B)⟩, ⟨row47791 h.agree (rest t A B), row47954 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row47992 h.agree (rest t A B), row47993 h.agree (rest t A B)⟩, ⟨row47994 h.agree (rest t A B), row47995 h.agree (rest t A B)⟩⟩, ⟨⟨row48020 h.agree (rest t A B), row48021 h.agree (rest t A B)⟩, ⟨row48190 h.agree (rest t A B), row48191 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row48212 h.agree (rest t A B), row48216 h.agree (rest t A B)⟩, ⟨row48217 h.agree (rest t A B), row48224 h.agree (rest t A B)⟩⟩, ⟨⟨row48380 h.agree (rest t A B), row48381 h.agree (rest t A B)⟩, ⟨row48382 h.agree (rest t A B), row48384 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row48410 h.agree (rest t A B), row48418 h.agree (rest t A B)⟩, ⟨row48419 h.agree (rest t A B), row48420 h.agree (rest t A B)⟩⟩, ⟨⟨row48421 h.agree (rest t A B), row48423 h.agree (rest t A B)⟩, ⟨row48617 h.agree (rest t A B), row48620 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row48622 h.agree (rest t A B), row48624 h.agree (rest t A B)⟩, ⟨row48636 h.agree (rest t A B), row48640 h.agree (rest t A B)⟩⟩, ⟨⟨row48808 h.agree (rest t A B), row48809 h.agree (rest t A B)⟩, ⟨row48811 h.agree (rest t A B), row48818 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row48822 h.agree (rest t A B), row48838 h.agree (rest t A B)⟩, ⟨row49026 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row49027 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row49028 h.agree (rest t A B), row49029 h.agree (rest t A B)⟩, ⟨row49030 h.agree (rest t A B), row49031 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row49033 h.agree (rest t A B), row49034 h.agree (rest t A B)⟩, ⟨row49036 h.agree (rest t A B), row49037 h.agree (rest t A B)⟩⟩, ⟨⟨row49038 h.agree (rest t A B), row49041 h.agree (rest t A B)⟩, ⟨row49050 h.agree (rest t A B), row49055 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row49057 h.agree (rest t A B), row49068 h.agree (rest t A B)⟩, ⟨row49184 h.agree (rest t A B), row49185 h.agree (rest t A B)⟩⟩, ⟨⟨row49192 h.agree (rest t A B), row49194 h.agree (rest t A B)⟩, ⟨row49196 h.agree (rest t A B), row49211 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row49212 h.agree (rest t A B), row49231 h.agree (rest t A B)⟩, ⟨row49235 h.agree (rest t A B), row49236 h.agree (rest t A B)⟩⟩, ⟨⟨row49237 h.agree (rest t A B), row49238 h.agree (rest t A B)⟩, ⟨row49239 h.agree (rest t A B), row49253 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row49402 h.agree (rest t A B), row49403 h.agree (rest t A B)⟩, ⟨row49405 h.agree (rest t A B), row49428 h.agree (rest t A B)⟩⟩, ⟨⟨row49429 h.agree (rest t A B), row49430 h.agree (rest t A B)⟩, ⟨row49431 h.agree (rest t A B), row49442 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row49443 h.agree (rest t A B), row49448 h.agree (rest t A B)⟩, ⟨row49449 h.agree (rest t A B), row49592 h.agree (rest t A B)⟩⟩, ⟨⟨row49593 h.agree (rest t A B), row49594 h.agree (rest t A B)⟩, ⟨row49595 h.agree (rest t A B), row49614 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row49615 h.agree (rest t A B), row49630 h.agree (rest t A B)⟩, ⟨row49631 h.agree (rest t A B), row49632 h.agree (rest t A B)⟩⟩, ⟨⟨row49633 h.agree (rest t A B), row49829 h.agree (rest t A B)⟩, ⟨row49831 h.agree (rest t A B), row49833 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row49836 h.agree (rest t A B), row49854 h.agree (rest t A B)⟩, ⟨row49855 h.agree (rest t A B), row49856 h.agree (rest t A B)⟩⟩, ⟨⟨row49857 h.agree (rest t A B), row49874 h.agree (rest t A B)⟩, ⟨row49875 h.agree (rest t A B), row50019 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row50021 h.agree (rest t A B), row50023 h.agree (rest t A B)⟩, ⟨row50025 h.agree (rest t A B), row50038 h.agree (rest t A B)⟩⟩, ⟨⟨row50056 h.agree (rest t A B), row50057 h.agree (rest t A B)⟩, ⟨row50058 h.agree (rest t A B), row50059 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row50254 h.agree (rest t A B), row50255 h.agree (rest t A B)⟩, ⟨row50256 h.agree (rest t A B), row50257 h.agree (rest t A B)⟩⟩, ⟨⟨row50258 h.agree (rest t A B), row50259 h.agree (rest t A B)⟩, ⟨row50275 h.agree (rest t A B), row50280 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row50281 h.agree (rest t A B), row50292 h.agree (rest t A B)⟩, ⟨row50297 h.agree (rest t A B), row50299 h.agree (rest t A B)⟩⟩, ⟨⟨row50446 h.agree (rest t A B), row50447 h.agree (rest t A B)⟩, ⟨row50448 h.agree (rest t A B), row50449 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row50456 h.agree (rest t A B), row50457 h.agree (rest t A B)⟩, ⟨row50459 h.agree (rest t A B), row50460 h.agree (rest t A B)⟩⟩, ⟨⟨row50461 h.agree (rest t A B), row50478 h.agree (rest t A B)⟩, ⟨row50482 h.agree (rest t A B), row50496 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row50497 h.agree (rest t A B), row50664 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row50665 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c50666 h⟩⟩, ⟨⟨c50667 h, c50668⟩, ⟨c50697 h, c50728 h⟩⟩⟩, ⟨⟨⟨c50759 h, c50760 h⟩, ⟨c50761, c50765⟩⟩, ⟨⟨c50775 h, c50776⟩, ⟨c50806 h, c50809⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c51038 h, c51069 h⟩, ⟨c51100 h, c51131 h⟩⟩, ⟨⟨c51162 h, c51178 h⟩, ⟨c51188, c51190⟩⟩⟩, ⟨⟨⟨c51192, c51193 h⟩, ⟨c51224 h, c51255 h⟩⟩, ⟨⟨c51271 h, c51272⟩, ⟨c51348 h, c51349 h⟩⟩⟩⟩, ⟨⟨⟨⟨c51350, c51364 h⟩, ⟨c51365, c51368⟩⟩, ⟨⟨c51369, c51379 h⟩, ⟨c51380 h, c51381⟩⟩⟩, ⟨⟨⟨c51410 h, c51441 h⟩, ⟨c51442 h, c51443⟩⟩, ⟨⟨c51450, c51457 h⟩, ⟨c51458, c51461⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c51462, c51472 h⟩, ⟨c51503 h, c51504 h⟩⟩, ⟨⟨c51505, c51534 h⟩, ⟨c51535 h, c51536⟩⟩⟩, ⟨⟨⟨c51537, c51538⟩, ⟨c51541, c51542⟩⟩, ⟨⟨c51545, c51547⟩, ⟨c51549, c51565 h⟩⟩⟩⟩, ⟨⟨⟨⟨c51566 h, c51569⟩, ⟨c51596 h, c51627 h⟩⟩, ⟨⟨c51628 h, c51629⟩, ⟨c51658 h, c51689 h⟩⟩⟩, ⟨⟨⟨c51690 h, c51691⟩, ⟨c51698, c51705 h⟩⟩, ⟨⟨c51706, c51720 h⟩, ⟨c51736 h, c51744⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c51751 h, c51782 h⟩, ⟨c51783 h, c51784⟩⟩, ⟨⟨c51788, c51813 h⟩, ⟨c51814 h, c51816⟩⟩⟩, ⟨⟨⟨c51906 h, c51922 h⟩, ⟨c51923, c51928⟩⟩, ⟨⟨c51937 h, c51953 h⟩, ⟨c51954, c51968 h⟩⟩⟩⟩, ⟨⟨⟨⟨c51999 h, c52030 h⟩, ⟨c52092 h, c52108 h⟩⟩, ⟨⟨c52109, c52123 h⟩, ⟨c52154 h, c52155 h⟩⟩⟩, ⟨⟨⟨c52156 h, c52157 h⟩, ⟨c52158 h, c52160 h⟩⟩, ⟨⟨c52161 h, c52164 h⟩, ⟨c52165 h, c52168 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c52169 h, c52172 h⟩, ⟨c52173 h, c52177 h⟩⟩, ⟨⟨c52178 h, c52181 h⟩, ⟨c52186 h, c52187 h⟩⟩⟩, ⟨⟨⟨c52188 h, c52189 h⟩, ⟨c52190 h, c52192 h⟩⟩, ⟨⟨c52194 h, c52195 h⟩, ⟨c52201 h, c52202⟩⟩⟩⟩, ⟨⟨⟨⟨c52230, c52233⟩, ⟨c52235, c52241⟩⟩, ⟨⟨c52243, c52246 h⟩, ⟨c52247 h, c52297⟩⟩⟩, ⟨⟨⟨c52299, c52301⟩, ⟨c52305, c52307⟩⟩, ⟨⟨c52309, c52312⟩, ⟨c52342 h, c52390⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c52418, c52419⟩, ⟨c52423, c52427⟩⟩, ⟨⟨c52431, c52434 h⟩, ⟨c52435 h, c52437⟩⟩⟩, ⟨⟨⟨c52466, c52468⟩, ⟨c52474, c52476⟩⟩, ⟨⟨c52481 h, c52532⟩, ⟨c52540, c52547⟩⟩⟩⟩, ⟨⟨⟨⟨c52577 h, c52673⟩, ⟨c52681, c52688⟩⟩, ⟨⟨c52718 h, c52719⟩, ⟨c52728, c52729⟩⟩⟩, ⟨⟨⟨c52732, c52735⟩, ⟨c52763 h, c52765 h⟩⟩, ⟨⟨c52766, c52797⟩, ⟨c52799, c52805⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c52807, c52810 h⟩, ⟨c52813, c52842⟩⟩, ⟨⟨c52844, c52850⟩, ⟨c52852, c52857 h⟩⟩⟩, ⟨⟨⟨c52954, c52985⟩, ⟨c52993, c52998 h⟩⟩, ⟨⟨c53049, c53057⟩, ⟨c53064, c53094 h⟩⟩⟩⟩, ⟨⟨⟨⟨c53707, c53711⟩, ⟨c53714, c53743⟩⟩, ⟨⟨c53747, c53751 h⟩, ⟨c53752 h, c53756⟩⟩⟩, ⟨⟨⟨c53761, c53792⟩, ⟨c53798 h, c53801⟩⟩, ⟨⟨c53808, c53836⟩, ⟨c53837, c53845 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c53850, c53855⟩, ⟨c53883, c53893 h⟩⟩, ⟨⟨c53942, c53949⟩, ⟨c53978, c53986 h⟩⟩⟩, ⟨⟨c54226, c54231⟩, ⟨c54262, c54268 h⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble35616
