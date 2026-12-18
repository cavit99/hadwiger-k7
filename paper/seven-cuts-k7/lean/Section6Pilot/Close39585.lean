import Section6Pilot.Attach39585
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.Batch29
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39585
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39585 Attach39585 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  if k < 1064 then
    if k < 992 then
      match k with
      | 881 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,6⟩
      | 896 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩
      | 899 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩
      | 902 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩
      | 917 => TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩
      | 923 => TradeIndex.Chosen (family G t B) (family G t A) ⟨1,2,4,6⟩
      | 929 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩
      | 932 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩
      | 933 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 4
      | 934 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 5
      | 935 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩
      | 938 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩
      | 939 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 4
      | 940 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 5
      | 941 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,3,6⟩
      | 944 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,1⟩
      | 947 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,6⟩
      | 950 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,1⟩
      | 953 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩
      | 956 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩
      | 959 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩
      | 960 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 0
      | 961 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 4
      | 962 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩
      | 974 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩
      | 977 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,6⟩
      | 980 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,1⟩
      | 983 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,6⟩
      | 986 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,1⟩
      | 989 => TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩
      | 990 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 0
      | 991 => TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 5
      | _ => False
    else
      match k with
      | 992 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩
      | 995 => TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩
      | 996 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0
      | 997 => TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5
      | 998 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩
      | 1001 => endFull t A B {0,2,4} {1,3,6} 5 1
      | 1008 => ordFull t A {0,2,4} {1,3,6} 5 3
      | 1009 => ordFull t A {0,2,4} {1,3,6} 5 6
      | 1010 => endFull t B A {0,2,4} {1,3,6} 5 1
      | 1011 => endC1 t A {0,2,4} {1,3,6} 5 1
      | 1012 => endC2 t B A {0,2,4} {1,3,6} 5 1 0
      | 1013 => endC2 t B A {0,2,4} {1,3,6} 5 1 2
      | 1014 => endC2 t B A {0,2,4} {1,3,6} 5 1 4
      | 1015 => False
      | 1016 => endC3b t B A {0,2,4} {1,3,6} 5 1
      | 1017 => ordFull t B {0,2,4} {1,3,6} 5 3
      | 1018 => ordFull t B {0,2,4} {1,3,6} 5 6
      | 1019 => ordFull t A {1,3,6} {0,2,4} 5 0
      | 1020 => endFull t A B {1,3,6} {0,2,4} 5 2
      | 1027 => ordFull t A {1,3,6} {0,2,4} 5 4
      | 1028 => ordFull t B {1,3,6} {0,2,4} 5 0
      | 1029 => endFull t B A {1,3,6} {0,2,4} 5 2
      | 1036 => ordFull t B {1,3,6} {0,2,4} 5 4
      | 1037 => ordFull t A {0,2,4} {3,5,6} 1 3
      | 1038 => endFull t A B {0,2,4} {3,5,6} 1 5
      | 1045 => ordFull t A {0,2,4} {3,5,6} 1 6
      | 1046 => ordFull t B {0,2,4} {3,5,6} 1 3
      | 1047 => endFull t B A {0,2,4} {3,5,6} 1 5
      | 1054 => ordFull t B {0,2,4} {3,5,6} 1 6
      | 1055 => ordFull t A {3,5,6} {0,2,4} 1 2
      | 1056 => ordFull t B {3,5,6} {0,2,4} 1 2
      | 1057 => endFull t A B {0,3,5} {1,2,6} 4 1
      | _ => False
  else
    if k < 1141 then
      match k with
      | 1064 => ordFull t A {0,3,5} {1,2,6} 4 2
      | 1065 => ordFull t A {0,3,5} {1,2,6} 4 6
      | 1066 => endFull t B A {0,3,5} {1,2,6} 4 1
      | 1073 => ordFull t B {0,3,5} {1,2,6} 4 2
      | 1074 => ordFull t B {0,3,5} {1,2,6} 4 6
      | 1075 => ordFull t A {1,2,6} {0,3,5} 4 0
      | 1076 => endFull t A B {1,2,6} {0,3,5} 4 3
      | 1083 => ordFull t A {1,2,6} {0,3,5} 4 5
      | 1084 => ordFull t B {1,2,6} {0,3,5} 4 0
      | 1085 => endFull t B A {1,2,6} {0,3,5} 4 3
      | 1092 => ordFull t B {1,2,6} {0,3,5} 4 5
      | 1093 => ordFull t A {0,4,5} {1,2,6} 3 1
      | 1094 => endFull t A B {0,4,5} {1,2,6} 3 2
      | 1101 => ordFull t A {0,4,5} {1,2,6} 3 6
      | 1102 => ordFull t B {0,4,5} {1,2,6} 3 1
      | 1103 => endFull t B A {0,4,5} {1,2,6} 3 2
      | 1110 => ordFull t B {0,4,5} {1,2,6} 3 6
      | 1111 => ordFull t A {1,2,6} {0,4,5} 3 0
      | 1112 => endFull t A B {1,2,6} {0,4,5} 3 4
      | 1113 => endC1 t B {1,2,6} {0,4,5} 3 4
      | 1114 => endC2 t A B {1,2,6} {0,4,5} 3 4 1
      | 1115 => endC2 t A B {1,2,6} {0,4,5} 3 4 2
      | 1116 => endC2 t A B {1,2,6} {0,4,5} 3 4 6
      | 1117 => False
      | 1118 => endC3b t A B {1,2,6} {0,4,5} 3 4
      | 1119 => ordFull t A {1,2,6} {0,4,5} 3 5
      | 1120 => ordFull t B {1,2,6} {0,4,5} 3 0
      | 1121 => endFull t B A {1,2,6} {0,4,5} 3 4
      | 1128 => ordFull t B {1,2,6} {0,4,5} 3 5
      | 1138 => ordFull t B {0,3,5} {2,4,6} 1 2
      | 1139 => endFull t B A {0,3,5} {2,4,6} 1 4
      | 1140 => endC1 t A {0,3,5} {2,4,6} 1 4
      | _ => False
    else
      match k with
      | 1141 => endC2 t B A {0,3,5} {2,4,6} 1 4 0
      | 1142 => endC2 t B A {0,3,5} {2,4,6} 1 4 3
      | 1143 => endC2 t B A {0,3,5} {2,4,6} 1 4 5
      | 1144 => False
      | 1145 => endC3b t B A {0,3,5} {2,4,6} 1 4
      | 1146 => ordFull t B {0,3,5} {2,4,6} 1 6
      | 1147 => ordFull t A {2,4,6} {0,3,5} 1 3
      | 1148 => ordFull t B {2,4,6} {0,3,5} 1 3
      | 1149 => ordFull t A {0,4,5} {1,3,6} 2 1
      | 1150 => endFull t A B {0,4,5} {1,3,6} 2 3
      | 1151 => endC1 t B {0,4,5} {1,3,6} 2 3
      | 1152 => endC2 t A B {0,4,5} {1,3,6} 2 3 0
      | 1153 => endC2 t A B {0,4,5} {1,3,6} 2 3 4
      | 1154 => endC2 t A B {0,4,5} {1,3,6} 2 3 5
      | 1155 => False
      | 1156 => endC3b t A B {0,4,5} {1,3,6} 2 3
      | 1157 => ordFull t A {0,4,5} {1,3,6} 2 6
      | 1158 => ordFull t B {0,4,5} {1,3,6} 2 1
      | 1159 => endFull t B A {0,4,5} {1,3,6} 2 3
      | 1166 => ordFull t B {0,4,5} {1,3,6} 2 6
      | 1167 => ordFull t A {1,3,6} {0,4,5} 2 0
      | 1168 => ordFull t A {1,3,6} {0,4,5} 2 4
      | 1169 => endFull t A B {1,3,6} {0,4,5} 2 5
      | 1176 => ordFull t B {1,3,6} {0,4,5} 2 0
      | 1177 => ordFull t B {1,3,6} {0,4,5} 2 4
      | 1178 => endFull t B A {1,3,6} {0,4,5} 2 5
      | 1179 => endC1 t A {1,3,6} {0,4,5} 2 5
      | 1180 => endC2 t B A {1,3,6} {0,4,5} 2 5 1
      | 1181 => endC2 t B A {1,3,6} {0,4,5} 2 5 3
      | 1182 => endC2 t B A {1,3,6} {0,4,5} 2 5 6
      | 1183 => False
      | 1184 => endC3b t B A {1,3,6} {0,4,5} 2 5
      | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach39585.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 160) (hid : (if rev then 160 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 160 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach39585.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 160) (hid : (if rev then 160 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 160 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach39585.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 160) (hid : (if rev then 160 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 160 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach39585.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 160)
    (hid : (if rev then 160 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 160 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach39585.val Selector.valuation
  rw [show (if rev then 160 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 160)
    (hid : (if rev then 160 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach39585.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (160 + k + 1) := by
  unfold v Attach39585.val Selector.valuation
  have hlen : 160 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,3,5,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 896 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,4,2,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 896 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,5,4⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,4,2,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

private theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨1,2,4,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

private theorem aux923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 923 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨1,2,4,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 923 (by decide)]
  rfl

private theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

private theorem aux932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 932 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 932 (by decide)]
  rfl

private theorem aux933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 933 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 933 (by decide)]
  rfl

private theorem aux934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 934 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 934 (by decide)]
  rfl

private theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

private theorem aux938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 938 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 938 (by decide)]
  rfl

private theorem aux939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 939 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 939 (by decide)]
  rfl

private theorem aux940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 940 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 940 (by decide)]
  rfl

private theorem aux941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 941 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,3,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 941 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,1⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 947 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 947 (by decide)]
  rfl

private theorem aux950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 950 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,1⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 950 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 956 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 956 (by decide)]
  rfl

private theorem aux959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 959 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 959 (by decide)]
  rfl

private theorem aux960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 960 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 960 (by decide)]
  rfl

private theorem aux961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 961 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 961 (by decide)]
  rfl

private theorem aux962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 962 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 962 (by decide)]
  rfl

private theorem aux974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 974 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,2,1,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 974 (by decide)]
  rfl

private theorem aux977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 977 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 977 (by decide)]
  rfl

private theorem aux980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 980 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,1⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 980 (by decide)]
  rfl

private theorem aux983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 983 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,6⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 983 (by decide)]
  rfl

private theorem aux986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 986 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,1⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 986 (by decide)]
  rfl

private theorem aux989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 989 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨5,0,2,4⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 989 (by decide)]
  rfl

private theorem aux990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 990 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 990 (by decide)]
  rfl

private theorem aux991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 991 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨5,0,2,4⟩ 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 991 (by decide)]
  rfl

private theorem aux992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 992 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,4,5,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 992 (by decide)]
  rfl

private theorem aux995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 995 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨5,0,2,4⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 995 (by decide)]
  rfl

private theorem aux996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 996 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 996 (by decide)]
  rfl

private theorem aux997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 997 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨5,0,2,4⟩ 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 997 (by decide)]
  rfl

private theorem aux998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 998 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,4,5,0⟩ := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 998 (by decide)]
  rfl

private theorem aux1001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1001 ↔ endFull t A B {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1001 (by decide)]
  rfl

private theorem aux1008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1008 ↔ ordFull t A {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1008 (by decide)]
  rfl

private theorem aux1009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1009 ↔ ordFull t A {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1009 (by decide)]
  rfl

private theorem aux1010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1010 ↔ endFull t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1010 (by decide)]
  rfl

private theorem aux1011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1011 ↔ endC1 t A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1011 (by decide)]
  rfl

private theorem aux1012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1012 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1012 (by decide)]
  rfl

private theorem aux1013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1013 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1013 (by decide)]
  rfl

private theorem aux1014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1014 ↔ endC2 t B A {0,2,4} {1,3,6} 5 1 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1014 (by decide)]
  rfl

private theorem aux1015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1015 ↔ False := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1015 (by decide)]
  rfl

private theorem aux1016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1016 ↔ endC3b t B A {0,2,4} {1,3,6} 5 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1016 (by decide)]
  rfl

private theorem aux1017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1017 ↔ ordFull t B {0,2,4} {1,3,6} 5 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1017 (by decide)]
  rfl

private theorem aux1018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1018 ↔ ordFull t B {0,2,4} {1,3,6} 5 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1018 (by decide)]
  rfl

private theorem aux1019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1019 ↔ ordFull t A {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1019 (by decide)]
  rfl

private theorem aux1020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1020 ↔ endFull t A B {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1020 (by decide)]
  rfl

private theorem aux1027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1027 ↔ ordFull t A {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1027 (by decide)]
  rfl

private theorem aux1028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1028 ↔ ordFull t B {1,3,6} {0,2,4} 5 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1028 (by decide)]
  rfl

private theorem aux1029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1029 ↔ endFull t B A {1,3,6} {0,2,4} 5 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1029 (by decide)]
  rfl

private theorem aux1036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1036 ↔ ordFull t B {1,3,6} {0,2,4} 5 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1036 (by decide)]
  rfl

private theorem aux1037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1037 ↔ ordFull t A {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1037 (by decide)]
  rfl

private theorem aux1038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1038 ↔ endFull t A B {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1038 (by decide)]
  rfl

private theorem aux1045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1045 ↔ ordFull t A {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1045 (by decide)]
  rfl

private theorem aux1046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1046 ↔ ordFull t B {0,2,4} {3,5,6} 1 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1046 (by decide)]
  rfl

private theorem aux1047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1047 ↔ endFull t B A {0,2,4} {3,5,6} 1 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1047 (by decide)]
  rfl

private theorem aux1054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1054 ↔ ordFull t B {0,2,4} {3,5,6} 1 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1054 (by decide)]
  rfl

private theorem aux1055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1055 ↔ ordFull t A {3,5,6} {0,2,4} 1 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1055 (by decide)]
  rfl

private theorem aux1056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1056 ↔ ordFull t B {3,5,6} {0,2,4} 1 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1056 (by decide)]
  rfl

private theorem aux1057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1057 ↔ endFull t A B {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1057 (by decide)]
  rfl

private theorem aux1064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1064 ↔ ordFull t A {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1064 (by decide)]
  rfl

private theorem aux1065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1065 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1065 (by decide)]
  rfl

private theorem aux1066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1066 ↔ endFull t B A {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1066 (by decide)]
  rfl

private theorem aux1073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1073 ↔ ordFull t B {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1073 (by decide)]
  rfl

private theorem aux1074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1074 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1074 (by decide)]
  rfl

private theorem aux1075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1075 ↔ ordFull t A {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1075 (by decide)]
  rfl

private theorem aux1076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1076 ↔ endFull t A B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1076 (by decide)]
  rfl

private theorem aux1083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1083 ↔ ordFull t A {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1083 (by decide)]
  rfl

private theorem aux1084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1084 ↔ ordFull t B {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1084 (by decide)]
  rfl

private theorem aux1085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1085 ↔ endFull t B A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1085 (by decide)]
  rfl

private theorem aux1092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1092 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1092 (by decide)]
  rfl

private theorem aux1093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1093 ↔ ordFull t A {0,4,5} {1,2,6} 3 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1093 (by decide)]
  rfl

private theorem aux1094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1094 ↔ endFull t A B {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1094 (by decide)]
  rfl

private theorem aux1101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1101 ↔ ordFull t A {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1101 (by decide)]
  rfl

private theorem aux1102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1102 ↔ ordFull t B {0,4,5} {1,2,6} 3 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1102 (by decide)]
  rfl

private theorem aux1103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1103 ↔ endFull t B A {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1103 (by decide)]
  rfl

private theorem aux1110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1110 ↔ ordFull t B {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1110 (by decide)]
  rfl

private theorem aux1111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1111 ↔ ordFull t A {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1111 (by decide)]
  rfl

private theorem aux1112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1112 ↔ endFull t A B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1112 (by decide)]
  rfl

private theorem aux1113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1113 ↔ endC1 t B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1113 (by decide)]
  rfl

private theorem aux1114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1114 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1114 (by decide)]
  rfl

private theorem aux1115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1115 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1115 (by decide)]
  rfl

private theorem aux1116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1116 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1116 (by decide)]
  rfl

private theorem aux1117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1117 ↔ False := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1117 (by decide)]
  rfl

private theorem aux1118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1118 ↔ endC3b t A B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1118 (by decide)]
  rfl

private theorem aux1119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1119 ↔ ordFull t A {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1119 (by decide)]
  rfl

private theorem aux1120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1120 ↔ ordFull t B {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1120 (by decide)]
  rfl

private theorem aux1121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1121 ↔ endFull t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1121 (by decide)]
  rfl

private theorem aux1128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1128 ↔ ordFull t B {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1128 (by decide)]
  rfl

private theorem aux1138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1138 ↔ ordFull t B {0,3,5} {2,4,6} 1 2 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1138 (by decide)]
  rfl

private theorem aux1139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1139 ↔ endFull t B A {0,3,5} {2,4,6} 1 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1139 (by decide)]
  rfl

private theorem aux1140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1140 ↔ endC1 t A {0,3,5} {2,4,6} 1 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1140 (by decide)]
  rfl

private theorem aux1141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1141 ↔ endC2 t B A {0,3,5} {2,4,6} 1 4 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1141 (by decide)]
  rfl

private theorem aux1142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1142 ↔ endC2 t B A {0,3,5} {2,4,6} 1 4 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1142 (by decide)]
  rfl

private theorem aux1143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1143 ↔ endC2 t B A {0,3,5} {2,4,6} 1 4 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1143 (by decide)]
  rfl

private theorem aux1144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1144 ↔ False := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1144 (by decide)]
  rfl

private theorem aux1145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1145 ↔ endC3b t B A {0,3,5} {2,4,6} 1 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1145 (by decide)]
  rfl

private theorem aux1146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1146 ↔ ordFull t B {0,3,5} {2,4,6} 1 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1146 (by decide)]
  rfl

private theorem aux1147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1147 ↔ ordFull t A {2,4,6} {0,3,5} 1 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1147 (by decide)]
  rfl

private theorem aux1148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1148 ↔ ordFull t B {2,4,6} {0,3,5} 1 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1148 (by decide)]
  rfl

private theorem aux1149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1149 ↔ ordFull t A {0,4,5} {1,3,6} 2 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1149 (by decide)]
  rfl

private theorem aux1150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1150 ↔ endFull t A B {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1150 (by decide)]
  rfl

private theorem aux1151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1151 ↔ endC1 t B {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1151 (by decide)]
  rfl

private theorem aux1152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1152 ↔ endC2 t A B {0,4,5} {1,3,6} 2 3 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1152 (by decide)]
  rfl

private theorem aux1153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1153 ↔ endC2 t A B {0,4,5} {1,3,6} 2 3 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1153 (by decide)]
  rfl

private theorem aux1154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1154 ↔ endC2 t A B {0,4,5} {1,3,6} 2 3 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1154 (by decide)]
  rfl

private theorem aux1155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1155 ↔ False := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1155 (by decide)]
  rfl

private theorem aux1156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1156 ↔ endC3b t A B {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1156 (by decide)]
  rfl

private theorem aux1157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1157 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1157 (by decide)]
  rfl

private theorem aux1158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1158 ↔ ordFull t B {0,4,5} {1,3,6} 2 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1158 (by decide)]
  rfl

private theorem aux1159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1159 ↔ endFull t B A {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1159 (by decide)]
  rfl

private theorem aux1166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1166 ↔ ordFull t B {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1166 (by decide)]
  rfl

private theorem aux1167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1167 ↔ ordFull t A {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1167 (by decide)]
  rfl

private theorem aux1168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1168 ↔ ordFull t A {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1168 (by decide)]
  rfl

private theorem aux1169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1169 ↔ endFull t A B {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1169 (by decide)]
  rfl

private theorem aux1176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1176 ↔ ordFull t B {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1176 (by decide)]
  rfl

private theorem aux1177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1177 ↔ ordFull t B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1177 (by decide)]
  rfl

private theorem aux1178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1178 ↔ endFull t B A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1178 (by decide)]
  rfl

private theorem aux1179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1179 ↔ endC1 t A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1179 (by decide)]
  rfl

private theorem aux1180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1180 ↔ endC2 t B A {1,3,6} {0,4,5} 2 5 1 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1180 (by decide)]
  rfl

private theorem aux1181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1181 ↔ endC2 t B A {1,3,6} {0,4,5} 2 5 3 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1181 (by decide)]
  rfl

private theorem aux1182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1182 ↔ endC2 t B A {1,3,6} {0,4,5} 2 5 6 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1182 (by decide)]
  rfl

private theorem aux1183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1183 ↔ False := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1183 (by decide)]
  rfl

private theorem aux1184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1184 ↔ endC3b t B A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach39585.val Selector.valuation
  rw [Membership.selector 1184 (by decide)]
  rfl

private theorem c42744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c42745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 2 → ¬ v t A B 16 → ¬ v t A B 1 → ¬ v t A B 881 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,3,5,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux881.mpr h3)

private theorem c42748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 93 94 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨1,3,5,6⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux881.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c42775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 162 → ¬ v t A B 176 → ¬ v t A B 163 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,5,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 1 162 [0, 1, 0, 1, 0, 2, 2] (TradeIndex.face ⟨1,3,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 15 176 [0, 1, 0, 2, 0, 3, 3] (TradeIndex.face ⟨1,3,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 2 163 [0, 1, 0, 1, 0, 2, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,5,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c42806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 4 → ¬ v t A B 106 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 105 106 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c42822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 88 → ¬ v t A B 896 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 87 88 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux896.mpr h3)

private theorem c42824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 152 153 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨5,4,2,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux896.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c42825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 150 151 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux896.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c42828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 22 23 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨5,4,2,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux896.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c42829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 1, 0, 2, 3, 3, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux896.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c42837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 164 → ¬ v t A B 266 → ¬ v t A B 167 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 3 164 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 105 266 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 6 167 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c42838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 164 → ¬ v t A B 266 → ¬ v t A B 161 → ¬ v t A B 899 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,5,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 3 164 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 105 266 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 161 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,0,5,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux899.mpr h3)

private theorem c42844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 183 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 22 183 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,5,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux899.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c42853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 164 → ¬ v t A B 167 → ¬ v t A B 248 → ¬ v t A B 902 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,4,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 3 164 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 6 167 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 87 248 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,4,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux902.mpr h3)

private theorem c42856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 902 → ¬ v t A B 311 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 150 311 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨5,4,2,0⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux902.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c42938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 32 → ¬ v t A B 77 → ¬ v t A B 33 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 31 32 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 32 33 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c42939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 32 → ¬ v t A B 77 → ¬ v t A B 31 → ¬ v t A B 917 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,2,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 31 32 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux917.mpr h3)

private theorem c42940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 32 33 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.paint ⟨1,2,4,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux917.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c42969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 192 → ¬ v t A B 237 → ¬ v t A B 193 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 31 192 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 76 237 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 32 193 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c42970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 192 → ¬ v t A B 237 → ¬ v t A B 191 → ¬ v t A B 923 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 31 192 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 76 237 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 30 191 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux923.mpr h3)

private theorem c42971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 923 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 32 193 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.paint ⟨1,2,4,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux923.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 34 → ¬ v t A B 59 → ¬ v t A B 37 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 58 59 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 36 37 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 34 → ¬ v t A B 59 → ¬ v t A B 31 → ¬ v t A B 929 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 58 59 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux929.mpr h3)

private theorem c43002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 37 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 36 37 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux929.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 83 84 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux929.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 79 80 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux929.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c43016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 34 → ¬ v t A B 37 → ¬ v t A B 41 → ¬ v t A B 932 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 36 37 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux932.mpr h3)

private theorem c43018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 151 152 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux932.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 150 151 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux932.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c43020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 61 62 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux932.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c43022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 80 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 79 80 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux932.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c43023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 79 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 78 79 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux932.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c43024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 35 36 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux932.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c43026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 50 51 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux933.mp p).1)

private theorem c43028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 46 47 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux934.mp p).1)

private theorem c43030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 933 → ¬ v t A B 934 → ¬ v t A B 201 → False := by
  intro p n0 n1 nb
  rcases (aux932.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 40 201 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux933.mpr hp)
  · exact n1 (aux934.mpr hq)

private theorem c43031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 194 → ¬ v t A B 219 → ¬ v t A B 197 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 33 194 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 58 219 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 36 197 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 194 → ¬ v t A B 219 → ¬ v t A B 191 → ¬ v t A B 935 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 33 194 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 58 219 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 30 191 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux935.mpr h3)

private theorem c43034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 244 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 83 244 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux935.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 240 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 79 240 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux935.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c43047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 194 → ¬ v t A B 197 → ¬ v t A B 201 → ¬ v t A B 938 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 33 194 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 36 197 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 40 201 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux938.mpr h3)

private theorem c43048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 219 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 58 219 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux938.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 312 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 151 312 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux938.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 311 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 150 311 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux938.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c43051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 222 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 61 222 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux938.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c43053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 240 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 79 240 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux938.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c43055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 196 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 35 196 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux938.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c43057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 50 211 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux939.mp p).1)

private theorem c43059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 207 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 46 207 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux940.mp p).1)

private theorem c43061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 939 → ¬ v t A B 940 → ¬ v t A B 41 → False := by
  intro p n0 n1 nb
  rcases (aux938.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux939.mpr hp)
  · exact n1 (aux940.mpr hq)

private theorem c43070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 42 → ¬ v t A B 117 → ¬ v t A B 43 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 116 117 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 42 → ¬ v t A B 117 → ¬ v t A B 41 → ¬ v t A B 941 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 116 117 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨2,1,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux941.mpr h3)

private theorem c43072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux941.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 61 62 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux941.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c43077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 59 60 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux941.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 52 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 51 52 [0, 1, 1, 2, 3, 0, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux941.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c43086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 42 → ¬ v t A B 43 → ¬ v t A B 88 → ¬ v t A B 944 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,2,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 87 88 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux944.mpr h3)

private theorem c43087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 116 117 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.paint ⟨3,6,2,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux944.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 125 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 124 125 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨3,6,2,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux944.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c43092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 59 60 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,2,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux944.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 202 → ¬ v t A B 277 → ¬ v t A B 203 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 41 202 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 116 277 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 42 203 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 202 → ¬ v t A B 277 → ¬ v t A B 201 → ¬ v t A B 947 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 41 202 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 116 277 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨2,1,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 40 201 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux947.mpr h3)

private theorem c43103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 42 203 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux947.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 222 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 61 222 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux947.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c43105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 53 214 [0, 1, 1, 2, 3, 0, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux947.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c43107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 202 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 41 202 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux947.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c43108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 220 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 59 220 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux947.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 202 → ¬ v t A B 203 → ¬ v t A B 248 → ¬ v t A B 950 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 41 202 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 42 203 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,2,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 87 248 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux950.mpr h3)

private theorem c43119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 313 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 152 313 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨3,6,2,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux950.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c43123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 220 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 59 220 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,2,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux950.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 212 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 51 212 [0, 1, 1, 2, 3, 0, 2] (TradeIndex.paint ⟨3,6,2,1⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux950.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c43132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 44 → ¬ v t A B 55 → ¬ v t A B 47 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 54 55 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 46 47 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 44 → ¬ v t A B 55 → ¬ v t A B 41 → ¬ v t A B 953 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 54 55 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux953.mpr h3)

private theorem c43136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 122 123 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux953.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c43140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 118 119 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux953.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c43148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 44 → ¬ v t A B 47 → ¬ v t A B 31 → ¬ v t A B 956 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 46 47 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux956.mpr h3)

private theorem c43149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 54 55 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux956.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 147 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 146 147 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux956.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux956.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c43163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 204 → ¬ v t A B 215 → ¬ v t A B 207 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 43 204 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 54 215 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 46 207 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 204 → ¬ v t A B 215 → ¬ v t A B 201 → ¬ v t A B 959 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 43 204 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 54 215 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 40 201 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux959.mpr h3)

private theorem c43166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 284 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 123 284 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux959.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 283 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 122 283 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux959.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c43170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 280 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 119 280 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux959.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c43171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 279 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 118 279 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux959.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c43174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 219 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 58 219 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.armFace ⟨4,0,3,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux960.mp p).1)

private theorem c43176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 211 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 50 211 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,0,3,5⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux961.mp p).1)

private theorem c43178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 960 → ¬ v t A B 961 → ¬ v t A B 41 → False := by
  intro p n0 n1 nb
  rcases (aux959.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux961.mpr hp)
  · exact n0 (aux960.mpr hq)

private theorem c43179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 204 → ¬ v t A B 207 → ¬ v t A B 191 → ¬ v t A B 962 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 43 204 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 46 207 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 30 191 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux962.mpr h3)

private theorem c43180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 962 → ¬ v t A B 215 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 54 215 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux962.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 45 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 120 121 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 44 45 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c43196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 205 → ¬ v t A B 281 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 120 281 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 44 205 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c43229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 228 → ¬ v t A B 230 → ¬ v t A B 235 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,6,2,4⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 67 228 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨1,6,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 69 230 [0, 1, 2, 0, 2, 0, 3] (TradeIndex.face ⟨1,6,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 74 235 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨1,6,2,4⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 228 → ¬ v t A B 235 → ¬ v t A B 229 → ¬ v t A B 974 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,2,1,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 67 228 [0, 1, 2, 0, 2, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 74 235 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.face ⟨4,2,1,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 68 229 [0, 1, 2, 0, 2, 0, 2] (TradeIndex.face ⟨4,2,1,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux974.mpr h3)

private theorem c43247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 295 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 134 295 [0, 1, 2, 3, 2, 3, 4] (TradeIndex.paint ⟨4,2,1,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux974.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c43251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 292 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 131 292 [0, 1, 2, 3, 2, 3, 1] (TradeIndex.paint ⟨4,2,1,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux974.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 89 → ¬ v t A B 116 → ¬ v t A B 90 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 88 89 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 89 90 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 89 → ¬ v t A B 116 → ¬ v t A B 88 → ¬ v t A B 977 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 88 89 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 87 88 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux977.mpr h3)

private theorem c43267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 977 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 106 107 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨3,1,2,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux977.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 89 → ¬ v t A B 90 → ¬ v t A B 41 → ¬ v t A B 980 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 88 89 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 89 90 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,3,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux980.mpr h3)

private theorem c43277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux980.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 151 152 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux980.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c43279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 141 142 [0, 1, 2, 3, 4, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux980.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c43280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 123 124 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux980.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c43282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 106 107 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux980.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 102 103 [0, 1, 2, 1, 3, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux980.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c43291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 249 → ¬ v t A B 276 → ¬ v t A B 250 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 88 249 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 115 276 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 89 250 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 249 → ¬ v t A B 276 → ¬ v t A B 248 → ¬ v t A B 983 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 88 249 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 115 276 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 87 248 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux983.mpr h3)

private theorem c43298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 267 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 106 267 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨3,1,2,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux983.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 252 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 91 252 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,2,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux983.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c43307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 249 → ¬ v t A B 250 → ¬ v t A B 201 → ¬ v t A B 986 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 88 249 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 89 250 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,3,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 40 201 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux986.mpr h3)

private theorem c43309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 986 → ¬ v t A B 312 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 151 312 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux986.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c43313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 986 → ¬ v t A B 267 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 106 267 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux986.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c43315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 986 → ¬ v t A B 252 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 91 252 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux986.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c43322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 95 → ¬ v t A B 98 → ¬ v t A B 102 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 94 95 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 97 98 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 95 → ¬ v t A B 98 → ¬ v t A B 88 → ¬ v t A B 989 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 94 95 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 97 98 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 87 88 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux989.mpr h3)

private theorem c43325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 989 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 142 143 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux989.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 989 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 140 141 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux989.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c43329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 989 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 129 130 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux989.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c43330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 989 → ¬ v t A B 128 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 127 128 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux989.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c43333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 990 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 105 106 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux990.mp p).1)

private theorem c43335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 90 91 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux991.mp p).1)

private theorem c43337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 989 → ¬ v t A B 990 → ¬ v t A B 991 → ¬ v t A B 248 → False := by
  intro p n0 n1 nb
  rcases (aux989.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 87 248 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux991.mpr hp)
  · exact n0 (aux990.mpr hq)

private theorem c43338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 95 → ¬ v t A B 102 → ¬ v t A B 1 → ¬ v t A B 992 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 94 95 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux992.mpr h3)

private theorem c43340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 137 138 [0, 1, 2, 3, 2, 4, 3] (TradeIndex.paint ⟨2,4,5,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux992.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 255 → ¬ v t A B 258 → ¬ v t A B 262 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,5,2,4⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 94 255 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 97 258 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨0,5,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 101 262 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face (TradeIndex.rev ⟨0,5,2,4⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c43354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 255 → ¬ v t A B 258 → ¬ v t A B 248 → ¬ v t A B 995 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨5,0,2,4⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 94 255 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 97 258 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 87 248 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux995.mpr h3)

private theorem c43356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 995 → ¬ v t A B 303 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 142 303 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux995.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c43357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 995 → ¬ v t A B 301 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 140 301 [0, 1, 2, 3, 4, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux995.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c43360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 995 → ¬ v t A B 290 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 129 290 [0, 1, 2, 3, 2, 0, 3] (TradeIndex.paint ⟨5,0,2,4⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux995.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c43361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 995 → ¬ v t A B 288 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 127 288 [0, 1, 2, 3, 2, 0, 1] (TradeIndex.paint ⟨5,0,2,4⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux995.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c43364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 996 → ¬ v t A B 266 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 105 266 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux996.mp p).1)

private theorem c43366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 251 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 90 251 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨5,0,2,4⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux997.mp p).1)

private theorem c43368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 995 → ¬ v t A B 996 → ¬ v t A B 997 → ¬ v t A B 88 → False := by
  intro p n0 n1 nb
  rcases (aux995.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 87 88 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨5,0,2,4⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux997.mpr hp)
  · exact n0 (aux996.mpr hq)

private theorem c43369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 255 → ¬ v t A B 262 → ¬ v t A B 161 → ¬ v t A B 998 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,4,5,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 94 255 [0, 1, 2, 1, 2, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 101 262 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 161 [0, 1, 0, 1, 0, 2, 1] (TradeIndex.face ⟨2,4,5,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux998.mpr h3)

private theorem c43370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 998 → ¬ v t A B 258 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 97 258 [0, 1, 2, 1, 2, 3, 1] (TradeIndex.paint ⟨2,4,5,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux998.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c43384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 96 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 128 129 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,5⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 95 96 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c43386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 256 → ¬ v t A B 289 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 128 289 [0, 1, 2, 3, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,5⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 95 256 [0, 1, 2, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,0,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c43390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1 → ¬ v t A B 98 → ¬ v t A B 7 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 97 6 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c43391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 161 → ¬ v t A B 258 → ¬ v t A B 167 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    160 0 97 6 {1,3,6} {0,2,4} 5 2 0 4
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 0, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 2, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c43394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 31 → ¬ v t A B 75 → ¬ v t A B 33 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 30 74 32 {0,3,5} {1,2,6} 4 1 2 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c43397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 191 → ¬ v t A B 215 → ¬ v t A B 197 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    160 30 54 36 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c43398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 41 → ¬ v t A B 116 → ¬ v t A B 43 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 40 115 42 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c43399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 201 → ¬ v t A B 276 → ¬ v t A B 203 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    160 40 115 42 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c43400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 41 → ¬ v t A B 59 → ¬ v t A B 47 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 40 58 46 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c43401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 201 → ¬ v t A B 219 → ¬ v t A B 207 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    160 40 58 46 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c43404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 88 → ¬ v t A B 117 → ¬ v t A B 90 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 87 116 89 {0,4,5} {1,3,6} 2 3 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 3] rfl (by decide +kernel))

private theorem c43405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 248 → ¬ v t A B 277 → ¬ v t A B 250 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    160 87 116 89 {0,4,5} {1,3,6} 2 3 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 3] rfl (by decide +kernel))

private theorem c43406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 88 → ¬ v t A B 106 → ¬ v t A B 102 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 87 105 101 {1,3,6} {0,4,5} 2 5 0 4
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 0, 1] rfl (by decide +kernel))

private theorem c43407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 248 → ¬ v t A B 266 → ¬ v t A B 262 → False := by
  unfold v Attach39585.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    160 87 105 101 {1,3,6} {0,4,5} 2 5 0 4
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 0, 1] rfl (by decide +kernel))

private theorem c43408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1001 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := (aux1001.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 14 15 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1008 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux1008.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 97 98 (by decide) rfl [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1008 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux1008.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1008 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux1008.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 122 123 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1008 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux1008.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 98 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 97 98 (by decide) rfl [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 94 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 93 94 (by decide) rfl [0, 1, 2, 1, 0, 3, 4] rfl {0,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux1009.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1 → ¬ v t A B 1001 → ¬ v t A B 1008 → ¬ v t A B 1009 → ¬ v t A B 15 → False := by
  intro p na1001 na1008 na1009 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 14 15 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39585 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1001 (aux1001.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1008 (aux1008.mpr hand)
    · exact na1009 (aux1009.mpr hand)

private theorem c43455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := (aux1010.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 14 175 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 12 → False := by
  intro p deny
  have mem := aux1011.mp p
  unfold endC1 at mem
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = {3,5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 11 12 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 298 → False := by
  intro p deny
  have mem := (aux1012.mp p).1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide,
      show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 137 298 (by decide) rfl [0, 1, 2, 3, 2, 4, 3] rfl {2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 258 → False := by
  intro p deny
  have mem := (aux1012.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 97 258 (by decide) rfl [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1012 → ¬ v t A B 12 → ¬ v t A B 134 → False := by
  intro p
  have hw := (aux1012.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 0 = Joint.decode 20 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 20 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 20 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [12, 134] (by decide +kernel) hw

private theorem c43461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1013 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := (aux1013.mp p).2.1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1014 → ¬ v t A B 12 → ¬ v t A B 19 → False := by
  intro p
  have hw := (aux1014.mp p).2.2
  rw [show insert (5 : V) (({1,3,6} : Finset V).erase 1) = Joint.decode 104 by decide,
      show ({0,2,4} : Finset V).erase 4 = Joint.decode 5 by decide,
      show ({1} : Finset V) = Joint.decode 2 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 104 5 2)
    (fun q => Joint.decode 104 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 104).Nonempty ∧ (s ∩ Joint.decode 2).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [12, 19] (by decide +kernel) hw

private theorem c43469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1015 → ¬ v t A B 251 → False := by
  intro p; exact (aux1015.mp p).elim

private theorem c43476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1016 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := ((aux1016.mp p).1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 1011 → ¬ v t A B 1012 → ¬ v t A B 1013 → ¬ v t A B 1014 → ¬ v t A B 1015 → ¬ v t A B 1016 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1010.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1011.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,4} : Finset V), d = 0 ∨ d = 2 ∨ d = 4 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1012.mpr h2)
    · exact n2b (aux1013.mpr h2)
    · exact n2c (aux1014.mpr h2)
  · exact n3b (aux1016.mpr h3)

private theorem c43484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1017 → ¬ v t A B 258 → False := by
  intro p deny
  have mem := ((aux1017.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 97 258 (by decide) rfl [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1017 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := ((aux1017.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1017 → ¬ v t A B 283 → False := by
  intro p deny
  have mem := ((aux1017.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 122 283 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1017 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux1017.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 167 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1018 → ¬ v t A B 258 → False := by
  intro p deny
  have mem := ((aux1018.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 97 258 (by decide) rfl [0, 1, 2, 1, 2, 3, 1] rfl {2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1018 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := ((aux1018.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1018 → ¬ v t A B 167 → False := by
  intro p deny
  have mem := ((aux1018.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 167 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 161 → ¬ v t A B 1010 → ¬ v t A B 1017 → ¬ v t A B 1018 → ¬ v t A B 175 → False := by
  intro p na1010 na1017 na1018 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {1,3,6} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 161 (by decide) rfl [0, 1, 0, 1, 0, 2, 1] rfl {0,2,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 14 175 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 5 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39585 5 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1010 (aux1010.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 5 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1017 (aux1017.mpr hand)
    · exact na1018 (aux1018.mpr hand)

private theorem c43503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1019 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux1019.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 14 15 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1020 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := (aux1020.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1027 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux1027.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 14 15 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1 → ¬ v t A B 1019 → ¬ v t A B 1020 → ¬ v t A B 1027 → ¬ v t A B 91 → False := by
  intro p na1019 na1020 na1027 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1020 (aux1020.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1019 (aux1019.mpr hand)
    · exact na1027 (aux1027.mpr hand)

private theorem c43550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1028 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux1028.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 14 175 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := (aux1029.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1036 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux1036.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 14 175 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 161 → ¬ v t A B 1028 → ¬ v t A B 1029 → ¬ v t A B 1036 → ¬ v t A B 251 → False := by
  intro p na1028 na1029 na1036 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,4} 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 161 (by decide) rfl [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 5 j = true → (∀ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 5 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1029 (aux1029.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 5 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1028 (aux1028.mpr hand)
    · exact na1036 (aux1036.mpr hand)

private theorem c43597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1037 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := ((aux1037.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 133 134 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1037 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux1037.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 18 19 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1038 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := (aux1038.mp p).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 14 15 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1045 → ¬ v t A B 134 → False := by
  intro p deny
  have mem := ((aux1045.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 133 134 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1045 → ¬ v t A B 19 → False := by
  intro p deny
  have mem := ((aux1045.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 18 19 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 12 → ¬ v t A B 1037 → ¬ v t A B 1038 → ¬ v t A B 1045 → ¬ v t A B 15 → False := by
  intro p na1037 na1038 na1045 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 11 12 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 14 15 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39585 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39585 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1038 (aux1038.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1037 (aux1037.mpr hand)
    · exact na1045 (aux1045.mpr hand)

private theorem c43648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1046 → ¬ v t A B 179 → False := by
  intro p deny
  have mem := ((aux1046.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 18 179 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1047 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := (aux1047.mp p).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 14 175 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1054 → ¬ v t A B 179 → False := by
  intro p deny
  have mem := ((aux1054.mp p).2.1 4 (by decide)).2
  rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 18 179 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {0,2} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 172 → ¬ v t A B 1046 → ¬ v t A B 1047 → ¬ v t A B 1054 → ¬ v t A B 175 → False := by
  intro p na1046 na1047 na1054 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,4} {3,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 11 172 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {0,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 14 175 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {0,2,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39585 1 j = true → (∀ u ∈ ({3,5,6} : Finset V).erase j, Census.bit 39585 1 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1047 (aux1047.mpr bnd)
  · have only_ord : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1046 (aux1046.mpr hand)
    · exact na1054 (aux1054.mpr hand)

private theorem c43690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1055 → ¬ v t A B 121 → False := by
  intro p deny
  have mem := (aux1055.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 120 121 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1055 → ¬ v t A B 16 → False := by
  intro p deny
  have mem := ((aux1055.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 15 16 (by decide) rfl [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1055 → ¬ v t A B 15 → False := by
  intro p deny
  have mem := ((aux1055.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 14 15 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1055 → ¬ v t A B 125 → False := by
  intro p deny
  have mem := ((aux1055.mp p).2.1 5 (by decide)).1
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide,
      show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 124 125 (by decide) rfl [0, 1, 2, 3, 0, 4, 3] rfl {3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 12 → ¬ v t A B 1055 → ¬ v t A B 134 → False := by
  intro p na1055 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 11 12 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 133 134 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1055 (aux1055.mpr hand)

private theorem c43699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 12 → ¬ v t A B 1055 → ¬ v t A B 121 → False := by
  intro p na1055 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 11 12 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 120 121 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1055 (aux1055.mpr hand)

private theorem c43700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 12 → ¬ v t A B 1055 → ¬ v t A B 19 → False := by
  intro p na1055 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 11 12 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 18 19 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1055 (aux1055.mpr hand)

private theorem c43701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1056 → ¬ v t A B 281 → False := by
  intro p deny
  have mem := (aux1056.mp p).1
  rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 120 281 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1056 → ¬ v t A B 176 → False := by
  intro p deny
  have mem := ((aux1056.mp p).2.1 3 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 15 176 (by decide) rfl [0, 1, 0, 2, 0, 3, 3] rfl {5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1056 → ¬ v t A B 175 → False := by
  intro p deny
  have mem := ((aux1056.mp p).2.1 5 (by decide)).2
  rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 14 175 (by decide) rfl [0, 1, 0, 2, 0, 3, 2] rfl {3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 172 → ¬ v t A B 1056 → ¬ v t A B 294 → False := by
  intro p na1056 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 11 172 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 133 294 (by decide) rfl [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1056 (aux1056.mpr hand)

private theorem c43710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 172 → ¬ v t A B 1056 → ¬ v t A B 281 → False := by
  intro p na1056 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 11 172 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 120 281 (by decide) rfl [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1056 (aux1056.mpr hand)

private theorem c43711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 172 → ¬ v t A B 1056 → ¬ v t A B 179 → False := by
  intro p na1056 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 11 172 (by decide) rfl [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 18 179 (by decide) rfl [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,2,4} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39585 1 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1056 (aux1056.mpr hand)

private theorem c43712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1057 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := (aux1057.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 75 76 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1064 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := (aux1064.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1064 → ¬ v t A B 55 → False := by
  intro p deny
  have mem := ((aux1064.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 54 55 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1064 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := ((aux1064.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1064 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := ((aux1064.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1064 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := ((aux1064.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 36 37 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux1065.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 55 → False := by
  intro p deny
  have mem := ((aux1065.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 54 55 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := ((aux1065.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux1065.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 53 54 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {0,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 37 → False := by
  intro p deny
  have mem := ((aux1065.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 36 37 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 31 → ¬ v t A B 1057 → ¬ v t A B 1064 → ¬ v t A B 1065 → ¬ v t A B 76 → False := by
  intro p na1057 na1064 na1065 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 75 76 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39585 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1057 (aux1057.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1064 (aux1064.mpr hand)
    · exact na1065 (aux1065.mpr hand)

private theorem c43757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 31 → ¬ v t A B 1057 → ¬ v t A B 1064 → ¬ v t A B 1065 → ¬ v t A B 75 → False := by
  intro p na1057 na1064 na1065 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39585 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1057 (aux1057.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1064 (aux1064.mpr hand)
    · exact na1065 (aux1065.mpr hand)

private theorem c43758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 31 → ¬ v t A B 1057 → ¬ v t A B 1064 → ¬ v t A B 1065 → ¬ v t A B 33 → False := by
  intro p na1057 na1064 na1065 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39585 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1057 (aux1057.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1064 (aux1064.mpr hand)
    · exact na1065 (aux1065.mpr hand)

private theorem c43759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1066 → ¬ v t A B 236 → False := by
  intro p deny
  have mem := (aux1066.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 75 236 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1073 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := ((aux1073.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 54 215 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1073 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := ((aux1073.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1073 → ¬ v t A B 301 → False := by
  intro p deny
  have mem := ((aux1073.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 140 301 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1073 → ¬ v t A B 197 → False := by
  intro p deny
  have mem := ((aux1073.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 36 197 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1074 → ¬ v t A B 193 → False := by
  intro p deny
  have mem := (aux1074.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 193 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1074 → ¬ v t A B 215 → False := by
  intro p deny
  have mem := ((aux1074.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 54 215 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1074 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := ((aux1074.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1074 → ¬ v t A B 197 → False := by
  intro p deny
  have mem := ((aux1074.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 36 197 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 191 → ¬ v t A B 1066 → ¬ v t A B 1073 → ¬ v t A B 1074 → ¬ v t A B 236 → False := by
  intro p na1066 na1073 na1074 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 30 191 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 75 236 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39585 4 u ≠ true) → j = 1 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1066 (aux1066.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 4 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1073 (aux1073.mpr hand)
    · exact na1074 (aux1074.mpr hand)

private theorem c43807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1075 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux1075.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 75 76 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1076 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := (aux1076.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1083 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux1083.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 75 76 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 31 → ¬ v t A B 1075 → ¬ v t A B 1076 → ¬ v t A B 1083 → ¬ v t A B 51 → False := by
  intro p na1075 na1076 na1083 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1076 (aux1076.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1075 (aux1075.mpr hand)
    · exact na1083 (aux1083.mpr hand)

private theorem c43854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1084 → ¬ v t A B 236 → False := by
  intro p deny
  have mem := ((aux1084.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 75 236 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1085 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := (aux1085.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1092 → ¬ v t A B 236 → False := by
  intro p deny
  have mem := ((aux1092.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 75 236 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 191 → ¬ v t A B 1084 → ¬ v t A B 1085 → ¬ v t A B 1092 → ¬ v t A B 211 → False := by
  intro p na1084 na1085 na1092 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 30 191 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1085 (aux1085.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1084 (aux1084.mpr hand)
    · exact na1092 (aux1092.mpr hand)

private theorem c43901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1093 → ¬ v t A B 59 → False := by
  intro p deny
  have mem := ((aux1093.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 58 59 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1093 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := ((aux1093.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1094 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := (aux1094.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1101 → ¬ v t A B 59 → False := by
  intro p deny
  have mem := ((aux1101.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 58 59 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1101 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := ((aux1101.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 41 → ¬ v t A B 1093 → ¬ v t A B 1094 → ¬ v t A B 1101 → ¬ v t A B 115 → False := by
  intro p na1093 na1094 na1101 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 40 41 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39585 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1094 (aux1094.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1093 (aux1093.mpr hand)
    · exact na1101 (aux1101.mpr hand)

private theorem c43948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1102 → ¬ v t A B 219 → False := by
  intro p deny
  have mem := ((aux1102.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 58 219 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1102 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := ((aux1102.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1102 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux1102.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 46 207 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1103 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := (aux1103.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1110 → ¬ v t A B 219 → False := by
  intro p deny
  have mem := ((aux1110.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 58 219 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1110 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := ((aux1110.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1110 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := ((aux1110.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 46 207 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 201 → ¬ v t A B 1102 → ¬ v t A B 1103 → ¬ v t A B 1110 → ¬ v t A B 275 → False := by
  intro p na1102 na1103 na1110 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 40 201 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 39585 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1103 (aux1103.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 39585 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1102 (aux1102.mpr hand)
    · exact na1110 (aux1110.mpr hand)

private theorem c43995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1111 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux1111.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1111 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1111.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c43999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1111 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux1111.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1112 → ¬ v t A B 51 → False := by
  intro p deny
  have mem := (aux1112.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1113 → ¬ v t A B 191 → False := by
  intro p deny
  have mem := aux1113.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = {0,3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 30 191 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1114 → ¬ v t A B 142 → False := by
  intro p deny
  have mem := (aux1114.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 141 142 (by decide) rfl [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1115 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := (aux1115.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1116 → ¬ v t A B 191 → ¬ v t A B 192 → ¬ v t A B 193 → False := by
  intro p
  have hw := (aux1116.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 160) h.agree checked matched outB
    (RawIndex.endC2Raw 41 6 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [191, 192, 193] (by decide +kernel) hw

private theorem c44016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1117 → ¬ v t A B 115 → False := by
  intro p; exact (aux1117.mp p).elim

private theorem c44023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1118 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1118.mp p).1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1112 → ¬ v t A B 1113 → ¬ v t A B 1114 → ¬ v t A B 1115 → ¬ v t A B 1116 → ¬ v t A B 1117 → ¬ v t A B 1118 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1112.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1113.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1114.mpr h2)
    · exact n2b (aux1115.mpr h2)
    · exact n2c (aux1116.mpr h2)
  · exact n3b (aux1118.mpr h3)

private theorem c44031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1119 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux1119.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1119 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1119.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1119 → ¬ v t A B 123 → False := by
  intro p deny
  have mem := ((aux1119.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 122 123 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {1,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1119 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux1119.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 41 → ¬ v t A B 1111 → ¬ v t A B 1112 → ¬ v t A B 1119 → ¬ v t A B 59 → False := by
  intro p na1111 na1112 na1119 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 40 41 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 58 59 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1112 (aux1112.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1111 (aux1111.mpr hand)
    · exact na1119 (aux1119.mpr hand)

private theorem c44039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 41 → ¬ v t A B 1111 → ¬ v t A B 1112 → ¬ v t A B 1119 → ¬ v t A B 51 → False := by
  intro p na1111 na1112 na1119 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 40 41 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1112 (aux1112.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1111 (aux1111.mpr hand)
    · exact na1119 (aux1119.mpr hand)

private theorem c44042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 276 → False := by
  intro p deny
  have mem := ((aux1120.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 115 276 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := ((aux1120.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 311 → False := by
  intro p deny
  have mem := ((aux1120.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 150 311 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {1,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 203 → False := by
  intro p deny
  have mem := ((aux1120.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 42 203 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1121 → ¬ v t A B 211 → False := by
  intro p deny
  have mem := (aux1121.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1128 → ¬ v t A B 207 → False := by
  intro p deny
  have mem := (aux1128.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 46 207 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1128 → ¬ v t A B 276 → False := by
  intro p deny
  have mem := ((aux1128.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 115 276 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1128 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := ((aux1128.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1128 → ¬ v t A B 203 → False := by
  intro p deny
  have mem := ((aux1128.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 42 203 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 201 → ¬ v t A B 1120 → ¬ v t A B 1121 → ¬ v t A B 1128 → ¬ v t A B 211 → False := by
  intro p na1120 na1121 na1128 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 40 201 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 50 211 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1121 (aux1121.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1120 (aux1120.mpr hand)
    · exact na1128 (aux1128.mpr hand)

private theorem c44087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 201 → ¬ v t A B 1120 → ¬ v t A B 1121 → ¬ v t A B 1128 → ¬ v t A B 207 → False := by
  intro p na1120 na1121 na1128 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 40 201 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 46 207 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1121 (aux1121.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1120 (aux1120.mpr hand)
    · exact na1128 (aux1128.mpr hand)

private theorem c44140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1138 → ¬ v t A B 232 → False := by
  intro p deny
  have mem := ((aux1138.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 71 232 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1139 → ¬ v t A B 236 → False := by
  intro p deny
  have mem := (aux1139.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 75 236 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1140 → ¬ v t A B 31 → False := by
  intro p deny
  have mem := aux1140.mp p
  unfold endC1 at mem
  rw [show insert (1 : V) (({2,4,6} : Finset V).erase 4) = {1,2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 30 31 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1141 → ¬ v t A B 307 → False := by
  intro p deny
  have mem := (aux1141.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 146 307 (by decide) rfl [0, 1, 2, 3, 4, 3, 2] rfl {3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1142 → ¬ v t A B 31 → ¬ v t A B 41 → ¬ v t A B 51 → False := by
  intro p
  have hw := (aux1142.mp p).2.2
  rw [show insert (1 : V) (({2,4,6} : Finset V).erase 4) = Joint.decode 70 by decide,
      show ({0,3,5} : Finset V).erase 3 = Joint.decode 33 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 70 33 16)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [31, 41, 51] (by decide +kernel) hw

private theorem c44152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1143 → ¬ v t A B 232 → False := by
  intro p deny
  have mem := (aux1143.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 71 232 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1144 → ¬ v t A B 232 → False := by
  intro p; exact (aux1144.mp p).elim

private theorem c44166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1145 → ¬ v t A B 232 → False := by
  intro p deny
  have mem := ((aux1145.mp p).1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 71 232 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1139 → ¬ v t A B 1140 → ¬ v t A B 1141 → ¬ v t A B 1142 → ¬ v t A B 1143 → ¬ v t A B 1144 → ¬ v t A B 1145 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1139.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1140.mpr h1)
  · have hcases : ∀ d ∈ ({0,3,5} : Finset V), d = 0 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1141.mpr h2)
    · exact n2b (aux1142.mpr h2)
    · exact n2c (aux1143.mpr h2)
  · exact n3b (aux1145.mpr h3)

private theorem c44176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1146 → ¬ v t A B 232 → False := by
  intro p deny
  have mem := ((aux1146.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 71 232 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {0,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 229 → ¬ v t A B 1138 → ¬ v t A B 1139 → ¬ v t A B 1146 → ¬ v t A B 236 → False := by
  intro p na1138 na1139 na1146 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 68 229 (by decide) rfl [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 75 236 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39585 1 j = true → (∀ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 39585 1 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1139 (aux1139.mpr bnd)
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39585 1 j ≠ true → j = 2 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1138 (aux1138.mpr hand)
    · exact na1146 (aux1146.mpr hand)

private theorem c44182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1147 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := (aux1147.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1147 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux1147.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1147 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux1147.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 75 76 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 69 → ¬ v t A B 1147 → ¬ v t A B 133 → False := by
  intro p na1147 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 68 69 (by decide) rfl [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 132 133 (by decide) rfl [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1147 (aux1147.mpr hand)

private theorem c44191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 69 → ¬ v t A B 1147 → ¬ v t A B 129 → False := by
  intro p na1147 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 68 69 (by decide) rfl [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1147 (aux1147.mpr hand)

private theorem c44192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 69 → ¬ v t A B 1147 → ¬ v t A B 72 → False := by
  intro p na1147 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 68 69 (by decide) rfl [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 71 72 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1147 (aux1147.mpr hand)

private theorem c44193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1148 → ¬ v t A B 289 → False := by
  intro p deny
  have mem := (aux1148.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 128 289 (by decide) rfl [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1148 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux1148.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 237 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1148 → ¬ v t A B 236 → False := by
  intro p deny
  have mem := ((aux1148.mp p).2.1 4 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 75 236 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1148 → ¬ v t A B 302 → False := by
  intro p deny
  have mem := ((aux1148.mp p).2.1 4 (by decide)).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 141 302 (by decide) rfl [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 229 → ¬ v t A B 1148 → ¬ v t A B 293 → False := by
  intro p na1148 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 68 229 (by decide) rfl [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 132 293 (by decide) rfl [0, 1, 2, 3, 2, 3, 2] rfl {2,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1148 (aux1148.mpr hand)

private theorem c44202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 229 → ¬ v t A B 1148 → ¬ v t A B 289 → False := by
  intro p na1148 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 68 229 (by decide) rfl [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 128 289 (by decide) rfl [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1148 (aux1148.mpr hand)

private theorem c44203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 229 → ¬ v t A B 1148 → ¬ v t A B 232 → False := by
  intro p na1148 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 68 229 (by decide) rfl [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 71 232 (by decide) rfl [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 39585 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39585 1 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na1148 (aux1148.mpr hand)

private theorem c44204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := (aux1149.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 116 117 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := ((aux1149.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux1149.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := (aux1150.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1151 → ¬ v t A B 201 → False := by
  intro p deny
  have mem := aux1151.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = {1,2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 40 201 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1152 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := (aux1152.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 150 151 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1152 → ¬ v t A B 194 → ¬ v t A B 201 → ¬ v t A B 219 → False := by
  intro p
  have hw := (aux1152.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 0 = Joint.decode 48 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 160) h.agree checked matched outB
    (RawIndex.endC2Raw 70 48 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [194, 201, 219] (by decide +kernel) hw

private theorem c44217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1153 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := (aux1153.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1153 → ¬ v t A B 191 → ¬ v t A B 201 → ¬ v t A B 211 → False := by
  intro p
  have hw := (aux1153.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 4 = Joint.decode 33 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 160) h.agree checked matched outB
    (RawIndex.endC2Raw 70 33 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [191, 201, 211] (by decide +kernel) hw

private theorem c44221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1154 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := (aux1154.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1155 → ¬ v t A B 141 → False := by
  intro p; exact (aux1155.mp p).elim

private theorem c44228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1155 → ¬ v t A B 91 → False := by
  intro p; exact (aux1155.mp p).elim

private theorem c44232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1156 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := ((aux1156.mp p).1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1156 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux1156.mp p).1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 1151 → ¬ v t A B 1152 → ¬ v t A B 1153 → ¬ v t A B 1154 → ¬ v t A B 1155 → ¬ v t A B 1156 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1150.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1151.mpr h1)
  · have hcases : ∀ d ∈ ({0,4,5} : Finset V), d = 0 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1152.mpr h2)
    · exact n2b (aux1153.mpr h2)
    · exact n2c (aux1154.mpr h2)
  · exact n3b (aux1156.mpr h3)

private theorem c44240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := (aux1157.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 89 90 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := ((aux1157.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 105 106 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := ((aux1157.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := ((aux1157.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → v t A B 89 → ¬ v t A B 110 → False := by
  intro p hd deny
  have htr : triple t A {0,4,5} (({1,3,6} : Finset V).erase 6) {2,6} := by
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
        show ({2,6} : Finset V) = {2,6} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 88 89 (by decide) rfl [0, 1, 2, 1, 0, 0, 2] rfl {0,4,5} {1,3} {2,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 109 110 (by decide) rfl [0, 1, 2, 1, 3, 4, 1] rfl {1,3,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1157.mp p).2.2 htr))

private theorem c44248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 88 → ¬ v t A B 1149 → ¬ v t A B 1150 → ¬ v t A B 1157 → ¬ v t A B 117 → False := by
  intro p na1149 na1150 na1157 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 87 88 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 116 117 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1150 (aux1150.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1149 (aux1149.mpr hand)
    · exact na1157 (aux1157.mpr hand)

private theorem c44249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 88 → ¬ v t A B 1149 → ¬ v t A B 1150 → ¬ v t A B 1157 → ¬ v t A B 115 → False := by
  intro p na1149 na1150 na1157 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 87 88 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1150 (aux1150.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1149 (aux1149.mpr hand)
    · exact na1157 (aux1157.mpr hand)

private theorem c44250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 88 → ¬ v t A B 1149 → ¬ v t A B 1150 → ¬ v t A B 1157 → ¬ v t A B 90 → False := by
  intro p na1149 na1150 na1157 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 87 88 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 89 90 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1150 (aux1150.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1149 (aux1149.mpr hand)
    · exact na1157 (aux1157.mpr hand)

private theorem c44251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 277 → False := by
  intro p deny
  have mem := (aux1158.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 116 277 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 266 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 105 266 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 262 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 101 262 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 285 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 124 285 (by decide) rfl [0, 1, 2, 3, 0, 4, 3] rfl {0,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1159 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := (aux1159.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 266 → False := by
  intro p deny
  have mem := ((aux1166.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 105 266 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 262 → False := by
  intro p deny
  have mem := ((aux1166.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 101 262 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := ((aux1166.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 254 → False := by
  intro p deny
  have mem := ((aux1166.mp p).2.1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 93 254 (by decide) rfl [0, 1, 2, 1, 0, 3, 4] rfl {0,4} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → v t A B 249 → ¬ v t A B 270 → False := by
  intro p hd deny
  have htr : triple t B {0,4,5} (({1,3,6} : Finset V).erase 6) {2,6} := by
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
        show ({2,6} : Finset V) = {2,6} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 88 249 (by decide) rfl [0, 1, 2, 1, 0, 0, 2] rfl {0,4,5} {1,3} {2,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 109 270 (by decide) rfl [0, 1, 2, 1, 3, 4, 1] rfl {1,3,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1166.mp p).2.2 htr))

private theorem c44295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 248 → ¬ v t A B 1158 → ¬ v t A B 1159 → ¬ v t A B 1166 → ¬ v t A B 277 → False := by
  intro p na1158 na1159 na1166 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 87 248 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 116 277 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1159 (aux1159.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1158 (aux1158.mpr hand)
    · exact na1166 (aux1166.mpr hand)

private theorem c44296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 248 → ¬ v t A B 1158 → ¬ v t A B 1159 → ¬ v t A B 1166 → ¬ v t A B 275 → False := by
  intro p na1158 na1159 na1166 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 87 248 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1159 (aux1159.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 39585 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1158 (aux1158.mpr hand)
    · exact na1166 (aux1166.mpr hand)

private theorem c44299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1167 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux1167.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 116 117 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1167 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1167.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1167 → ¬ v t A B 151 → False := by
  intro p deny
  have mem := ((aux1167.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 150 151 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {1,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1167 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := ((aux1167.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 89 90 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → ¬ v t A B 117 → False := by
  intro p deny
  have mem := ((aux1168.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 116 117 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1168.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → ¬ v t A B 90 → False := by
  intro p deny
  have mem := ((aux1168.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 89 90 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1169 → ¬ v t A B 91 → False := by
  intro p deny
  have mem := (aux1169.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 88 → ¬ v t A B 1167 → ¬ v t A B 1168 → ¬ v t A B 1169 → ¬ v t A B 91 → False := by
  intro p na1167 na1168 na1169 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 87 88 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 90 91 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1169 (aux1169.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1167 (aux1167.mpr hand)
    · exact na1168 (aux1168.mpr hand)

private theorem c44345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 266 → False := by
  intro p deny
  have mem := (aux1176.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 105 266 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 277 → False := by
  intro p deny
  have mem := ((aux1176.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 116 277 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := ((aux1176.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 311 → False := by
  intro p deny
  have mem := ((aux1176.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 150 311 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {1,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 250 → False := by
  intro p deny
  have mem := ((aux1176.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 89 250 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 277 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 116 277 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 301 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 140 301 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 250 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 89 250 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → v t A B 255 → ¬ v t A B 278 → False := by
  intro p hd deny
  have htr : triple t B {1,3,6} (({0,4,5} : Finset V).erase 4) {2,4} := by
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
        show ({2,4} : Finset V) = {2,4} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 94 255 (by decide) rfl [0, 1, 2, 1, 2, 0, 1] rfl {1,3,6} {0,5} {2,4} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 117 278 (by decide) rfl [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1177.mp p).2.2 htr))

private theorem c44361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1178 → ¬ v t A B 251 → False := by
  intro p deny
  have mem := (aux1178.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1179 → ¬ v t A B 1 → False := by
  intro p deny
  have mem := aux1179.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 5) = {0,2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 0, 2, 1] rfl {1,3,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1180 → ¬ v t A B 285 → False := by
  intro p deny
  have mem := (aux1180.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 124 285 (by decide) rfl [0, 1, 2, 3, 0, 4, 3] rfl {3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1181 → ¬ v t A B 283 → False := by
  intro p deny
  have mem := (aux1181.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 122 283 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {1,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1181 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := (aux1181.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 1182 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  have hw := (aux1182.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 5) = Joint.decode 21 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({5} : Finset V) = Joint.decode 32 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 21 10 32)
    (fun q => Joint.decode 21 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 21).Nonempty ∧ (s ∩ Joint.decode 32).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 2, 3] (by decide +kernel) hw

private theorem c44372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1183 → ¬ v t A B 285 → False := by
  intro p; exact (aux1183.mp p).elim

private theorem c44375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1183 → ¬ v t A B 275 → False := by
  intro p; exact (aux1183.mp p).elim

private theorem c44379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 285 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 1 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 124 285 (by decide) rfl [0, 1, 2, 3, 0, 4, 3] rfl {3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 277 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 116 277 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 283 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 122 283 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {1,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 275 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 275 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 254 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 6 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 93 254 (by decide) rfl [0, 1, 2, 1, 0, 3, 4] rfl {1,3} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 250 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 89 250 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 278 → False := by
  intro p deny
  exact deny ((litSingle (t := t) (A := A) (B := B) true 117 278 (by decide) rfl [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr (aux1184.mp p).2.2.1)

private theorem c44388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1178 → ¬ v t A B 1179 → ¬ v t A B 1180 → ¬ v t A B 1181 → ¬ v t A B 1182 → ¬ v t A B 1183 → ¬ v t A B 1184 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1178.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1179.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1180.mpr h2)
    · exact n2b (aux1181.mpr h2)
    · exact n2c (aux1182.mpr h2)
  · exact n3b (aux1184.mpr h3)

private theorem c44389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 248 → ¬ v t A B 1176 → ¬ v t A B 1177 → ¬ v t A B 1178 → ¬ v t A B 266 → False := by
  intro p na1176 na1177 na1178 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 87 248 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 105 266 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1178 (aux1178.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1176 (aux1176.mpr hand)
    · exact na1177 (aux1177.mpr hand)

private theorem c44390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 248 → ¬ v t A B 1176 → ¬ v t A B 1177 → ¬ v t A B 1178 → ¬ v t A B 262 → False := by
  intro p na1176 na1177 na1178 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 87 248 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 101 262 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1178 (aux1178.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1176 (aux1176.mpr hand)
    · exact na1177 (aux1177.mpr hand)

private theorem c44391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 39585) : v t A B 248 → ¬ v t A B 1176 → ¬ v t A B 1177 → ¬ v t A B 1178 → ¬ v t A B 251 → False := by
  intro p na1176 na1177 na1178 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 87 248 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 90 251 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 39585 2 u ≠ true) → j = 5 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1178 (aux1178.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 39585 2 j ≠ true → j = 0 ∨ j = 4 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1176 (aux1176.mpr hand)
    · exact na1177 (aux1177.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39585 i j = true) : False := by
  have agree : Realizes G t 39585 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39585 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R39585.unsat (v t A B) (show R39585.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 3 (by decide)⟩⟩, ⟨⟨no 6 (by decide), no 11 (by decide)⟩, ⟨no 14 (by decide), no 15 (by decide)⟩⟩⟩, ⟨⟨⟨no 18 (by decide), no 21 (by decide)⟩, ⟨no 22 (by decide), no 30 (by decide)⟩⟩, ⟨⟨no 31 (by decide), no 32 (by decide)⟩, ⟨no 33 (by decide), no 35 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 36 (by decide), no 40 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩, ⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 46 (by decide), no 50 (by decide)⟩⟩⟩, ⟨⟨⟨no 51 (by decide), no 53 (by decide)⟩, ⟨no 54 (by decide), no 55 (by decide)⟩⟩, ⟨⟨no 58 (by decide), no 59 (by decide)⟩, ⟨no 61 (by decide), no 67 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 68 (by decide), no 69 (by decide)⟩, ⟨no 71 (by decide), no 74 (by decide)⟩⟩, ⟨⟨no 75 (by decide), no 76 (by decide)⟩, ⟨no 78 (by decide), no 79 (by decide)⟩⟩⟩, ⟨⟨⟨no 83 (by decide), no 87 (by decide)⟩, ⟨no 88 (by decide), no 89 (by decide)⟩⟩, ⟨⟨no 90 (by decide), no 91 (by decide)⟩, ⟨no 93 (by decide), no 94 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 95 (by decide), no 97 (by decide)⟩, ⟨no 98 (by decide), no 101 (by decide)⟩⟩, ⟨⟨no 102 (by decide), no 105 (by decide)⟩, ⟨no 106 (by decide), no 109 (by decide)⟩⟩⟩, ⟨⟨⟨no 114 (by decide), no 115 (by decide)⟩, ⟨no 116 (by decide), no 117 (by decide)⟩⟩, ⟨⟨no 118 (by decide), no 119 (by decide)⟩, ⟨no 120 (by decide), no 122 (by decide)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨no 123 (by decide), no 124 (by decide)⟩, ⟨no 127 (by decide), no 128 (by decide)⟩⟩, ⟨⟨no 129 (by decide), no 131 (by decide)⟩, ⟨no 132 (by decide), no 133 (by decide)⟩⟩⟩, ⟨⟨⟨no 134 (by decide), no 137 (by decide)⟩, ⟨no 140 (by decide), no 141 (by decide)⟩⟩, ⟨⟨no 142 (by decide), no 146 (by decide)⟩, ⟨no 150 (by decide), no 151 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 152 (by decide), row749 h.agree (rest t A B)⟩, ⟨row754 h.agree (rest t A B), row755 h.agree (rest t A B)⟩⟩, ⟨⟨row756 h.agree (rest t A B), row757 h.agree (rest t A B)⟩, ⟨row762 h.agree (rest t A B), row869 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row876 h.agree (rest t A B), row877 h.agree (rest t A B)⟩, ⟨row882 h.agree (rest t A B), row883 h.agree (rest t A B)⟩⟩, ⟨⟨row924 h.agree (rest t A B), row992 h.agree (rest t A B)⟩, ⟨row993 h.agree (rest t A B), row996 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1012 h.agree (rest t A B), row1014 h.agree (rest t A B)⟩, ⟨row1146 h.agree (rest t A B), row1150 h.agree (rest t A B)⟩⟩, ⟨⟨row1151 h.agree (rest t A B), row1154 h.agree (rest t A B)⟩, ⟨row1344 h.agree (rest t A B), row1345 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1346 h.agree (rest t A B), row1347 h.agree (rest t A B)⟩, ⟨row1349 h.agree (rest t A B), row1365 h.agree (rest t A B)⟩⟩, ⟨⟨row1366 h.agree (rest t A B), row1377 h.agree (rest t A B)⟩, ⟨row1496 h.agree (rest t A B), row1498 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1499 h.agree (rest t A B), row1500 h.agree (rest t A B)⟩, ⟨row1501 h.agree (rest t A B), row1502 h.agree (rest t A B)⟩⟩, ⟨⟨row1503 h.agree (rest t A B), row1507 h.agree (rest t A B)⟩, ⟨row1508 h.agree (rest t A B), row1509 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1539 h.agree (rest t A B), row1543 h.agree (rest t A B)⟩, ⟨row1700 h.agree (rest t A B), row1701 h.agree (rest t A B)⟩⟩, ⟨⟨row1702 h.agree (rest t A B), row1703 h.agree (rest t A B)⟩, ⟨row1812 h.agree (rest t A B), row1813 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row1816 h.agree (rest t A B), row1817 h.agree (rest t A B)⟩, ⟨row1831 h.agree (rest t A B), row1834 h.agree (rest t A B)⟩⟩, ⟨⟨row1850 h.agree (rest t A B), row1851 h.agree (rest t A B)⟩, ⟨row1856 h.agree (rest t A B), row1857 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1978 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1979 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1980 h.agree (rest t A B), row1981 h.agree (rest t A B)⟩⟩, ⟨⟨row1982 h.agree (rest t A B), row1983 h.agree (rest t A B)⟩, ⟨row1985 h.agree (rest t A B), row1994 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1995 h.agree (rest t A B), row2002 h.agree (rest t A B)⟩, ⟨row2101 h.agree (rest t A B), row2102 h.agree (rest t A B)⟩⟩, ⟨⟨row2103 h.agree (rest t A B), row2105 h.agree (rest t A B)⟩, ⟨row2106 h.agree (rest t A B), row2107 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2108 h.agree (rest t A B), row2111 h.agree (rest t A B)⟩, ⟨row2142 h.agree (rest t A B), row2143 h.agree (rest t A B)⟩⟩, ⟨⟨row2294 h.agree (rest t A B), row2295 h.agree (rest t A B)⟩, ⟨row2296 h.agree (rest t A B), row2297 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2298 h.agree (rest t A B), row2299 h.agree (rest t A B)⟩, ⟨row2300 h.agree (rest t A B), row2301 h.agree (rest t A B)⟩⟩, ⟨⟨row2303 h.agree (rest t A B), row2311 h.agree (rest t A B)⟩, ⟨row2322 h.agree (rest t A B), row2323 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2324 h.agree (rest t A B), row2408 h.agree (rest t A B)⟩, ⟨row2409 h.agree (rest t A B), row2410 h.agree (rest t A B)⟩⟩, ⟨⟨row2411 h.agree (rest t A B), row2412 h.agree (rest t A B)⟩, ⟨row2413 h.agree (rest t A B), row2414 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2416 h.agree (rest t A B), row2417 h.agree (rest t A B)⟩, ⟨row2420 h.agree (rest t A B), row2426 h.agree (rest t A B)⟩⟩, ⟨⟨row2429 h.agree (rest t A B), row2436 h.agree (rest t A B)⟩, ⟨row2437 h.agree (rest t A B), row2440 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2476 h.agree (rest t A B), row2477 h.agree (rest t A B)⟩, ⟨row2606 h.agree (rest t A B), row2607 h.agree (rest t A B)⟩⟩, ⟨⟨row2620 h.agree (rest t A B), row2621 h.agree (rest t A B)⟩, ⟨row2622 h.agree (rest t A B), row2623 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2632 h.agree (rest t A B), row2633 h.agree (rest t A B)⟩, ⟨row2772 h.agree (rest t A B), row2773 h.agree (rest t A B)⟩⟩, ⟨⟨row2778 h.agree (rest t A B), row2779 h.agree (rest t A B)⟩, ⟨row2784 h.agree (rest t A B), row2786 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2787 h.agree (rest t A B), row2792 h.agree (rest t A B)⟩, ⟨row2793 h.agree (rest t A B), row2814 h.agree (rest t A B)⟩⟩, ⟨⟨row2924 h.agree (rest t A B), row2925 h.agree (rest t A B)⟩, ⟨row2926 h.agree (rest t A B), row2928 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2932 h.agree (rest t A B), row2944 h.agree (rest t A B)⟩, ⟨row2946 h.agree (rest t A B), row2947 h.agree (rest t A B)⟩⟩, ⟨⟨row3066 h.agree (rest t A B), row3068 h.agree (rest t A B)⟩, ⟨row3069 h.agree (rest t A B), row3070 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3072 h.agree (rest t A B), row3073 h.agree (rest t A B)⟩, ⟨row3078 h.agree (rest t A B), row3080 h.agree (rest t A B)⟩⟩, ⟨⟨row3082 h.agree (rest t A B), row3098 h.agree (rest t A B)⟩, ⟨row3100 h.agree (rest t A B), row3101 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3116 h.agree (rest t A B), row3228 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3229 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3230 h.agree (rest t A B)⟩⟩, ⟨⟨row3231 h.agree (rest t A B), row3232 h.agree (rest t A B)⟩, ⟨row3233 h.agree (rest t A B), row3234 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3235 h.agree (rest t A B), row3241 h.agree (rest t A B)⟩, ⟨row3245 h.agree (rest t A B), row3252 h.agree (rest t A B)⟩⟩, ⟨⟨row3253 h.agree (rest t A B), row3338 h.agree (rest t A B)⟩, ⟨row3339 h.agree (rest t A B), row3340 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3341 h.agree (rest t A B), row3342 h.agree (rest t A B)⟩, ⟨row3343 h.agree (rest t A B), row3346 h.agree (rest t A B)⟩⟩, ⟨⟨row3350 h.agree (rest t A B), row3352 h.agree (rest t A B)⟩, ⟨row3354 h.agree (rest t A B), row3362 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3363 h.agree (rest t A B), row3365 h.agree (rest t A B)⟩, ⟨row3488 h.agree (rest t A B), row3489 h.agree (rest t A B)⟩⟩, ⟨⟨row3490 h.agree (rest t A B), row3491 h.agree (rest t A B)⟩, ⟨row3492 h.agree (rest t A B), row3493 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row3496 h.agree (rest t A B), row3497 h.agree (rest t A B)⟩, ⟨row3502 h.agree (rest t A B), row3503 h.agree (rest t A B)⟩⟩, ⟨⟨row3504 h.agree (rest t A B), row3505 h.agree (rest t A B)⟩, ⟨row3510 h.agree (rest t A B), row3511 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3612 h.agree (rest t A B), row3613 h.agree (rest t A B)⟩, ⟨row3614 h.agree (rest t A B), row3616 h.agree (rest t A B)⟩⟩, ⟨⟨row3617 h.agree (rest t A B), row3618 h.agree (rest t A B)⟩, ⟨row3619 h.agree (rest t A B), row3620 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3621 h.agree (rest t A B), row3625 h.agree (rest t A B)⟩, ⟨row3627 h.agree (rest t A B), row3628 h.agree (rest t A B)⟩⟩, ⟨⟨row3646 h.agree (rest t A B), row3647 h.agree (rest t A B)⟩, ⟨row3648 h.agree (rest t A B), row3669 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3830 h.agree (rest t A B), row3831 h.agree (rest t A B)⟩, ⟨row3832 h.agree (rest t A B), row3842 h.agree (rest t A B)⟩⟩, ⟨⟨row4006 h.agree (rest t A B), row4008 h.agree (rest t A B)⟩, ⟨row4009 h.agree (rest t A B), row4010 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4012 h.agree (rest t A B), row4013 h.agree (rest t A B)⟩, ⟨row4022 h.agree (rest t A B), row4024 h.agree (rest t A B)⟩⟩, ⟨⟨row4175 h.agree (rest t A B), row4178 h.agree (rest t A B)⟩, ⟨row4184 h.agree (rest t A B), row4186 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4187 h.agree (rest t A B), row4190 h.agree (rest t A B)⟩, ⟨row4191 h.agree (rest t A B), row4316 h.agree (rest t A B)⟩⟩, ⟨⟨row4317 h.agree (rest t A B), row4320 h.agree (rest t A B)⟩, ⟨row4326 h.agree (rest t A B), row4327 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4328 h.agree (rest t A B), row4330 h.agree (rest t A B)⟩, ⟨row4331 h.agree (rest t A B), row4468 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4469 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4476 h.agree (rest t A B)⟩, ⟨row4477 h.agree (rest t A B), row4583 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4584 h.agree (rest t A B), row4728 h.agree (rest t A B)⟩, ⟨row4733 h.agree (rest t A B), row4918 h.agree (rest t A B)⟩⟩, ⟨⟨row4937 h.agree (rest t A B), row5081 h.agree (rest t A B)⟩, ⟨row5090 h.agree (rest t A B), row5208 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5211 h.agree (rest t A B), row5212 h.agree (rest t A B)⟩, ⟨row5222 h.agree (rest t A B), row5384 h.agree (rest t A B)⟩⟩, ⟨⟨row5401 h.agree (rest t A B), row5534 h.agree (rest t A B)⟩, ⟨row5535 h.agree (rest t A B), row5656 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row5657 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5660 h.agree (rest t A B)⟩, ⟨row5661 h.agree (rest t A B), row5662 h.agree (rest t A B)⟩⟩, ⟨⟨row5663 h.agree (rest t A B), row5664 h.agree (rest t A B)⟩, ⟨row5665 h.agree (rest t A B), row5770 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5771 h.agree (rest t A B), row5775 h.agree (rest t A B)⟩, ⟨row5781 h.agree (rest t A B), row5782 h.agree (rest t A B)⟩⟩, ⟨⟨row5783 h.agree (rest t A B), row5784 h.agree (rest t A B)⟩, ⟨row5788 h.agree (rest t A B), row5918 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5920 h.agree (rest t A B), row5921 h.agree (rest t A B)⟩, ⟨row5922 h.agree (rest t A B), row5925 h.agree (rest t A B)⟩⟩, ⟨⟨row6096 h.agree (rest t A B), row6099 h.agree (rest t A B)⟩, ⟨row6107 h.agree (rest t A B), row6108 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6109 h.agree (rest t A B), row6115 h.agree (rest t A B)⟩, ⟨row6220 h.agree (rest t A B), row6221 h.agree (rest t A B)⟩⟩, ⟨⟨row6222 h.agree (rest t A B), row6224 h.agree (rest t A B)⟩, ⟨row6225 h.agree (rest t A B), row6233 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6242 h.agree (rest t A B), row6243 h.agree (rest t A B)⟩, ⟨row6271 h.agree (rest t A B), row6406 h.agree (rest t A B)⟩⟩, ⟨⟨row6410 h.agree (rest t A B), row6411 h.agree (rest t A B)⟩, ⟨row6413 h.agree (rest t A B), row6416 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6616 h.agree (rest t A B), row6617 h.agree (rest t A B)⟩, ⟨row6619 h.agree (rest t A B), row6622 h.agree (rest t A B)⟩⟩, ⟨⟨row6623 h.agree (rest t A B), row6645 h.agree (rest t A B)⟩, ⟨row6646 h.agree (rest t A B), row6647 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6680 h.agree (rest t A B), row6681 h.agree (rest t A B)⟩, ⟨row6789 h.agree (rest t A B), row6792 h.agree (rest t A B)⟩⟩, ⟨⟨row6793 h.agree (rest t A B), row6794 h.agree (rest t A B)⟩, ⟨row6795 h.agree (rest t A B), row6814 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6815 h.agree (rest t A B), row6910 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6911 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6912 h.agree (rest t A B)⟩⟩, ⟨⟨row6913 h.agree (rest t A B), row6915 h.agree (rest t A B)⟩, ⟨row6916 h.agree (rest t A B), row6917 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6930 h.agree (rest t A B), row6931 h.agree (rest t A B)⟩, ⟨row7020 h.agree (rest t A B), row7021 h.agree (rest t A B)⟩⟩, ⟨⟨row7022 h.agree (rest t A B), row7023 h.agree (rest t A B)⟩, ⟨row7024 h.agree (rest t A B), row7025 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7032 h.agree (rest t A B), row7033 h.agree (rest t A B)⟩, ⟨row7047 h.agree (rest t A B), row7057 h.agree (rest t A B)⟩⟩, ⟨⟨row7170 h.agree (rest t A B), row7171 h.agree (rest t A B)⟩, ⟨row7172 h.agree (rest t A B), row7175 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7184 h.agree (rest t A B), row7187 h.agree (rest t A B)⟩, ⟨row7196 h.agree (rest t A B), row7197 h.agree (rest t A B)⟩⟩, ⟨⟨row7211 h.agree (rest t A B), row7294 h.agree (rest t A B)⟩, ⟨row7296 h.agree (rest t A B), row7298 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7300 h.agree (rest t A B), row7301 h.agree (rest t A B)⟩, ⟨row7302 h.agree (rest t A B), row7304 h.agree (rest t A B)⟩⟩, ⟨⟨row7305 h.agree (rest t A B), row7309 h.agree (rest t A B)⟩, ⟨row7320 h.agree (rest t A B), row7349 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7512 h.agree (rest t A B), row7513 h.agree (rest t A B)⟩, ⟨row7514 h.agree (rest t A B), row7515 h.agree (rest t A B)⟩⟩, ⟨⟨row7521 h.agree (rest t A B), row7536 h.agree (rest t A B)⟩, ⟨row7537 h.agree (rest t A B), row7546 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7548 h.agree (rest t A B), row7689 h.agree (rest t A B)⟩, ⟨row7690 h.agree (rest t A B), row7691 h.agree (rest t A B)⟩⟩, ⟨⟨row7692 h.agree (rest t A B), row7693 h.agree (rest t A B)⟩, ⟨row7694 h.agree (rest t A B), row7695 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7716 h.agree (rest t A B), row7722 h.agree (rest t A B)⟩, ⟨row7723 h.agree (rest t A B), row7856 h.agree (rest t A B)⟩⟩, ⟨⟨row7857 h.agree (rest t A B), row7866 h.agree (rest t A B)⟩, ⟨row7868 h.agree (rest t A B), row7872 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7873 h.agree (rest t A B), row7998 h.agree (rest t A B)⟩, ⟨row7999 h.agree (rest t A B), row8004 h.agree (rest t A B)⟩⟩, ⟨⟨row8010 h.agree (rest t A B), row8012 h.agree (rest t A B)⟩, ⟨row8013 h.agree (rest t A B), row8150 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row8151 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8152 h.agree (rest t A B)⟩, ⟨row8153 h.agree (rest t A B), row8154 h.agree (rest t A B)⟩⟩, ⟨⟨row8155 h.agree (rest t A B), row8166 h.agree (rest t A B)⟩, ⟨row8272 h.agree (rest t A B), row8274 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8275 h.agree (rest t A B), row8278 h.agree (rest t A B)⟩, ⟨row8279 h.agree (rest t A B), row8280 h.agree (rest t A B)⟩⟩, ⟨⟨row8282 h.agree (rest t A B), row8466 h.agree (rest t A B)⟩, ⟨row8468 h.agree (rest t A B), row8472 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8473 h.agree (rest t A B), row8494 h.agree (rest t A B)⟩, ⟨row8495 h.agree (rest t A B), row8580 h.agree (rest t A B)⟩⟩, ⟨⟨row8581 h.agree (rest t A B), row8582 h.agree (rest t A B)⟩, ⟨row8583 h.agree (rest t A B), row8587 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8589 h.agree (rest t A B), row8596 h.agree (rest t A B)⟩, ⟨row8597 h.agree (rest t A B), row8603 h.agree (rest t A B)⟩⟩, ⟨⟨row8604 h.agree (rest t A B), row8650 h.agree (rest t A B)⟩, ⟨row8651 h.agree (rest t A B), row8782 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8783 h.agree (rest t A B), row8796 h.agree (rest t A B)⟩, ⟨row8797 h.agree (rest t A B), row8801 h.agree (rest t A B)⟩⟩, ⟨⟨row8851 h.agree (rest t A B), row8946 h.agree (rest t A B)⟩, ⟨row8947 h.agree (rest t A B), row8960 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8961 h.agree (rest t A B), row9096 h.agree (rest t A B)⟩, ⟨row9097 h.agree (rest t A B), row9098 h.agree (rest t A B)⟩⟩, ⟨⟨row9099 h.agree (rest t A B), row9101 h.agree (rest t A B)⟩, ⟨row9105 h.agree (rest t A B), row9116 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9117 h.agree (rest t A B), row9118 h.agree (rest t A B)⟩, ⟨row9119 h.agree (rest t A B), row9128 h.agree (rest t A B)⟩⟩, ⟨⟨row9153 h.agree (rest t A B), row9238 h.agree (rest t A B)⟩, ⟨row9239 h.agree (rest t A B), row9240 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row9241 h.agree (rest t A B), row9243 h.agree (rest t A B)⟩, ⟨row9244 h.agree (rest t A B), row9245 h.agree (rest t A B)⟩⟩, ⟨⟨row9247 h.agree (rest t A B), row9270 h.agree (rest t A B)⟩, ⟨row9271 h.agree (rest t A B), row9272 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9273 h.agree (rest t A B), row9286 h.agree (rest t A B)⟩, ⟨row9287 h.agree (rest t A B), row9400 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9401 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9408 h.agree (rest t A B)⟩, ⟨row9409 h.agree (rest t A B), row9423 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9444 h.agree (rest t A B), row9521 h.agree (rest t A B)⟩, ⟨row9522 h.agree (rest t A B), row9524 h.agree (rest t A B)⟩⟩, ⟨⟨row9710 h.agree (rest t A B), row9722 h.agree (rest t A B)⟩, ⟨row9725 h.agree (rest t A B), row9737 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9850 h.agree (rest t A B), row9851 h.agree (rest t A B)⟩, ⟨row9863 h.agree (rest t A B), row9868 h.agree (rest t A B)⟩⟩, ⟨⟨row10018 h.agree (rest t A B), row10019 h.agree (rest t A B)⟩, ⟨row10140 h.agree (rest t A B), row10151 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10158 h.agree (rest t A B), row10293 h.agree (rest t A B)⟩, ⟨row10296 h.agree (rest t A B), row10347 h.agree (rest t A B)⟩⟩, ⟨⟨row10466 h.agree (rest t A B), row10467 h.agree (rest t A B)⟩, ⟨row10468 h.agree (rest t A B), row10588 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row10589 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10590 h.agree (rest t A B)⟩, ⟨row10591 h.agree (rest t A B), row10594 h.agree (rest t A B)⟩⟩, ⟨⟨row10595 h.agree (rest t A B), row10596 h.agree (rest t A B)⟩, ⟨row10597 h.agree (rest t A B), row10704 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10705 h.agree (rest t A B), row10708 h.agree (rest t A B)⟩, ⟨row10710 h.agree (rest t A B), row10711 h.agree (rest t A B)⟩⟩, ⟨⟨row10712 h.agree (rest t A B), row10874 h.agree (rest t A B)⟩, ⟨row10875 h.agree (rest t A B), row10879 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10880 h.agree (rest t A B), row10881 h.agree (rest t A B)⟩, ⟨row10882 h.agree (rest t A B), row10883 h.agree (rest t A B)⟩⟩, ⟨⟨row10888 h.agree (rest t A B), row11028 h.agree (rest t A B)⟩, ⟨row11029 h.agree (rest t A B), row11037 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11038 h.agree (rest t A B), row11040 h.agree (rest t A B)⟩, ⟨row11041 h.agree (rest t A B), row11152 h.agree (rest t A B)⟩⟩, ⟨⟨row11153 h.agree (rest t A B), row11157 h.agree (rest t A B)⟩, ⟨row11163 h.agree (rest t A B), row11164 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11174 h.agree (rest t A B), row11175 h.agree (rest t A B)⟩, ⟨row11204 h.agree (rest t A B), row11205 h.agree (rest t A B)⟩⟩, ⟨⟨row11336 h.agree (rest t A B), row11337 h.agree (rest t A B)⟩, ⟨row11338 h.agree (rest t A B), row11340 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11341 h.agree (rest t A B), row11348 h.agree (rest t A B)⟩, ⟨row11349 h.agree (rest t A B), row11350 h.agree (rest t A B)⟩⟩, ⟨⟨row11354 h.agree (rest t A B), row11366 h.agree (rest t A B)⟩, ⟨row11367 h.agree (rest t A B), row11401 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11507 h.agree (rest t A B), row11508 h.agree (rest t A B)⟩, ⟨row11510 h.agree (rest t A B), row11512 h.agree (rest t A B)⟩⟩, ⟨⟨row11514 h.agree (rest t A B), row11516 h.agree (rest t A B)⟩, ⟨row11517 h.agree (rest t A B), row11518 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row11520 h.agree (rest t A B), row11542 h.agree (rest t A B)⟩, ⟨row11724 h.agree (rest t A B), row11725 h.agree (rest t A B)⟩⟩, ⟨⟨row11726 h.agree (rest t A B), row11727 h.agree (rest t A B)⟩, ⟨row11742 h.agree (rest t A B), row11743 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11842 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row11843 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11844 h.agree (rest t A B), row11845 h.agree (rest t A B)⟩⟩, ⟨⟨row11846 h.agree (rest t A B), row11847 h.agree (rest t A B)⟩, ⟨row11848 h.agree (rest t A B), row11849 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11850 h.agree (rest t A B), row11851 h.agree (rest t A B)⟩, ⟨row11853 h.agree (rest t A B), row11856 h.agree (rest t A B)⟩⟩, ⟨⟨row11859 h.agree (rest t A B), row11871 h.agree (rest t A B)⟩, ⟨row11954 h.agree (rest t A B), row11955 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11956 h.agree (rest t A B), row11957 h.agree (rest t A B)⟩, ⟨row11958 h.agree (rest t A B), row11959 h.agree (rest t A B)⟩⟩, ⟨⟨row11961 h.agree (rest t A B), row11965 h.agree (rest t A B)⟩, ⟨row11967 h.agree (rest t A B), row11969 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row11974 h.agree (rest t A B), row11975 h.agree (rest t A B)⟩, ⟨row11983 h.agree (rest t A B), row11994 h.agree (rest t A B)⟩⟩, ⟨⟨row11995 h.agree (rest t A B), row11999 h.agree (rest t A B)⟩, ⟨row12172 h.agree (rest t A B), row12173 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12174 h.agree (rest t A B), row12175 h.agree (rest t A B)⟩, ⟨row12176 h.agree (rest t A B), row12180 h.agree (rest t A B)⟩⟩, ⟨⟨row12186 h.agree (rest t A B), row12187 h.agree (rest t A B)⟩, ⟨row12188 h.agree (rest t A B), row12189 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12194 h.agree (rest t A B), row12298 h.agree (rest t A B)⟩, ⟨row12299 h.agree (rest t A B), row12300 h.agree (rest t A B)⟩⟩, ⟨⟨row12301 h.agree (rest t A B), row12302 h.agree (rest t A B)⟩, ⟨row12303 h.agree (rest t A B), row12304 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12306 h.agree (rest t A B), row12308 h.agree (rest t A B)⟩, ⟨row12312 h.agree (rest t A B), row12326 h.agree (rest t A B)⟩⟩, ⟨⟨row12327 h.agree (rest t A B), row12328 h.agree (rest t A B)⟩, ⟨row12329 h.agree (rest t A B), row12332 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12472 h.agree (rest t A B), row12473 h.agree (rest t A B)⟩, ⟨row12474 h.agree (rest t A B), row12475 h.agree (rest t A B)⟩⟩, ⟨⟨row12477 h.agree (rest t A B), row12480 h.agree (rest t A B)⟩, ⟨row12481 h.agree (rest t A B), row12486 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12489 h.agree (rest t A B), row12598 h.agree (rest t A B)⟩, ⟨row12599 h.agree (rest t A B), row12600 h.agree (rest t A B)⟩⟩, ⟨⟨row12601 h.agree (rest t A B), row12603 h.agree (rest t A B)⟩, ⟨row12604 h.agree (rest t A B), row12605 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12607 h.agree (rest t A B), row12626 h.agree (rest t A B)⟩, ⟨row12627 h.agree (rest t A B), row12629 h.agree (rest t A B)⟩⟩, ⟨⟨row12643 h.agree (rest t A B), row12772 h.agree (rest t A B)⟩, ⟨row12773 h.agree (rest t A B), row12780 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12781 h.agree (rest t A B), row12798 h.agree (rest t A B)⟩, ⟨row12960 h.agree (rest t A B), row12961 h.agree (rest t A B)⟩⟩, ⟨⟨row12964 h.agree (rest t A B), row12965 h.agree (rest t A B)⟩, ⟨row12968 h.agree (rest t A B), row13110 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13111 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13112 h.agree (rest t A B)⟩, ⟨row13113 h.agree (rest t A B), row13127 h.agree (rest t A B)⟩⟩, ⟨⟨row13141 h.agree (rest t A B), row13243 h.agree (rest t A B)⟩, ⟨row13245 h.agree (rest t A B), row13274 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13420 h.agree (rest t A B), row13421 h.agree (rest t A B)⟩, ⟨row13427 h.agree (rest t A B), row13431 h.agree (rest t A B)⟩⟩, ⟨⟨row13542 h.agree (rest t A B), row13544 h.agree (rest t A B)⟩, ⟨row13545 h.agree (rest t A B), row13546 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13707 h.agree (rest t A B), row13709 h.agree (rest t A B)⟩, ⟨row13712 h.agree (rest t A B), row13881 h.agree (rest t A B)⟩⟩, ⟨⟨row13882 h.agree (rest t A B), row13883 h.agree (rest t A B)⟩, ⟨row13885 h.agree (rest t A B), row14021 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14032 h.agree (rest t A B), row14197 h.agree (rest t A B)⟩, ⟨row14210 h.agree (rest t A B), row14211 h.agree (rest t A B)⟩⟩, ⟨⟨row14212 h.agree (rest t A B), row14316 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14317 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14318 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14319 h.agree (rest t A B), row14322 h.agree (rest t A B)⟩, ⟨row14428 h.agree (rest t A B), row14435 h.agree (rest t A B)⟩⟩, ⟨⟨row14475 h.agree (rest t A B), row14484 h.agree (rest t A B)⟩, ⟨row14576 h.agree (rest t A B), row14577 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14730 h.agree (rest t A B), row14732 h.agree (rest t A B)⟩, ⟨row14733 h.agree (rest t A B), row14894 h.agree (rest t A B)⟩⟩, ⟨⟨row14896 h.agree (rest t A B), row14898 h.agree (rest t A B)⟩, ⟨row14899 h.agree (rest t A B), row14918 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15074 h.agree (rest t A B), row15075 h.agree (rest t A B)⟩, ⟨row15212 h.agree (rest t A B), row15213 h.agree (rest t A B)⟩⟩, ⟨⟨row15214 h.agree (rest t A B), row15215 h.agree (rest t A B)⟩, ⟨row15216 h.agree (rest t A B), row15244 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15444 h.agree (rest t A B), row15448 h.agree (rest t A B)⟩, ⟨row15456 h.agree (rest t A B), row15457 h.agree (rest t A B)⟩⟩, ⟨⟨row15458 h.agree (rest t A B), row15459 h.agree (rest t A B)⟩, ⟨row15596 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15597 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row15598 h.agree (rest t A B), row15599 h.agree (rest t A B)⟩, ⟨row15600 h.agree (rest t A B), row15601 h.agree (rest t A B)⟩⟩, ⟨⟨row15603 h.agree (rest t A B), row15606 h.agree (rest t A B)⟩, ⟨row15607 h.agree (rest t A B), row15612 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15613 h.agree (rest t A B), row15729 h.agree (rest t A B)⟩, ⟨row15730 h.agree (rest t A B), row15731 h.agree (rest t A B)⟩⟩, ⟨⟨row15733 h.agree (rest t A B), row15735 h.agree (rest t A B)⟩, ⟨row15737 h.agree (rest t A B), row15745 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15750 h.agree (rest t A B), row15751 h.agree (rest t A B)⟩, ⟨row15906 h.agree (rest t A B), row15909 h.agree (rest t A B)⟩⟩, ⟨⟨row15910 h.agree (rest t A B), row15918 h.agree (rest t A B)⟩, ⟨row15919 h.agree (rest t A B), row15922 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15936 h.agree (rest t A B), row16079 h.agree (rest t A B)⟩, ⟨row16080 h.agree (rest t A B), row16081 h.agree (rest t A B)⟩⟩, ⟨⟨row16084 h.agree (rest t A B), row16085 h.agree (rest t A B)⟩, ⟨row16224 h.agree (rest t A B), row16225 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16226 h.agree (rest t A B), row16227 h.agree (rest t A B)⟩, ⟨row16342 h.agree (rest t A B), row16343 h.agree (rest t A B)⟩⟩, ⟨⟨row16344 h.agree (rest t A B), row16345 h.agree (rest t A B)⟩, ⟨row16347 h.agree (rest t A B), row16348 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16349 h.agree (rest t A B), row16351 h.agree (rest t A B)⟩, ⟨row16373 h.agree (rest t A B), row16388 h.agree (rest t A B)⟩⟩, ⟨⟨row16389 h.agree (rest t A B), row16390 h.agree (rest t A B)⟩, ⟨row16510 h.agree (rest t A B), row16511 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16520 h.agree (rest t A B), row16522 h.agree (rest t A B)⟩, ⟨row16523 h.agree (rest t A B), row16682 h.agree (rest t A B)⟩⟩, ⟨⟨row16683 h.agree (rest t A B), row16696 h.agree (rest t A B)⟩, ⟨row16697 h.agree (rest t A B), row16698 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16699 h.agree (rest t A B), row16802 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16803 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16804 h.agree (rest t A B)⟩⟩, ⟨⟨row16805 h.agree (rest t A B), row16815 h.agree (rest t A B)⟩, ⟨row16917 h.agree (rest t A B), row16921 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16924 h.agree (rest t A B), row17057 h.agree (rest t A B)⟩, ⟨row17060 h.agree (rest t A B), row17063 h.agree (rest t A B)⟩⟩, ⟨⟨row17232 h.agree (rest t A B), row17236 h.agree (rest t A B)⟩, ⟨row17237 h.agree (rest t A B), row17374 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17378 h.agree (rest t A B), row17382 h.agree (rest t A B)⟩, ⟨row17383 h.agree (rest t A B), row17531 h.agree (rest t A B)⟩⟩, ⟨⟨row17532 h.agree (rest t A B), row17537 h.agree (rest t A B)⟩, ⟨row17698 h.agree (rest t A B), row17700 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17714 h.agree (rest t A B), row17715 h.agree (rest t A B)⟩, ⟨row17722 h.agree (rest t A B), row17724 h.agree (rest t A B)⟩⟩, ⟨⟨row17728 h.agree (rest t A B), row17729 h.agree (rest t A B)⟩, ⟨row17931 h.agree (rest t A B), row17934 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17936 h.agree (rest t A B), row17942 h.agree (rest t A B)⟩, ⟨row17959 h.agree (rest t A B), row17961 h.agree (rest t A B)⟩⟩, ⟨⟨row18082 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18083 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row18088 h.agree (rest t A B), row18089 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18095 h.agree (rest t A B), row18172 h.agree (rest t A B)⟩, ⟨row18173 h.agree (rest t A B), row18174 h.agree (rest t A B)⟩⟩, ⟨⟨row18175 h.agree (rest t A B), row18176 h.agree (rest t A B)⟩, ⟨row18177 h.agree (rest t A B), row18179 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18186 h.agree (rest t A B), row18187 h.agree (rest t A B)⟩, ⟨row18202 h.agree (rest t A B), row18203 h.agree (rest t A B)⟩⟩, ⟨⟨row18210 h.agree (rest t A B), row18326 h.agree (rest t A B)⟩, ⟨row18327 h.agree (rest t A B), row18332 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18333 h.agree (rest t A B), row18334 h.agree (rest t A B)⟩, ⟨row18335 h.agree (rest t A B), row18451 h.agree (rest t A B)⟩⟩, ⟨⟨row18452 h.agree (rest t A B), row18453 h.agree (rest t A B)⟩, ⟨row18454 h.agree (rest t A B), row18455 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18598 h.agree (rest t A B), row18599 h.agree (rest t A B)⟩, ⟨row18602 h.agree (rest t A B), row18603 h.agree (rest t A B)⟩⟩, ⟨⟨row18719 h.agree (rest t A B), row18720 h.agree (rest t A B)⟩, ⟨row18724 h.agree (rest t A B), row18726 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row18729 h.agree (rest t A B), row18752 h.agree (rest t A B)⟩, ⟨row18754 h.agree (rest t A B), row18768 h.agree (rest t A B)⟩⟩, ⟨⟨row18920 h.agree (rest t A B), row18921 h.agree (rest t A B)⟩, ⟨row18922 h.agree (rest t A B), row18923 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18925 h.agree (rest t A B), row18929 h.agree (rest t A B)⟩, ⟨row18931 h.agree (rest t A B), row18932 h.agree (rest t A B)⟩⟩, ⟨⟨row18933 h.agree (rest t A B), row18943 h.agree (rest t A B)⟩, ⟨row18945 h.agree (rest t A B), row19094 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19095 h.agree (rest t A B), row19096 h.agree (rest t A B)⟩, ⟨row19097 h.agree (rest t A B), row19099 h.agree (rest t A B)⟩⟩, ⟨⟨row19100 h.agree (rest t A B), row19106 h.agree (rest t A B)⟩, ⟨row19111 h.agree (rest t A B), row19123 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19124 h.agree (rest t A B), row19125 h.agree (rest t A B)⟩, ⟨row19248 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19249 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19250 h.agree (rest t A B), row19251 h.agree (rest t A B)⟩, ⟨row19254 h.agree (rest t A B), row19255 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19256 h.agree (rest t A B), row19257 h.agree (rest t A B)⟩, ⟨row19258 h.agree (rest t A B), row19259 h.agree (rest t A B)⟩⟩, ⟨⟨row19365 h.agree (rest t A B), row19368 h.agree (rest t A B)⟩, ⟨row19369 h.agree (rest t A B), row19374 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19375 h.agree (rest t A B), row19395 h.agree (rest t A B)⟩, ⟨row19498 h.agree (rest t A B), row19499 h.agree (rest t A B)⟩⟩, ⟨⟨row19501 h.agree (rest t A B), row19502 h.agree (rest t A B)⟩, ⟨row19503 h.agree (rest t A B), row19504 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19505 h.agree (rest t A B), row19615 h.agree (rest t A B)⟩, ⟨row19620 h.agree (rest t A B), row19621 h.agree (rest t A B)⟩⟩, ⟨⟨row19629 h.agree (rest t A B), row19630 h.agree (rest t A B)⟩, ⟨row19631 h.agree (rest t A B), row19782 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19783 h.agree (rest t A B), row19784 h.agree (rest t A B)⟩, ⟨row19785 h.agree (rest t A B), row19787 h.agree (rest t A B)⟩⟩, ⟨⟨row19806 h.agree (rest t A B), row19807 h.agree (rest t A B)⟩, ⟨row19944 h.agree (rest t A B), row19946 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19947 h.agree (rest t A B), row19950 h.agree (rest t A B)⟩, ⟨row19951 h.agree (rest t A B), row19952 h.agree (rest t A B)⟩⟩, ⟨⟨row19954 h.agree (rest t A B), row19955 h.agree (rest t A B)⟩, ⟨row19957 h.agree (rest t A B), row19985 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19988 h.agree (rest t A B), row20126 h.agree (rest t A B)⟩, ⟨row20127 h.agree (rest t A B), row20128 h.agree (rest t A B)⟩⟩, ⟨⟨row20146 h.agree (rest t A B), row20160 h.agree (rest t A B)⟩, ⟨row20264 h.agree (rest t A B), row20266 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20270 h.agree (rest t A B), row20271 h.agree (rest t A B)⟩, ⟨row20272 h.agree (rest t A B), row20276 h.agree (rest t A B)⟩⟩, ⟨⟨row20286 h.agree (rest t A B), row20290 h.agree (rest t A B)⟩, ⟨row20318 h.agree (rest t A B), row20454 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row20455 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20456 h.agree (rest t A B)⟩, ⟨row20457 h.agree (rest t A B), row20458 h.agree (rest t A B)⟩⟩, ⟨⟨row20459 h.agree (rest t A B), row20574 h.agree (rest t A B)⟩, ⟨row20575 h.agree (rest t A B), row20576 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20578 h.agree (rest t A B), row20579 h.agree (rest t A B)⟩, ⟨row20583 h.agree (rest t A B), row20594 h.agree (rest t A B)⟩⟩, ⟨⟨row20705 h.agree (rest t A B), row20708 h.agree (rest t A B)⟩, ⟨row20710 h.agree (rest t A B), row20711 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20826 h.agree (rest t A B), row20827 h.agree (rest t A B)⟩, ⟨row20832 h.agree (rest t A B), row20833 h.agree (rest t A B)⟩⟩, ⟨⟨row20835 h.agree (rest t A B), row20850 h.agree (rest t A B)⟩, ⟨row20851 h.agree (rest t A B), row20988 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20989 h.agree (rest t A B), row20990 h.agree (rest t A B)⟩, ⟨row21012 h.agree (rest t A B), row21152 h.agree (rest t A B)⟩⟩, ⟨⟨row21156 h.agree (rest t A B), row21157 h.agree (rest t A B)⟩, ⟨row21170 h.agree (rest t A B), row21194 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21332 h.agree (rest t A B), row21333 h.agree (rest t A B)⟩, ⟨row21334 h.agree (rest t A B), row21337 h.agree (rest t A B)⟩⟩, ⟨⟨row21352 h.agree (rest t A B), row21353 h.agree (rest t A B)⟩, ⟨row21472 h.agree (rest t A B), row21473 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row21475 h.agree (rest t A B), row21476 h.agree (rest t A B)⟩, ⟨row21478 h.agree (rest t A B), row21479 h.agree (rest t A B)⟩⟩, ⟨⟨row21485 h.agree (rest t A B), row21510 h.agree (rest t A B)⟩, ⟨row21660 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row21661 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row21662 h.agree (rest t A B), row21764 h.agree (rest t A B)⟩, ⟨row21890 h.agree (rest t A B), row22012 h.agree (rest t A B)⟩⟩, ⟨⟨row22168 h.agree (rest t A B), row22294 h.agree (rest t A B)⟩, ⟨row22472 h.agree (rest t A B), row22646 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22760 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22762 h.agree (rest t A B)⟩, ⟨row22763 h.agree (rest t A B), row22764 h.agree (rest t A B)⟩⟩, ⟨⟨row22765 h.agree (rest t A B), row22767 h.agree (rest t A B)⟩, ⟨row22773 h.agree (rest t A B), row22779 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22793 h.agree (rest t A B), row22798 h.agree (rest t A B)⟩, ⟨row22799 h.agree (rest t A B), row22893 h.agree (rest t A B)⟩⟩, ⟨⟨row22894 h.agree (rest t A B), row22895 h.agree (rest t A B)⟩, ⟨row22897 h.agree (rest t A B), row22898 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22899 h.agree (rest t A B), row22900 h.agree (rest t A B)⟩, ⟨row22903 h.agree (rest t A B), row22935 h.agree (rest t A B)⟩⟩, ⟨⟨row23064 h.agree (rest t A B), row23066 h.agree (rest t A B)⟩, ⟨row23071 h.agree (rest t A B), row23103 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23106 h.agree (rest t A B), row23243 h.agree (rest t A B)⟩, ⟨row23256 h.agree (rest t A B), row23257 h.agree (rest t A B)⟩⟩, ⟨⟨row23370 h.agree (rest t A B), row23371 h.agree (rest t A B)⟩, ⟨row23378 h.agree (rest t A B), row23379 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23512 h.agree (rest t A B), row23513 h.agree (rest t A B)⟩, ⟨row23532 h.agree (rest t A B), row23545 h.agree (rest t A B)⟩⟩, ⟨⟨row23672 h.agree (rest t A B), row23673 h.agree (rest t A B)⟩, ⟨row23674 h.agree (rest t A B), row23675 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23677 h.agree (rest t A B), row23692 h.agree (rest t A B)⟩, ⟨row23693 h.agree (rest t A B), row23836 h.agree (rest t A B)⟩⟩, ⟨⟨row23837 h.agree (rest t A B), row23838 h.agree (rest t A B)⟩, ⟨row23839 h.agree (rest t A B), row23920 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23921 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23922 h.agree (rest t A B)⟩, ⟨row23926 h.agree (rest t A B), row23927 h.agree (rest t A B)⟩⟩, ⟨⟨row24008 h.agree (rest t A B), row24013 h.agree (rest t A B)⟩, ⟨row24016 h.agree (rest t A B), row24017 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24022 h.agree (rest t A B), row24023 h.agree (rest t A B)⟩, ⟨row24154 h.agree (rest t A B), row24156 h.agree (rest t A B)⟩⟩, ⟨⟨row24157 h.agree (rest t A B), row24280 h.agree (rest t A B)⟩, ⟨row24281 h.agree (rest t A B), row24282 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24283 h.agree (rest t A B), row24436 h.agree (rest t A B)⟩, ⟨row24437 h.agree (rest t A B), row24438 h.agree (rest t A B)⟩⟩, ⟨⟨row24439 h.agree (rest t A B), row24441 h.agree (rest t A B)⟩, ⟨row24450 h.agree (rest t A B), row24572 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24574 h.agree (rest t A B), row24576 h.agree (rest t A B)⟩, ⟨row24608 h.agree (rest t A B), row24609 h.agree (rest t A B)⟩⟩, ⟨⟨row24776 h.agree (rest t A B), row24777 h.agree (rest t A B)⟩, ⟨row24778 h.agree (rest t A B), row24779 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24781 h.agree (rest t A B), row24782 h.agree (rest t A B)⟩, ⟨row24783 h.agree (rest t A B), row24804 h.agree (rest t A B)⟩⟩, ⟨⟨row24948 h.agree (rest t A B), row24952 h.agree (rest t A B)⟩, ⟨row24958 h.agree (rest t A B), row24962 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24966 h.agree (rest t A B), row24968 h.agree (rest t A B)⟩, ⟨row24969 h.agree (rest t A B), row25096 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row25097 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26264 h.agree (rest t A B)⟩, ⟨row26265 h.agree (rest t A B), row26266 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26267 h.agree (rest t A B), row26269 h.agree (rest t A B)⟩, ⟨row26271 h.agree (rest t A B), row26276 h.agree (rest t A B)⟩⟩, ⟨⟨row26278 h.agree (rest t A B), row26391 h.agree (rest t A B)⟩, ⟨row26410 h.agree (rest t A B), row26411 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26418 h.agree (rest t A B), row26419 h.agree (rest t A B)⟩, ⟨row26505 h.agree (rest t A B), row26506 h.agree (rest t A B)⟩⟩, ⟨⟨row26507 h.agree (rest t A B), row26510 h.agree (rest t A B)⟩, ⟨row26513 h.agree (rest t A B), row26516 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row26524 h.agree (rest t A B), row26529 h.agree (rest t A B)⟩, ⟨row26559 h.agree (rest t A B), row26685 h.agree (rest t A B)⟩⟩, ⟨⟨row26686 h.agree (rest t A B), row26687 h.agree (rest t A B)⟩, ⟨row26691 h.agree (rest t A B), row26692 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26694 h.agree (rest t A B), row26722 h.agree (rest t A B)⟩, ⟨row26723 h.agree (rest t A B), row26854 h.agree (rest t A B)⟩⟩, ⟨⟨row26855 h.agree (rest t A B), row26857 h.agree (rest t A B)⟩, ⟨row26868 h.agree (rest t A B), row26869 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26875 h.agree (rest t A B), row27005 h.agree (rest t A B)⟩, ⟨row27009 h.agree (rest t A B), row27010 h.agree (rest t A B)⟩⟩, ⟨⟨row27011 h.agree (rest t A B), row27013 h.agree (rest t A B)⟩, ⟨row27143 h.agree (rest t A B), row27157 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27168 h.agree (rest t A B), row27169 h.agree (rest t A B)⟩, ⟨row27185 h.agree (rest t A B), row27332 h.agree (rest t A B)⟩⟩, ⟨⟨row27333 h.agree (rest t A B), row27334 h.agree (rest t A B)⟩, ⟨row27335 h.agree (rest t A B), row27337 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27472 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27473 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row27478 h.agree (rest t A B), row27479 h.agree (rest t A B)⟩⟩, ⟨⟨row27481 h.agree (rest t A B), row27575 h.agree (rest t A B)⟩, ⟨row27576 h.agree (rest t A B), row27577 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27702 h.agree (rest t A B), row27703 h.agree (rest t A B)⟩, ⟨row27705 h.agree (rest t A B), row27709 h.agree (rest t A B)⟩⟩, ⟨⟨row27826 h.agree (rest t A B), row27827 h.agree (rest t A B)⟩, ⟨row27829 h.agree (rest t A B), row27968 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27977 h.agree (rest t A B), row27979 h.agree (rest t A B)⟩, ⟨row28109 h.agree (rest t A B), row28111 h.agree (rest t A B)⟩⟩, ⟨⟨row28113 h.agree (rest t A B), row28114 h.agree (rest t A B)⟩, ⟨row28115 h.agree (rest t A B), row28145 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28293 h.agree (rest t A B), row28295 h.agree (rest t A B)⟩, ⟨row28296 h.agree (rest t A B), row28477 h.agree (rest t A B)⟩⟩, ⟨⟨row28490 h.agree (rest t A B), row28491 h.agree (rest t A B)⟩, ⟨row28497 h.agree (rest t A B), row28604 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row28605 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row28606 h.agree (rest t A B)⟩, ⟨row28607 h.agree (rest t A B), row28616 h.agree (rest t A B)⟩⟩, ⟨⟨row28621 h.agree (rest t A B), row28636 h.agree (rest t A B)⟩, ⟨row28723 h.agree (rest t A B), row28726 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28752 h.agree (rest t A B), row28854 h.agree (rest t A B)⟩, ⟨row28856 h.agree (rest t A B), row28858 h.agree (rest t A B)⟩⟩, ⟨⟨row28860 h.agree (rest t A B), row28863 h.agree (rest t A B)⟩, ⟨row29050 h.agree (rest t A B), row29051 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29052 h.agree (rest t A B), row29058 h.agree (rest t A B)⟩, ⟨row29068 h.agree (rest t A B), row29202 h.agree (rest t A B)⟩⟩, ⟨⟨row29204 h.agree (rest t A B), row29348 h.agree (rest t A B)⟩, ⟨row29349 h.agree (rest t A B), row29350 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29356 h.agree (rest t A B), row29500 h.agree (rest t A B)⟩, ⟨row29501 h.agree (rest t A B), row29524 h.agree (rest t A B)⟩⟩, ⟨⟨row29534 h.agree (rest t A B), row29694 h.agree (rest t A B)⟩, ⟨row29695 h.agree (rest t A B), row29706 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29711 h.agree (rest t A B), row29824 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row29825 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29826 h.agree (rest t A B)⟩⟩, ⟨⟨row29827 h.agree (rest t A B), row29830 h.agree (rest t A B)⟩, ⟨row29831 h.agree (rest t A B), row29914 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29915 h.agree (rest t A B), row29917 h.agree (rest t A B)⟩, ⟨row29948 h.agree (rest t A B), row30074 h.agree (rest t A B)⟩⟩, ⟨⟨row30075 h.agree (rest t A B), row30079 h.agree (rest t A B)⟩, ⟨row30084 h.agree (rest t A B), row30085 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30090 h.agree (rest t A B), row30091 h.agree (rest t A B)⟩, ⟨row30190 h.agree (rest t A B), row30191 h.agree (rest t A B)⟩⟩, ⟨⟨row30192 h.agree (rest t A B), row30193 h.agree (rest t A B)⟩, ⟨row30195 h.agree (rest t A B), row30203 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30211 h.agree (rest t A B), row30348 h.agree (rest t A B)⟩, ⟨row30349 h.agree (rest t A B), row30461 h.agree (rest t A B)⟩⟩, ⟨⟨row30463 h.agree (rest t A B), row30465 h.agree (rest t A B)⟩, ⟨row30466 h.agree (rest t A B), row30467 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row30471 h.agree (rest t A B), row30473 h.agree (rest t A B)⟩, ⟨row30653 h.agree (rest t A B), row30662 h.agree (rest t A B)⟩⟩, ⟨⟨row30663 h.agree (rest t A B), row30675 h.agree (rest t A B)⟩, ⟨row30804 h.agree (rest t A B), row30805 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30819 h.agree (rest t A B), row30934 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row30935 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30937 h.agree (rest t A B)⟩⟩, ⟨⟨row30940 h.agree (rest t A B), row30941 h.agree (rest t A B)⟩, ⟨row31026 h.agree (rest t A B), row31031 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row31032 h.agree (rest t A B), row31033 h.agree (rest t A B)⟩, ⟨row31168 h.agree (rest t A B), row31169 h.agree (rest t A B)⟩⟩, ⟨⟨row31173 h.agree (rest t A B), row31175 h.agree (rest t A B)⟩, ⟨row31176 h.agree (rest t A B), row31177 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31292 h.agree (rest t A B), row31295 h.agree (rest t A B)⟩, ⟨row31296 h.agree (rest t A B), row31297 h.agree (rest t A B)⟩⟩, ⟨⟨row31450 h.agree (rest t A B), row31451 h.agree (rest t A B)⟩, ⟨row31452 h.agree (rest t A B), row31464 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row31580 h.agree (rest t A B), row31581 h.agree (rest t A B)⟩, ⟨row31586 h.agree (rest t A B), row31589 h.agree (rest t A B)⟩⟩, ⟨⟨row31791 h.agree (rest t A B), row31792 h.agree (rest t A B)⟩, ⟨row31793 h.agree (rest t A B), row31963 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31965 h.agree (rest t A B), row31968 h.agree (rest t A B)⟩, ⟨row31995 h.agree (rest t A B), row32110 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row32111 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row32117 h.agree (rest t A B)⟩, ⟨row32118 h.agree (rest t A B), row32216 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row32217 h.agree (rest t A B), row32219 h.agree (rest t A B)⟩, ⟨row32341 h.agree (rest t A B), row32346 h.agree (rest t A B)⟩⟩, ⟨⟨row32348 h.agree (rest t A B), row32465 h.agree (rest t A B)⟩, ⟨row32466 h.agree (rest t A B), row32468 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32606 h.agree (rest t A B), row32609 h.agree (rest t A B)⟩, ⟨row32744 h.agree (rest t A B), row32750 h.agree (rest t A B)⟩⟩, ⟨⟨row32751 h.agree (rest t A B), row32931 h.agree (rest t A B)⟩, ⟨row32932 h.agree (rest t A B), row32963 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row33131 h.agree (rest t A B), row33134 h.agree (rest t A B)⟩, ⟨row33242 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row33243 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row33245 h.agree (rest t A B), row33257 h.agree (rest t A B)⟩, ⟨row33259 h.agree (rest t A B), row33359 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33361 h.agree (rest t A B), row33363 h.agree (rest t A B)⟩, ⟨row33365 h.agree (rest t A B), row33367 h.agree (rest t A B)⟩⟩, ⟨⟨row33391 h.agree (rest t A B), row33499 h.agree (rest t A B)⟩, ⟨row33687 h.agree (rest t A B), row33691 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row33699 h.agree (rest t A B), row33709 h.agree (rest t A B)⟩, ⟨row33841 h.agree (rest t A B), row33843 h.agree (rest t A B)⟩⟩, ⟨⟨row33987 h.agree (rest t A B), row34139 h.agree (rest t A B)⟩, ⟨row34141 h.agree (rest t A B), row34143 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34163 h.agree (rest t A B), row34333 h.agree (rest t A B)⟩, ⟨row34341 h.agree (rest t A B), row34349 h.agree (rest t A B)⟩⟩, ⟨⟨row34463 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row34468 h.agree (rest t A B)⟩, ⟨row34472 h.agree (rest t A B), row34478 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row34588 h.agree (rest t A B), row34590 h.agree (rest t A B)⟩, ⟨row34706 h.agree (rest t A B), row34708 h.agree (rest t A B)⟩⟩, ⟨⟨row34840 h.agree (rest t A B), row34842 h.agree (rest t A B)⟩, ⟨row34974 h.agree (rest t A B), row34978 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row34980 h.agree (rest t A B), row34982 h.agree (rest t A B)⟩, ⟨row35154 h.agree (rest t A B), row35156 h.agree (rest t A B)⟩⟩, ⟨⟨row35168 h.agree (rest t A B), row35322 h.agree (rest t A B)⟩, ⟨row35326 h.agree (rest t A B), row35486 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row35490 h.agree (rest t A B), row35518 h.agree (rest t A B)⟩, ⟨row35628 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row35630 h.agree (rest t A B)⟩⟩, ⟨⟨row35631 h.agree (rest t A B), row35632 h.agree (rest t A B)⟩, ⟨row35633 h.agree (rest t A B), row35634 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35635 h.agree (rest t A B), row35636 h.agree (rest t A B)⟩, ⟨row35637 h.agree (rest t A B), row35638 h.agree (rest t A B)⟩⟩, ⟨⟨row35660 h.agree (rest t A B), row35675 h.agree (rest t A B)⟩, ⟨row35758 h.agree (rest t A B), row35759 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row35770 h.agree (rest t A B), row35771 h.agree (rest t A B)⟩, ⟨row35772 h.agree (rest t A B), row35773 h.agree (rest t A B)⟩⟩, ⟨⟨row35870 h.agree (rest t A B), row35871 h.agree (rest t A B)⟩, ⟨row35872 h.agree (rest t A B), row35873 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35881 h.agree (rest t A B), row35886 h.agree (rest t A B)⟩, ⟨row35887 h.agree (rest t A B), row35891 h.agree (rest t A B)⟩⟩, ⟨⟨row35892 h.agree (rest t A B), row35893 h.agree (rest t A B)⟩, ⟨row35926 h.agree (rest t A B), row35927 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row36050 h.agree (rest t A B), row36052 h.agree (rest t A B)⟩, ⟨row36054 h.agree (rest t A B), row36056 h.agree (rest t A B)⟩⟩, ⟨⟨row36057 h.agree (rest t A B), row36060 h.agree (rest t A B)⟩, ⟨row36220 h.agree (rest t A B), row36221 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row36222 h.agree (rest t A B), row36234 h.agree (rest t A B)⟩, ⟨row36370 h.agree (rest t A B), row36376 h.agree (rest t A B)⟩⟩, ⟨⟨row36377 h.agree (rest t A B), row36398 h.agree (rest t A B)⟩, ⟨row36512 h.agree (rest t A B), row36513 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row36521 h.agree (rest t A B), row36528 h.agree (rest t A B)⟩, ⟨row36529 h.agree (rest t A B), row36532 h.agree (rest t A B)⟩⟩, ⟨⟨row36533 h.agree (rest t A B), row36698 h.agree (rest t A B)⟩, ⟨row36699 h.agree (rest t A B), row36700 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row36701 h.agree (rest t A B), row36703 h.agree (rest t A B)⟩, ⟨row36718 h.agree (rest t A B), row36838 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row36839 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row36842 h.agree (rest t A B)⟩, ⟨row36843 h.agree (rest t A B), row36844 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row36928 h.agree (rest t A B), row36929 h.agree (rest t A B)⟩, ⟨row36932 h.agree (rest t A B), row36937 h.agree (rest t A B)⟩⟩, ⟨⟨row36946 h.agree (rest t A B), row37058 h.agree (rest t A B)⟩, ⟨row37060 h.agree (rest t A B), row37061 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37075 h.agree (rest t A B), row37174 h.agree (rest t A B)⟩, ⟨row37176 h.agree (rest t A B), row37181 h.agree (rest t A B)⟩⟩, ⟨⟨row37182 h.agree (rest t A B), row37210 h.agree (rest t A B)⟩, ⟨row37362 h.agree (rest t A B), row37363 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row37476 h.agree (rest t A B), row37477 h.agree (rest t A B)⟩, ⟨row37478 h.agree (rest t A B), row37479 h.agree (rest t A B)⟩⟩, ⟨⟨row37643 h.agree (rest t A B), row37646 h.agree (rest t A B)⟩, ⟨row37647 h.agree (rest t A B), row37789 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37790 h.agree (rest t A B), row37794 h.agree (rest t A B)⟩, ⟨row37795 h.agree (rest t A B), row37818 h.agree (rest t A B)⟩⟩, ⟨⟨row37948 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row37949 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row37962 h.agree (rest t A B), row38078 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row38200 h.agree (rest t A B), row38326 h.agree (rest t A B)⟩, ⟨row38470 h.agree (rest t A B), row38688 h.agree (rest t A B)⟩⟩, ⟨⟨row38820 h.agree (rest t A B), row38990 h.agree (rest t A B)⟩, ⟨row39148 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row39150 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row39151 h.agree (rest t A B), row39154 h.agree (rest t A B)⟩, ⟨row39155 h.agree (rest t A B), row39158 h.agree (rest t A B)⟩⟩, ⟨⟨row39159 h.agree (rest t A B), row39164 h.agree (rest t A B)⟩, ⟨row39165 h.agree (rest t A B), row39258 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row39259 h.agree (rest t A B), row39260 h.agree (rest t A B)⟩, ⟨row39261 h.agree (rest t A B), row39263 h.agree (rest t A B)⟩⟩, ⟨⟨row39264 h.agree (rest t A B), row39265 h.agree (rest t A B)⟩, ⟨row39267 h.agree (rest t A B), row39284 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row39285 h.agree (rest t A B), row39296 h.agree (rest t A B)⟩, ⟨row39299 h.agree (rest t A B), row39394 h.agree (rest t A B)⟩⟩, ⟨⟨row39395 h.agree (rest t A B), row39396 h.agree (rest t A B)⟩, ⟨row39397 h.agree (rest t A B), row39398 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row39400 h.agree (rest t A B), row39401 h.agree (rest t A B)⟩, ⟨row39406 h.agree (rest t A B), row39408 h.agree (rest t A B)⟩⟩, ⟨⟨row39420 h.agree (rest t A B), row39424 h.agree (rest t A B)⟩, ⟨row39530 h.agree (rest t A B), row39531 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row39532 h.agree (rest t A B), row39533 h.agree (rest t A B)⟩, ⟨row39534 h.agree (rest t A B), row39535 h.agree (rest t A B)⟩⟩, ⟨⟨row39536 h.agree (rest t A B), row39537 h.agree (rest t A B)⟩, ⟨row39542 h.agree (rest t A B), row39543 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row39550 h.agree (rest t A B), row39551 h.agree (rest t A B)⟩, ⟨row39554 h.agree (rest t A B), row39566 h.agree (rest t A B)⟩⟩, ⟨⟨row39567 h.agree (rest t A B), row39726 h.agree (rest t A B)⟩, ⟨row39727 h.agree (rest t A B), row39728 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row39729 h.agree (rest t A B), row39730 h.agree (rest t A B)⟩, ⟨row39732 h.agree (rest t A B), row39733 h.agree (rest t A B)⟩⟩, ⟨⟨row39874 h.agree (rest t A B), row39875 h.agree (rest t A B)⟩, ⟨row39876 h.agree (rest t A B), row39877 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row39883 h.agree (rest t A B), row39888 h.agree (rest t A B)⟩, ⟨row39892 h.agree (rest t A B), row40030 h.agree (rest t A B)⟩⟩, ⟨⟨row40031 h.agree (rest t A B), row40032 h.agree (rest t A B)⟩, ⟨row40033 h.agree (rest t A B), row40035 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row40038 h.agree (rest t A B), row40039 h.agree (rest t A B)⟩, ⟨row40044 h.agree (rest t A B), row40045 h.agree (rest t A B)⟩⟩, ⟨⟨row40051 h.agree (rest t A B), row40186 h.agree (rest t A B)⟩, ⟨row40187 h.agree (rest t A B), row40194 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row40195 h.agree (rest t A B), row40202 h.agree (rest t A B)⟩, ⟨row40203 h.agree (rest t A B), row40206 h.agree (rest t A B)⟩⟩, ⟨⟨row40207 h.agree (rest t A B), row40214 h.agree (rest t A B)⟩, ⟨row40215 h.agree (rest t A B), row40386 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row40387 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row40389 h.agree (rest t A B)⟩, ⟨row40396 h.agree (rest t A B), row40405 h.agree (rest t A B)⟩⟩, ⟨⟨row40504 h.agree (rest t A B), row40505 h.agree (rest t A B)⟩, ⟨row40507 h.agree (rest t A B), row40627 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row40638 h.agree (rest t A B), row40658 h.agree (rest t A B)⟩, ⟨row40777 h.agree (rest t A B), row40800 h.agree (rest t A B)⟩⟩, ⟨⟨row40801 h.agree (rest t A B), row40944 h.agree (rest t A B)⟩, ⟨row40947 h.agree (rest t A B), row40949 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41078 h.agree (rest t A B), row41079 h.agree (rest t A B)⟩, ⟨row41085 h.agree (rest t A B), row41089 h.agree (rest t A B)⟩⟩, ⟨⟨row41217 h.agree (rest t A B), row41219 h.agree (rest t A B)⟩, ⟨row41222 h.agree (rest t A B), row41381 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row41392 h.agree (rest t A B), row41393 h.agree (rest t A B)⟩, ⟨row41401 h.agree (rest t A B), row41564 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row41565 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row41566 h.agree (rest t A B)⟩, ⟨row41567 h.agree (rest t A B), row41580 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41581 h.agree (rest t A B), row41582 h.agree (rest t A B)⟩, ⟨row41583 h.agree (rest t A B), row41678 h.agree (rest t A B)⟩⟩, ⟨⟨row41679 h.agree (rest t A B), row41680 h.agree (rest t A B)⟩, ⟨row41681 h.agree (rest t A B), row41682 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row41683 h.agree (rest t A B), row41684 h.agree (rest t A B)⟩, ⟨row41685 h.agree (rest t A B), row41702 h.agree (rest t A B)⟩⟩, ⟨⟨row41706 h.agree (rest t A B), row41721 h.agree (rest t A B)⟩, ⟨row41828 h.agree (rest t A B), row41829 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41833 h.agree (rest t A B), row41950 h.agree (rest t A B)⟩, ⟨row41951 h.agree (rest t A B), row41952 h.agree (rest t A B)⟩⟩, ⟨⟨row41953 h.agree (rest t A B), row41956 h.agree (rest t A B)⟩, ⟨row41966 h.agree (rest t A B), row41972 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row41973 h.agree (rest t A B), row42122 h.agree (rest t A B)⟩, ⟨row42124 h.agree (rest t A B), row42126 h.agree (rest t A B)⟩⟩, ⟨⟨row42131 h.agree (rest t A B), row42132 h.agree (rest t A B)⟩, ⟨row42256 h.agree (rest t A B), row42260 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row42269 h.agree (rest t A B), row42270 h.agree (rest t A B)⟩, ⟨row42424 h.agree (rest t A B), row42425 h.agree (rest t A B)⟩⟩, ⟨⟨row42426 h.agree (rest t A B), row42562 h.agree (rest t A B)⟩, ⟨row42574 h.agree (rest t A B), row42575 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row42576 h.agree (rest t A B), row42582 h.agree (rest t A B)⟩, ⟨row42742 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row42743 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨c42744 h, c42745 h⟩, ⟨c42748, c42775 h⟩⟩⟩, ⟨⟨⟨c42806 h, c42822 h⟩, ⟨c42824, c42825⟩⟩, ⟨⟨c42828, c42829⟩, ⟨c42837 h, c42838 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c42844, c42853 h⟩, ⟨c42856, c42938 h⟩⟩, ⟨⟨c42939 h, c42940⟩, ⟨c42969 h, c42970 h⟩⟩⟩, ⟨⟨⟨c42971, c43000 h⟩, ⟨c43001 h, c43002⟩⟩, ⟨⟨c43003, c43007⟩, ⟨c43016 h, c43018⟩⟩⟩⟩, ⟨⟨⟨⟨c43019, c43020⟩, ⟨c43022, c43023⟩⟩, ⟨⟨c43024, c43026⟩, ⟨c43028, c43030⟩⟩⟩, ⟨⟨⟨c43031 h, c43032 h⟩, ⟨c43034, c43038⟩⟩, ⟨⟨c43047 h, c43048⟩, ⟨c43049, c43050⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c43051, c43053⟩, ⟨c43055, c43057⟩⟩, ⟨⟨c43059, c43061⟩, ⟨c43070 h, c43071 h⟩⟩⟩, ⟨⟨⟨c43072, c43073⟩, ⟨c43077, c43078⟩⟩, ⟨⟨c43086 h, c43087⟩, ⟨c43090, c43092⟩⟩⟩⟩, ⟨⟨⟨⟨c43101 h, c43102 h⟩, ⟨c43103, c43104⟩⟩, ⟨⟨c43105, c43107⟩, ⟨c43108, c43117 h⟩⟩⟩, ⟨⟨⟨c43119, c43123⟩, ⟨c43124, c43132 h⟩⟩, ⟨⟨c43133 h, c43136⟩, ⟨c43140, c43148 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c43149, c43150⟩, ⟨c43153, c43163 h⟩⟩, ⟨⟨c43164 h, c43166⟩, ⟨c43167, c43170⟩⟩⟩, ⟨⟨⟨c43171, c43174⟩, ⟨c43176, c43178⟩⟩, ⟨⟨c43179 h, c43180⟩, ⟨c43194 h, c43196 h⟩⟩⟩⟩, ⟨⟨⟨⟨c43229 h, c43245 h⟩, ⟨c43247, c43251⟩⟩, ⟨⟨c43260 h, c43261 h⟩, ⟨c43267, c43276 h⟩⟩⟩, ⟨⟨⟨c43277, c43278⟩, ⟨c43279, c43280⟩⟩, ⟨⟨c43282, c43283⟩, ⟨c43291 h, c43292 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c43298, c43300⟩, ⟨c43307 h, c43309⟩⟩, ⟨⟨c43313, c43315⟩, ⟨c43322 h, c43323 h⟩⟩⟩, ⟨⟨⟨c43325, c43326⟩, ⟨c43329, c43330⟩⟩, ⟨⟨c43333, c43335⟩, ⟨c43337, c43338 h⟩⟩⟩⟩, ⟨⟨⟨⟨c43340, c43353 h⟩, ⟨c43354 h, c43356⟩⟩, ⟨⟨c43357, c43360⟩, ⟨c43361, c43364⟩⟩⟩, ⟨⟨⟨c43366, c43368⟩, ⟨c43369 h, c43370⟩⟩, ⟨⟨c43384 h, c43386 h⟩, ⟨c43390 h, c43391 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c43394 h, c43397 h⟩, ⟨c43398 h, c43399 h⟩⟩, ⟨⟨c43400 h, c43401 h⟩, ⟨c43404 h, c43405 h⟩⟩⟩, ⟨⟨⟨c43406 h, c43407 h⟩, ⟨c43408, c43437⟩⟩, ⟨⟨c43439, c43440⟩, ⟨c43441, c43445⟩⟩⟩⟩, ⟨⟨⟨⟨c43447, c43448⟩, ⟨c43449, c43452 h⟩⟩, ⟨⟨c43455, c43456⟩, ⟨c43457, c43458⟩⟩⟩, ⟨⟨⟨c43459 h, c43461⟩, ⟨c43465 h, c43469⟩⟩, ⟨⟨c43476, c43482⟩, ⟨c43484, c43486⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c43487, c43488⟩, ⟨c43492, c43494⟩⟩, ⟨⟨c43496, c43499 h⟩, ⟨c43503, c43510⟩⟩⟩, ⟨⟨⟨c43539, c43547 h⟩, ⟨c43550, c43557⟩⟩, ⟨⟨c43586, c43594 h⟩, ⟨c43597, c43601⟩⟩⟩⟩, ⟨⟨⟨⟨c43604, c43633⟩, ⟨c43637, c43641 h⟩⟩, ⟨⟨c43648, c43651⟩, ⟨c43684, c43688 h⟩⟩⟩, ⟨⟨⟨c43690, c43691⟩, ⟨c43693, c43694⟩⟩, ⟨⟨c43698 h, c43699 h⟩, ⟨c43700 h, c43701⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c43702, c43704⟩, ⟨c43709 h, c43710 h⟩⟩, ⟨⟨c43711 h, c43712⟩, ⟨c43740, c43741⟩⟩⟩, ⟨⟨⟨c43743, c43744⟩, ⟨c43745, c43748⟩⟩, ⟨⟨c43749, c43751⟩, ⟨c43752, c43753⟩⟩⟩⟩, ⟨⟨⟨⟨c43756 h, c43757 h⟩, ⟨c43758 h, c43759⟩⟩, ⟨⟨c43788, c43790⟩, ⟨c43791, c43792⟩⟩⟩, ⟨⟨⟨c43795, c43796⟩, ⟨c43798, c43800⟩⟩, ⟨⟨c43803 h, c43807⟩, ⟨c43814, c43843⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c43851 h, c43854⟩, ⟨c43861, c43890⟩⟩, ⟨⟨c43898 h, c43901⟩, ⟨c43903, c43908⟩⟩⟩, ⟨⟨⟨c43937, c43939⟩, ⟨c43945 h, c43948⟩⟩, ⟨⟨c43950, c43952⟩, ⟨c43955, c43984⟩⟩⟩⟩, ⟨⟨⟨⟨c43986, c43988⟩, ⟨c43992 h, c43995⟩⟩, ⟨⟨c43997, c43999⟩, ⟨c44002, c44003⟩⟩⟩, ⟨⟨⟨c44004, c44008⟩, ⟨c44012 h, c44016⟩⟩, ⟨⟨c44023, c44029⟩, ⟨c44031, c44033⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c44034, c44035⟩, ⟨c44038 h, c44039 h⟩⟩, ⟨⟨c44042, c44044⟩, ⟨c44045, c44046⟩⟩⟩, ⟨⟨⟨c44049, c44077⟩, ⟨c44078, c44080⟩⟩, ⟨⟨c44082, c44086 h⟩, ⟨c44087 h, c44140⟩⟩⟩⟩, ⟨⟨⟨⟨c44143, c44144⟩, ⟨c44145, c44150 h⟩⟩, ⟨⟨c44152, c44159⟩, ⟨c44166, c44170⟩⟩⟩, ⟨⟨⟨c44176, c44180 h⟩, ⟨c44182, c44183⟩⟩, ⟨⟨c44185, c44190 h⟩, ⟨c44191 h, c44192 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44193, c44194⟩, ⟨c44196, c44197⟩⟩, ⟨⟨c44201 h, c44202 h⟩, ⟨c44203 h, c44204⟩⟩⟩, ⟨⟨⟨c44207, c44209⟩, ⟨c44212, c44213⟩⟩, ⟨⟨c44214, c44216 h⟩, ⟨c44217, c44219 h⟩⟩⟩⟩, ⟨⟨⟨⟨c44221, c44225⟩, ⟨c44228, c44232⟩⟩, ⟨⟨c44235, c44239⟩, ⟨c44240, c44241⟩⟩⟩, ⟨⟨⟨c44243, c44245⟩, ⟨c44247, c44248 h⟩⟩, ⟨⟨c44249 h, c44250 h⟩, ⟨c44251, c44252⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c44254, c44256⟩, ⟨c44257, c44259⟩⟩, ⟨⟨c44288, c44290⟩, ⟨c44292, c44293⟩⟩⟩, ⟨⟨⟨c44294, c44295 h⟩, ⟨c44296 h, c44299⟩⟩, ⟨⟨c44301, c44302⟩, ⟨c44303, c44307⟩⟩⟩⟩, ⟨⟨⟨⟨c44309, c44311⟩, ⟨c44314, c44344 h⟩⟩, ⟨⟨c44345, c44346⟩, ⟨c44348, c44349⟩⟩⟩, ⟨⟨⟨c44350, c44354⟩, ⟨c44356, c44357⟩⟩, ⟨⟨c44358, c44360⟩, ⟨c44361, c44362⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44363, c44366⟩, ⟨c44367, c44371 h⟩⟩, ⟨⟨c44372, c44375⟩, ⟨c44379, c44380⟩⟩⟩, ⟨⟨⟨c44381, c44382⟩, ⟨c44383, c44384⟩⟩, ⟨⟨c44386, c44388⟩, ⟨c44389 h, c44390 h⟩⟩⟩⟩, c44391 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39585
