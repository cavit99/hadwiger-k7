import Section6Pilot.Attach241634
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.JointLinkData
import Section6Pilot.Batch00
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble241634
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask241634 Attach241634 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  match k with
  | 507 => ordFull t A {4,5,6} {0,1,3} 2 1
  | 508 => ordFull t B {4,5,6} {0,1,3} 2 1
  | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach241634.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 52) (hid : (if rev then 52 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 52 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241634.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 52) (hid : (if rev then 52 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 52 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241634.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 52) (hid : (if rev then 52 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 52 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241634.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 52)
    (hid : (if rev then 52 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 52 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241634.val Selector.valuation
  rw [show (if rev then 52 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 52)
    (hid : (if rev then 52 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach241634.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (52 + k + 1) := by
  unfold v Attach241634.val Selector.valuation
  have hlen : 52 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 507 ↔ ordFull t A {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach241634.val Selector.valuation
  rw [Membership.selector 507 (by decide)]
  rfl

private theorem aux508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 508 ↔ ordFull t B {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach241634.val Selector.valuation
  rw [Membership.selector 508 (by decide)]
  rfl

private theorem c11776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241634) : v t A B 18 → ¬ v t A B 32 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 31 32 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 17 18 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c11778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241634) : v t A B 70 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 31 84 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 17 70 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c11802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 507 → ¬ v t A B 32 → False := by
  intro p deny
  have mem := (aux507.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 31 32 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c11811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241634) : v t A B 3 → ¬ v t A B 507 → ¬ v t A B 32 → False := by
  intro p na507 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 31 32 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 241634 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 241634 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 241634 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na507 (aux507.mpr hand)

private theorem c11813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 508 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := (aux508.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 31 84 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c11822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241634) : v t A B 55 → ¬ v t A B 508 → ¬ v t A B 84 → False := by
  intro p na508 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 2 55 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 31 84 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 241634 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 241634 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 241634 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na508 (aux508.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241634 i j = true) : False := by
  have agree : Realizes G t 241634 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 241634 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  have jIn : Joint.Rows.Inputs241634 G t A B (v t A B) := {
    crit := crit, sep := sep, cut := cut, graph := adj,
    sel105 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 105) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp,
    sel107 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 107) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp,
    sel109 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 109) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp,
    sel111 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 111) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp,
    sel113 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 113) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp,
    sel115 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 115) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp,
    sel117 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 117) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp,
    sel119 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 119) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp,
    sel121 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 121) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp,
    sel122 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 122) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp,
    sel123 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 123) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp,
    sel124 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 124) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp,
    sel125 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 125) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp,
    sel126 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 126) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp,
    sel127 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 127) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp,
    sel128 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 128) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp,
    sel130 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 130) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp,
    sel131 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 131) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp,
    sel132 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 132) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp,
    sel133 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 133) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp,
    sel134 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 134) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp,
    sel135 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 135) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp,
    sel136 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 136) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp,
    sel234 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 234) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp,
    sel236 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 236) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp,
    sel238 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 238) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp,
    sel240 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 240) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp,
    sel242 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 242) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp,
    sel244 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 244) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp,
    sel246 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 246) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp,
    sel248 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 248) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp,
    sel442 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 442) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp,
    sel444 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 444) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp,
    sel446 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 446) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp,
    sel448 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 448) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp,
    sel450 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 450) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp,
    sel452 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 452) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp,
    sel454 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 454) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp,
    sel456 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 456) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp,
    sel457 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 457) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp,
    sel459 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 459) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp,
    sel460 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 460) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp,
    sel461 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 461) (rev := false) (d := 13) (i := 82) (by decide) rfl).mp,
    sel462 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 462) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp,
    sel463 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 463) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp,
    sel464 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 464) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp,
    sel465 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 465) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp,
    sel466 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 466) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp,
    sel467 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 467) (rev := false) (d := 13) (i := 34) (by decide) rfl).mp,
    sel468 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 468) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp,
    sel469 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 469) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp,
    sel470 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 470) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp,
    sel471 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 471) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp,
    sel472 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 472) (rev := true) (d := 13) (i := 2) (by decide) rfl).mp,
    sel489 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 489) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp,
    sel490 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 490) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp,
    sel491 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 491) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp,
    sel492 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 492) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp,
    sel493 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 493) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp,
    sel494 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 494) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp,
    sel495 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 495) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp,
    sel496 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 496) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp,
    sel497 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 497) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp,
    sel498 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 498) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp,
    sel499 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 499) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp,
    sel500 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 500) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp,
    sel501 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 501) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp,
    sel502 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 502) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp,
    sel503 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 503) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp,
    sel504 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 504) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp
  }
  exact R241634.unsat (v t A B) (show R241634.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨no 31 (by decide), no 41 (by decide)⟩, ⟨row268 h.agree (rest t A B), row282 h.agree (rest t A B)⟩⟩, ⟨⟨row318 h.agree (rest t A B), row370 h.agree (rest t A B)⟩, ⟨row384 h.agree (rest t A B), row438 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row710 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row946 h.agree (rest t A B)⟩, ⟨row947 h.agree (rest t A B), row1021 h.agree (rest t A B)⟩⟩, ⟨⟨row1186 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1187 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4327 h.agree (rest t A B), row4453 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row10339 h.agree (rest t A B), row10409 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10411 h.agree (rest t A B), row10784 h.agree (rest t A B)⟩⟩, ⟨⟨row10854 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10855 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11709 h.agree (rest t A B), row11770 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row11771 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c11776 h⟩, ⟨c11778 h, c11802⟩⟩, ⟨⟨c11811 h, c11813⟩, ⟨c11822 h, Joint.Rows.row241634_44385 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row241634_44730 jIn, Joint.Rows.row241634_44732 jIn⟩, ⟨Joint.Rows.row241634_44734 jIn, Joint.Rows.row241634_44773 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_45030 jIn, Joint.Rows.row241634_45032 jIn⟩, ⟨Joint.Rows.row241634_45034 jIn, Joint.Rows.row241634_45036 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241634_45040 jIn, Joint.Rows.row241634_45077 jIn⟩, ⟨Joint.Rows.row241634_45308 jIn, Joint.Rows.row241634_45310 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_45312 jIn, Joint.Rows.row241634_45314 jIn⟩, ⟨Joint.Rows.row241634_45316 jIn, Joint.Rows.row241634_45343 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241634_45546 jIn, Joint.Rows.row241634_45548 jIn⟩, ⟨Joint.Rows.row241634_45550 jIn, Joint.Rows.row241634_45552 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_45554 jIn, Joint.Rows.row241634_45590 jIn⟩, ⟨Joint.Rows.row241634_45935 jIn, Joint.Rows.row241634_45937 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241634_45939 jIn, Joint.Rows.row241634_45941 jIn⟩, ⟨Joint.Rows.row241634_45945 jIn, Joint.Rows.row241634_45979 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_46324 jIn, Joint.Rows.row241634_46326 jIn⟩, ⟨Joint.Rows.row241634_46328 jIn, Joint.Rows.row241634_46330 jIn⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨Joint.Rows.row241634_46334 jIn, Joint.Rows.row241634_46359 jIn⟩, ⟨Joint.Rows.row241634_46624 jIn, Joint.Rows.row241634_46626 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_46628 jIn, Joint.Rows.row241634_46630 jIn⟩, ⟨Joint.Rows.row241634_46634 jIn, Joint.Rows.row241634_46664 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241634_47009 jIn, Joint.Rows.row241634_47011 jIn⟩, ⟨Joint.Rows.row241634_47013 jIn, Joint.Rows.row241634_47015 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_47019 jIn, Joint.Rows.row241634_49817 jIn⟩, ⟨Joint.Rows.row241634_49948 jIn, Joint.Rows.row241634_50141 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241634_50260 jIn, Joint.Rows.row241634_50492 jIn⟩, ⟨Joint.Rows.row241634_50623 jIn, Joint.Rows.row241634_50853 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_50984 jIn, Joint.Rows.row241634_51212 jIn⟩, ⟨Joint.Rows.row241634_51343 jIn, Joint.Rows.row241634_51547 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241634_51662 jIn, Joint.Rows.row241634_51869 jIn⟩, ⟨Joint.Rows.row241634_52113 jIn, Joint.Rows.row241634_52475 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_52487 jIn, Joint.Rows.row241634_52771 jIn⟩, ⟨Joint.Rows.row241634_52783 jIn, Joint.Rows.row241634_53118 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row241634_53130 jIn, Joint.Rows.row241634_53411 jIn⟩, ⟨Joint.Rows.row241634_53413 jIn, Joint.Rows.row241634_53415 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_53419 jIn, Joint.Rows.row241634_53421 jIn⟩, ⟨Joint.Rows.row241634_53423 jIn, Joint.Rows.row241634_53425 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241634_53427 jIn, Joint.Rows.row241634_53766 jIn⟩, ⟨Joint.Rows.row241634_53778 jIn, Joint.Rows.row241634_54107 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_54119 jIn, Joint.Rows.row241634_54371 jIn⟩, ⟨Joint.Rows.row241634_54381 jIn, Joint.Rows.row241634_54706 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241634_54718 jIn, Joint.Rows.row241634_74720 jIn⟩, ⟨Joint.Rows.row241634_74861 jIn, Joint.Rows.row241634_74984 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_75117 jIn, Joint.Rows.row241634_75252 jIn⟩, ⟨Joint.Rows.row241634_75492 jIn, Joint.Rows.row241634_75612 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241634_79073 jIn, Joint.Rows.row241634_79100 jIn⟩, ⟨Joint.Rows.row241634_79125 jIn, Joint.Rows.row241634_79145 jIn⟩⟩, ⟨⟨Joint.Rows.row241634_79162 jIn, Joint.Rows.row241634_79177 jIn⟩, Joint.Rows.row241634_79194 jIn⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble241634
