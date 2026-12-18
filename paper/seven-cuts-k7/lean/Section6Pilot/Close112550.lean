import Section6Pilot.Attach112550
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.JointLinkData
import Section6Pilot.Batch00
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112550
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112550 Attach112550 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach112550.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach112550.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach112550.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach112550.val Selector.valuation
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

private theorem c11570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112550) : v t A B 2 → ¬ v t A B 21 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth false 20 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112550 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112550 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112550 2 j = true) j hj)

private theorem c11573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112550) : v t A B 57 → ¬ v t A B 76 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth true 20 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112550 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112550 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112550 2 j = true) j hj)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112550 i j = true) : False := by
  have agree : Realizes G t 112550 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112550 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  have jIn : Joint.Rows.Inputs112550 G t A B (v t A B) := {
    crit := crit, sep := sep, cut := cut, graph := adj,
    sel111 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 111) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp,
    sel112 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 112) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp,
    sel114 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 114) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp,
    sel115 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 115) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp,
    sel116 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 116) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp,
    sel118 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 118) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp,
    sel119 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 119) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp,
    sel120 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 120) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp,
    sel121 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 121) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp,
    sel122 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 122) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp,
    sel123 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 123) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp,
    sel124 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 124) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp,
    sel125 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 125) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp,
    sel126 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 126) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp,
    sel255 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 255) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp,
    sel257 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 257) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp,
    sel259 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 259) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp,
    sel261 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 261) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp,
    sel263 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 263) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp,
    sel265 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 265) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp,
    sel267 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 267) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp,
    sel269 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 269) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp,
    sel287 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 287) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp,
    sel289 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 289) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp,
    sel291 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 291) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp,
    sel293 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 293) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp,
    sel295 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 295) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp,
    sel297 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 297) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp,
    sel299 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 299) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp,
    sel301 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 301) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp,
    sel431 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 431) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp,
    sel432 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 432) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp,
    sel433 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 433) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp,
    sel434 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 434) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp,
    sel435 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 435) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp,
    sel436 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 436) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp,
    sel437 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 437) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp,
    sel438 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 438) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp,
    sel439 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 439) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp,
    sel440 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 440) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp,
    sel441 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 441) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp,
    sel442 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 442) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp,
    sel443 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 443) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp,
    sel444 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 444) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp,
    sel445 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 445) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp,
    sel446 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 446) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp
  }
  exact R112550.unsat (v t A B) (show R112550.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨no 20 (by decide), no 24 (by decide)⟩, ⟨row288 h.agree (rest t A B), row335 h.agree (rest t A B)⟩⟩, ⟨⟨row416 h.agree (rest t A B), row491 h.agree (rest t A B)⟩, ⟨row492 h.agree (rest t A B), row845 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row846 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5637 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6533 h.agree (rest t A B), row6589 h.agree (rest t A B)⟩⟩, ⟨⟨row6649 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10521 h.agree (rest t A B)⟩, ⟨row10522 h.agree (rest t A B), row11009 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11010 h.agree (rest t A B), row11053 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11054 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c11570 h⟩⟩, ⟨⟨c11573 h, Joint.Rows.row112550_44600 jIn⟩, ⟨Joint.Rows.row112550_44821 jIn, Joint.Rows.row112550_44823 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112550_44825 jIn, Joint.Rows.row112550_44831 jIn⟩, ⟨Joint.Rows.row112550_44833 jIn, Joint.Rows.row112550_44916 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_45015 jIn, Joint.Rows.row112550_45017 jIn⟩, ⟨Joint.Rows.row112550_45019 jIn, Joint.Rows.row112550_45021 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row112550_45023 jIn, Joint.Rows.row112550_45025 jIn⟩, ⟨Joint.Rows.row112550_45027 jIn, Joint.Rows.row112550_45029 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_45031 jIn, Joint.Rows.row112550_45108 jIn⟩, ⟨Joint.Rows.row112550_45207 jIn, Joint.Rows.row112550_45209 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112550_45213 jIn, Joint.Rows.row112550_45215 jIn⟩, ⟨Joint.Rows.row112550_45217 jIn, Joint.Rows.row112550_45425 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_45427 jIn, Joint.Rows.row112550_45429 jIn⟩, ⟨Joint.Rows.row112550_45435 jIn, Joint.Rows.row112550_45437 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112550_45439 jIn, Joint.Rows.row112550_45643 jIn⟩, ⟨Joint.Rows.row112550_45645 jIn, Joint.Rows.row112550_45647 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_45651 jIn, Joint.Rows.row112550_45653 jIn⟩, ⟨Joint.Rows.row112550_45655 jIn, Joint.Rows.row112550_45754 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112550_45871 jIn, Joint.Rows.row112550_45873 jIn⟩, ⟨Joint.Rows.row112550_45875 jIn, Joint.Rows.row112550_45881 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_45883 jIn, Joint.Rows.row112550_45885 jIn⟩, ⟨Joint.Rows.row112550_45976 jIn, Joint.Rows.row112550_46099 jIn⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row112550_46101 jIn, Joint.Rows.row112550_46103 jIn⟩, ⟨Joint.Rows.row112550_46109 jIn, Joint.Rows.row112550_46111 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_46113 jIn, Joint.Rows.row112550_46365 jIn⟩, ⟨Joint.Rows.row112550_46367 jIn, Joint.Rows.row112550_46369 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112550_46375 jIn, Joint.Rows.row112550_46377 jIn⟩, ⟨Joint.Rows.row112550_46379 jIn, Joint.Rows.row112550_55270 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_55429 jIn, Joint.Rows.row112550_55584 jIn⟩, ⟨Joint.Rows.row112550_55741 jIn, Joint.Rows.row112550_55839 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112550_56039 jIn, Joint.Rows.row112550_56169 jIn⟩, ⟨Joint.Rows.row112550_56982 jIn, Joint.Rows.row112550_57105 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_57234 jIn, Joint.Rows.row112550_57361 jIn⟩, ⟨Joint.Rows.row112550_57437 jIn, Joint.Rows.row112550_57519 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112550_57601 jIn, Joint.Rows.row112550_57691 jIn⟩, ⟨Joint.Rows.row112550_60323 jIn, Joint.Rows.row112550_60333 jIn⟩⟩, ⟨⟨Joint.Rows.row112550_60343 jIn, Joint.Rows.row112550_60351 jIn⟩, ⟨Joint.Rows.row112550_60360 jIn, Joint.Rows.row112550_60362 jIn⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112550
