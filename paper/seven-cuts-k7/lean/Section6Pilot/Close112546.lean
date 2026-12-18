import Section6Pilot.Attach112546
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.JointLinkData
import Section6Pilot.Batch01
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112546
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112546 Attach112546 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  match k with
  | 543 => ordFull t A {4,5,6} {0,1,3} 2 1
  | 544 => ordFull t B {4,5,6} {0,1,3} 2 1
  | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach112546.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 70) (hid : (if rev then 70 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 70 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112546.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 70) (hid : (if rev then 70 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 70 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112546.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 70) (hid : (if rev then 70 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 70 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112546.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 70)
    (hid : (if rev then 70 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 70 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112546.val Selector.valuation
  rw [show (if rev then 70 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 70)
    (hid : (if rev then 70 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach112546.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (70 + k + 1) := by
  unfold v Attach112546.val Selector.valuation
  have hlen : 70 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 543 ↔ ordFull t A {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach112546.val Selector.valuation
  rw [Membership.selector 543 (by decide)]
  rfl

private theorem aux544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 544 ↔ ordFull t B {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach112546.val Selector.valuation
  rw [Membership.selector 544 (by decide)]
  rfl

private theorem c16530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 1 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c16532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 71 → ¬ v t A B 73 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 2 73 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 0 71 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c16534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 17 → ¬ v t A B 36 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 16 17 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c16536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 87 → ¬ v t A B 106 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 35 106 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 16 87 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c16560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 543 → ¬ v t A B 36 → False := by
  intro p deny
  have mem := (aux543.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 35 36 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 543 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux543.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 5 6 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 543 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux543.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 4 5 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 2 → ¬ v t A B 543 → ¬ v t A B 46 → False := by
  intro p na543 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 45 46 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112546 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na543 (aux543.mpr hand)

private theorem c16569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 2 → ¬ v t A B 543 → ¬ v t A B 36 → False := by
  intro p na543 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 35 36 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112546 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na543 (aux543.mpr hand)

private theorem c16570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 2 → ¬ v t A B 543 → ¬ v t A B 10 → False := by
  intro p na543 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 9 10 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112546 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na543 (aux543.mpr hand)

private theorem c16571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 544 → ¬ v t A B 106 → False := by
  intro p deny
  have mem := (aux544.mp p).1
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 35 106 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 544 → ¬ v t A B 76 → False := by
  intro p deny
  have mem := ((aux544.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 5 76 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 544 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := ((aux544.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 4 75 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 72 → ¬ v t A B 544 → ¬ v t A B 116 → False := by
  intro p na544 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 72 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 45 116 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112546 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na544 (aux544.mpr hand)

private theorem c16580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 72 → ¬ v t A B 544 → ¬ v t A B 106 → False := by
  intro p na544 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 72 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 35 106 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112546 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na544 (aux544.mpr hand)

private theorem c16581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112546) : v t A B 72 → ¬ v t A B 544 → ¬ v t A B 80 → False := by
  intro p na544 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 72 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 9 80 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112546 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112546 2 j ≠ true → j = 1 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na544 (aux544.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112546 i j = true) : False := by
  have agree : Realizes G t 112546 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112546 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  have jIn : Joint.Rows.Inputs112546 G t A B (v t A B) := {
    crit := crit, sep := sep, cut := cut, graph := adj,
    sel141 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 141) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp,
    sel143 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 143) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp,
    sel144 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 144) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp,
    sel145 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 145) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp,
    sel146 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 146) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp,
    sel147 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 147) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp,
    sel148 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 148) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp,
    sel149 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 149) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp,
    sel150 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 150) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp,
    sel152 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 152) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp,
    sel153 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 153) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp,
    sel154 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 154) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp,
    sel155 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 155) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp,
    sel156 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 156) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp,
    sel164 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 164) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp,
    sel221 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 221) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp,
    sel225 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 225) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp,
    sel227 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 227) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp,
    sel272 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 272) (rev := true) (d := 56) (i := 69) (by decide) rfl).mp,
    sel276 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 276) (rev := true) (d := 56) (i := 65) (by decide) rfl).mp,
    sel279 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 279) (rev := false) (d := 56) (i := 5) (by decide) rfl).mp,
    sel283 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 283) (rev := false) (d := 56) (i := 1) (by decide) rfl).mp,
    sel301 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 301) (rev := false) (d := 50) (i := 77) (by decide) rfl).mp,
    sel303 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 303) (rev := false) (d := 50) (i := 73) (by decide) rfl).mp,
    sel304 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 304) (rev := true) (d := 50) (i := 73) (by decide) rfl).mp,
    sel307 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 307) (rev := false) (d := 50) (i := 65) (by decide) rfl).mp,
    sel308 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 308) (rev := true) (d := 50) (i := 65) (by decide) rfl).mp,
    sel310 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 310) (rev := true) (d := 50) (i := 13) (by decide) rfl).mp,
    sel312 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 312) (rev := true) (d := 50) (i := 9) (by decide) rfl).mp,
    sel313 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 313) (rev := false) (d := 50) (i := 5) (by decide) rfl).mp,
    sel314 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 314) (rev := true) (d := 50) (i := 5) (by decide) rfl).mp,
    sel315 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 315) (rev := false) (d := 50) (i := 1) (by decide) rfl).mp,
    sel316 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 316) (rev := true) (d := 50) (i := 1) (by decide) rfl).mp,
    sel317 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 317) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp,
    sel319 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 319) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp,
    sel321 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 321) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp,
    sel328 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 328) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp,
    sel329 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 329) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp,
    sel330 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 330) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp,
    sel331 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 331) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp,
    sel349 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 349) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp,
    sel351 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 351) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp,
    sel352 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 352) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp,
    sel353 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 353) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp,
    sel355 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 355) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp,
    sel357 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 357) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp,
    sel358 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 358) (rev := true) (d := 42) (i := 21) (by decide) rfl).mp,
    sel359 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 359) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp,
    sel360 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 360) (rev := true) (d := 42) (i := 17) (by decide) rfl).mp,
    sel361 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 361) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp,
    sel362 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 362) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp,
    sel363 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 363) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp,
    sel364 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 364) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp,
    sel365 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 365) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp,
    sel369 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 369) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp,
    sel371 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 371) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp,
    sel373 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 373) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp,
    sel374 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 374) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp,
    sel375 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 375) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp,
    sel376 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 376) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp,
    sel429 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 429) (rev := false) (d := 25) (i := 102) (by decide) rfl).mp,
    sel433 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 433) (rev := false) (d := 25) (i := 70) (by decide) rfl).mp,
    sel437 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 437) (rev := false) (d := 25) (i := 38) (by decide) rfl).mp,
    sel438 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 438) (rev := true) (d := 25) (i := 38) (by decide) rfl).mp,
    sel439 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 439) (rev := false) (d := 25) (i := 34) (by decide) rfl).mp,
    sel440 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 440) (rev := true) (d := 25) (i := 34) (by decide) rfl).mp,
    sel511 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 511) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp,
    sel512 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 512) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp,
    sel513 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 513) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp,
    sel514 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 514) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp,
    sel515 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 515) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp,
    sel516 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 516) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp,
    sel517 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 517) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp,
    sel518 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 518) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp,
    sel519 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 519) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp,
    sel520 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 520) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp,
    sel521 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 521) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp,
    sel522 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 522) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp
  }
  exact R112546.unsat (v t A B) (show R112546.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 4 (by decide)⟩⟩, ⟨⟨no 5 (by decide), no 9 (by decide)⟩, ⟨no 13 (by decide), no 14 (by decide)⟩⟩⟩, ⟨⟨⟨no 35 (by decide), no 45 (by decide)⟩, ⟨row354 h.agree (rest t A B), row355 h.agree (rest t A B)⟩⟩, ⟨⟨row361 h.agree (rest t A B), row367 h.agree (rest t A B)⟩, ⟨row438 h.agree (rest t A B), row439 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row500 h.agree (rest t A B), row501 h.agree (rest t A B)⟩, ⟨row507 h.agree (rest t A B), row513 h.agree (rest t A B)⟩⟩, ⟨⟨row610 h.agree (rest t A B), row611 h.agree (rest t A B)⟩, ⟨row714 h.agree (rest t A B), row715 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row718 h.agree (rest t A B), row719 h.agree (rest t A B)⟩, ⟨row792 h.agree (rest t A B), row793 h.agree (rest t A B)⟩⟩, ⟨⟨row870 h.agree (rest t A B), row871 h.agree (rest t A B)⟩, ⟨row874 h.agree (rest t A B), row875 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row876 h.agree (rest t A B), row877 h.agree (rest t A B)⟩, ⟨row950 h.agree (rest t A B), row951 h.agree (rest t A B)⟩⟩, ⟨⟨row1032 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1033 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1034 h.agree (rest t A B), row1035 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1104 h.agree (rest t A B), row1105 h.agree (rest t A B)⟩, ⟨row1200 h.agree (rest t A B), row1201 h.agree (rest t A B)⟩⟩, ⟨⟨row1282 h.agree (rest t A B), row1416 h.agree (rest t A B)⟩, ⟨row1421 h.agree (rest t A B), row1506 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1507 h.agree (rest t A B), row1570 h.agree (rest t A B)⟩, ⟨row1575 h.agree (rest t A B), row1652 h.agree (rest t A B)⟩⟩, ⟨⟨row1653 h.agree (rest t A B), row1722 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1723 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3700 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3701 h.agree (rest t A B), row3776 h.agree (rest t A B)⟩, ⟨row3777 h.agree (rest t A B), row3856 h.agree (rest t A B)⟩⟩, ⟨⟨row3857 h.agree (rest t A B), row3968 h.agree (rest t A B)⟩, ⟨row3969 h.agree (rest t A B), row4056 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4057 h.agree (rest t A B), row4132 h.agree (rest t A B)⟩, ⟨row4133 h.agree (rest t A B), row4190 h.agree (rest t A B)⟩⟩, ⟨⟨row4191 h.agree (rest t A B), row4306 h.agree (rest t A B)⟩, ⟨row4307 h.agree (rest t A B), row4376 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row4377 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5736 h.agree (rest t A B)⟩, ⟨row5737 h.agree (rest t A B), row5796 h.agree (rest t A B)⟩⟩, ⟨⟨row5797 h.agree (rest t A B), row5874 h.agree (rest t A B)⟩, ⟨row5875 h.agree (rest t A B), row5928 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5929 h.agree (rest t A B), row6014 h.agree (rest t A B)⟩, ⟨row6015 h.agree (rest t A B), row6027 h.agree (rest t A B)⟩⟩, ⟨⟨row6105 h.agree (rest t A B), row6168 h.agree (rest t A B)⟩, ⟨row6169 h.agree (rest t A B), row6181 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6275 h.agree (rest t A B), row6368 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6369 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6972 h.agree (rest t A B)⟩⟩, ⟨⟨row6973 h.agree (rest t A B), row7050 h.agree (rest t A B)⟩, ⟨row7051 h.agree (rest t A B), row7132 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7133 h.agree (rest t A B), row7210 h.agree (rest t A B)⟩, ⟨row7211 h.agree (rest t A B), row7266 h.agree (rest t A B)⟩⟩, ⟨⟨row7273 h.agree (rest t A B), row7279 h.agree (rest t A B)⟩, ⟨row7336 h.agree (rest t A B), row7343 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7452 h.agree (rest t A B), row7453 h.agree (rest t A B)⟩, ⟨row7542 h.agree (rest t A B), row7543 h.agree (rest t A B)⟩⟩, ⟨⟨row7652 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7653 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7655 h.agree (rest t A B), row7730 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7731 h.agree (rest t A B), row7794 h.agree (rest t A B)⟩, ⟨row7795 h.agree (rest t A B), row7882 h.agree (rest t A B)⟩⟩, ⟨⟨row7883 h.agree (rest t A B), row7934 h.agree (rest t A B)⟩, ⟨row7935 h.agree (rest t A B), row8010 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8108 h.agree (rest t A B), row8220 h.agree (rest t A B)⟩, ⟨row8221 h.agree (rest t A B), row8320 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row8321 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8876 h.agree (rest t A B)⟩, ⟨row8877 h.agree (rest t A B), row8950 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row8951 h.agree (rest t A B), row9028 h.agree (rest t A B)⟩, ⟨row9029 h.agree (rest t A B), row9104 h.agree (rest t A B)⟩⟩, ⟨⟨row9105 h.agree (rest t A B), row9170 h.agree (rest t A B)⟩, ⟨row9171 h.agree (rest t A B), row9402 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9478 h.agree (rest t A B), row9491 h.agree (rest t A B)⟩, ⟨row9564 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9565 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row9569 h.agree (rest t A B), row9628 h.agree (rest t A B)⟩, ⟨row9629 h.agree (rest t A B), row9677 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9775 h.agree (rest t A B), row10008 h.agree (rest t A B)⟩, ⟨row10009 h.agree (rest t A B), row10110 h.agree (rest t A B)⟩⟩, ⟨⟨row10111 h.agree (rest t A B), row10198 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10199 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12008 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12009 h.agree (rest t A B), row12082 h.agree (rest t A B)⟩, ⟨row12083 h.agree (rest t A B), row12140 h.agree (rest t A B)⟩⟩, ⟨⟨row12141 h.agree (rest t A B), row12230 h.agree (rest t A B)⟩, ⟨row12231 h.agree (rest t A B), row12496 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12497 h.agree (rest t A B), row12594 h.agree (rest t A B)⟩, ⟨row12595 h.agree (rest t A B), row12670 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row12671 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15184 h.agree (rest t A B)⟩, ⟨row15185 h.agree (rest t A B), row15350 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15351 h.agree (rest t A B), row15356 h.agree (rest t A B)⟩, ⟨row15357 h.agree (rest t A B), row15434 h.agree (rest t A B)⟩⟩, ⟨⟨row15435 h.agree (rest t A B), row15552 h.agree (rest t A B)⟩, ⟨row15616 h.agree (rest t A B), row15617 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15620 h.agree (rest t A B), row15621 h.agree (rest t A B)⟩, ⟨row15692 h.agree (rest t A B), row15693 h.agree (rest t A B)⟩⟩, ⟨⟨row15696 h.agree (rest t A B), row15697 h.agree (rest t A B)⟩, ⟨row15770 h.agree (rest t A B), row15771 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15862 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15863 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c16530 h, c16532 h⟩⟩, ⟨⟨c16534 h, c16536 h⟩, ⟨c16560, c16561⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c16563, c16568 h⟩, ⟨c16569 h, c16570 h⟩⟩, ⟨⟨c16571, c16572⟩, ⟨c16574, c16579 h⟩⟩⟩, ⟨⟨⟨c16580 h, c16581 h⟩, ⟨Joint.Rows.row112546_64298 jIn, Joint.Rows.row112546_64300 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_64301 jIn, Joint.Rows.row112546_64415 jIn⟩, ⟨Joint.Rows.row112546_64421 jIn, Joint.Rows.row112546_64490 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112546_64491 jIn, Joint.Rows.row112546_64493 jIn⟩, ⟨Joint.Rows.row112546_64495 jIn, Joint.Rows.row112546_64496 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_64497 jIn, Joint.Rows.row112546_64499 jIn⟩, ⟨Joint.Rows.row112546_64556 jIn, Joint.Rows.row112546_64557 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112546_64558 jIn, Joint.Rows.row112546_64559 jIn⟩, ⟨Joint.Rows.row112546_64560 jIn, Joint.Rows.row112546_64562 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_64564 jIn, Joint.Rows.row112546_64565 jIn⟩, ⟨Joint.Rows.row112546_64566 jIn, Joint.Rows.row112546_64567 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row112546_64611 jIn, Joint.Rows.row112546_64612 jIn⟩, ⟨Joint.Rows.row112546_64613 jIn, Joint.Rows.row112546_64655 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_64657 jIn, Joint.Rows.row112546_64713 jIn⟩, ⟨Joint.Rows.row112546_64719 jIn, Joint.Rows.row112546_64790 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112546_64791 jIn, Joint.Rows.row112546_64794 jIn⟩, ⟨Joint.Rows.row112546_64875 jIn, Joint.Rows.row112546_64879 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_64929 jIn, Joint.Rows.row112546_64932 jIn⟩, ⟨Joint.Rows.row112546_64933 jIn, Joint.Rows.row112546_65043 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112546_65045 jIn, Joint.Rows.row112546_65049 jIn⟩, ⟨Joint.Rows.row112546_65051 jIn, Joint.Rows.row112546_65142 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_65143 jIn, Joint.Rows.row112546_65144 jIn⟩, ⟨Joint.Rows.row112546_65145 jIn, Joint.Rows.row112546_65146 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112546_70037 jIn, Joint.Rows.row112546_70122 jIn⟩, ⟨Joint.Rows.row112546_70217 jIn, Joint.Rows.row112546_70310 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_70510 jIn, Joint.Rows.row112546_70734 jIn⟩, ⟨Joint.Rows.row112546_74092 jIn, Joint.Rows.row112546_74187 jIn⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨Joint.Rows.row112546_74234 jIn, Joint.Rows.row112546_74281 jIn⟩, ⟨Joint.Rows.row112546_74291 jIn, Joint.Rows.row112546_74524 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_74578 jIn, Joint.Rows.row112546_74664 jIn⟩, ⟨Joint.Rows.row112546_74777 jIn, Joint.Rows.row112546_74839 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112546_74946 jIn, Joint.Rows.row112546_75115 jIn⟩, ⟨Joint.Rows.row112546_75192 jIn, Joint.Rows.row112546_75211 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_75277 jIn, Joint.Rows.row112546_75327 jIn⟩, ⟨Joint.Rows.row112546_75354 jIn, Joint.Rows.row112546_75445 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112546_75513 jIn, Joint.Rows.row112546_76393 jIn⟩, ⟨Joint.Rows.row112546_76411 jIn, Joint.Rows.row112546_76510 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_76526 jIn, Joint.Rows.row112546_76831 jIn⟩, ⟨Joint.Rows.row112546_76837 jIn, Joint.Rows.row112546_76839 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112546_76869 jIn, Joint.Rows.row112546_76871 jIn⟩, ⟨Joint.Rows.row112546_76961 jIn, Joint.Rows.row112546_76963 jIn⟩⟩, ⟨⟨Joint.Rows.row112546_77090 jIn, Joint.Rows.row112546_77092 jIn⟩, ⟨Joint.Rows.row112546_77122 jIn, Joint.Rows.row112546_77124 jIn⟩⟩⟩⟩⟩, ⟨⟨Joint.Rows.row112546_77126 jIn, Joint.Rows.row112546_79285 jIn⟩, Joint.Rows.row112546_79347 jIn⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112546
