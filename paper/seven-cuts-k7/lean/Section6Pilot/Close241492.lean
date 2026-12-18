import Section6Pilot.Attach241492
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.JointLinkData
import Section6Pilot.Batch01
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble241492
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask241492 Attach241492 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  match k with
  | 559 => ordFull t A {0,2,3} {4,5,6} 1 4
  | 560 => ordFull t B {0,2,3} {4,5,6} 1 4
  | 561 => ordFull t A {4,5,6} {0,2,3} 1 0
  | 562 => ordFull t B {4,5,6} {0,2,3} 1 0
  | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach241492.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 63) (hid : (if rev then 63 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 63 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241492.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 63) (hid : (if rev then 63 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 63 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241492.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 63) (hid : (if rev then 63 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 63 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241492.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 63)
    (hid : (if rev then 63 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 63 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach241492.val Selector.valuation
  rw [show (if rev then 63 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 63)
    (hid : (if rev then 63 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach241492.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (63 + k + 1) := by
  unfold v Attach241492.val Selector.valuation
  have hlen : 63 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 559 ↔ ordFull t A {0,2,3} {4,5,6} 1 4 := by
  unfold v Attach241492.val Selector.valuation
  rw [Membership.selector 559 (by decide)]
  rfl

private theorem aux560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 560 ↔ ordFull t B {0,2,3} {4,5,6} 1 4 := by
  unfold v Attach241492.val Selector.valuation
  rw [Membership.selector 560 (by decide)]
  rfl

private theorem aux561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 561 ↔ ordFull t A {4,5,6} {0,2,3} 1 0 := by
  unfold v Attach241492.val Selector.valuation
  rw [Membership.selector 561 (by decide)]
  rfl

private theorem aux562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 562 ↔ ordFull t B {4,5,6} {0,2,3} 1 0 := by
  unfold v Attach241492.val Selector.valuation
  rw [Membership.selector 562 (by decide)]
  rfl

private theorem c16307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 16 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 20 21 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,5,6⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c16309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 79 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 20 84 [0, 1, 0, 0, 2, 3, 3] (TradeIndex.face ⟨1,4,5,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,5,6⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 15 79 [0, 1, 0, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,5,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c16311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux559.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := ((aux559.mp p).2.1 0 (by decide)).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide,
      show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 2, 2, 3, 4, 4] rfl {2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := ((aux559.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 559 → ¬ v t A B 27 → False := by
  intro p deny
  have mem := ((aux559.mp p).2.1 3 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 26 27 (by decide) rfl [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 18 → ¬ v t A B 559 → ¬ v t A B 21 → False := by
  intro p na559 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 17 18 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na559 (aux559.mpr hand)

private theorem c16320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 18 → ¬ v t A B 559 → ¬ v t A B 20 → False := by
  intro p na559 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 17 18 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 19 20 (by decide) rfl [0, 1, 0, 0, 2, 3, 2] rfl {0,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na559 (aux559.mpr hand)

private theorem c16321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 18 → ¬ v t A B 559 → ¬ v t A B 19 → False := by
  intro p na559 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 17 18 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 18 19 (by decide) rfl [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na559 (aux559.mpr hand)

private theorem c16322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 560 → ¬ v t A B 84 → False := by
  intro p deny
  have mem := (aux560.mp p).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 20 84 (by decide) rfl [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 560 → ¬ v t A B 111 → False := by
  intro p deny
  have mem := ((aux560.mp p).2.1 0 (by decide)).1
  rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide,
      show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 47 111 (by decide) rfl [0, 1, 2, 2, 3, 4, 4] rfl {2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 560 → ¬ v t A B 101 → False := by
  intro p deny
  have mem := ((aux560.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 37 101 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 81 → ¬ v t A B 560 → ¬ v t A B 84 → False := by
  intro p na560 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 17 81 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 20 84 (by decide) rfl [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na560 (aux560.mpr hand)

private theorem c16331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 81 → ¬ v t A B 560 → ¬ v t A B 83 → False := by
  intro p na560 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 17 81 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 19 83 (by decide) rfl [0, 1, 0, 0, 2, 3, 2] rfl {0,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 241492 1 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na560 (aux560.mpr hand)

private theorem c16335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 561 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := ((aux561.mp p).2.1 4 (by decide)).1
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide,
      show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 2, 2, 3, 4, 4] rfl {5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 18 → ¬ v t A B 561 → ¬ v t A B 38 → False := by
  intro p na561 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 17 18 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 241492 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na561 (aux561.mpr hand)

private theorem c16343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 18 → ¬ v t A B 561 → ¬ v t A B 27 → False := by
  intro p na561 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 17 18 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 26 27 (by decide) rfl [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 241492 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na561 (aux561.mpr hand)

private theorem c16347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 562 → ¬ v t A B 83 → False := by
  intro p deny
  have mem := ((aux562.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 19 83 (by decide) rfl [0, 1, 0, 0, 2, 3, 2] rfl {4,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c16353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 241492) : v t A B 81 → ¬ v t A B 562 → ¬ v t A B 101 → False := by
  intro p na562 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 17 81 (by decide) rfl [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 37 101 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 241492 1 j = true → ∃ u ∈ ({0,2,3} : Finset V).erase j, Census.bit 241492 1 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 241492 1 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na562 (aux562.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241492 i j = true) : False := by
  have agree : Realizes G t 241492 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 241492 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  have jIn : Joint.Rows.Inputs241492 G t A B (v t A B) := {
    crit := crit, sep := sep, cut := cut, graph := adj,
    sel147 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 147) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp,
    sel149 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 149) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp,
    sel155 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 155) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp,
    sel157 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 157) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp,
    sel192 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 192) (rev := true) (d := 97) (i := 30) (by decide) rfl).mp,
    sel193 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 193) (rev := false) (d := 97) (i := 26) (by decide) rfl).mp,
    sel194 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 194) (rev := true) (d := 97) (i := 26) (by decide) rfl).mp,
    sel195 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 195) (rev := false) (d := 97) (i := 22) (by decide) rfl).mp,
    sel196 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 196) (rev := true) (d := 97) (i := 22) (by decide) rfl).mp,
    sel197 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 197) (rev := false) (d := 97) (i := 18) (by decide) rfl).mp,
    sel198 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 198) (rev := true) (d := 97) (i := 18) (by decide) rfl).mp,
    sel199 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 199) (rev := false) (d := 97) (i := 14) (by decide) rfl).mp,
    sel201 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 201) (rev := false) (d := 97) (i := 10) (by decide) rfl).mp,
    sel202 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 202) (rev := true) (d := 97) (i := 10) (by decide) rfl).mp,
    sel203 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 203) (rev := false) (d := 97) (i := 6) (by decide) rfl).mp,
    sel204 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 204) (rev := true) (d := 97) (i := 6) (by decide) rfl).mp,
    sel205 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 205) (rev := false) (d := 97) (i := 2) (by decide) rfl).mp,
    sel206 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 206) (rev := true) (d := 97) (i := 2) (by decide) rfl).mp,
    sel271 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 271) (rev := false) (d := 73) (i := 54) (by decide) rfl).mp,
    sel272 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 272) (rev := true) (d := 73) (i := 54) (by decide) rfl).mp,
    sel273 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 273) (rev := false) (d := 73) (i := 50) (by decide) rfl).mp,
    sel274 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 274) (rev := true) (d := 73) (i := 50) (by decide) rfl).mp,
    sel275 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 275) (rev := false) (d := 73) (i := 38) (by decide) rfl).mp,
    sel276 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 276) (rev := true) (d := 73) (i := 38) (by decide) rfl).mp,
    sel277 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 277) (rev := false) (d := 73) (i := 34) (by decide) rfl).mp,
    sel278 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 278) (rev := true) (d := 73) (i := 34) (by decide) rfl).mp,
    sel279 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 279) (rev := false) (d := 73) (i := 22) (by decide) rfl).mp,
    sel280 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 280) (rev := true) (d := 73) (i := 22) (by decide) rfl).mp,
    sel281 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 281) (rev := false) (d := 73) (i := 18) (by decide) rfl).mp,
    sel282 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 282) (rev := true) (d := 73) (i := 18) (by decide) rfl).mp,
    sel283 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 283) (rev := false) (d := 73) (i := 6) (by decide) rfl).mp,
    sel285 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 285) (rev := false) (d := 73) (i := 2) (by decide) rfl).mp,
    sel286 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 286) (rev := true) (d := 73) (i := 2) (by decide) rfl).mp,
    sel351 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 351) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp,
    sel352 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 352) (rev := true) (d := 44) (i := 83) (by decide) rfl).mp,
    sel353 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 353) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp,
    sel354 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 354) (rev := true) (d := 44) (i := 81) (by decide) rfl).mp,
    sel355 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 355) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp,
    sel357 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 357) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp,
    sel358 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 358) (rev := true) (d := 44) (i := 65) (by decide) rfl).mp,
    sel359 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 359) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp,
    sel360 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 360) (rev := true) (d := 44) (i := 19) (by decide) rfl).mp,
    sel361 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 361) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp,
    sel362 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 362) (rev := true) (d := 44) (i := 17) (by decide) rfl).mp,
    sel363 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 363) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp,
    sel365 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 365) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp,
    sel399 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 399) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp,
    sel400 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 400) (rev := true) (d := 37) (i := 90) (by decide) rfl).mp,
    sel401 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 401) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp,
    sel402 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 402) (rev := true) (d := 37) (i := 82) (by decide) rfl).mp,
    sel403 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 403) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp,
    sel404 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 404) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp,
    sel405 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 405) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp,
    sel406 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 406) (rev := true) (d := 37) (i := 66) (by decide) rfl).mp,
    sel407 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 407) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp,
    sel408 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 408) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp,
    sel409 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 409) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp,
    sel410 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 410) (rev := true) (d := 37) (i := 18) (by decide) rfl).mp,
    sel411 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 411) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp,
    sel413 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 413) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp,
    sel414 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 414) (rev := true) (d := 37) (i := 2) (by decide) rfl).mp,
    sel415 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 415) (rev := false) (d := 35) (i := 92) (by decide) rfl).mp,
    sel417 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 417) (rev := false) (d := 35) (i := 84) (by decide) rfl).mp,
    sel419 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 419) (rev := false) (d := 35) (i := 76) (by decide) rfl).mp,
    sel421 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 421) (rev := false) (d := 35) (i := 68) (by decide) rfl).mp,
    sel425 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 425) (rev := false) (d := 35) (i := 20) (by decide) rfl).mp,
    sel427 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 427) (rev := false) (d := 35) (i := 12) (by decide) rfl).mp,
    sel429 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 429) (rev := false) (d := 35) (i := 4) (by decide) rfl).mp,
    sel447 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 447) (rev := false) (d := 26) (i := 101) (by decide) rfl).mp,
    sel448 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 448) (rev := true) (d := 26) (i := 101) (by decide) rfl).mp,
    sel449 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 449) (rev := false) (d := 26) (i := 97) (by decide) rfl).mp,
    sel450 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 450) (rev := true) (d := 26) (i := 97) (by decide) rfl).mp,
    sel451 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 451) (rev := false) (d := 26) (i := 69) (by decide) rfl).mp,
    sel452 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 452) (rev := true) (d := 26) (i := 69) (by decide) rfl).mp,
    sel453 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 453) (rev := false) (d := 26) (i := 65) (by decide) rfl).mp,
    sel454 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 454) (rev := true) (d := 26) (i := 65) (by decide) rfl).mp,
    sel455 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 455) (rev := false) (d := 26) (i := 37) (by decide) rfl).mp,
    sel456 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 456) (rev := true) (d := 26) (i := 37) (by decide) rfl).mp,
    sel457 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 457) (rev := false) (d := 26) (i := 33) (by decide) rfl).mp,
    sel458 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 458) (rev := true) (d := 26) (i := 33) (by decide) rfl).mp,
    sel461 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 461) (rev := false) (d := 26) (i := 1) (by decide) rfl).mp,
    sel462 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 462) (rev := true) (d := 26) (i := 1) (by decide) rfl).mp,
    sel495 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 495) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp,
    sel497 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 497) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp,
    sel499 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 499) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp,
    sel501 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 501) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp,
    sel503 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 503) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp,
    sel505 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 505) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp,
    sel507 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 507) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp,
    sel511 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 511) (rev := false) (d := 13) (i := 114) (by decide) rfl).mp,
    sel512 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 512) (rev := true) (d := 13) (i := 114) (by decide) rfl).mp,
    sel513 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 513) (rev := false) (d := 13) (i := 98) (by decide) rfl).mp,
    sel514 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 514) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp,
    sel516 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 516) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp,
    sel517 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 517) (rev := false) (d := 13) (i := 66) (by decide) rfl).mp,
    sel518 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 518) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp,
    sel519 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 519) (rev := false) (d := 13) (i := 50) (by decide) rfl).mp,
    sel520 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 520) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp,
    sel522 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 522) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp,
    sel523 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 523) (rev := false) (d := 13) (i := 18) (by decide) rfl).mp,
    sel524 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 524) (rev := true) (d := 13) (i := 18) (by decide) rfl).mp,
    sel525 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 525) (rev := false) (d := 13) (i := 2) (by decide) rfl).mp,
    sel527 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 527) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp,
    sel528 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 528) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp,
    sel529 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 529) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp,
    sel530 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 530) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp,
    sel531 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 531) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp,
    sel532 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 532) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp,
    sel533 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 533) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp,
    sel534 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 534) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp,
    sel535 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 535) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp,
    sel536 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 536) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp,
    sel537 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 537) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp,
    sel538 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 538) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp,
    sel539 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 539) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp,
    sel540 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 540) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp,
    sel541 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 541) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp,
    sel543 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 543) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp,
    sel544 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 544) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp,
    sel545 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 545) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp,
    sel546 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 546) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp,
    sel547 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 547) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp,
    sel548 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 548) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp,
    sel549 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 549) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp,
    sel550 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 550) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp,
    sel551 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 551) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp,
    sel552 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 552) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp,
    sel553 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 553) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp,
    sel554 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 554) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp,
    sel555 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 555) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp,
    sel556 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 556) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp,
    sel557 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 557) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp,
    sel558 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 558) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp
  }
  exact R241492.unsat (v t A B) (show R241492.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 15 (by decide), no 17 (by decide)⟩, ⟨no 18 (by decide), no 19 (by decide)⟩⟩, ⟨⟨no 20 (by decide), no 26 (by decide)⟩, ⟨no 37 (by decide), no 38 (by decide)⟩⟩⟩, ⟨⟨⟨no 47 (by decide), row911 h.agree (rest t A B)⟩, ⟨row977 h.agree (rest t A B), row1207 h.agree (rest t A B)⟩⟩, ⟨⟨row1283 h.agree (rest t A B), row1447 h.agree (rest t A B)⟩, ⟨row1515 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2699 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2700 h.agree (rest t A B), row2753 h.agree (rest t A B)⟩, ⟨row2835 h.agree (rest t A B), row2836 h.agree (rest t A B)⟩⟩, ⟨⟨row2917 h.agree (rest t A B), row2918 h.agree (rest t A B)⟩, ⟨row2927 h.agree (rest t A B), row2928 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2933 h.agree (rest t A B), row2934 h.agree (rest t A B)⟩, ⟨row3023 h.agree (rest t A B), row3024 h.agree (rest t A B)⟩⟩, ⟨⟨row3033 h.agree (rest t A B), row3034 h.agree (rest t A B)⟩, ⟨row3041 h.agree (rest t A B), row3042 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3093 h.agree (rest t A B), row3094 h.agree (rest t A B)⟩, ⟨row3163 h.agree (rest t A B), row3241 h.agree (rest t A B)⟩⟩, ⟨⟨row3242 h.agree (rest t A B), row3293 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row3294 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5673 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5674 h.agree (rest t A B), row5742 h.agree (rest t A B)⟩, ⟨row5745 h.agree (rest t A B), row5751 h.agree (rest t A B)⟩⟩, ⟨⟨row5752 h.agree (rest t A B), row5757 h.agree (rest t A B)⟩, ⟨row5819 h.agree (rest t A B), row5820 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5889 h.agree (rest t A B), row5890 h.agree (rest t A B)⟩, ⟨row5941 h.agree (rest t A B), row5942 h.agree (rest t A B)⟩⟩, ⟨⟨row6009 h.agree (rest t A B), row6130 h.agree (rest t A B)⟩, ⟨row6133 h.agree (rest t A B), row6139 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6140 h.agree (rest t A B), row6147 h.agree (rest t A B)⟩, ⟨row6205 h.agree (rest t A B), row6206 h.agree (rest t A B)⟩⟩, ⟨⟨row6279 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6280 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8741 h.agree (rest t A B), row8742 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8743 h.agree (rest t A B), row9009 h.agree (rest t A B)⟩, ⟨row9060 h.agree (rest t A B), row9069 h.agree (rest t A B)⟩⟩, ⟨⟨row9070 h.agree (rest t A B), row9156 h.agree (rest t A B)⟩, ⟨row9165 h.agree (rest t A B), row9166 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9171 h.agree (rest t A B), row9233 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9234 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10444 h.agree (rest t A B)⟩⟩, ⟨⟨row10454 h.agree (rest t A B), row10456 h.agree (rest t A B)⟩, ⟨row10459 h.agree (rest t A B), row10591 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10643 h.agree (rest t A B), row10832 h.agree (rest t A B)⟩, ⟨row10842 h.agree (rest t A B), row10849 h.agree (rest t A B)⟩⟩, ⟨⟨row10981 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10982 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11247 h.agree (rest t A B), row11569 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row12284 h.agree (rest t A B), row12572 h.agree (rest t A B)⟩, ⟨row12582 h.agree (rest t A B), row12591 h.agree (rest t A B)⟩⟩, ⟨⟨row12666 h.agree (rest t A B), row12753 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12754 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14447 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14457 h.agree (rest t A B), row14537 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14539 h.agree (rest t A B), row14540 h.agree (rest t A B)⟩⟩, ⟨⟨row14611 h.agree (rest t A B), row14657 h.agree (rest t A B)⟩, ⟨row14658 h.agree (rest t A B), row14733 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14801 h.agree (rest t A B), row14877 h.agree (rest t A B)⟩, ⟨row14878 h.agree (rest t A B), row14951 h.agree (rest t A B)⟩⟩, ⟨⟨row15043 h.agree (rest t A B), row15044 h.agree (rest t A B)⟩, ⟨row15129 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15130 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row15136 h.agree (rest t A B), row15477 h.agree (rest t A B)⟩, ⟨row15478 h.agree (rest t A B), row15630 h.agree (rest t A B)⟩⟩, ⟨⟨row15640 h.agree (rest t A B), row15649 h.agree (rest t A B)⟩, ⟨row15715 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row15716 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row15952 h.agree (rest t A B), row16087 h.agree (rest t A B)⟩, ⟨row16088 h.agree (rest t A B), row16216 h.agree (rest t A B)⟩⟩, ⟨⟨row16225 h.agree (rest t A B), row16226 h.agree (rest t A B)⟩, ⟨row16235 h.agree (rest t A B), row16301 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row16302 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c16307 h⟩, ⟨c16309 h, c16311⟩⟩, ⟨⟨c16313, c16314⟩, ⟨c16316, c16319 h⟩⟩⟩, ⟨⟨⟨c16320 h, c16321 h⟩, ⟨c16322, c16324⟩⟩, ⟨⟨c16325, c16330 h⟩, ⟨c16331 h, c16335⟩⟩⟩⟩, ⟨⟨⟨⟨c16342 h, c16343 h⟩, ⟨c16347, c16353 h⟩⟩, ⟨⟨Joint.Rows.row241492_56763 jIn, Joint.Rows.row241492_56911 jIn⟩, ⟨Joint.Rows.row241492_56915 jIn, Joint.Rows.row241492_56983 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_56984 jIn, Joint.Rows.row241492_57093 jIn⟩, ⟨Joint.Rows.row241492_57108 jIn, Joint.Rows.row241492_57136 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_57138 jIn, Joint.Rows.row241492_57173 jIn⟩, ⟨Joint.Rows.row241492_57174 jIn, Joint.Rows.row241492_57175 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row241492_57225 jIn, Joint.Rows.row241492_57226 jIn⟩, ⟨Joint.Rows.row241492_57307 jIn, Joint.Rows.row241492_57364 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_57366 jIn, Joint.Rows.row241492_57368 jIn⟩, ⟨Joint.Rows.row241492_57370 jIn, Joint.Rows.row241492_57413 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_57465 jIn, Joint.Rows.row241492_57466 jIn⟩, ⟨Joint.Rows.row241492_57512 jIn, Joint.Rows.row241492_57530 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_57532 jIn, Joint.Rows.row241492_57545 jIn⟩, ⟨Joint.Rows.row241492_57546 jIn, Joint.Rows.row241492_57561 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_57562 jIn, Joint.Rows.row241492_57736 jIn⟩, ⟨Joint.Rows.row241492_57738 jIn, Joint.Rows.row241492_57803 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_57804 jIn, Joint.Rows.row241492_57807 jIn⟩, ⟨Joint.Rows.row241492_57863 jIn, Joint.Rows.row241492_57864 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_57990 jIn, Joint.Rows.row241492_58024 jIn⟩, ⟨Joint.Rows.row241492_58026 jIn, Joint.Rows.row241492_58073 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_58074 jIn, Joint.Rows.row241492_58133 jIn⟩, ⟨Joint.Rows.row241492_58134 jIn, Joint.Rows.row241492_58288 jIn⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨Joint.Rows.row241492_58290 jIn, Joint.Rows.row241492_58292 jIn⟩, ⟨Joint.Rows.row241492_58345 jIn, Joint.Rows.row241492_58346 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_58347 jIn, Joint.Rows.row241492_58409 jIn⟩, ⟨Joint.Rows.row241492_58410 jIn, Joint.Rows.row241492_58560 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_58562 jIn, Joint.Rows.row241492_58564 jIn⟩, ⟨Joint.Rows.row241492_58566 jIn, Joint.Rows.row241492_58619 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_58620 jIn, Joint.Rows.row241492_58621 jIn⟩, ⟨Joint.Rows.row241492_58689 jIn, Joint.Rows.row241492_58690 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_58963 jIn, Joint.Rows.row241492_58967 jIn⟩, ⟨Joint.Rows.row241492_59043 jIn, Joint.Rows.row241492_59275 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_59276 jIn, Joint.Rows.row241492_59365 jIn⟩, ⟨Joint.Rows.row241492_59404 jIn, Joint.Rows.row241492_59577 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_59578 jIn, Joint.Rows.row241492_59837 jIn⟩, ⟨Joint.Rows.row241492_59838 jIn, Joint.Rows.row241492_59985 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_59986 jIn, Joint.Rows.row241492_60029 jIn⟩, ⟨Joint.Rows.row241492_60079 jIn, Joint.Rows.row241492_60080 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row241492_60110 jIn, Joint.Rows.row241492_60175 jIn⟩, ⟨Joint.Rows.row241492_60176 jIn, Joint.Rows.row241492_60241 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_60316 jIn, Joint.Rows.row241492_60361 jIn⟩, ⟨Joint.Rows.row241492_60362 jIn, Joint.Rows.row241492_60429 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_60430 jIn, Joint.Rows.row241492_60515 jIn⟩, ⟨Joint.Rows.row241492_60637 jIn, Joint.Rows.row241492_60638 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_60705 jIn, Joint.Rows.row241492_60706 jIn⟩, ⟨Joint.Rows.row241492_61027 jIn, Joint.Rows.row241492_61271 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_61272 jIn, Joint.Rows.row241492_61448 jIn⟩, ⟨Joint.Rows.row241492_61827 jIn, Joint.Rows.row241492_61828 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_61868 jIn, Joint.Rows.row241492_61932 jIn⟩, ⟨Joint.Rows.row241492_62037 jIn, Joint.Rows.row241492_62038 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_62348 jIn, Joint.Rows.row241492_62443 jIn⟩, ⟨Joint.Rows.row241492_62444 jIn, Joint.Rows.row241492_62606 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_62612 jIn, Joint.Rows.row241492_62614 jIn⟩, ⟨Joint.Rows.row241492_62749 jIn, Joint.Rows.row241492_63193 jIn⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨Joint.Rows.row241492_63489 jIn, Joint.Rows.row241492_63777 jIn⟩, ⟨Joint.Rows.row241492_64023 jIn, Joint.Rows.row241492_64303 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_64531 jIn, Joint.Rows.row241492_64687 jIn⟩, ⟨Joint.Rows.row241492_68101 jIn, Joint.Rows.row241492_68102 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_68103 jIn, Joint.Rows.row241492_68586 jIn⟩, ⟨Joint.Rows.row241492_68590 jIn, Joint.Rows.row241492_68592 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_68596 jIn, Joint.Rows.row241492_68602 jIn⟩, ⟨Joint.Rows.row241492_68629 jIn, Joint.Rows.row241492_68630 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_68666 jIn, Joint.Rows.row241492_68694 jIn⟩, ⟨Joint.Rows.row241492_68720 jIn, Joint.Rows.row241492_68726 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_68771 jIn, Joint.Rows.row241492_68775 jIn⟩, ⟨Joint.Rows.row241492_68779 jIn, Joint.Rows.row241492_68817 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_68818 jIn, Joint.Rows.row241492_68819 jIn⟩, ⟨Joint.Rows.row241492_68871 jIn, Joint.Rows.row241492_68927 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_68961 jIn, Joint.Rows.row241492_68967 jIn⟩, ⟨Joint.Rows.row241492_69051 jIn, Joint.Rows.row241492_69052 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row241492_69262 jIn, Joint.Rows.row241492_69263 jIn⟩, ⟨Joint.Rows.row241492_69264 jIn, Joint.Rows.row241492_69374 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_69392 jIn, Joint.Rows.row241492_69393 jIn⟩, ⟨Joint.Rows.row241492_69394 jIn, Joint.Rows.row241492_69406 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_69434 jIn, Joint.Rows.row241492_69438 jIn⟩, ⟨Joint.Rows.row241492_69484 jIn, Joint.Rows.row241492_69486 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_69487 jIn, Joint.Rows.row241492_69488 jIn⟩, ⟨Joint.Rows.row241492_71273 jIn, Joint.Rows.row241492_71532 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_71604 jIn, Joint.Rows.row241492_71847 jIn⟩, ⟨Joint.Rows.row241492_72041 jIn, Joint.Rows.row241492_72167 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_72175 jIn, Joint.Rows.row241492_72225 jIn⟩, ⟨Joint.Rows.row241492_72425 jIn, Joint.Rows.row241492_72545 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_72553 jIn, Joint.Rows.row241492_72593 jIn⟩, ⟨Joint.Rows.row241492_72737 jIn, Joint.Rows.row241492_72743 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_72745 jIn, Joint.Rows.row241492_72808 jIn⟩, ⟨Joint.Rows.row241492_72864 jIn, Joint.Rows.row241492_73073 jIn⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨Joint.Rows.row241492_73145 jIn, Joint.Rows.row241492_73271 jIn⟩, ⟨Joint.Rows.row241492_73277 jIn, Joint.Rows.row241492_73279 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_73352 jIn, Joint.Rows.row241492_73356 jIn⟩, ⟨Joint.Rows.row241492_73428 jIn, Joint.Rows.row241492_73566 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_73610 jIn, Joint.Rows.row241492_73611 jIn⟩, ⟨Joint.Rows.row241492_73706 jIn, Joint.Rows.row241492_73707 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_73816 jIn, Joint.Rows.row241492_73858 jIn⟩, ⟨Joint.Rows.row241492_73859 jIn, Joint.Rows.row241492_73946 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_73952 jIn, Joint.Rows.row241492_74023 jIn⟩, ⟨Joint.Rows.row241492_74085 jIn, Joint.Rows.row241492_74231 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_74285 jIn, Joint.Rows.row241492_74286 jIn⟩, ⟨Joint.Rows.row241492_77209 jIn, Joint.Rows.row241492_77440 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_77534 jIn, Joint.Rows.row241492_77634 jIn⟩, ⟨Joint.Rows.row241492_77640 jIn, Joint.Rows.row241492_77672 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_77680 jIn, Joint.Rows.row241492_77718 jIn⟩, ⟨Joint.Rows.row241492_77777 jIn, Joint.Rows.row241492_77907 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row241492_77976 jIn, Joint.Rows.row241492_78070 jIn⟩, ⟨Joint.Rows.row241492_78172 jIn, Joint.Rows.row241492_78176 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_78178 jIn, Joint.Rows.row241492_78180 jIn⟩, ⟨Joint.Rows.row241492_78222 jIn, Joint.Rows.row241492_78224 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_78228 jIn, Joint.Rows.row241492_78302 jIn⟩, ⟨Joint.Rows.row241492_78306 jIn, Joint.Rows.row241492_78308 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_78338 jIn, Joint.Rows.row241492_78342 jIn⟩, ⟨Joint.Rows.row241492_78410 jIn, Joint.Rows.row241492_82633 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_82637 jIn, Joint.Rows.row241492_82701 jIn⟩, ⟨Joint.Rows.row241492_82854 jIn, Joint.Rows.row241492_82935 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_82939 jIn, Joint.Rows.row241492_83009 jIn⟩, ⟨Joint.Rows.row241492_83117 jIn, Joint.Rows.row241492_83118 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row241492_83144 jIn, Joint.Rows.row241492_83150 jIn⟩, ⟨Joint.Rows.row241492_83187 jIn, Joint.Rows.row241492_83188 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_83190 jIn, Joint.Rows.row241492_83192 jIn⟩, ⟨Joint.Rows.row241492_83194 jIn, Joint.Rows.row241492_83262 jIn⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row241492_83264 jIn, Joint.Rows.row241492_83265 jIn⟩, ⟨Joint.Rows.row241492_83266 jIn, Joint.Rows.row241492_83268 jIn⟩⟩, ⟨⟨Joint.Rows.row241492_83270 jIn, Joint.Rows.row241492_83272 jIn⟩, ⟨Joint.Rows.row241492_83382 jIn, Joint.Rows.row241492_83492 jIn⟩⟩⟩, ⟨⟨Joint.Rows.row241492_86035 jIn, Joint.Rows.row241492_86037 jIn⟩, ⟨Joint.Rows.row241492_86043 jIn, Joint.Rows.row241492_86045 jIn⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble241492
