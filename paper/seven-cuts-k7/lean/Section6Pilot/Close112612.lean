import Section6Pilot.Attach112612
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.OrderIndex
import Section6Pilot.JointLinkData
import Section6Pilot.Batch01
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112612
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112612 Attach112612 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  match k with
  | 522 => ordFull t B {0,1,3} {4,5,6} 2 6
  | 523 => ordFull t A {4,5,6} {0,1,3} 2 0
  | 524 => ordFull t B {4,5,6} {0,1,3} 2 0
  | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach112612.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 60) (hid : (if rev then 60 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 60 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112612.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 60) (hid : (if rev then 60 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 60 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112612.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 60) (hid : (if rev then 60 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 60 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112612.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 60)
    (hid : (if rev then 60 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 60 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112612.val Selector.valuation
  rw [show (if rev then 60 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 60)
    (hid : (if rev then 60 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach112612.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (60 + k + 1) := by
  unfold v Attach112612.val Selector.valuation
  have hlen : 60 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 522 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach112612.val Selector.valuation
  rw [Membership.selector 522 (by decide)]
  rfl

private theorem aux523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 523 ↔ ordFull t A {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach112612.val Selector.valuation
  rw [Membership.selector 523 (by decide)]
  rfl

private theorem aux524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 524 ↔ ordFull t B {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach112612.val Selector.valuation
  rw [Membership.selector 524 (by decide)]
  rfl

private theorem c13924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 1 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,4,5⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 61 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 2 63 [0, 0, 1, 0, 2, 2, 3] (TradeIndex.face ⟨2,6,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 0 61 [0, 0, 1, 0, 2, 2, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 17 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 16 17 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 77 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 42 103 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 16 77 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 522 → ¬ v t A B 63 → False := by
  intro p deny
  have mem := (aux522.mp p).1
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 63 (by decide) rfl [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 522 → ¬ v t A B 103 → False := by
  intro p deny
  have mem := ((aux522.mp p).2.1 0 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 42 103 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 522 → ¬ v t A B 96 → False := by
  intro p deny
  have mem := ((aux522.mp p).2.1 1 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 35 96 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 522 → ¬ v t A B 70 → False := by
  intro p deny
  have mem := ((aux522.mp p).2.1 3 (by decide)).2
  rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 9 70 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 62 → ¬ v t A B 522 → ¬ v t A B 66 → False := by
  intro p na522 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 62 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 5 66 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112612 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na522 (aux522.mpr hand)

private theorem c13952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 62 → ¬ v t A B 522 → ¬ v t A B 65 → False := by
  intro p na522 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 62 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 4 65 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112612 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na522 (aux522.mpr hand)

private theorem c13953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 62 → ¬ v t A B 522 → ¬ v t A B 63 → False := by
  intro p na522 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 62 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 2 63 (by decide) rfl [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({4,5,6} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112612 2 j ≠ true → j = 6 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na522 (aux522.mpr hand)

private theorem c13954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 523 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := (aux523.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 523 → ¬ v t A B 6 → False := by
  intro p deny
  have mem := ((aux523.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 5 6 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 523 → ¬ v t A B 5 → False := by
  intro p deny
  have mem := ((aux523.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 4 5 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 523 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux523.mp p).2.1 6 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 2 → ¬ v t A B 523 → ¬ v t A B 43 → False := by
  intro p na523 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na523 (aux523.mpr hand)

private theorem c13963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 2 → ¬ v t A B 523 → ¬ v t A B 36 → False := by
  intro p na523 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 35 36 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na523 (aux523.mpr hand)

private theorem c13964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 2 → ¬ v t A B 523 → ¬ v t A B 10 → False := by
  intro p na523 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 9 10 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na523 (aux523.mpr hand)

private theorem c13965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 103 → False := by
  intro p deny
  have mem := (aux524.mp p).1
  rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 42 103 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := ((aux524.mp p).2.1 4 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 5 66 (by decide) rfl [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 524 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux524.mp p).2.1 5 (by decide)).2
  rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 4 65 (by decide) rfl [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 62 → ¬ v t A B 524 → ¬ v t A B 103 → False := by
  intro p na524 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 62 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 42 103 (by decide) rfl [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na524 (aux524.mpr hand)

private theorem c13974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 62 → ¬ v t A B 524 → ¬ v t A B 96 → False := by
  intro p na524 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 62 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 35 96 (by decide) rfl [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na524 (aux524.mpr hand)

private theorem c13975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 62 → ¬ v t A B 524 → ¬ v t A B 70 → False := by
  intro p na524 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 1 62 (by decide) rfl [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 9 70 (by decide) rfl [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j = true → ∃ u ∈ ({0,1,3} : Finset V).erase j, Census.bit 112612 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112612 2 j ≠ true → j = 0 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na524 (aux524.mpr hand)

private theorem c52203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112612) : v t A B 64 → ¬ v t A B 67 → False := by
  intro p deny
  rcases OrderIndex.ordering (r := ⟨2,6,4,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 3 64 [0, 0, 1, 0, 2, 3, 1] (TradeIndex.face ⟨2,6,4,5⟩ 1 1 2 3) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h4 | ⟨hrisk, _⟩
  · exact deny ((litPat (t := t) (A := A) (B := B) true 6 67 [0, 0, 1, 0, 2, 3, 4] (TradeIndex.face ⟨2,6,4,5⟩ 1 4 2 3) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h4)
  · exfalso
    obtain ⟨u, hu, v', hv', hne, huz, hvt⟩ := hrisk
    exact (by decide +kernel : ∀ u ∈ univ \ TradeIndex.W ⟨2,6,4,5⟩, ∀ v' ∈ univ \ TradeIndex.W ⟨2,6,4,5⟩,
      u ≠ v' → Census.bit 112612 u 4 ≠ true → Census.bit 112612 v' 5 ≠ true → False)
      u hu v' hv' hne huz hvt

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112612 i j = true) : False := by
  have agree : Realizes G t 112612 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112612 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  have jIn : Joint.Rows.Inputs112612 G t A B (v t A B) := {
    crit := crit, sep := sep, cut := cut, graph := adj,
    sel124 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 124) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp,
    sel128 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 128) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp,
    sel130 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 130) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp,
    sel132 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 132) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp,
    sel134 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 134) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp,
    sel136 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 136) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp,
    sel137 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 137) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp,
    sel138 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 138) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp,
    sel139 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 139) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp,
    sel140 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 140) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp,
    sel141 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 141) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp,
    sel142 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 142) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp,
    sel143 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 143) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp,
    sel144 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 144) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp,
    sel145 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 145) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp,
    sel146 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 146) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp,
    sel148 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 148) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp,
    sel149 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 149) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp,
    sel150 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 150) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp,
    sel151 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 151) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp,
    sel152 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 152) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp,
    sel201 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 201) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp,
    sel202 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 202) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp,
    sel203 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 203) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp,
    sel204 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 204) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp,
    sel205 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 205) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp,
    sel206 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 206) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp,
    sel207 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 207) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp,
    sel208 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 208) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp,
    sel209 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 209) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp,
    sel211 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 211) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp,
    sel213 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 213) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp,
    sel214 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 214) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp,
    sel215 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 215) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp,
    sel216 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 216) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp,
    sel217 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 217) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp,
    sel218 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 218) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp,
    sel219 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 219) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp,
    sel220 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 220) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp,
    sel221 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 221) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp,
    sel222 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 222) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp,
    sel223 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 223) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp,
    sel224 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 224) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp,
    sel225 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 225) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp,
    sel226 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 226) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp,
    sel227 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 227) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp,
    sel228 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 228) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp,
    sel229 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 229) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp,
    sel230 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 230) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp,
    sel232 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 232) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp,
    sel233 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 233) (rev := false) (d := 69) (i := 58) (by decide) rfl).mp,
    sel234 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 234) (rev := true) (d := 69) (i := 58) (by decide) rfl).mp,
    sel235 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 235) (rev := false) (d := 69) (i := 50) (by decide) rfl).mp,
    sel237 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 237) (rev := false) (d := 69) (i := 42) (by decide) rfl).mp,
    sel238 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 238) (rev := true) (d := 69) (i := 42) (by decide) rfl).mp,
    sel239 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 239) (rev := false) (d := 69) (i := 34) (by decide) rfl).mp,
    sel240 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 240) (rev := true) (d := 69) (i := 34) (by decide) rfl).mp,
    sel241 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 241) (rev := false) (d := 69) (i := 26) (by decide) rfl).mp,
    sel243 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 243) (rev := false) (d := 69) (i := 18) (by decide) rfl).mp,
    sel244 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 244) (rev := true) (d := 69) (i := 18) (by decide) rfl).mp,
    sel246 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 246) (rev := true) (d := 69) (i := 10) (by decide) rfl).mp,
    sel247 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 247) (rev := false) (d := 69) (i := 2) (by decide) rfl).mp,
    sel248 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 248) (rev := true) (d := 69) (i := 2) (by decide) rfl).mp,
    sel297 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 297) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp,
    sel299 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 299) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp,
    sel305 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 305) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp,
    sel307 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 307) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp,
    sel309 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 309) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp,
    sel311 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 311) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp,
    sel329 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 329) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp,
    sel330 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 330) (rev := true) (d := 42) (i := 85) (by decide) rfl).mp,
    sel331 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 331) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp,
    sel332 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 332) (rev := true) (d := 42) (i := 81) (by decide) rfl).mp,
    sel333 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 333) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp,
    sel334 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 334) (rev := true) (d := 42) (i := 69) (by decide) rfl).mp,
    sel335 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 335) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp,
    sel336 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 336) (rev := true) (d := 42) (i := 65) (by decide) rfl).mp,
    sel337 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 337) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp,
    sel339 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 339) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp,
    sel341 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 341) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp,
    sel342 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 342) (rev := true) (d := 42) (i := 5) (by decide) rfl).mp,
    sel343 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 343) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp,
    sel344 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 344) (rev := true) (d := 42) (i := 1) (by decide) rfl).mp,
    sel345 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 345) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp,
    sel346 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 346) (rev := true) (d := 38) (i := 89) (by decide) rfl).mp,
    sel347 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 347) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp,
    sel348 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 348) (rev := true) (d := 38) (i := 81) (by decide) rfl).mp,
    sel349 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 349) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp,
    sel350 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 350) (rev := true) (d := 38) (i := 73) (by decide) rfl).mp,
    sel351 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 351) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp,
    sel352 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 352) (rev := true) (d := 38) (i := 65) (by decide) rfl).mp,
    sel353 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 353) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp,
    sel354 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 354) (rev := true) (d := 38) (i := 25) (by decide) rfl).mp,
    sel355 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 355) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp,
    sel356 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 356) (rev := true) (d := 38) (i := 17) (by decide) rfl).mp,
    sel357 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 357) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp,
    sel358 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 358) (rev := true) (d := 38) (i := 9) (by decide) rfl).mp,
    sel359 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 359) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp,
    sel360 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 360) (rev := true) (d := 38) (i := 1) (by decide) rfl).mp,
    sel362 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 362) (rev := true) (d := 37) (i := 90) (by decide) rfl).mp,
    sel364 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 364) (rev := true) (d := 37) (i := 82) (by decide) rfl).mp,
    sel366 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 366) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp,
    sel370 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 370) (rev := true) (d := 37) (i := 26) (by decide) rfl).mp,
    sel372 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 372) (rev := true) (d := 37) (i := 18) (by decide) rfl).mp,
    sel376 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 376) (rev := true) (d := 37) (i := 2) (by decide) rfl).mp,
    sel457 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 457) (rev := false) (d := 14) (i := 113) (by decide) rfl).mp,
    sel458 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 458) (rev := true) (d := 14) (i := 113) (by decide) rfl).mp,
    sel459 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 459) (rev := false) (d := 14) (i := 97) (by decide) rfl).mp,
    sel460 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 460) (rev := true) (d := 14) (i := 97) (by decide) rfl).mp,
    sel461 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 461) (rev := false) (d := 14) (i := 81) (by decide) rfl).mp,
    sel462 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 462) (rev := true) (d := 14) (i := 81) (by decide) rfl).mp,
    sel463 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 463) (rev := false) (d := 14) (i := 65) (by decide) rfl).mp,
    sel464 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 464) (rev := true) (d := 14) (i := 65) (by decide) rfl).mp,
    sel465 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 465) (rev := false) (d := 14) (i := 49) (by decide) rfl).mp,
    sel466 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 466) (rev := true) (d := 14) (i := 49) (by decide) rfl).mp,
    sel467 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 467) (rev := false) (d := 14) (i := 33) (by decide) rfl).mp,
    sel468 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 468) (rev := true) (d := 14) (i := 33) (by decide) rfl).mp,
    sel469 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 469) (rev := false) (d := 14) (i := 17) (by decide) rfl).mp,
    sel470 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 470) (rev := true) (d := 14) (i := 17) (by decide) rfl).mp,
    sel472 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 472) (rev := true) (d := 14) (i := 1) (by decide) rfl).mp,
    sel476 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 476) (rev := true) (d := 13) (i := 98) (by decide) rfl).mp,
    sel478 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 478) (rev := true) (d := 13) (i := 82) (by decide) rfl).mp,
    sel480 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 480) (rev := true) (d := 13) (i := 66) (by decide) rfl).mp,
    sel482 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 482) (rev := true) (d := 13) (i := 50) (by decide) rfl).mp,
    sel484 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 484) (rev := true) (d := 13) (i := 34) (by decide) rfl).mp,
    sel489 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 489) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp,
    sel490 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 490) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp,
    sel491 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 491) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp,
    sel493 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 493) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp,
    sel494 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 494) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp,
    sel495 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 495) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp,
    sel496 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 496) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp,
    sel497 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 497) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp,
    sel498 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 498) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp,
    sel499 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 499) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp,
    sel500 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 500) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp,
    sel501 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 501) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp,
    sel503 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 503) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp,
    sel504 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 504) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp,
    sel505 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 505) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp,
    sel506 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 506) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp,
    sel507 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 507) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp,
    sel508 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 508) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp,
    sel509 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 509) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp,
    sel510 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 510) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp,
    sel511 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 511) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp,
    sel512 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 512) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp,
    sel513 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 513) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp,
    sel514 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 514) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp,
    sel515 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 515) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp,
    sel516 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 516) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp,
    sel517 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 517) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp,
    sel518 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 518) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp,
    sel519 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 519) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp,
    sel520 := (Selector.meaning (ps := ps) (key := lookup) (rest := rest t A B) (t := t) (A := A) (B := B) (id := 520) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp
  }
  exact R112612.unsat (v t A B) (show R112612.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 3 (by decide), no 4 (by decide)⟩⟩, ⟨⟨no 5 (by decide), no 6 (by decide)⟩, ⟨no 9 (by decide), no 35 (by decide)⟩⟩⟩, ⟨⟨⟨no 39 (by decide), no 42 (by decide)⟩, ⟨row299 h.agree (rest t A B), row310 h.agree (rest t A B)⟩⟩, ⟨⟨row311 h.agree (rest t A B), row313 h.agree (rest t A B)⟩, ⟨row374 h.agree (rest t A B), row375 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row447 h.agree (rest t A B), row458 h.agree (rest t A B)⟩, ⟨row459 h.agree (rest t A B), row461 h.agree (rest t A B)⟩⟩, ⟨⟨row522 h.agree (rest t A B), row523 h.agree (rest t A B)⟩, ⟨row580 h.agree (rest t A B), row581 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row662 h.agree (rest t A B), row663 h.agree (rest t A B)⟩, ⟨row738 h.agree (rest t A B), row739 h.agree (rest t A B)⟩⟩, ⟨⟨row794 h.agree (rest t A B), row795 h.agree (rest t A B)⟩, ⟨row836 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row837 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row915 h.agree (rest t A B), row1119 h.agree (rest t A B)⟩, ⟨row1204 h.agree (rest t A B), row1207 h.agree (rest t A B)⟩⟩, ⟨⟨row1422 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1423 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row1425 h.agree (rest t A B), row1489 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1555 h.agree (rest t A B), row1615 h.agree (rest t A B)⟩, ⟨row1679 h.agree (rest t A B), row1751 h.agree (rest t A B)⟩⟩, ⟨⟨row1873 h.agree (rest t A B), row1925 h.agree (rest t A B)⟩, ⟨row1989 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3186 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3234 h.agree (rest t A B), row3308 h.agree (rest t A B)⟩, ⟨row3364 h.agree (rest t A B), row3365 h.agree (rest t A B)⟩⟩, ⟨⟨row3452 h.agree (rest t A B), row3453 h.agree (rest t A B)⟩, ⟨row3504 h.agree (rest t A B), row3506 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3508 h.agree (rest t A B), row3516 h.agree (rest t A B)⟩, ⟨row3518 h.agree (rest t A B), row3618 h.agree (rest t A B)⟩⟩, ⟨⟨row3620 h.agree (rest t A B), row3622 h.agree (rest t A B)⟩, ⟨row3630 h.agree (rest t A B), row3632 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3686 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3687 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4087 h.agree (rest t A B), row4176 h.agree (rest t A B)⟩⟩, ⟨⟨row4252 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4253 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4326 h.agree (rest t A B), row4329 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4425 h.agree (rest t A B), row4531 h.agree (rest t A B)⟩, ⟨row4594 h.agree (rest t A B), row4595 h.agree (rest t A B)⟩⟩, ⟨⟨row4601 h.agree (rest t A B), row4706 h.agree (rest t A B)⟩, ⟨row4709 h.agree (rest t A B), row4710 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4721 h.agree (rest t A B), row4864 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row4865 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6582 h.agree (rest t A B)⟩⟩, ⟨⟨row6583 h.agree (rest t A B), row6648 h.agree (rest t A B)⟩, ⟨row6649 h.agree (rest t A B), row6713 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6773 h.agree (rest t A B), row7000 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row7733 h.agree (rest t A B), row7772 h.agree (rest t A B)⟩⟩, ⟨⟨row7773 h.agree (rest t A B), row7852 h.agree (rest t A B)⟩, ⟨row7853 h.agree (rest t A B), row7920 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7923 h.agree (rest t A B), row7924 h.agree (rest t A B)⟩, ⟨row8016 h.agree (rest t A B), row8019 h.agree (rest t A B)⟩⟩, ⟨⟨row8020 h.agree (rest t A B), row8090 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8091 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8322 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8323 h.agree (rest t A B), row8456 h.agree (rest t A B)⟩, ⟨row8461 h.agree (rest t A B), row8468 h.agree (rest t A B)⟩⟩, ⟨⟨row8471 h.agree (rest t A B), row8624 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row8625 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row8815 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9041 h.agree (rest t A B), row9191 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row10192 h.agree (rest t A B), row10195 h.agree (rest t A B)⟩⟩, ⟨⟨row10248 h.agree (rest t A B), row10251 h.agree (rest t A B)⟩, ⟨row10308 h.agree (rest t A B), row10309 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10372 h.agree (rest t A B), row10373 h.agree (rest t A B)⟩, ⟨row10433 h.agree (rest t A B), row10505 h.agree (rest t A B)⟩⟩, ⟨⟨row10605 h.agree (rest t A B), row10607 h.agree (rest t A B)⟩, ⟨row10671 h.agree (rest t A B), row10673 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10733 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12104 h.agree (rest t A B)⟩, ⟨row12166 h.agree (rest t A B), row12170 h.agree (rest t A B)⟩⟩, ⟨⟨row12262 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12263 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12271 h.agree (rest t A B), row12679 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12733 h.agree (rest t A B), row12811 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12816 h.agree (rest t A B), row12827 h.agree (rest t A B)⟩⟩, ⟨⟨row12884 h.agree (rest t A B), row12885 h.agree (rest t A B)⟩, ⟨row12893 h.agree (rest t A B), row12937 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13161 h.agree (rest t A B), row13226 h.agree (rest t A B)⟩, ⟨row13227 h.agree (rest t A B), row13233 h.agree (rest t A B)⟩⟩, ⟨⟨row13290 h.agree (rest t A B), row13301 h.agree (rest t A B)⟩, ⟨row13372 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13373 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row13375 h.agree (rest t A B), row13570 h.agree (rest t A B)⟩, ⟨row13782 h.agree (rest t A B), row13784 h.agree (rest t A B)⟩⟩, ⟨⟨row13785 h.agree (rest t A B), row13791 h.agree (rest t A B)⟩, ⟨row13840 h.agree (rest t A B), row13841 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13848 h.agree (rest t A B), row13850 h.agree (rest t A B)⟩, ⟨row13851 h.agree (rest t A B), row13922 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13923 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c13924 h⟩, ⟨c13926 h, c13928 h⟩⟩⟩, ⟨⟨⟨c13930 h, c13943⟩, ⟨c13944, c13946⟩⟩, ⟨⟨c13948, c13951 h⟩, ⟨c13952 h, c13953 h⟩⟩⟩⟩, ⟨⟨⟨⟨c13954, c13955⟩, ⟨c13957, c13959⟩⟩, ⟨⟨c13962 h, c13963 h⟩, ⟨c13964 h, c13965⟩⟩⟩, ⟨⟨⟨c13966, c13968⟩, ⟨c13973 h, c13974 h⟩⟩, ⟨⟨c13975 h, c52203 h⟩, ⟨Joint.Rows.row112612_52453 jIn, Joint.Rows.row112612_52462 jIn⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨Joint.Rows.row112612_52464 jIn, Joint.Rows.row112612_52515 jIn⟩, ⟨Joint.Rows.row112612_52517 jIn, Joint.Rows.row112612_52519 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_52523 jIn, Joint.Rows.row112612_52525 jIn⟩, ⟨Joint.Rows.row112612_52527 jIn, Joint.Rows.row112612_52529 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_52551 jIn, Joint.Rows.row112612_52553 jIn⟩, ⟨Joint.Rows.row112612_52555 jIn, Joint.Rows.row112612_52557 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_52559 jIn, Joint.Rows.row112612_52643 jIn⟩, ⟨Joint.Rows.row112612_52645 jIn, Joint.Rows.row112612_52647 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_52705 jIn, Joint.Rows.row112612_52707 jIn⟩, ⟨Joint.Rows.row112612_52712 jIn, Joint.Rows.row112612_52713 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_52714 jIn, Joint.Rows.row112612_52715 jIn⟩, ⟨Joint.Rows.row112612_52717 jIn, Joint.Rows.row112612_52718 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_52757 jIn, Joint.Rows.row112612_52857 jIn⟩, ⟨Joint.Rows.row112612_52858 jIn, Joint.Rows.row112612_52863 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_52865 jIn, Joint.Rows.row112612_52871 jIn⟩, ⟨Joint.Rows.row112612_52872 jIn, Joint.Rows.row112612_52873 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row112612_52874 jIn, Joint.Rows.row112612_52875 jIn⟩, ⟨Joint.Rows.row112612_52876 jIn, Joint.Rows.row112612_52877 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_52878 jIn, Joint.Rows.row112612_52940 jIn⟩, ⟨Joint.Rows.row112612_52942 jIn, Joint.Rows.row112612_52944 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_52946 jIn, Joint.Rows.row112612_52948 jIn⟩, ⟨Joint.Rows.row112612_52952 jIn, Joint.Rows.row112612_52993 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53011 jIn, Joint.Rows.row112612_53014 jIn⟩, ⟨Joint.Rows.row112612_53015 jIn, Joint.Rows.row112612_53016 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_53017 jIn, Joint.Rows.row112612_53018 jIn⟩, ⟨Joint.Rows.row112612_53020 jIn, Joint.Rows.row112612_53021 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53081 jIn, Joint.Rows.row112612_53082 jIn⟩, ⟨Joint.Rows.row112612_53098 jIn, Joint.Rows.row112612_53162 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_53164 jIn, Joint.Rows.row112612_53168 jIn⟩, ⟨Joint.Rows.row112612_53203 jIn, Joint.Rows.row112612_53253 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53255 jIn, Joint.Rows.row112612_53257 jIn⟩, ⟨Joint.Rows.row112612_53259 jIn, Joint.Rows.row112612_53261 jIn⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨Joint.Rows.row112612_53263 jIn, Joint.Rows.row112612_53265 jIn⟩, ⟨Joint.Rows.row112612_53344 jIn, Joint.Rows.row112612_53345 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53426 jIn, Joint.Rows.row112612_53434 jIn⟩, ⟨Joint.Rows.row112612_53435 jIn, Joint.Rows.row112612_53446 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_53457 jIn, Joint.Rows.row112612_53459 jIn⟩, ⟨Joint.Rows.row112612_53653 jIn, Joint.Rows.row112612_53654 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53731 jIn, Joint.Rows.row112612_53732 jIn⟩, ⟨Joint.Rows.row112612_53735 jIn, Joint.Rows.row112612_53736 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_53738 jIn, Joint.Rows.row112612_53739 jIn⟩, ⟨Joint.Rows.row112612_53740 jIn, Joint.Rows.row112612_53742 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53744 jIn, Joint.Rows.row112612_53745 jIn⟩, ⟨Joint.Rows.row112612_53746 jIn, Joint.Rows.row112612_53768 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_53770 jIn, Joint.Rows.row112612_53825 jIn⟩, ⟨Joint.Rows.row112612_53843 jIn, Joint.Rows.row112612_53907 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53908 jIn, Joint.Rows.row112612_53909 jIn⟩, ⟨Joint.Rows.row112612_53911 jIn, Joint.Rows.row112612_53912 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row112612_53913 jIn, Joint.Rows.row112612_53914 jIn⟩, ⟨Joint.Rows.row112612_53915 jIn, Joint.Rows.row112612_53916 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_53917 jIn, Joint.Rows.row112612_53918 jIn⟩, ⟨Joint.Rows.row112612_53990 jIn, Joint.Rows.row112612_53992 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_53994 jIn, Joint.Rows.row112612_54031 jIn⟩, ⟨Joint.Rows.row112612_54045 jIn, Joint.Rows.row112612_54047 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_54049 jIn, Joint.Rows.row112612_54053 jIn⟩, ⟨Joint.Rows.row112612_54128 jIn, Joint.Rows.row112612_54130 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_54131 jIn, Joint.Rows.row112612_54132 jIn⟩, ⟨Joint.Rows.row112612_54134 jIn, Joint.Rows.row112612_54136 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_54138 jIn, Joint.Rows.row112612_54208 jIn⟩, ⟨Joint.Rows.row112612_54210 jIn, Joint.Rows.row112612_54212 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_54214 jIn, Joint.Rows.row112612_54216 jIn⟩, ⟨Joint.Rows.row112612_54218 jIn, Joint.Rows.row112612_54220 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_54222 jIn, Joint.Rows.row112612_54224 jIn⟩, ⟨Joint.Rows.row112612_54226 jIn, Joint.Rows.row112612_54228 jIn⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨Joint.Rows.row112612_54277 jIn, Joint.Rows.row112612_54422 jIn⟩, ⟨Joint.Rows.row112612_54429 jIn, Joint.Rows.row112612_54431 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_54433 jIn, Joint.Rows.row112612_54435 jIn⟩, ⟨Joint.Rows.row112612_54726 jIn, Joint.Rows.row112612_54944 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_54951 jIn, Joint.Rows.row112612_55021 jIn⟩, ⟨Joint.Rows.row112612_55027 jIn, Joint.Rows.row112612_55029 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_55033 jIn, Joint.Rows.row112612_55168 jIn⟩, ⟨Joint.Rows.row112612_55169 jIn, Joint.Rows.row112612_55173 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_55175 jIn, Joint.Rows.row112612_55177 jIn⟩, ⟨Joint.Rows.row112612_55179 jIn, Joint.Rows.row112612_55181 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_55203 jIn, Joint.Rows.row112612_55205 jIn⟩, ⟨Joint.Rows.row112612_55207 jIn, Joint.Rows.row112612_55209 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_55213 jIn, Joint.Rows.row112612_55269 jIn⟩, ⟨Joint.Rows.row112612_55311 jIn, Joint.Rows.row112612_55313 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_55317 jIn, Joint.Rows.row112612_55319 jIn⟩, ⟨Joint.Rows.row112612_55321 jIn, Joint.Rows.row112612_55323 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row112612_55453 jIn, Joint.Rows.row112612_55454 jIn⟩, ⟨Joint.Rows.row112612_55460 jIn, Joint.Rows.row112612_55462 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_55464 jIn, Joint.Rows.row112612_55466 jIn⟩, ⟨Joint.Rows.row112612_55804 jIn, Joint.Rows.row112612_55805 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_55811 jIn, Joint.Rows.row112612_55813 jIn⟩, ⟨Joint.Rows.row112612_55815 jIn, Joint.Rows.row112612_55817 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_55819 jIn, Joint.Rows.row112612_56108 jIn⟩, ⟨Joint.Rows.row112612_56391 jIn, Joint.Rows.row112612_56398 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_56400 jIn, Joint.Rows.row112612_56402 jIn⟩, ⟨Joint.Rows.row112612_56404 jIn, Joint.Rows.row112612_56406 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_57426 jIn, Joint.Rows.row112612_57771 jIn⟩, ⟨Joint.Rows.row112612_58119 jIn, Joint.Rows.row112612_58261 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_58365 jIn, Joint.Rows.row112612_58998 jIn⟩, ⟨Joint.Rows.row112612_59262 jIn, Joint.Rows.row112612_59442 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_59589 jIn, Joint.Rows.row112612_59775 jIn⟩, ⟨Joint.Rows.row112612_59908 jIn, Joint.Rows.row112612_60080 jIn⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨Joint.Rows.row112612_60213 jIn, Joint.Rows.row112612_60403 jIn⟩, ⟨Joint.Rows.row112612_60550 jIn, Joint.Rows.row112612_60671 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_60734 jIn, Joint.Rows.row112612_60827 jIn⟩, ⟨Joint.Rows.row112612_60906 jIn, Joint.Rows.row112612_68695 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_69125 jIn, Joint.Rows.row112612_69311 jIn⟩, ⟨Joint.Rows.row112612_69525 jIn, Joint.Rows.row112612_69639 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_69763 jIn, Joint.Rows.row112612_70002 jIn⟩, ⟨Joint.Rows.row112612_70006 jIn, Joint.Rows.row112612_70209 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_70213 jIn, Joint.Rows.row112612_70398 jIn⟩, ⟨Joint.Rows.row112612_70402 jIn, Joint.Rows.row112612_70468 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_70470 jIn, Joint.Rows.row112612_70472 jIn⟩, ⟨Joint.Rows.row112612_70474 jIn, Joint.Rows.row112612_70476 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_70478 jIn, Joint.Rows.row112612_70480 jIn⟩, ⟨Joint.Rows.row112612_70482 jIn, Joint.Rows.row112612_70552 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_70556 jIn, Joint.Rows.row112612_70612 jIn⟩, ⟨Joint.Rows.row112612_70614 jIn, Joint.Rows.row112612_70616 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Joint.Rows.row112612_70618 jIn, Joint.Rows.row112612_70620 jIn⟩, ⟨Joint.Rows.row112612_70622 jIn, Joint.Rows.row112612_70624 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_70626 jIn, Joint.Rows.row112612_70688 jIn⟩, ⟨Joint.Rows.row112612_70690 jIn, Joint.Rows.row112612_70692 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_70694 jIn, Joint.Rows.row112612_70696 jIn⟩, ⟨Joint.Rows.row112612_70698 jIn, Joint.Rows.row112612_70840 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_70844 jIn, Joint.Rows.row112612_70982 jIn⟩, ⟨Joint.Rows.row112612_70984 jIn, Joint.Rows.row112612_70986 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_70988 jIn, Joint.Rows.row112612_70990 jIn⟩, ⟨Joint.Rows.row112612_70992 jIn, Joint.Rows.row112612_70994 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_71085 jIn, Joint.Rows.row112612_71086 jIn⟩, ⟨Joint.Rows.row112612_71087 jIn, Joint.Rows.row112612_71089 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_71090 jIn, Joint.Rows.row112612_71093 jIn⟩, ⟨Joint.Rows.row112612_71094 jIn, Joint.Rows.row112612_71095 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_71096 jIn, Joint.Rows.row112612_71118 jIn⟩, ⟨Joint.Rows.row112612_71120 jIn, Joint.Rows.row112612_71121 jIn⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨Joint.Rows.row112612_71122 jIn, Joint.Rows.row112612_71814 jIn⟩, ⟨Joint.Rows.row112612_71816 jIn, Joint.Rows.row112612_71818 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_71820 jIn, Joint.Rows.row112612_71822 jIn⟩, ⟨Joint.Rows.row112612_71826 jIn, Joint.Rows.row112612_72030 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_72034 jIn, Joint.Rows.row112612_72036 jIn⟩, ⟨Joint.Rows.row112612_72084 jIn, Joint.Rows.row112612_72086 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_72090 jIn, Joint.Rows.row112612_72092 jIn⟩, ⟨Joint.Rows.row112612_72297 jIn, Joint.Rows.row112612_72299 jIn⟩⟩⟩⟩, ⟨⟨⟨⟨Joint.Rows.row112612_72301 jIn, Joint.Rows.row112612_72303 jIn⟩, ⟨Joint.Rows.row112612_72305 jIn, Joint.Rows.row112612_72309 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_72590 jIn, Joint.Rows.row112612_72592 jIn⟩, ⟨Joint.Rows.row112612_72594 jIn, Joint.Rows.row112612_72596 jIn⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_72598 jIn, Joint.Rows.row112612_72602 jIn⟩, ⟨Joint.Rows.row112612_77441 jIn, Joint.Rows.row112612_77534 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_77631 jIn, Joint.Rows.row112612_77718 jIn⟩, ⟨Joint.Rows.row112612_77807 jIn, Joint.Rows.row112612_77889 jIn⟩⟩⟩⟩⟩, ⟨⟨⟨Joint.Rows.row112612_78030 jIn, Joint.Rows.row112612_78282 jIn⟩, ⟨Joint.Rows.row112612_78284 jIn, Joint.Rows.row112612_78286 jIn⟩⟩, ⟨⟨Joint.Rows.row112612_78288 jIn, Joint.Rows.row112612_78290 jIn⟩, ⟨Joint.Rows.row112612_78292 jIn, Joint.Rows.row112612_78294 jIn⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112612
