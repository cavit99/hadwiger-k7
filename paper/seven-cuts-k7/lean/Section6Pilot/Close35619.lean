import Section6Pilot.Attach35619
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.Batch01
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble35619
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask35619 Attach35619 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) : Nat → Prop
  | 960 => ordFull t B {1,4,6} {0,3,5} 2 5
  | 979 => ordFull t A {1,3,6} {0,4,5} 2 5
  | 980 => ordFull t B {1,3,6} {0,4,5} 2 5
  | _ => False

private abbrev v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach35619.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ both t (if rev then B else A) U W := by
  unfold v Attach35619.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ single t (if rev then B else A) Y := by
  unfold v Attach35619.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)
  · simpa using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi).trans (RevIndex.lookupSingle (ws := ws) hi w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B ((if rev then ps.length else 0) + i + 1) ↔ triple t (if rev then B else A) X P Z := by
  unfold v Attach35619.val Selector.valuation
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

private theorem aux960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 960 ↔ ordFull t B {1,4,6} {0,3,5} 2 5 := by
  unfold v Attach35619.val Selector.valuation
  rw [Membership.selector 960 (by decide)]
  rfl

private theorem aux979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 979 ↔ ordFull t A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach35619.val Selector.valuation
  rw [Membership.selector 979 (by decide)]
  rfl

private theorem aux980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 980 ↔ ordFull t B {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach35619.val Selector.valuation
  rw [Membership.selector 980 (by decide)]
  rfl

private theorem c36418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 12 → ¬ v t A B 94 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide)
    ((litPat false 11 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 93 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 162 → ¬ v t A B 244 → ¬ v t A B 163 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat true 11 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 93 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 12 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 41 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat false 43 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.face ⟨2,5,0,3⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,5,0,3⟩) h (by decide) (by decide) ((litPat false 40 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.face ⟨2,5,0,3⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 66 → ¬ v t A B 93 → ¬ v t A B 67 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide)
    ((litPat false 65 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat false 92 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat false 66 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 216 → ¬ v t A B 243 → ¬ v t A B 217 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat true 65 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat true 92 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h1)
  · exact n2 ((litPat true 66 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr h2)

private theorem c36686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 68 → ¬ v t A B 71 → False := by
  intro p deny
  exact deny ((litPat false 70 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face ⟨2,5,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,5,0,4⟩) h (by decide) (by decide) ((litPat false 67 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨2,5,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 218 → ¬ v t A B 221 → False := by
  intro p deny
  exact deny ((litPat true 70 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face ⟨2,5,0,4⟩ 1 3 2 2) (by decide) rfl (by decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨2,5,0,4⟩) h.flip (by decide) (by decide) ((litPat true 67 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨2,5,0,4⟩ 1 1 2 2) (by decide) rfl (by decide +kernel)).mp p)))

private theorem c36702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 11 → ¬ v t A B 93 → ¬ v t A B 13 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 92 12 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c36703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 161 → ¬ v t A B 243 → ¬ v t A B 163 → False := by
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    ps.length 10 92 12 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inr (by simp [ps, decode])) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c37191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := (aux960.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth true 43 (by decide) [0, 1, 2, 0, 1, 3, 1] rfl {1,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := ((aux960.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth true 47 (by decide) [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 188 → ¬ v t A B 960 → ¬ v t A B 267 → False := by
  intro p na960 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 37 (by decide) [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth true 116 (by decide) [0, 1, 2, 3, 1, 3, 1] rfl {1,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35619 2 j = true → ∃ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35619 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35619 2 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na960 (aux960.mpr hand)

private theorem c37296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 71 → False := by
  intro p deny
  have mem := (aux979.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth false 70 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 94 → False := by
  intro p deny
  have mem := ((aux979.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth false 93 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 92 → False := by
  intro p deny
  have mem := ((aux979.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth false 91 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 67 → False := by
  intro p deny
  have mem := ((aux979.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth false 66 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 65 → ¬ v t A B 979 → ¬ v t A B 83 → False := by
  intro p na979 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth false 82 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35619 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35619 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35619 2 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na979 (aux979.mpr hand)

private theorem c37306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 65 → ¬ v t A B 979 → ¬ v t A B 71 → False := by
  intro p na979 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth false 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth false 70 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35619 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35619 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35619 2 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na979 (aux979.mpr hand)

private theorem c37307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := (aux980.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth true 70 (by decide) [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 244 → False := by
  intro p deny
  have mem := ((aux980.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth true 93 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 242 → False := by
  intro p deny
  have mem := ((aux980.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth true 91 (by decide) [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 217 → False := by
  intro p deny
  have mem := ((aux980.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth true 66 (by decide) [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c37315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35619) : v t A B 215 → ¬ v t A B 980 → ¬ v t A B 233 → False := by
  intro p na980 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth true 64 (by decide) [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth true 82 (by decide) [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35619 2 j = true → ∃ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35619 2 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35619 2 j ≠ true → j = 5 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na980 (aux980.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 35619 i j = true) : False := by
  have agree : Realizes G t 35619 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 35619 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R35619.unsat (v t A B) (show R35619.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 37 (by decide)⟩⟩, ⟨⟨no 43 (by decide), no 47 (by decide)⟩, ⟨no 64 (by decide), no 65 (by decide)⟩⟩⟩, ⟨⟨⟨no 66 (by decide), no 70 (by decide)⟩, ⟨no 82 (by decide), no 84 (by decide)⟩⟩, ⟨⟨no 91 (by decide), no 92 (by decide)⟩, ⟨no 93 (by decide), no 116 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 118 (by decide), row704 h.agree (rest t A B)⟩, ⟨row705 h.agree (rest t A B), row710 h.agree (rest t A B)⟩⟩, ⟨⟨row711 h.agree (rest t A B), row819 h.agree (rest t A B)⟩, ⟨row822 h.agree (rest t A B), row824 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row825 h.agree (rest t A B), row956 h.agree (rest t A B)⟩, ⟨row957 h.agree (rest t A B), row966 h.agree (rest t A B)⟩⟩, ⟨⟨row967 h.agree (rest t A B), row1131 h.agree (rest t A B)⟩, ⟨row1136 h.agree (rest t A B), row1138 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1139 h.agree (rest t A B), row1170 h.agree (rest t A B)⟩, ⟨row1346 h.agree (rest t A B), row1347 h.agree (rest t A B)⟩⟩, ⟨⟨row1354 h.agree (rest t A B), row1355 h.agree (rest t A B)⟩, ⟨row1477 h.agree (rest t A B), row1480 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1482 h.agree (rest t A B), row1483 h.agree (rest t A B)⟩, ⟨row1630 h.agree (rest t A B), row1631 h.agree (rest t A B)⟩⟩, ⟨⟨row1640 h.agree (rest t A B), row1641 h.agree (rest t A B)⟩, ⟨row1759 h.agree (rest t A B), row1762 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1764 h.agree (rest t A B), row1765 h.agree (rest t A B)⟩, ⟨row1926 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1927 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4348 h.agree (rest t A B), row4349 h.agree (rest t A B)⟩, ⟨row4462 h.agree (rest t A B), row4463 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4606 h.agree (rest t A B), row4607 h.agree (rest t A B)⟩, ⟨row4734 h.agree (rest t A B), row4735 h.agree (rest t A B)⟩⟩, ⟨⟨row4928 h.agree (rest t A B), row4929 h.agree (rest t A B)⟩, ⟨row5074 h.agree (rest t A B), row5075 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row5210 h.agree (rest t A B), row5211 h.agree (rest t A B)⟩, ⟨row5400 h.agree (rest t A B), row5401 h.agree (rest t A B)⟩⟩, ⟨⟨row5560 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5561 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6704 h.agree (rest t A B), row6828 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7008 h.agree (rest t A B), row7148 h.agree (rest t A B)⟩, ⟨row7296 h.agree (rest t A B), row7432 h.agree (rest t A B)⟩⟩, ⟨⟨row7658 h.agree (rest t A B), row7796 h.agree (rest t A B)⟩, ⟨row7910 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10237 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10241 h.agree (rest t A B), row10243 h.agree (rest t A B)⟩, ⟨row10247 h.agree (rest t A B), row10367 h.agree (rest t A B)⟩⟩, ⟨⟨row10369 h.agree (rest t A B), row10387 h.agree (rest t A B)⟩, ⟨row10541 h.agree (rest t A B), row10545 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10547 h.agree (rest t A B), row10679 h.agree (rest t A B)⟩, ⟨row10681 h.agree (rest t A B), row10683 h.agree (rest t A B)⟩⟩, ⟨⟨row10687 h.agree (rest t A B), row10689 h.agree (rest t A B)⟩, ⟨row10829 h.agree (rest t A B), row10843 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10965 h.agree (rest t A B), row10991 h.agree (rest t A B)⟩, ⟨row11171 h.agree (rest t A B), row11179 h.agree (rest t A B)⟩⟩, ⟨⟨row11191 h.agree (rest t A B), row11311 h.agree (rest t A B)⟩, ⟨row11321 h.agree (rest t A B), row11329 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11443 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14822 h.agree (rest t A B)⟩, ⟨row14823 h.agree (rest t A B), row14824 h.agree (rest t A B)⟩⟩, ⟨⟨row14825 h.agree (rest t A B), row14928 h.agree (rest t A B)⟩, ⟨row14929 h.agree (rest t A B), row14930 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14931 h.agree (rest t A B), row15062 h.agree (rest t A B)⟩, ⟨row15063 h.agree (rest t A B), row15066 h.agree (rest t A B)⟩⟩, ⟨⟨row15067 h.agree (rest t A B), row15172 h.agree (rest t A B)⟩, ⟨row15173 h.agree (rest t A B), row15174 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15175 h.agree (rest t A B), row15354 h.agree (rest t A B)⟩, ⟨row15355 h.agree (rest t A B), row15356 h.agree (rest t A B)⟩⟩, ⟨⟨row15357 h.agree (rest t A B), row15492 h.agree (rest t A B)⟩, ⟨row15493 h.agree (rest t A B), row15495 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row15498 h.agree (rest t A B), row15502 h.agree (rest t A B)⟩, ⟨row15508 h.agree (rest t A B), row15642 h.agree (rest t A B)⟩⟩, ⟨⟨row15643 h.agree (rest t A B), row15644 h.agree (rest t A B)⟩, ⟨row15645 h.agree (rest t A B), row15816 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15822 h.agree (rest t A B), row15823 h.agree (rest t A B)⟩, ⟨row15827 h.agree (rest t A B), row15830 h.agree (rest t A B)⟩⟩, ⟨⟨row15836 h.agree (rest t A B), row16022 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16023 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17164 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17270 h.agree (rest t A B), row17452 h.agree (rest t A B)⟩, ⟨row17584 h.agree (rest t A B), row17720 h.agree (rest t A B)⟩⟩, ⟨⟨row17726 h.agree (rest t A B), row17912 h.agree (rest t A B)⟩, ⟨row18092 h.agree (rest t A B), row18250 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18384 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row18393 h.agree (rest t A B)⟩, ⟨row18408 h.agree (rest t A B), row18516 h.agree (rest t A B)⟩⟩, ⟨⟨row18517 h.agree (rest t A B), row18646 h.agree (rest t A B)⟩, ⟨row18680 h.agree (rest t A B), row18681 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row18812 h.agree (rest t A B), row18813 h.agree (rest t A B)⟩, ⟨row18817 h.agree (rest t A B), row18930 h.agree (rest t A B)⟩⟩, ⟨⟨row18931 h.agree (rest t A B), row19080 h.agree (rest t A B)⟩, ⟨row19081 h.agree (rest t A B), row19260 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19261 h.agree (rest t A B), row19430 h.agree (rest t A B)⟩, ⟨row19431 h.agree (rest t A B), row19528 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19529 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row30831 h.agree (rest t A B)⟩, ⟨row30949 h.agree (rest t A B), row31109 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row31239 h.agree (rest t A B), row31395 h.agree (rest t A B)⟩, ⟨row31523 h.agree (rest t A B), row31689 h.agree (rest t A B)⟩⟩, ⟨⟨row31835 h.agree (rest t A B), row31953 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨c36418 h, c36449 h⟩⟩⟩, ⟨⟨⟨c36612 h, c36624 h⟩, ⟨c36655 h, c36686 h⟩⟩, ⟨⟨c36688 h, c36702 h⟩, ⟨c36703 h, c37191⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c37194, c37199 h⟩, ⟨c37296, c37297⟩⟩, ⟨⟨c37299, c37301⟩, ⟨c37304 h, c37306 h⟩⟩⟩, ⟨⟨⟨c37307, c37308⟩, ⟨c37310, c37312⟩⟩, c37315 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble35619
