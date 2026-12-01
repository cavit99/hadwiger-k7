import C21.Quotient
import Mathlib.Tactic.FinCases

/-! The four-terminal step in the six-connected degree-six argument. -/
namespace C21.Graph.DegreeSix

open C21

noncomputable def internalEdges (G : Graph) (W : Finset (Fin G.n)) : Finset (Sym2 (Fin G.n)) := by
  classical exact G.graph.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)

/-- A path from a prescribed root, with its last vertex omitted. A spanning
tree of the indicated connected set supplies a simple path to the contact. -/
structure Arm (G : Graph) (W roots : Finset (Fin G.n)) (a b : Fin G.n)
    (A : Finset (Fin G.n)) : Prop where
  subset : A ⊆ W
  start : a ∈ A
  onlyRoot : ∀ x ∈ A, x ∈ roots → x = a
  reach : ∀ x ∈ A, Within G.graph (· ∈ A) a x
  last : ∃ x ∈ A, G.graph.Adj x b

def Cross (G : Graph) (W : Finset (Fin G.n)) (t : Fin 4 → Fin G.n) : Prop :=
  ∃ A B, Disjoint A B ∧ Arm G W (Finset.univ.image t) (t 0) (t 2) A ∧
    Arm G W (Finset.univ.image t) (t 1) (t 3) B

/-- The order-four instance of RST (2.4), with the disc alternative
replaced by the elementary Euler bound for four distinct boundary vertices.
The graph in this statement is the induced graph on the arbitrary set W.
There is no connectivity, forbidden minor, or degree assumption. -/
def FourTerminalBound : Prop := ∀ (G : Graph) (W : Finset (Fin G.n))
    (t : Fin 4 → Fin G.n), Function.Injective t → (∀ i, t i ∈ W) →
    Cross G W t ∨
    (∃ X : Finset (Fin G.n), X ⊆ W ∧ 2 ≤ X.card ∧ (∀ i, t i ∉ X) ∧
      ((G.boundary X) ∩ W).card ≤ 3) ∨
    (internalEdges G W).card + 7 ≤ 3 * W.card

private def term (i : Fin 4) : Fin 7 := ⟨i.val + 3, by omega⟩

private theorem term_injective : Function.Injective term := by
  intro i j eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  simpa [term] using h

/-- Slots 0 and 1 form the reserved pair, 2 is the centre, and the
other two opposite pairs are (3,5) and (4,6). Extra adjacencies are allowed. -/
def standard (i j : Fin 7) : Prop :=
  i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨ (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4))

private instance (i j : Fin 7) : Decidable (standard i j) := by unfold standard; infer_instance

structure Frame (G : Graph) where
  f : Fin 7 → Fin G.n
  inj : Function.Injective f
  edges : ∀ {i j}, standard i j → G.graph.Adj (f i) (f j)
  six : G.deg (f 2) = 6
  neighbours : ∀ x, G.graph.Adj (f 2) x → x = f 0 ∨ x = f 1 ∨ ∃ i, x = f (term i)

structure Frame.Good {G : Graph} (F : Frame G) : Prop where
  pair : ¬ G.graph.Adj (F.f 0) (F.f 1)
  common : ∀ x, G.graph.Adj (F.f 0) x → G.graph.Adj (F.f 1) x →
    x = F.f 2 ∨ ∃ i, x = F.f (term i)

namespace Frame
variable {G : Graph} (F : Frame G)

def terminals (i : Fin 4) := F.f (term i)

def retained : Finset (Fin G.n) := Finset.univ \ {F.f 0, F.f 1, F.f 2}

theorem mem_retained (x : Fin G.n) :
    x ∈ F.retained ↔ x ≠ F.f 0 ∧ x ≠ F.f 1 ∧ x ≠ F.f 2 := by
  simp [retained]

theorem term_mem (i : Fin 4) : F.terminals i ∈ F.retained := by
  rw [F.mem_retained]
  change F.f (term i) ≠ _ ∧ F.f (term i) ≠ _ ∧ F.f (term i) ≠ _
  simp only [F.inj.ne_iff]
  fin_cases i <;> decide

theorem card_retained : F.retained.card + 3 = G.n := by
  have h : ({F.f 0,F.f 1,F.f 2} : Finset (Fin G.n)).card = 3 := by
    simp [F.inj.eq_iff]
  have cut := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
    ({F.f 0,F.f 1,F.f 2} : Finset (Fin G.n)))
  rw [h,Finset.card_univ,Fintype.card_fin] at cut
  exact cut

private theorem onlySlot {A : Finset (Fin G.n)} {a b : Fin 4}
    (arm : Arm G F.retained (Finset.univ.image F.terminals) (F.terminals a) (F.terminals b) A)
    {i : Fin 7} (hi : F.f i ∈ A) : i = term a := by
  have inside := (F.mem_retained _).mp (arm.subset hi)
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ ∃ j, i = term j := by
    fin_cases i <;> decide
  rcases cases' with h | h | h | ⟨j,h⟩
  · exact False.elim (inside.1 (congrArg F.f h))
  · exact False.elim (inside.2.1 (congrArg F.f h))
  · exact False.elim (inside.2.2 (congrArg F.f h))
  · exact F.inj (arm.onlyRoot _ hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg F.f h.symm⟩))

theorem model_of_cross (cross : Cross G F.retained F.terminals) : IsMinor k7minus G.graph := by
  classical
  obtain ⟨A,B,dis,pa,pb⟩ := cross
  let bag (i : Fin 7) (x : Fin G.n) := if i = 3 then x ∈ A else if i = 4 then x ∈ B else x = F.f i
  have root (i : Fin 7) : bag i (F.f i) := by
    by_cases h : i = 3
    · subst i; simpa [bag] using pa.start
    by_cases k : i = 4
    · subst i; simpa [bag] using pb.start
    simp [bag,h,k]
  have unique (i j : Fin 7) (h : bag i (F.f j)) : j = i := by
    by_cases hi : i = 3
    · subst i; exact F.onlySlot pa (by simpa [bag] using h)
    by_cases hi' : i = 4
    · subst i; exact F.onlySlot pb (by simpa [bag] using h)
    exact F.inj (by simpa [bag,hi,hi'] using h)
  refine ⟨{ bag := bag, inhabited := fun i => ⟨_,root i⟩, exclusive := ?_, connected := ?_, contact := ?_ }⟩
  · intro i j x hi hj
    by_cases si : i = 3 ∨ i = 4
    · by_cases sj : j = 3 ∨ j = 4
      · rcases si with rfl | rfl <;> rcases sj with rfl | rfl
        · rfl
        · exact False.elim (Finset.disjoint_left.mp dis (by simpa [bag] using hi) (by simpa [bag] using hj))
        · exact False.elim (Finset.disjoint_left.mp dis (by simpa [bag] using hj) (by simpa [bag] using hi))
        · rfl
      · push_neg at sj
        have ex : x = F.f j := by simpa [bag,sj.1,sj.2] using hj
        exact (unique i j (ex ▸ hi)).symm
    · push_neg at si
      have ex : x = F.f i := by simpa [bag,si.1,si.2] using hi
      exact unique j i (ex ▸ hj)
  · intro i x y hx hy
    by_cases a : i = 3
    · subst i; simp only [bag,if_pos] at hx hy ⊢
      exact (pa.reach _ hx).reverse.trans (pa.reach _ hy)
    by_cases b : i = 4
    · subst i; simp [bag] at hx hy ⊢
      exact (pb.reach _ hx).reverse.trans (pb.reach _ hy)
    have eq : x = y := (show x = F.f i by simpa [bag,a,b] using hx).trans
      (show y = F.f i by simpa [bag,a,b] using hy).symm
    exact eq ▸ Within.refl hx
  · intro i j edge
    by_cases good : standard i j
    · exact ⟨_,_,root i,root j,F.edges good⟩
    have pairs : (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨
        (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4) := by
      change i ≠ j ∧ _ at edge
      unfold standard at good
      tauto
    rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨z,hz,e⟩ := pa.last
      exact ⟨z,_,by simpa [bag] using hz,root _,e⟩
    · obtain ⟨z,hz,e⟩ := pa.last
      exact ⟨_,z,root _,by simpa [bag] using hz,e.symm⟩
    · obtain ⟨z,hz,e⟩ := pb.last
      exact ⟨z,_,by simpa [bag] using hz,root _,e⟩
    · obtain ⟨z,hz,e⟩ := pb.last
      exact ⟨_,z,root _,by simpa [bag] using hz,e.symm⟩

theorem no_small_cut (hc : KConnected 6 G) (X : Finset (Fin G.n))
    (sub : X ⊆ F.retained) (big : 2 ≤ X.card) (off : ∀ i, F.terminals i ∉ X) :
    ¬ ((G.boundary X) ∩ F.retained).card ≤ 3 := by
  classical
  intro small
  have noCentre (x) (hx : x ∈ X) : ¬ G.graph.Adj x (F.f 2) := by
    intro e
    have keep := (F.mem_retained _).mp (sub hx)
    rcases F.neighbours x e.symm with h | h | ⟨i,h⟩
    · exact keep.1 h
    · exact keep.2.1 h
    · exact off i (show F.f (term i) ∈ X by rwa [← h])
  have sep : G.Separated X {F.f 2} := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro x hx h
      exact ((F.mem_retained _).mp (sub hx)).2.2 (Finset.mem_singleton.mp h)
    · intro x hx y hy
      exact Finset.mem_singleton.mp hy ▸ noCentre x hx
  have six := hc.2 X {F.f 2} (Finset.card_pos.mp (by omega)) (Finset.singleton_nonempty _) sep
  let D := (G.boundary X) ∩ F.retained
  have incl : G.boundary X ⊆ D ∪ {F.f 0,F.f 1} := by
    intro y hy
    by_cases hw : y ∈ F.retained
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy,hw⟩)
    apply Finset.mem_union_right
    rw [F.mem_retained] at hw
    obtain ⟨_,z,hz,e⟩ := (mem_vertexBoundary G.graph X y).mp hy
    have h2 : y ≠ F.f 2 := fun h => noCentre z hz (h ▸ e)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have count := Finset.card_le_card incl
  have unionBound := Finset.card_union_le D ({F.f 0,F.f 1} : Finset (Fin G.n))
  have two : ({F.f 0,F.f 1} : Finset (Fin G.n)).card = 2 := by simp [F.inj.eq_iff]
  change D.card ≤ 3 at small
  omega

private theorem edges_le (F : Frame G) (good : F.Good) :
    G.edges ≤ (internalEdges G F.retained).card + F.retained.card + 10 := by
  classical
  let W := F.retained
  let A := W.filter (G.graph.Adj (F.f 0))
  let B := W.filter (G.graph.Adj (F.f 1))
  let S := Finset.univ.image F.terminals
  have uc : (A ∪ B).card ≤ W.card := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have ic : (A ∩ B).card ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
    obtain ⟨hw,e⟩ := Finset.mem_filter.mp ha
    rcases good.common _ e (Finset.mem_filter.mp hb).2 with eq | ⟨i,eq⟩
    · exact False.elim (((F.mem_retained _).mp hw).2.2 eq)
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩
  have sc : S.card ≤ 4 := (Finset.card_image_le.trans_eq (by simp))
  have doubleCount := Finset.card_union_add_card_inter A B
  have border : A.card + B.card ≤ W.card + 4 := by omega
  let centre := (G.neighbours (F.f 2)).image (fun z => s(F.f 2,z))
  let left := A.image (fun z => s(F.f 0,z))
  let right := B.image (fun z => s(F.f 1,z))
  let base := internalEdges G W
  let all := ((base ∪ centre) ∪ left) ∪ right
  have includeEdge : G.graph.edgeFinset ⊆ all := by
    intro z
    induction z using Sym2.inductionOn with
    | _ a b =>
      intro hz
      have edge : G.graph.Adj a b := (SimpleGraph.mem_edgeFinset.mp hz)
      have vc (x) (hx : G.graph.Adj (F.f 2) x) : s(F.f 2,x) ∈ all :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x,(mem_neighbours _ _ _).mpr hx,rfl⟩)))
      by_cases a2 : a = F.f 2
      · subst a; exact vc b edge
      by_cases b2 : b = F.f 2
      · subst b; exact Sym2.eq_swap ▸ vc a edge.symm
      have exteriorEdge (x y : Fin G.n) (hx0 : x = F.f 0 ∨ x = F.f 1)
          (hy2 : y ≠ F.f 2) (xy : G.graph.Adj x y) : s(x,y) ∈ all := by
        rcases hx0 with rfl | rfl
        · have hy : y ∈ W := (F.mem_retained _).mpr ⟨xy.ne.symm,
              fun h => good.pair (h ▸ xy),hy2⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨y,Finset.mem_filter.mpr ⟨hy,xy⟩,rfl⟩))
        · have hy : y ∈ W := (F.mem_retained _).mpr ⟨fun h => good.pair (h ▸ xy.symm),
              xy.ne.symm,hy2⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,xy⟩,rfl⟩)
      by_cases am : a = F.f 0 ∨ a = F.f 1
      · exact exteriorEdge _ _ am b2 edge
      by_cases bm : b = F.f 0 ∨ b = F.f 1
      · exact Sym2.eq_swap ▸ exteriorEdge _ _ bm a2 edge.symm
      have ha : a ∈ W := (F.mem_retained _).mpr (by tauto)
      have hb : b ∈ W := (F.mem_retained _).mpr (by tauto)
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hz,?_⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have c0 : centre.card ≤ 6 := Finset.card_image_le.trans_eq
    ((card_neighbours _ _).trans F.six)
  have c1 : left.card ≤ A.card := Finset.card_image_le
  have c2 : right.card ≤ B.card := Finset.card_image_le
  have h0 := Finset.card_le_card includeEdge
  have h1 := Finset.card_union_le base centre
  have h2 := Finset.card_union_le (base ∪ centre) left
  have h3 := Finset.card_union_le ((base ∪ centre) ∪ left) right
  change G.edges ≤ (((base ∪ centre) ∪ left) ∪ right).card at h0
  change G.edges ≤ base.card + W.card + 10
  omega

theorem bound (F : Frame G) (good : F.Good) (rst : FourTerminalBound) (hc : KConnected 6 G)
    (no : ¬ IsMinor k7minus G.graph) : G.edges + 9 ≤ 4 * G.n := by
  rcases rst G F.retained F.terminals (F.inj.comp term_injective) F.term_mem with cross | cut | planar
  · exact False.elim (no (F.model_of_cross cross))
  · obtain ⟨X,sub,sz,off,small⟩ := cut
    exact False.elim (F.no_small_cut hc X sub sz off small)
  · have count := F.edges_le good
    have order := F.card_retained
    omega

end Frame

/-- Each neighbour has at most one other nonneighbour on a six-vertex ring. -/
private theorem missing_unique (G : Graph) (v : Fin G.n) (deg : G.deg v = 6)
    (tri : G.Triangles) (w a b : Fin G.n) (hw : w ∈ G.neighbours v)
    (ha : a ∈ G.neighbours v) (hb : b ∈ G.neighbours v) (wa : w ≠ a) (wb : w ≠ b)
    (na : ¬ G.graph.Adj w a) (nb : ¬ G.graph.Adj w b) : a = b := by
  classical
  by_contra ab
  let C := Finset.univ.filter (fun x => G.graph.Adj v x ∧ G.graph.Adj w x)
  let T : Finset (Fin G.n) := {w,a,b}
  have dis : Disjoint T C := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    have e := (Finset.mem_filter.mp h).2.2
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact G.graph.loopless _ e
    · exact na e
    · exact nb e
  have sub : T ∪ C ⊆ G.neighbours v := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · simp only [T,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> assumption
    · exact (mem_neighbours _ _ _).mpr (Finset.mem_filter.mp h).2.1
  have bound := Finset.card_le_card sub
  have tc : T.card = 3 := by simp [T,wa,wb,ab]
  have cc : 4 ≤ C.card := tri v w ((mem_neighbours _ _ _).mp hw)
  rw [Finset.card_union_of_disjoint dis,tc,card_neighbours,deg] at bound
  omega

private theorem select_pair {X : Type} [DecidableEq X] (R : SimpleGraph X) (N S : Finset X)
    (sub : S ⊆ N) (size : 2 ≤ S.card)
    (unique : ∀ w ∈ N, ∀ a ∈ N, ∀ b ∈ N, w ≠ a → w ≠ b →
      ¬ R.Adj w a → ¬ R.Adj w b → a = b) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ z ∈ S, z ≠ a → z ≠ b → R.Adj a z ∧ R.Adj b z := by
  classical
  by_cases bad : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ R.Adj a b
  · obtain ⟨a,ha,b,hb,ab,no⟩ := bad
    refine ⟨a,ha,b,hb,ab,?_⟩
    intro z hz za zb
    constructor
    · by_contra missing
      exact zb (unique a (sub ha) z (sub hz) b (sub hb) za.symm ab missing no)
    · by_contra missing
      exact za (unique b (sub hb) z (sub hz) a (sub ha) zb.symm ab.symm missing (fun e => no e.symm))
  · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    refine ⟨a,ha,b,hb,ab,?_⟩
    intro z hz za zb
    exact ⟨by by_contra no; exact bad ⟨a,ha,z,hz,za.symm,no⟩,
      by by_contra no; exact bad ⟨b,hb,z,hz,zb.symm,no⟩⟩

private theorem remove_pair {X : Type} [DecidableEq X] (S : Finset X) {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) :
    (S \ {a,b}).card + 2 = S.card := by
  have incl : ({a,b} : Finset X) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact ha
    · exact Finset.mem_singleton.mp h ▸ hb
  simpa [ab] using Finset.card_sdiff_add_card_eq_card incl

set_option maxHeartbeats 1500000 in
private theorem labelled {G : Graph} (v : Fin G.n) (deg : G.deg v = 6) (tri : G.Triangles) :
    Nonempty (Frame G) := by
  classical
  let N := G.neighbours v
  have cap : N.card = 6 := (card_neighbours _ _).trans deg
  have unique : ∀ w ∈ N, ∀ a ∈ N, ∀ b ∈ N, w ≠ a → w ≠ b →
      ¬ G.graph.Adj w a → ¬ G.graph.Adj w b → a = b := by
    intro w hw a ha b hb; exact missing_unique G v deg tri w a b hw ha hb
  obtain ⟨a,ha,b,hb,ab,hab⟩ := select_pair G.graph N N (fun _ h => h) (by omega) unique
  let P := N \ {a,b}
  have cp : P.card = 4 := by have h := remove_pair N ha hb ab; change P.card + 2 = _ at h; omega
  have psub : P ⊆ N := Finset.sdiff_subset
  obtain ⟨c,hc,d,hd,cd,hcd⟩ := select_pair G.graph N P psub (by omega) unique
  let Q := P \ {c,d}
  have cq : Q.card = 2 := by have h := remove_pair P hc hd cd; change Q.card + 2 = _ at h; omega
  obtain ⟨e,he,f,hf,ef⟩ := Finset.one_lt_card.mp (show 1 < Q.card by omega)
  have eqQ : Q = {e,f} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact he
      · exact Finset.mem_singleton.mp h ▸ hf
    · simp [cq,ef]
  have inP {z} (h : z ∈ P) : z ∈ N ∧ z ≠ a ∧ z ≠ b := by simpa [P] using h
  have inQ {z} (h : z ∈ Q) : z ∈ P ∧ z ≠ c ∧ z ≠ d := by simpa [Q] using h
  obtain ⟨hcN,hca,hcb⟩ := inP hc
  obtain ⟨hdN,hda,hdb⟩ := inP hd
  obtain ⟨heP,hec,hed⟩ := inQ he
  obtain ⟨hfP,hfc,hfd⟩ := inQ hf
  obtain ⟨heN,hea,heb⟩ := inP heP
  obtain ⟨hfN,hfa,hfb⟩ := inP hfP
  have sees {x} (h : x ∈ N) : G.graph.Adj v x := (mem_neighbours _ _ _).mp h
  have va := sees ha; have vb := sees hb; have vc := sees hcN
  have vd := sees hdN; have ve := sees heN; have vf := sees hfN
  obtain ⟨ac,bc⟩ := hab c hcN hca hcb
  obtain ⟨ad,bd⟩ := hab d hdN hda hdb
  obtain ⟨ae,be⟩ := hab e heN hea heb
  obtain ⟨af,bf⟩ := hab f hfN hfa hfb
  obtain ⟨ce,de⟩ := hcd e heP hec hed
  obtain ⟨cf,df⟩ := hcd f hfP hfc hfd
  let label : Fin 7 → Fin G.n := ![a,b,v,c,e,d,f]
  have distinct : Function.Injective label := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (ab eq).elim | exact (ab eq.symm).elim
      | exact (cd eq).elim | exact (cd eq.symm).elim
      | exact (ef eq).elim | exact (ef eq.symm).elim
      | exact (hca eq).elim | exact (hca eq.symm).elim
      | exact (hcb eq).elim | exact (hcb eq.symm).elim
      | exact (hda eq).elim | exact (hda eq.symm).elim
      | exact (hdb eq).elim | exact (hdb eq.symm).elim
      | exact (hea eq).elim | exact (hea eq.symm).elim
      | exact (heb eq).elim | exact (heb eq.symm).elim
      | exact (hfa eq).elim | exact (hfa eq.symm).elim
      | exact (hfb eq).elim | exact (hfb eq.symm).elim
      | exact (hec eq).elim | exact (hec eq.symm).elim
      | exact (hed eq).elim | exact (hed eq.symm).elim
      | exact (hfc eq).elim | exact (hfc eq.symm).elim
      | exact (hfd eq).elim | exact (hfd eq.symm).elim
      | exact (va.ne eq).elim | exact (va.ne eq.symm).elim
      | exact (vb.ne eq).elim | exact (vb.ne eq.symm).elim
      | exact (vc.ne eq).elim | exact (vc.ne eq.symm).elim
      | exact (vd.ne eq).elim | exact (vd.ne eq.symm).elim
      | exact (ve.ne eq).elim | exact (ve.ne eq.symm).elim
      | exact (vf.ne eq).elim | exact (vf.ne eq.symm).elim
  have labelledEdges : ∀ {i j}, standard i j → G.graph.Adj (label i) (label j) := by
    intro i j good
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim ((by decide : ¬ standard _ _) good)
      | exact va | exact va.symm
      | exact vb | exact vb.symm
      | exact vc | exact vc.symm
      | exact vd | exact vd.symm
      | exact ve | exact ve.symm
      | exact vf | exact vf.symm
      | exact ac | exact ac.symm
      | exact bc | exact bc.symm
      | exact ad | exact ad.symm
      | exact bd | exact bd.symm
      | exact ae | exact ae.symm
      | exact be | exact be.symm
      | exact af | exact af.symm
      | exact bf | exact bf.symm
      | exact ce | exact ce.symm
      | exact de | exact de.symm
      | exact cf | exact cf.symm
      | exact df | exact df.symm
  refine ⟨{ f := label, inj := distinct, edges := labelledEdges, six := deg, neighbours := ?_ }⟩
  intro x adj
  have hx : x ∈ N := (mem_neighbours _ _ _).mpr adj
  by_cases xa : x = a
  · exact .inl xa
  by_cases xb : x = b
  · exact .inr (.inl xb)
  have xp : x ∈ P := by simp [P,hx,xa,xb]
  by_cases xc : x = c
  · exact .inr (.inr ⟨0,xc⟩)
  by_cases xd : x = d
  · exact .inr (.inr ⟨2,xd⟩)
  have xq : x ∈ Q := by simp [Q,xp,xc,xd]
  rw [eqQ] at xq
  rcases Finset.mem_insert.mp xq with xe | xf
  · exact .inr (.inr ⟨1,xe⟩)
  · exact .inr (.inr ⟨3,Finset.mem_singleton.mp xf⟩)


private def p : Fin 3 → Fin 7 := ![0,3,4]
private def q : Fin 3 → Fin 7 := ![1,5,6]
private def rotateSlot : Fin 7 → Fin 7 := ![3,5,2,4,0,6,1]

namespace Frame
variable {G : Graph} (F : Frame G)

private def rotate : Frame G where
  f i := F.f (rotateSlot i)
  inj := F.inj.comp (by decide : Function.Injective rotateSlot)
  edges := fun {i j} h => F.edges ((by decide : ∀ i j, standard i j →
      standard (rotateSlot i) (rotateSlot j)) i j h)
  six := F.six
  neighbours x hx := by
    rcases F.neighbours x hx with h | h | ⟨i,h⟩
    · exact .inr (.inr ⟨1,h⟩)
    · exact .inr (.inr ⟨3,h⟩)
    · fin_cases i
      · exact .inl h
      · exact .inr (.inr ⟨0,h⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨2,h⟩)

private theorem adjacent_centre (i : Fin 7) (h : i ≠ 2) : G.graph.Adj (F.f 2) (F.f i) :=
  F.edges ((by decide : ∀ i : Fin 7, i ≠ 2 → standard 2 i) i h)

end Frame

private def exterior (G : Graph) (v x : Fin G.n) := x ≠ v ∧ ¬ G.graph.Adj v x

/-- An exterior set used to repair just one opposite pair. -/
private structure Bridge (G : Graph) (v a b : Fin G.n) (X : Finset (Fin G.n)) : Prop where
  outside : ∀ x ∈ X, exterior G v x
  reach : ∀ x ∈ insert a X, Within G.graph (· ∈ insert a X) a x
  last : ∃ x ∈ insert a X, G.graph.Adj x b

private theorem direct {G : Graph} {v a b : Fin G.n} (e : G.graph.Adj a b) :
    Bridge G v a b ∅ := by
  refine ⟨by simp,?_,⟨a,Finset.mem_insert_self _ _,e⟩⟩
  intro x hx
  have h : x = a := by simpa using hx
  subst x; exact .refl (Finset.mem_insert_self _ _)

private theorem singletonBridge {G : Graph} {v a b x : Fin G.n} (out : exterior G v x)
    (ax : G.graph.Adj a x) (bx : G.graph.Adj b x) : Bridge G v a b {x} := by
  refine ⟨?_,?_,⟨x,by simp,bx.symm⟩⟩
  · intro y hy; exact Finset.mem_singleton.mp hy ▸ out
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact .refl (Finset.mem_insert_self _ _)
    · have z := Finset.mem_singleton.mp h; subst y
      exact (Within.refl (Finset.mem_insert_self _ _)).step ax (by simp)

namespace Frame
variable {G : Graph} (F : Frame G)

private theorem arm_of_bridge {i j : Fin 4} {X : Finset (Fin G.n)}
    (br : Bridge G (F.f 2) (F.terminals i) (F.terminals j) X) :
    Arm G F.retained (Finset.univ.image F.terminals) (F.terminals i) (F.terminals j)
      (insert (F.terminals i) X) := by
  refine ⟨?_,Finset.mem_insert_self _ _,?_,br.reach,br.last⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact F.term_mem i
    · obtain ⟨nv,no⟩ := br.outside x h
      exact (F.mem_retained _).mpr ⟨fun e => no (e ▸ F.adjacent_centre 0 (by decide)),
        fun e => no (e ▸ F.adjacent_centre 1 (by decide)),nv⟩
  · intro x hx root
    rcases Finset.mem_insert.mp hx with eq | h
    · exact eq
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp root
      exact False.elim ((br.outside _ h).2 (F.adjacent_centre (term k) (by
        fin_cases k <;> decide)))

private theorem model_of_bridges {X Y : Finset (Fin G.n)}
    (first : Bridge G (F.f 2) (F.f 3) (F.f 5) X)
    (second : Bridge G (F.f 2) (F.f 4) (F.f 6) Y) (dis : Disjoint X Y) :
    IsMinor k7minus G.graph := by
  apply F.model_of_cross
  refine ⟨_,_,?_,F.arm_of_bridge (i:=0) (j:=2) first,F.arm_of_bridge (i:=1) (j:=3) second⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_insert.mp hx with rfl | h
  · rcases Finset.mem_insert.mp hy with e | h
    · exact (by decide : (3 : Fin 7) ≠ 4) (F.inj e)
    · exact (second.outside _ h).2 (F.adjacent_centre 3 (by decide))
  · rcases Finset.mem_insert.mp hy with rfl | h'
    · exact (first.outside _ h).2 (F.adjacent_centre 4 (by decide))
    · exact Finset.disjoint_left.mp dis h h'

private theorem two_repairs {i j : Fin 3} (ij : i ≠ j) {X Y : Finset (Fin G.n)}
    (a : Bridge G (F.f 2) (F.f (p i)) (F.f (q i)) X)
    (b : Bridge G (F.f 2) (F.f (p j)) (F.f (q j)) Y) (dis : Disjoint X Y) :
    IsMinor k7minus G.graph := by
  fin_cases i <;> fin_cases j
  · exact (ij rfl).elim
  · exact F.rotate.rotate.model_of_bridges a b dis
  · exact F.rotate.model_of_bridges b a dis.symm
  · exact F.rotate.rotate.model_of_bridges b a dis.symm
  · exact (ij rfl).elim
  · exact F.model_of_bridges a b dis
  · exact F.rotate.model_of_bridges a b dis
  · exact F.model_of_bridges b a dis.symm
  · exact (ij rfl).elim

end Frame

private structure ExteriorComponent (G : Graph) (v : Fin G.n) (avoid : Finset (Fin G.n)) where
  C : Finset (Fin G.n)
  inhabited : C.Nonempty
  outside : ∀ y ∈ C, exterior G v y ∧ y ∉ avoid
  connected : ∀ a ∈ C, ∀ b ∈ C, Within G.graph (· ∈ C) a b
  boundary : 6 ≤ (G.boundary C).card
  located : G.boundary C ⊆ G.neighbours v ∪ avoid

namespace ExteriorComponent
variable {G : Graph} {v : Fin G.n} {A : Finset (Fin G.n)} (E : ExteriorComponent G v A)

private theorem exists_component (order : 9 ≤ G.n) (conn : KConnected 6 G)
    (degree : G.deg v = 6) (small : A.card ≤ 1) : Nonempty (ExteriorComponent G v A) := by
  classical
  let allowed (x : Fin G.n) := exterior G v x ∧ x ∉ A
  have exists' : ∃ s, allowed s := by
    by_contra no
    have sub : Finset.univ ⊆ insert v (G.neighbours v) ∪ A := by
      intro x _
      by_cases ax : x ∈ A
      · exact Finset.mem_union_right _ ax
      apply Finset.mem_union_left
      by_cases xv : x = v
      · simp [xv]
      exact Finset.mem_insert_of_mem ((mem_neighbours _ _ _).mpr (by
        by_contra h; exact no ⟨x,⟨xv,h⟩,ax⟩))
    have count := Finset.card_le_card sub
    have lim := Finset.card_union_le (insert v (G.neighbours v)) A
    have lim' := Finset.card_insert_le v (G.neighbours v)
    rw [Finset.card_univ,Fintype.card_fin] at count
    rw [card_neighbours,degree] at lim'
    omega
  obtain ⟨s,hs⟩ := exists'
  let C := Finset.univ.filter (fun x => Within G.graph allowed s x)
  have mem (x) : x ∈ C ↔ Within G.graph allowed s x := by simp [C]
  have root : s ∈ C := (mem _).mpr (.refl hs)
  have ext (x) (hx : x ∈ C) : allowed x := ((mem _).mp hx).finish
  have sep : G.Separated C {v} := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro x hx hv; exact (ext x hx).1.1 (Finset.mem_singleton.mp hv)
    · intro x hx y hy e
      exact (ext x hx).1.2 (Finset.mem_singleton.mp hy ▸ e.symm)
  refine ⟨⟨C,⟨s,root⟩,ext,?_,conn.2 C {v} ⟨s,root⟩ (Finset.singleton_nonempty _) sep,?_⟩⟩
  · intro a ha b hb
    exact (((mem a).mp ha).inComponent.reverse.trans ((mem b).mp hb).inComponent).mono
      (fun _ h => (mem _).mpr h)
  · intro y hy
    obtain ⟨yc,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp hy
    by_cases bad : y ∈ A
    · exact Finset.mem_union_right _ bad
    apply Finset.mem_union_left
    apply (mem_neighbours _ _ _).mpr
    by_contra no
    have nv : y ≠ v := fun h => (ext x hx).1.2 (h ▸ e.symm)
    exact yc ((mem _).mpr (((mem _).mp hx).step e ⟨⟨nv,no⟩,bad⟩))

private theorem count :
    6 ≤ ((G.boundary E.C) ∩ (G.neighbours v)).card + A.card := by
  have sub : G.boundary E.C ⊆ ((G.boundary E.C) ∩ (G.neighbours v)) ∪ A := by
    intro x hx
    rcases Finset.mem_union.mp (E.located hx) with hn | ha
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hn⟩)
    · exact Finset.mem_union_right _ ha
  exact E.boundary.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))

private theorem bridge {a b : Fin G.n} (ha : a ∈ G.boundary E.C) (hb : b ∈ G.boundary E.C) :
    Bridge G v a b E.C := by
  obtain ⟨_,x,hx,ex⟩ := (mem_vertexBoundary _ _ _).mp ha
  obtain ⟨_,y,hy,ey⟩ := (mem_vertexBoundary _ _ _).mp hb
  refine ⟨fun z hz => (E.outside z hz).1,?_,⟨y,Finset.mem_insert_of_mem hy,ey⟩⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact .refl (Finset.mem_insert_self _ _)
  · exact ((Within.refl (Finset.mem_insert_self _ _)).step ex.symm
      (Finset.mem_insert_of_mem hx)).trans ((E.connected x hx z hz).mono
        (fun _ h => Finset.mem_insert_of_mem h))

end ExteriorComponent
namespace Frame
variable {G : Graph} (F : Frame G)

private theorem pair_neighbours (i : Fin 3) :
    F.f (p i) ∈ G.neighbours (F.f 2) ∧ F.f (q i) ∈ G.neighbours (F.f 2) := by
  constructor <;> apply (mem_neighbours _ _ _).mpr <;> apply F.adjacent_centre <;>
    fin_cases i <;> decide

private theorem nonedges (order : 9 ≤ G.n) (conn : KConnected 6 G)
    (free : ¬ IsMinor k7minus G.graph) (i : Fin 3) : ¬G.graph.Adj (F.f (p i)) (F.f (q i)) := by
  classical
  intro edge
  obtain ⟨E⟩ := ExteriorComponent.exists_component (A:=∅) order conn F.six (by simp)
  have sub : G.boundary E.C ⊆ G.neighbours (F.f 2) := by simpa using E.located
  have eq : G.boundary E.C = G.neighbours (F.f 2) := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [card_neighbours,F.six]
    exact E.boundary
  obtain ⟨j,ij⟩ := (by decide : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j) i
  obtain ⟨ha,hb⟩ := F.pair_neighbours j
  rw [← eq] at ha hb
  exact free (F.two_repairs ij (direct edge) (E.bridge ha hb) (by simp))

private theorem pair_without_common_neighbour (order : 9 ≤ G.n) (conn : KConnected 6 G)
    (free : ¬ IsMinor k7minus G.graph) :
    ∃ i : Fin 3, ∀ x, G.graph.Adj (F.f (p i)) x → G.graph.Adj (F.f (q i)) x →
      ¬exterior G (F.f 2) x := by
  classical
  by_contra no
  push_neg at no
  choose xs ep eq out using no
  have equal (i j : Fin 3) : xs i = xs j := by
    by_contra different
    have ij : i ≠ j := fun h => different (congrArg xs h)
    exact free (F.two_repairs ij (singletonBridge (out i) (ep i) (eq i))
      (singletonBridge (out j) (ep j) (eq j)) (by simpa using Ne.symm different))
  let x := xs 0
  obtain ⟨E⟩ := ExteriorComponent.exists_component (A:={x}) order conn F.six (by simp)
  let N := G.neighbours (F.f 2)
  let D := (G.boundary E.C) ∩ N
  have count : 6 ≤ D.card + 1 := by simpa [D,N] using E.count
  have sizeN : N.card = 6 := (card_neighbours _ _).trans F.six
  have oneMiss {a b : Fin G.n} (ha : a ∈ N) (hb : b ∈ N)
      (na : a ∉ D) (nb : b ∉ D) : a = b := by
    apply Classical.byContradiction
    intro different
    have sub : insert a (insert b D) ⊆ N := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hb
      · exact (Finset.mem_inter.mp h).2
    have bound := Finset.card_le_card sub
    have fresh : a ∉ insert b D := by simp [different,na]
    rw [Finset.card_insert_of_not_mem fresh,Finset.card_insert_of_not_mem nb,sizeN] at bound
    omega
  have full : ∃ j, F.f (p j) ∈ D ∧ F.f (q j) ∈ D := by
    by_cases hits : F.f (p 0) ∈ D ∧ F.f (q 0) ∈ D
    · exact ⟨0,hits⟩
    have lost : ∃ k : Fin 7, (k = p 0 ∨ k = q 0) ∧ F.f k ∈ N ∧ F.f k ∉ D := by
      obtain ⟨h1,h2⟩ := F.pair_neighbours 0
      by_cases hp : F.f (p 0) ∈ D
      · exact ⟨_,.inr rfl,h2,fun h => hits ⟨hp,h⟩⟩
      · exact ⟨_,.inl rfl,h1,hp⟩
    obtain ⟨k,hk,kn,km⟩ := lost
    obtain ⟨h1,h2⟩ := F.pair_neighbours 1
    refine ⟨1,?_,?_⟩
    · apply Classical.byContradiction
      intro h
      have clash := F.inj (oneMiss kn h1 km h)
      rcases hk with rfl | rfl <;> exact (by decide : ¬_ ) clash
    · apply Classical.byContradiction
      intro h
      have clash := F.inj (oneMiss kn h2 km h)
      rcases hk with rfl | rfl <;> exact (by decide : ¬_ ) clash
  obtain ⟨j,pj,qj⟩ := full
  obtain ⟨i,ij⟩ := (by decide : ∀ j : Fin 3, ∃ i : Fin 3, i ≠ j) j
  have dis : Disjoint ({xs i} : Finset (Fin G.n)) E.C := by
    apply Finset.disjoint_left.mpr
    intro y hy hc
    have yx : y = x := (Finset.mem_singleton.mp hy).trans (equal i 0)
    exact (E.outside y hc).2 (Finset.mem_singleton.mpr yx)
  exact free (F.two_repairs ij (singletonBridge (out i) (ep i) (eq i))
    (E.bridge (Finset.mem_inter.mp pj).1 (Finset.mem_inter.mp qj).1) dis)

private theorem good_pair (pair : ¬G.graph.Adj (F.f 0) (F.f 1))
    (common : ∀ x, G.graph.Adj (F.f 0) x → G.graph.Adj (F.f 1) x →
      ¬exterior G (F.f 2) x) : F.Good := by
  refine ⟨pair,?_⟩
  intro x h0 h1
  by_cases eq : x = F.f 2
  · exact .inl eq
  have edge : G.graph.Adj (F.f 2) x := by
    by_contra no
    exact common x h0 h1 ⟨eq,no⟩
  rcases F.neighbours x edge with k | k | h
  · exact (h0.ne k.symm).elim
  · exact (h1.ne k.symm).elim
  · exact .inr h

theorem choose_good (F : Frame G) (order : 9 ≤ G.n) (conn : KConnected 6 G) (free : ¬ IsMinor k7minus G.graph) :
    ∃ R : Frame G, R.Good := by
  obtain ⟨i,h⟩ := F.pair_without_common_neighbour order conn free
  have miss := F.nonedges order conn free i
  fin_cases i
  · exact ⟨F,F.good_pair miss h⟩
  · exact ⟨F.rotate,F.rotate.good_pair miss h⟩
  · exact ⟨F.rotate.rotate,F.rotate.rotate.good_pair miss h⟩

end Frame

/-- Manuscript Lemma 7.1. The only external input is the four-terminal
disjoint paths theorem followed by the face-length-four Euler bound.
All three opposite pairs, the exterior paths, the separator lift and the
edge count concern the original finite host and are checked here. -/
theorem degreeSixBound_of_fourTerminals (rst : FourTerminalBound) : DegreeSixBound := by
  rintro G order conn free tri ⟨v,degree⟩
  obtain ⟨F⟩ := labelled v degree tri
  obtain ⟨R,good⟩ := F.choose_good order conn free
  exact R.bound good rst conn free

end C21.Graph.DegreeSix
