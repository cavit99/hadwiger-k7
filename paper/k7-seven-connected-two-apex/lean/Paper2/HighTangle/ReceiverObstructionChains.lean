module

public import Paper2.HighTangle.ReceiverTurtleForest
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section7
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E I : Type} {P : I → Graph V E} {a b : I → V}

namespace ReceiverWitnessChains

/-- Splitting at marked witnesses retains the complete incidence of each
label with the reconstructed paths, including contacts inside paths. -/
theorem replay_incidence [Fintype I] {X : Set V}
    (C : ReceiverWitnessChains P a b (fun i => X ∩ (P i).vertexSet))
    (ends : ∀ i, a i ∈ X ∧ b i ∈ X) {W F : Type} (H : Graph W F) (f : V → W)
    (inj : InjOn f X) (Q : C.index → Graph W F)
    (path : ∀ j, IsGraphPathWithEnds H (Q j) (f (C.first j)) (f (C.last j)))
    (meeting : ∀ j k, j ≠ k → (Q j).vertexSet ∩ (Q k).vertexSet ⊆
      {f (C.first j), f (C.last j)} ∩ {f (C.first k), f (C.last k)})
    (labels : ∀ j, (Q j).vertexSet ∩ f '' X ⊆ {f (C.first j), f (C.last j)}) :
    ∃ R : I → Graph W F,
      (∀ i, IsGraphPathWithEnds H (R i) (f (a i)) (f (b i))) ∧
      (∀ i, (R i).vertexSet = ⋃ j, ⋃ (_ : C.parent j = i), (Q j).vertexSet) ∧
      (∀ i, (R i).edgeSet = ⋃ j, ⋃ (_ : C.parent j = i), (Q j).edgeSet) ∧
      (∀ i, (R i).vertexSet ∩ f '' X = f '' ((P i).vertexSet ∩ X)) ∧
      (∀ i k, i ≠ k → (R i).vertexSet ∩ (R k).vertexSet = f '' ((P i).vertexSet ∩ (P k).vertexSet)) := by
  classical
  have allLabels (i : I) : (X ∩ (P i).vertexSet) ∪ {a i, b i} ⊆ X :=
    union_subset inter_subset_left (by rintro _ (rfl | rfl); exacts [(ends i).1, (ends i).2])
  have endLabel (j : C.index) : C.first j ∈ X ∧ C.last j ∈ X :=
    ⟨allLabels _ (C.endLabels j).1, allLabels _ (C.endLabels j).2⟩
  have inject : InjOn f (⋃ i, (X ∩ (P i).vertexSet) ∪ {a i, b i}) := inj.mono <| iUnion_subset allLabels
  choose R hp hv he using C.replay H f inject Q path meeting
  have incidence (i : I) : (R i).vertexSet ∩ f '' X = f '' ((P i).vertexSet ∩ X) := by
    ext z
    constructor
    · rintro ⟨hz, hx⟩
      obtain ⟨j, eq, hj⟩ := mem_iUnion₂.1 ((hv i) ▸ hz)
      have fromChain : (C.chain j).vertexSet ⊆ (P i).vertexSet :=
        eq ▸ (C.path j).le.vertexSet_mono
      rcases labels j ⟨hj, hx⟩ with rfl | rfl
      · exact ⟨C.first j, ⟨fromChain (C.path j).left_mem, (endLabel j).1⟩, rfl⟩
      · exact ⟨C.last j, ⟨fromChain (C.path j).right_mem, (endLabel j).2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hX⟩, rfl⟩
      obtain ⟨j, eq, hj⟩ := mem_iUnion₂.1 ((C.vertices i).symm ▸ hx)
      have h := C.inside j ⟨hj, Or.inl ⟨hX, (C.path j).le.vertexSet_mono hj⟩⟩
      refine ⟨(hv i).symm ▸ mem_iUnion₂.2 ⟨j, eq, ?_⟩, ⟨x, hX, rfl⟩⟩
      rcases h with rfl | rfl
      · exact (path j).left_mem
      · exact (path j).right_mem
  refine ⟨R, hp, hv, he, incidence, ?_⟩
  intro i k ne
  ext z
  constructor
  · rintro ⟨hi, hk⟩
    obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 ((hv i) ▸ hi)
    obtain ⟨l, hl, hql⟩ := mem_iUnion₂.1 ((hv k) ▸ hk)
    have jl : j ≠ l := fun e => ne (hj.symm.trans (e ▸ hl))
    have hlabel : z ∈ f '' X := by
      rcases (meeting j l jl ⟨hqj, hql⟩).1 with rfl | rfl
      · exact mem_image_of_mem _ (endLabel j).1
      · exact mem_image_of_mem _ (endLabel j).2
    have hi' : z ∈ f '' ((P i).vertexSet ∩ X) := incidence i ▸ ⟨hi, hlabel⟩
    have hk' : z ∈ f '' ((P k).vertexSet ∩ X) := incidence k ▸ ⟨hk, hlabel⟩
    obtain ⟨x, hx, eq⟩ := hi'
    obtain ⟨y, hy, eq'⟩ := hk'
    exact ⟨x, ⟨hx.1, (inj hx.2 hy.2 (eq.trans eq'.symm)).symm ▸ hy.1⟩, eq⟩
  · rintro ⟨x, ⟨hi, hk⟩, rfl⟩
    obtain ⟨j, hj, hcj⟩ := mem_iUnion₂.1 ((C.vertices i).symm ▸ hi)
    obtain ⟨l, hl, hcl⟩ := mem_iUnion₂.1 ((C.vertices k).symm ▸ hk)
    have jl : j ≠ l := fun e => ne (hj.symm.trans (e ▸ hl))
    have hlabel : x ∈ X := by
      rcases (C.meetings j l jl ⟨hcj, hcl⟩).1 with rfl | rfl
      · exact (endLabel j).1
      · exact (endLabel j).2
    exact ⟨((incidence i).symm ▸ (show f x ∈ f '' ((P i).vertexSet ∩ X) from
      mem_image_of_mem _ ⟨hi, hlabel⟩)).1,
      ((incidence k).symm ▸ (show f x ∈ f '' ((P k).vertexSet ∩ X) from
      mem_image_of_mem _ ⟨hk, hlabel⟩)).1⟩

end ReceiverWitnessChains

/-- Rejoin the retained arm of a turtle to the first body path, using
the prefix to its fork. The first body's far end does not enter the
reconstructed second path. -/
theorem receiver_replay_turtle_fork {G P R : Graph V E} {a b d c : V} {X : Set V}
    (path : IsGraphPathWithEnds G P a b) (arm : IsGraphPathWithEnds G R d c)
    (fork : P.vertexSet ∩ R.vertexSet = {d}) (notFinish : d ≠ b)
    (offPath : Disjoint (P.vertexSet \ {a, b}) X)
    (offArm : Disjoint (R.vertexSet \ {d, c}) X) :
    ∃ T, T ≤ subgraphUnion G P R ∧ IsGraphPathWithEnds G T a c ∧
      Disjoint (T.vertexSet \ {a, c}) X := by
  have fd : d ∈ P.vertexSet := (show d ∈ P.vertexSet ∩ R.vertexSet from fork.symm ▸ mem_singleton d).1
  obtain ⟨A, B, subA, _, pathA, pathB, _, meet, _⟩ := path.exists_split_at fd
  have notInA : b ∉ A.vertexSet := fun h => notFinish
    (mem_singleton_iff.1 (meet ▸ ⟨h, pathB.right_mem⟩)).symm
  have shared : A.vertexSet ∩ R.vertexSet = {d} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨pathA.right_mem, arm.left_mem⟩)
    exact (inter_subset_inter_left _ subA.vertexSet_mono).trans fork.subset
  let T := subgraphUnion G A R
  have pathT := (pathA.mono path.le).subgraphUnion arm shared
  have subT : T ≤ subgraphUnion G P R := by
    apply (subgraphUnion_le_iff (pathA.mono path.le).le arm.le (subgraphUnion_le path.le arm.le)).2
    exact ⟨subA.trans (le_subgraphUnion_left path.le arm.le), le_subgraphUnion_right path.le arm.le⟩
  refine ⟨T, subT, pathT, disjoint_left.2 ?_⟩
  rintro z ⟨hz, hn⟩ hx
  change z ∈ A.vertexSet ∪ R.vertexSet at hz
  have ha : z ≠ a := fun e => hn (Or.inl e)
  have hc : z ≠ c := fun e => hn (Or.inr e)
  have freeA (hz : z ∈ A.vertexSet) : False :=
    disjoint_left.1 offPath ⟨subA.vertexSet_mono hz, fun h => h.elim ha (fun e => notInA (e ▸ hz))⟩ hx
  rcases hz with hz | hz
  · exact freeA hz
  · exact disjoint_left.1 offArm ⟨hz, fun h => h.elim (fun e => freeA (e.symm ▸ pathA.right_mem)) hc⟩ hx

open SimpleGraph in
/-- A component of a forest with maximum degree three has at most two
more leaves than its number of possible branch vertices. -/
theorem receiver_subcubic_component_leaves [Finite V] {G : SimpleGraph V}
    (forest : G.IsAcyclic) {X : Set V} (degreeMax : ∀ x, Paper2.degree G x ≤ 3)
    (branch : ∀ x, 3 ≤ Paper2.degree G x → x ∈ X) (C : G.ConnectedComponent) :
    {x ∈ C.supp | Paper2.degree G x = 1}.ncard ≤ X.ncard + 2 := by
  classical
  let L := {x ∈ C.supp | Paper2.degree G x = 1}
  change L.ncard ≤ X.ncard + 2
  by_cases empty : L = ∅
  · simp [empty]
  obtain ⟨a, ha, hdeg⟩ := nonempty_iff_ne_empty.2 empty
  let T := G.induce C.supp
  let _ : Fintype C.supp := Fintype.ofFinite _
  have degreeEq (x : C.supp) : T.degree x = Paper2.degree G x.val := by
    have eq : G.neighborSet x.val = Subtype.val '' T.neighborSet x := by
      refine subset_antisymm ?_ ?_
      · intro y hy
        have hreach := ConnectedComponent.sound (show G.Adj x.val y from hy).reachable
        exact ⟨⟨y, hreach.symm.trans x.2⟩, hy, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hy
    rw [Paper2.degree, eq, ncard_image_of_injective _ Subtype.val_injective, ncard_neighborSet]
  have ha' : T.degree ⟨a, ha⟩ = 1 := (degreeEq ⟨a, ha⟩).trans hdeg
  have tree : T.IsTree := forest.isTree_connectedComponent C
  have positive (x : C.supp) : 0 < T.degree x := by
    by_cases eq : x = ⟨a, ha⟩
    · rw [eq, ha']
      decide
    · rw [← ncard_neighborSet]
      exact (ncard_pos (Set.toFinite _)).2
        ((tree.connected.preconnected ⟨a, ha⟩ x).nonempty_neighborSet_right (Ne.symm eq))
  let leaves : Finset C.supp := Finset.univ.filter fun x => T.degree x = 1
  let branches : Finset C.supp := Finset.univ.filter fun x => T.degree x = 3
  have split (x : C.supp) : T.degree x + (if T.degree x = 1 then 1 else 0) =
      2 + (if T.degree x = 3 then 1 else 0) := by
    have hmin := positive x
    have hmax : T.degree x ≤ 3 := (degreeEq x).le.trans (degreeMax x.val)
    split <;> split <;> omega
  have count (h : C.supp → Prop) [DecidablePred h] :
      (∑ x : C.supp, if h x then (1 : ℕ) else 0) = (Finset.univ.filter h).card := by
    rw [← Finset.sum_filter]
    simp
  have sum := Finset.sum_congr (rfl : (Finset.univ : Finset C.supp) = Finset.univ) (fun x _ => split x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, count, count, Finset.sum_const,
    nsmul_eq_mul, T.sum_degrees_eq_twice_card_edges] at sum
  have edgeCount := tree.card_edgeFinset
  have leafEq : L = Subtype.val '' (leaves : Set C.supp) := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      exact ⟨⟨x, hx⟩, by simpa [leaves, degreeEq] using hd, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, by simpa [leaves, degreeEq] using hx⟩
  have branchCount : branches.card ≤ X.ncard := by
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ Subtype.val_injective]
    refine ncard_le_ncard ?_ (Set.toFinite X)
    rintro _ ⟨x, hx, rfl⟩
    have hd : T.degree x = 3 := by simpa [branches] using hx
    exact branch _ (hd ▸ (degreeEq x).le)
  rw [leafEq, ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
  simp only [Finset.card_univ] at sum
  change 2 * T.edgeFinset.card + leaves.card = Fintype.card C.supp * 2 + branches.card at sum
  omega

open SimpleGraph in
/-- Adding successive witness paths with at most one earlier contact
gives a forest on the selected edges. -/
theorem receiver_successive_paths_acyclic {G : SimpleGraph V} {n : ℕ} {a b : Fin n → V}
    (P : ∀ i, G.Walk (a i) (b i)) (path : ∀ i, (P i).IsPath)
    (contact : ∀ i x y, x ∈ (P i).support → y ∈ (P i).support →
      (∃ j < i, x ∈ (P j).support) → (∃ j < i, y ∈ (P j).support) → x = y) :
    (fromEdgeSet {e | ∃ i, e ∈ (P i).edges}).IsAcyclic := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Q (i : Fin n) := P i.castSucc
    let L : SimpleGraph V := fromEdgeSet {e | ∃ i, e ∈ (Q i).edges}
    let l := Fin.last n
    have eq : fromEdgeSet {e | ∃ i, e ∈ (P i).edges} = L ⊔ walkEdgeGraph (P l) := by
      rw [walkEdgeGraph, ← fromEdgeSet_union]
      congr 1
      ext e
      constructor
      · rintro ⟨i, he⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr he
        | cast i => exact Or.inl ⟨i, he⟩
      · rintro (⟨i, he⟩ | he)
        · exact ⟨i.castSucc, he⟩
        · exact ⟨l, he⟩
    have old : L.IsAcyclic := ih Q (fun i => path i.castSucc) (by
      rintro i x y hx hy ⟨j, hji, hj⟩ ⟨k, hki, hk⟩
      exact contact i.castSucc x y hx hy ⟨j.castSucc, hji, hj⟩ ⟨k.castSucc, hki, hk⟩)
    have earlier {x y : V} (h : L.Adj x y) : ∃ i < l, x ∈ (P i).support := by
      obtain ⟨i, he⟩ := ((fromEdgeSet_adj _).1 h).1
      exact ⟨i.castSucc, i.isLt, Walk.mem_support_of_mem_edges he (Sym2.mem_mk_left _ _)⟩
    rw [eq]
    exact receiver_acyclic_sup_path_at_most_one_contact (P l) (path l) old
      (by rintro x hx y hy ⟨u, hu⟩ ⟨v, hv⟩; exact contact l x y hx hy (earlier hu) (earlier hv))

open SimpleGraph in
private theorem receiver_path_degree_bound [Finite V] {G : SimpleGraph V} {a b x : V}
    (P : G.Walk a b) (path : P.IsPath) (nontrivial : a ≠ b) :
    (P.toSubgraph.neighborSet x).ncard ≤ 2 ∧
      (x = a ∨ x = b → (P.toSubgraph.neighborSet x).ncard ≤ 1) := by
  have atStart : (P.toSubgraph.neighborSet a).ncard = 1 := by
    rw [path.neighborSet_toSubgraph_startpoint (P.not_nil_of_ne nontrivial), ncard_singleton]
  have atEnd : (P.toSubgraph.neighborSet b).ncard = 1 := by
    rw [path.neighborSet_toSubgraph_endpoint (P.not_nil_of_ne nontrivial), ncard_singleton]
  refine ⟨?_, fun h => h.elim (fun e => e.symm ▸ atStart.le) (fun e => e.symm ▸ atEnd.le)⟩
  by_cases hx : x ∈ P.support
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
    by_cases first : i = 0
    · rw [first, P.getVert_zero, atStart]
      decide
    by_cases last : i = P.length
    · rw [last, P.getVert_length, atEnd]
      decide
    exact (path.ncard_neighborSet_toSubgraph_internal_eq_two first (lt_of_le_of_ne hi last)).le
  · have none : P.toSubgraph.neighborSet x = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro y e
      exact hx (P.mem_verts_toSubgraph.1 (P.toSubgraph.edge_vert e))
    simp [none]

open SimpleGraph in
/-- At a shared vertex, one path ends there and at most one other path
passes through. Elsewhere a single path accounts for the degree. -/
theorem receiver_path_union_subcubic [Finite V] {G : SimpleGraph V} {a b : I → V}
    (P : ∀ i, G.Walk (a i) (b i)) (path : ∀ i, (P i).IsPath) (ends : ∀ i, a i ≠ b i)
    (X : Set V) (localDegree : ∀ x,
      (∀ i, x ∉ (P i).support) ∨
      (∃ i, ∀ j, x ∈ (P j).support → j = i) ∨
      (∃ i j, (x ∈ X ∨ x = a i ∨ x = b i) ∧ (x = a j ∨ x = b j) ∧
        ∀ k, x ∈ (P k).support → k = i ∨ k = j)) :
    let B : SimpleGraph V := fromEdgeSet {e | ∃ i, e ∈ (P i).edges}
    (∀ x, Paper2.degree B x ≤ 3) ∧ (∀ x, 3 ≤ Paper2.degree B x → x ∈ X) := by
  intro B
  have boundAt (x : V) : Paper2.degree B x ≤ 3 ∧ (3 ≤ Paper2.degree B x → x ∈ X) := by
    have owns {y : V} (e : B.Adj x y) : ∃ i, x ∈ (P i).support ∧ y ∈ (P i).toSubgraph.neighborSet x := by
      obtain ⟨i, he⟩ := ((fromEdgeSet_adj _).1 e).1
      exact ⟨i, Walk.mem_support_of_mem_edges he (Sym2.mem_mk_left _ _), Walk.adj_toSubgraph_iff_mem_edges.2 he⟩
    rcases localDegree x with off | ⟨i, owner⟩ | ⟨i, j, hx, atEnd, owners⟩
    · have none : B.neighborSet x = ∅ := eq_empty_iff_forall_notMem.2 fun _ e => by
        obtain ⟨i, hi, _⟩ := owns e
        exact off i hi
      simp [Paper2.degree, none]
    · have sub : B.neighborSet x ⊆ (P i).toSubgraph.neighborSet x := by
        intro y e
        obtain ⟨j, hj, hy⟩ := owns e
        exact owner j hj ▸ hy
      have h := (ncard_le_ncard sub).trans (receiver_path_degree_bound (P i) (path i) (ends i)).1
      change Paper2.degree B x ≤ 2 at h
      exact ⟨by omega, fun h' => (by omega : False).elim⟩
    · have sub : B.neighborSet x ⊆ (P i).toSubgraph.neighborSet x ∪ (P j).toSubgraph.neighborSet x := by
        intro y e
        obtain ⟨k, hk, hy⟩ := owns e
        exact (owners k hk).elim (fun e' => Or.inl (e' ▸ hy)) (fun e' => Or.inr (e' ▸ hy))
      have sum := (ncard_le_ncard sub).trans (ncard_union_le _ _)
      have hi := receiver_path_degree_bound (P i) (path i) (ends i) (x := x)
      have hj := (receiver_path_degree_bound (P j) (path j) (ends j)).2 atEnd
      change Paper2.degree B x ≤ _ at sum
      refine ⟨by have := hi.1; omega, ?_⟩
      intro h
      exact hx.resolve_right (fun e => by have := hi.2 e; omega)
  exact ⟨fun x => (boundAt x).1, fun x => (boundAt x).2⟩

open Classical in
/-- Retain a full turtle neck when one of the split pieces spans its
two primary feet. Otherwise the split pieces can only meet at their
common intermediate foot. -/
theorem receiver_prune_turtle_neck {S : Society V E} {u v : V} {L : Graph V E} {Z : Set V}
    (uv : u ≠ v) (neck : IsTurtleNeck S u v L Z) :
    ∃ (K : Graph V E) (Z' : Set V), K ≤ L ∧ Z' ⊆ Z ∧ IsTurtleNeck S u v K Z' ∧
      (IsBump S K u v ∨ ∃ (x y : V) (P Q : Graph V E),
        x ∈ closedSocietyInterval S.Ω u v ∧ y ∈ closedSocietyInterval S.Ω u v ∧
        IsBump S P u x ∧ IsBump S Q v y ∧
        x ≠ v ∧ y ≠ u ∧ P.vertexSet ∩ Q.vertexSet ⊆ {x} ∧
        K = subgraphUnion S.G P Q ∧
        Z' = (if x = y then {x}
          else if S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v then closedSocietyInterval S.Ω x y
          else closedSocietyInterval S.Ω y x)) := by
  classical
  rcases neck with ⟨hp, rfl⟩ | ⟨x, y, P, Q, hx, hy, hp, hq, meet, rfl, hZ⟩
  · exact ⟨L, ∅, le_rfl, Subset.rfl, Or.inl ⟨hp, rfl⟩, Or.inl hp⟩
  by_cases hxv : x = v
  · have bump : IsBump S P u v := hxv ▸ hp
    exact ⟨P, ∅, le_subgraphUnion_left hp.1.1.le hq.1.1.le, empty_subset _,
      Or.inl ⟨bump, rfl⟩, Or.inl bump⟩
  by_cases hyu : y = u
  · have bump : IsBump S Q u v := by
      have h : IsBump S Q v u := hyu ▸ hq
      exact ⟨⟨h.1.1.symm, h.1.2.1.symm, h.1.2.2.2, h.1.2.2.1⟩,
        fun z hz => (h.2 hz).symm⟩
    exact ⟨Q, ∅, le_subgraphUnion_right hp.1.1.le hq.1.1.le, empty_subset _,
      Or.inl ⟨bump, rfl⟩, Or.inl bump⟩
  have contact : P.vertexSet ∩ Q.vertexSet ⊆ {x} := by
    intro z hz
    obtain ⟨h, h'⟩ := meet hz
    rcases h with rfl | rfl
    · exact (h'.elim uv (Ne.symm hyu)).elim
    · rfl
  exact ⟨_, Z, le_rfl, Subset.rfl, Or.inr ⟨x, y, P, Q, hx, hy, hp, hq, meet, rfl, hZ⟩,
    Or.inr ⟨x, y, P, Q, hx, hy, hp, hq, hxv, hyu, contact, rfl, hZ⟩⟩

/-- The body graph that will be subdivided uses two paths. In the
intersecting case the second starts at their single retained fork. -/
structure ReceiverRetainedTurtleBody (S : Society V E) (u v : Fin 3 → V)
    (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V) (b : Fin 2 → V) where
  a : Fin 2 → V
  d : V
  Q : Graph V E
  R : Graph V E
  start : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z
  pathQ : IsGraphPathWithEnds S.G Q (a 0) (b 0)
  pathR : IsGraphPathWithEnds S.G R d (b 1)
  neQ : a 0 ≠ b 0
  neR : d ≠ b 1
  meeting : Disjoint Q.vertexSet R.vertexSet ∧ d = a 1 ∨
    Q.vertexSet ∩ R.vertexSet = {d} ∧ d ≠ b 0 ∧ a 1 = a 0
  offQ : Disjoint (Q.vertexSet \ {a 0, b 0}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar)
  offR : Disjoint (R.vertexSet \ {d, b 1}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar)

namespace ReceiverRetainedTurtleBody

/-- Restore paths to both turtle ends without using an unretained
piece of the original intersecting body. -/
theorem bodyPaths {S : Society V E} {u v : Fin 3 → V} {P : Fin 2 → Graph V E}
    {L : Graph V E} {Z : Set V} {b : Fin 2 → V}
    (B : ReceiverRetainedTurtleBody S u v P L Z b) :
    ∃ U : Fin 2 → Graph V E, (∀ i, U i ≤ subgraphUnion S.G B.Q B.R) ∧
      ∀ i, B.a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (U i) (B.a i) (b i) ∧
        Disjoint ((U i).vertexSet \ {B.a i, b i}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar) := by
  classical
  have chooseArm : ∃ T, T ≤ subgraphUnion S.G B.Q B.R ∧ IsGraphPathWithEnds S.G T (B.a 1) (b 1) ∧
      Disjoint (T.vertexSet \ {B.a 1, b 1}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar) := by
    rcases B.meeting with ⟨_, eq⟩ | ⟨meet, notFinish, eq⟩
    · exact ⟨B.R, le_subgraphUnion_right B.pathQ.le B.pathR.le, eq ▸ B.pathR, eq ▸ B.offR⟩
    · rw [eq]
      exact receiver_replay_turtle_fork B.pathQ B.pathR meet notFinish B.offQ B.offR
  obtain ⟨T, subT, pathT, offT⟩ := chooseArm
  refine ⟨fun i => if i = 0 then B.Q else T, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using le_subgraphUnion_left B.pathQ.le B.pathR.le
    · simpa using subT
  · intro i
    fin_cases i
    · simpa using And.intro (B.start 0) (And.intro B.pathQ B.offQ)
    · simpa using And.intro (B.start 1) (And.intro pathT offT)

/-- These are all possible intersections of the pruned body with its
legs and neck. The fork is never an additional boundary toe. -/
theorem contacts {S : Society V E} {u v : Fin 3 → V} {P : Fin 2 → Graph V E}
    {L : Graph V E} {Z : Set V} {b : Fin 2 → V} (B : ReceiverRetainedTurtleBody S u v P L Z b)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (leg : ∀ i : Fin 2, IsBump S (P i) (u (Fin.castSucc i)) (v (Fin.castSucc i)))
    (neck : IsTurtleNeck S (u 2) (v 2) L Z)
    (legNeck : ∀ i, Disjoint (P i).vertexSet L.vertexSet)
    (finish : ∀ i, b i ∈ ((P 0).vertexSet ∪ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (different₀ : ¬ ({b 0, b 1} : Set V) ⊆ (P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (different₁ : ¬ ({b 0, b 1} : Set V) ⊆ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 2)) :
    (∀ i, B.Q.vertexSet ∩ (P i).vertexSet ⊆ {b 0}) ∧
    (∀ i, B.R.vertexSet ∩ (P i).vertexSet ⊆ {b 1}) ∧
    Disjoint B.Q.vertexSet L.vertexSet ∧ Disjoint B.R.vertexSet L.vertexSet ∧
    (B.d ∈ S.Ω.bar → B.d ∈ range B.a) ∧
    (∀ i, b 0 ∈ (P i).vertexSet → b 1 ∉ (P i).vertexSet) := by
  obtain ⟨startLeg, startNeck, finishNeck, separate⟩ := receiver_turtle_body_contacts S u v P L Z B.a b
    order leg neck legNeck B.start finish different₀ different₁
  let X := (P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar
  have legX (i : Fin 2) : (P i).vertexSet ⊆ X := by
    fin_cases i
    · exact fun _ h => Or.inl (Or.inl (Or.inl h))
    · exact fun _ h => Or.inl (Or.inl (Or.inr h))
  have onlyQ (x : V) (hq : x ∈ B.Q.vertexSet) (hx : x ∈ X) : x = B.a 0 ∨ x = b 0 := by
    by_contra hn
    exact disjoint_left.1 B.offQ ⟨hq, hn⟩ hx
  have onlyR (x : V) (hr : x ∈ B.R.vertexSet) (hx : x ∈ X) : x = B.d ∨ x = b 1 := by
    by_contra hn
    exact disjoint_left.1 B.offR ⟨hr, hn⟩ hx
  have fork (hd : B.d ∈ X) : B.d ∈ range B.a := by
    rcases B.meeting with ⟨_, eq⟩ | ⟨shared, ne, _⟩
    · exact ⟨1, eq.symm⟩
    · have both : B.d ∈ B.Q.vertexSet ∩ B.R.vertexSet := shared.symm ▸ mem_singleton _
      exact ⟨0, ((onlyQ _ both.1 hd).resolve_right ne).symm⟩
  have offD (i : Fin 2) (hd : B.d ∈ (P i).vertexSet) : False := by
    obtain ⟨j, eq⟩ := fork (legX i hd)
    exact startLeg j i (eq.symm ▸ hd)
  refine ⟨?_, ?_, ?_, ?_, fun hd => fork (Or.inr hd), separate⟩
  · rintro i x ⟨hq, hp⟩
    exact (onlyQ x hq (legX i hp)).resolve_left (fun e => startLeg 0 i (e ▸ hp))
  · rintro i x ⟨hr, hp⟩
    exact (onlyR x hr (legX i hp)).resolve_left (fun e => offD i (e ▸ hp))
  · refine disjoint_left.2 fun x hq hl => ?_
    exact (onlyQ x hq (Or.inl (Or.inr hl))).elim
      (fun e => startNeck 0 (e ▸ hl)) (fun e => finishNeck 0 (e ▸ hl))
  · refine disjoint_left.2 fun x hr hl => ?_
    have hLX : x ∈ X := Or.inl (Or.inr hl)
    rcases onlyR x hr hLX with e | e
    · obtain ⟨j, eq⟩ := fork (e ▸ hLX)
      exact startNeck j ((e.trans eq.symm) ▸ hl)
    · exact finishNeck 1 (e ▸ hl)

end ReceiverRetainedTurtleBody

/-- The ordered core of the turtle consists of the two body paths
followed by its legs. Each meeting is a registered body attachment. -/
theorem receiver_turtle_core_path_properties {a d : V} {b : Fin 2 → V}
    (P : Fin 2 → Graph V E) (Q R : Graph V E)
    (legs : Disjoint (P 0).vertexSet (P 1).vertexSet)
    (first : ∀ i, Q.vertexSet ∩ (P i).vertexSet ⊆ {b 0})
    (second : ∀ i, R.vertexSet ∩ (P i).vertexSet ⊆ {b 1})
    (separate : ∀ i, b 0 ∈ (P i).vertexSet → b 1 ∉ (P i).vertexSet)
    (fork : Disjoint Q.vertexSet R.vertexSet ∨ Q.vertexSet ∩ R.vertexSet = {d} ∧ d ≠ b 0) :
    let F : Fin 4 → Graph V E := Fin.cases Q (Fin.cases R P)
    (∀ i, ∃ x, ∀ j < i, (F i).vertexSet ∩ (F j).vertexSet ⊆ {x}) ∧
    (∀ i j, i ≠ j → (F i).vertexSet ∩ (F j).vertexSet ⊆ {b 0, b 1, d}) ∧
    (∀ i j k, i ≠ j → ∀ x ∈ (F i).vertexSet ∩ (F j).vertexSet, x ∈ (F k).vertexSet → k = i ∨ k = j) ∧
    (∀ i j, i ≠ j → ∀ x ∈ (F i).vertexSet ∩ (F j).vertexSet,
      (i = 0 ∧ x = b 0) ∨ (j = 0 ∧ x = b 0) ∨
      (i = 1 ∧ (x = d ∨ x = b 1)) ∨ (j = 1 ∧ (x = d ∨ x = b 1))) := by
  classical
  intro F
  have fd : Q.vertexSet ∩ R.vertexSet ⊆ ({d} : Set V) := by
    rcases fork with h | ⟨h, _⟩
    · exact fun _ h' => (disjoint_left.1 h h'.1 h'.2).elim
    · exact h.subset
  have noBoth (i : Fin 2) : ∀ x ∈ Q.vertexSet, x ∈ R.vertexSet → x ∉ (P i).vertexSet := by
    intro x hq hr hp
    have e : x = b 0 := first i ⟨hq, hp⟩
    rcases fork with apart | ⟨_, ne⟩
    · exact disjoint_left.1 apart hq hr
    · exact ne ((fd ⟨hq, hr⟩).symm.trans e)
  have hit (i : Fin 2) : ∃ x, ∀ w ∈ (P i).vertexSet, w ∈ Q.vertexSet ∨ w ∈ R.vertexSet → w = x := by
    by_cases h : b 0 ∈ (P i).vertexSet
    · refine ⟨b 0, fun w hw h' => h'.elim (fun hq => first i ⟨hq, hw⟩) (fun hr => ?_)⟩
      exact (separate i h ((show w = b 1 from second i ⟨hr, hw⟩) ▸ hw)).elim
    · refine ⟨b 1, fun w hw h' => h'.elim (fun hq => ?_) (fun hr => second i ⟨hr, hw⟩)⟩
      exact (h ((show w = b 0 from first i ⟨hq, hw⟩) ▸ hw)).elim
  have avoiding (x : V) (p : x ∈ (P 0).vertexSet) (q : x ∈ (P 1).vertexSet) : False :=
    disjoint_left.1 legs p q
  have legAttach (l : Fin 2) : ∃ x, ∀ j < l.succ.succ, (F l.succ.succ).vertexSet ∩ (F j).vertexSet ⊆ {x} := by
    obtain ⟨x, hx⟩ := hit l
    refine ⟨x, ?_⟩
    rintro j lt w ⟨hl, hj⟩
    induction j using Fin.cases with
    | zero => exact hx w hl (Or.inl hj)
    | succ j =>
      induction j using Fin.cases with
      | zero => exact hx w hl (Or.inr hj)
      | succ j =>
        have lt' : j < l := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ lt)
        have hsep : Disjoint (P l).vertexSet (P j).vertexSet := by
          have hj := j.isLt
          have hl := l.isLt
          change j.val < l.val at lt'
          have j₀ : j = 0 := Fin.ext (by omega)
          have l₁ : l = 1 := Fin.ext (by omega)
          simpa only [j₀, l₁] using legs.symm
        exact (disjoint_left.1 hsep hl hj).elim
  have pair (i j : Fin 4) (ne : i ≠ j) (x : V) (hx : x ∈ (F i).vertexSet ∩ (F j).vertexSet) :
      (i = 0 ∧ x = b 0) ∨ (j = 0 ∧ x = b 0) ∨
      (i = 1 ∧ (x = d ∨ x = b 1)) ∨ (j = 1 ∧ (x = d ∨ x = b 1)) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (fd hx)⟩))
    · exact Or.inl ⟨rfl, first 0 hx⟩
    · exact Or.inl ⟨rfl, first 1 hx⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (fd ⟨hx.2, hx.1⟩)⟩))
    · exact (ne rfl).elim
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (second 0 hx)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (second 1 hx)⟩))
    · exact Or.inr (Or.inl ⟨rfl, first 0 ⟨hx.2, hx.1⟩⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (second 0 ⟨hx.2, hx.1⟩)⟩))
    · exact (ne rfl).elim
    · exact (avoiding x hx.1 hx.2).elim
    · exact Or.inr (Or.inl ⟨rfl, first 1 ⟨hx.2, hx.1⟩⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (second 1 ⟨hx.2, hx.1⟩)⟩))
    · exact (avoiding x hx.2 hx.1).elim
    · exact (ne rfl).elim
  refine ⟨?_, ?_, ?_, pair⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨a, fun j lt => (not_lt_of_ge (Fin.zero_le j) lt).elim⟩
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        refine ⟨d, ?_⟩
        rintro j lt w ⟨hr, hq⟩
        have eq : j = 0 := Fin.ext (show j.val = 0 by exact Nat.lt_one_iff.1 lt)
        subst j
        exact fd ⟨hq, hr⟩
      | succ i => exact legAttach i
  · intro i j ne x hx
    rcases pair i j ne x hx with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ | ⟨_, e | e⟩
    · exact Or.inl e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  · intro i j k ne x hx hk
    by_contra hn
    obtain ⟨ni, nj⟩ : k ≠ i ∧ k ≠ j := not_or.1 hn
    have hi := hx.1
    have hj := hx.2
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try exact ne rfl
    all_goals try exact ni rfl
    all_goals try exact nj rfl
    all_goals first
      | exact noBoth 0 x hi hj hk
      | exact noBoth 0 x hi hk hj
      | exact noBoth 0 x hj hi hk
      | exact noBoth 0 x hj hk hi
      | exact noBoth 0 x hk hi hj
      | exact noBoth 0 x hk hj hi
      | exact noBoth 1 x hi hj hk
      | exact noBoth 1 x hi hk hj
      | exact noBoth 1 x hj hi hk
      | exact noBoth 1 x hj hk hi
      | exact noBoth 1 x hk hi hj
      | exact noBoth 1 x hk hj hi
      | exact avoiding x hi hj
      | exact avoiding x hi hk
      | exact avoiding x hj hi
      | exact avoiding x hj hk
      | exact avoiding x hk hi
      | exact avoiding x hk hj

/-- Select the two nontrivial paths of the turtle body and retain their
leg and neck avoidance for reconstruction after replacing chains. -/
theorem receiver_retain_turtle_body (S : Society V E) (u v : Fin 3 → V)
    (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V) (a b : Fin 2 → V) (Q : Fin 2 → Graph V E)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (leg : ∀ i : Fin 2, IsBump S (P i) (u (Fin.castSucc i)) (v (Fin.castSucc i)))
    (neck : IsTurtleNeck S (u 2) (v 2) L Z)
    (legNeck : ∀ i, Disjoint (P i).vertexSet L.vertexSet)
    (distinct : b 0 ≠ b 1)
    (finish : ∀ i, b i ∈ ((P 0).vertexSet ∪ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (different₀ : ¬ ({b 0, b 1} : Set V) ⊆ (P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (different₁ : ¬ ({b 0, b 1} : Set V) ⊆ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 2))
    (body : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
      Disjoint ((Q i).vertexSet \ {a i, b i}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar)) :
    ∃ B : ReceiverRetainedTurtleBody S u v P L Z b, B.Q = Q 0 ∧ B.R ≤ Q 1 := by
  obtain ⟨starts, _, _, _⟩ := receiver_turtle_body_contacts S u v P L Z a b order leg neck legNeck
    (fun i => (body i).1) finish different₀ different₁
  let F := (P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar
  have startsNeFinish (i j : Fin 2) : a i ≠ b j := by
    intro eq
    rcases (finish j).1 with (h | h) | h
    · exact starts i 0 (eq.symm ▸ h)
    · exact starts i 1 (eq.symm ▸ h)
    · have hi := h.resolve_left (fun he => (finish j).2 (he.elim Or.inr Or.inl))
      exact disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) ((body i).1.1) (eq.symm ▸ hi)
  have terminalIn (i : Fin 2) : b i ∈ F := by
    rcases (finish i).1 with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr (S.Ω.interval_subset_bar _ _
        (h.resolve_left (fun he => (finish i).2 (he.elim Or.inr Or.inl))))
  have secondOutsideFirst : b 1 ∉ (Q 0).vertexSet := by
    intro h
    exact disjoint_left.1 (body 0).2.2 ⟨h, fun e => e.elim (startsNeFinish 0 1).symm distinct.symm⟩ (terminalIn 1)
  have leg₀ : IsBump S (P 0) (u 0) (v 0) := leg 0
  have leg₁ : IsBump S (P 1) (u 1) (v 1) := leg 1
  rcases receiver_turtle_body_disjoint_or_retained_fork S u v P L Z a b Q order leg₀ leg₁ finish distinct body with
      apart | ⟨d, R, _, sub, hR, shared, _, _, _, notFinish, offR⟩
  · exact ⟨⟨a, a 1, Q 0, Q 1, fun i => (body i).1, (body 0).2.1, (body 1).2.1,
      startsNeFinish 0 0, startsNeFinish 1 1, Or.inl ⟨apart, rfl⟩, (body 0).2.2, (body 1).2.2⟩, rfl, le_rfl⟩
  · have hne : d ≠ b 1 := fun e => secondOutsideFirst
      (e ▸ (show d ∈ (Q 0).vertexSet ∩ R.vertexSet from shared.symm ▸ mem_singleton d).1)
    exact ⟨⟨fun _ => a 0, d, Q 0, R, fun _ => (body 0).1, (body 0).2.1, hR,
      startsNeFinish 0 0, hne, Or.inr ⟨shared, notFinish, rfl⟩, (body 0).2.2, offR⟩, rfl, sub⟩

/-- A correspondence of registered vertices with the transported
society boundary. Both orientations use the same vertex labels. -/
structure ReceiverObstructionOrder {W : Type} (Ω : CyclicPerm V) (Ψ : CyclicPerm W)
    (labels : Set V) (f : V → W) where
  injective : InjOn f labels
  bar : Ψ.bar = f '' (Ω.bar ∩ labels)
  clockwise : ∀ l : List V, (∀ x ∈ l, x ∈ labels) →
    (Ψ.IsClockwiseSeq (l.map f) ↔ Ω.IsClockwiseSeq l)
  counterclockwise : ∀ l : List V, (∀ x ∈ l, x ∈ labels) →
    (Ψ.reverse.IsClockwiseSeq (l.map f) ↔ Ω.reverse.IsClockwiseSeq l)

namespace ReceiverObstructionOrder

variable {W F : Type} {S : Society V E} {U : Society W F} {X : Set V} {f : V → W}

theorem mem_bar {Ω : CyclicPerm V} {Ψ : CyclicPerm W}
    (order : ReceiverObstructionOrder Ω Ψ X f) {x : V} (hx : x ∈ X) :
    f x ∈ Ψ.bar ↔ x ∈ Ω.bar := by
  rw [order.bar]
  constructor
  · rintro ⟨y, hy, he⟩
    exact order.injective hy.2 hx he ▸ hy.1
  · exact fun h => mem_image_of_mem _ ⟨h, hx⟩

/-- A replayed bump remains a bump by exact incidence of the
registered labels on its path and on the new boundary. -/
theorem bump (order : ReceiverObstructionOrder S.Ω U.Ω X f) {x y : V} {A : Graph V E} {B : Graph W F}
    (hx : x ∈ X) (hy : y ∈ X) (old : IsBump S A x y)
    (path : IsGraphPathWithEnds U.G B (f x) (f y))
    (incidence : B.vertexSet ∩ f '' X = f '' (A.vertexSet ∩ X)) :
    IsBump U B (f x) (f y) := by
  refine ⟨⟨path, (order.injective.ne_iff hx hy).2 old.1.2.1,
    (order.mem_bar hx).2 old.1.2.2.1, (order.mem_bar hy).2 old.1.2.2.2⟩, ?_⟩
  rintro z ⟨hB, hz⟩
  obtain ⟨v, hv, rfl⟩ : z ∈ f '' (S.Ω.bar ∩ X) := order.bar ▸ hz
  have oldB : f v ∈ f '' (A.vertexSet ∩ X) := incidence ▸ ⟨hB, mem_image_of_mem _ hv.2⟩
  obtain ⟨w, hw, eq⟩ := oldB
  have he : w = v := order.injective hw.2 hv.2 eq
  exact (old.2 ⟨he ▸ hw.1, hv.1⟩).imp (congrArg f) (congrArg f)

/-- The transported boundary agrees on closed intervals between
registered labels in either matching orientation. -/
theorem closedInterval {Ω : CyclicPerm V} {Ψ : CyclicPerm W}
    (order : ReceiverObstructionOrder Ω Ψ X f) {Ω' : CyclicPerm V} {Ψ' : CyclicPerm W}
    (bar : Ω'.bar = Ω.bar) (bar' : Ψ'.bar = Ψ.bar)
    (clock : ∀ l : List V, (∀ x ∈ l, x ∈ X) → (Ψ'.IsClockwiseSeq (l.map f) ↔ Ω'.IsClockwiseSeq l))
    {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    f x ∈ closedSocietyInterval Ψ' (f y) (f z) ↔ x ∈ closedSocietyInterval Ω' y z := by
  change ((f x = f y ∨ f x = f z) ∨ _) ↔ ((x = y ∨ x = z) ∨ _)
  have left := order.injective.eq_iff hx hy
  have right := order.injective.eq_iff hx hz
  refine or_congr (or_congr left right) ?_
  change (f x ∈ Ψ'.bar ∧ ¬ (f x = f y ∨ f x = f z)) ∧ _ ↔
    (x ∈ Ω'.bar ∧ ¬ (x = y ∨ x = z)) ∧ _
  refine and_congr (and_congr ?_ (not_congr (or_congr left right))) ?_
  · simpa only [bar, bar'] using order.mem_bar hx
  · exact clock [y, x, z] (by simpa using ⟨hy, hx, hz⟩)

/-- Transport an open interval when all three labels are registered. -/
theorem interval {Ω : CyclicPerm V} {Ψ : CyclicPerm W}
    (order : ReceiverObstructionOrder Ω Ψ X f) {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    f x ∈ Ψ.interval (f y) (f z) ↔ x ∈ Ω.interval y z := by
  change (f x ∈ Ψ.bar ∧ ¬ (f x = f y ∨ f x = f z)) ∧ _ ↔
    (x ∈ Ω.bar ∧ ¬ (x = y ∨ x = z)) ∧ _
  exact and_congr (and_congr (order.mem_bar hx)
    (not_congr (or_congr (order.injective.eq_iff hx hy) (order.injective.eq_iff hx hz))))
    (order.clockwise [y, x, z] (by simpa using ⟨hy, hx, hz⟩))

theorem pathIncidence {Ω : CyclicPerm V} {Ψ : CyclicPerm W}
    (order : ReceiverObstructionOrder Ω Ψ X f) {A : Set V} {B : Set W}
    (incidence : B ∩ f '' X = f '' (A ∩ X)) {x : V} (hx : x ∈ X) :
    f x ∈ B ↔ x ∈ A := by
  constructor
  · intro h
    have share : f x ∈ f '' (A ∩ X) := incidence ▸ ⟨h, mem_image_of_mem _ hx⟩
    obtain ⟨y, hy, eq⟩ := share
    exact order.injective hy.2 hx eq ▸ hy.1
  · intro h
    have share : f x ∈ B ∩ f '' X := incidence.symm ▸ mem_image_of_mem _ ⟨h, hx⟩
    exact share.1

theorem awayFromBoundary {Ω : CyclicPerm V} {Ψ : CyclicPerm W}
    (order : ReceiverObstructionOrder Ω Ψ X f) {A : Set V} {B : Set W}
    (incidence : B ∩ f '' X = f '' (A ∩ X)) {a b : V}
    (old : Disjoint (A \ {a, b}) Ω.bar) : Disjoint (B \ {f a, f b}) Ψ.bar := by
  refine disjoint_left.2 ?_
  rintro w ⟨hw, hne⟩ hbar
  obtain ⟨v, hv, rfl⟩ : w ∈ f '' (Ω.bar ∩ X) := order.bar ▸ hbar
  exact disjoint_left.1 old ⟨(order.pathIncidence incidence hv.2).1 hw,
    fun h => hne (h.imp (congrArg f) (congrArg f))⟩ hv.1

theorem awayFromPath {A B : Set V} {A' B' : Set W} {x y : V}
    (meeting : A' ∩ B' = f '' (A ∩ B)) (old : Disjoint (A \ {x, y}) B) :
    Disjoint (A' \ {f x, f y}) B' := by
  refine disjoint_left.2 ?_
  rintro z ⟨hz, hne⟩ hb
  obtain ⟨v, hv, rfl⟩ : z ∈ f '' (A ∩ B) := meeting ▸ ⟨hz, hb⟩
  exact disjoint_left.1 old ⟨hv.1, fun h => hne (h.imp (congrArg f) (congrArg f))⟩ hv.2

open Classical in
/-- The transported split neck excludes precisely the old forbidden
labels. The two bumps may still share their intermediate foot. -/
theorem splitNeck (order : ReceiverObstructionOrder S.Ω U.Ω X f)
    {u v x y : V} (hu : u ∈ X) (hv : v ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (posX : x ∈ closedSocietyInterval S.Ω u v) (posY : y ∈ closedSocietyInterval S.Ω u v)
    {P Q : Graph W F} (hp : IsBump U P (f u) (f x)) (hq : IsBump U Q (f v) (f y))
    (meet : P.vertexSet ∩ Q.vertexSet ⊆ ({f u, f x} : Set W) ∩ {f v, f y})
    {Z : Set V} (oldZ : Z = (if x = y then {x}
      else if S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v then closedSocietyInterval S.Ω x y
      else closedSocietyInterval S.Ω y x)) :
    ∃ Z' : Set W, IsTurtleNeck U (f u) (f v) (subgraphUnion U.G P Q) Z' ∧
      ∀ z ∈ X, f z ∈ Z' ↔ z ∈ Z := by
  classical
  let Z' := if f x = f y then {f x}
    else if U.Ω.IsClockwise3 (f u) (f x) (f y) ∨ f x = f u ∨ f y = f v then
      closedSocietyInterval U.Ω (f x) (f y) else closedSocietyInterval U.Ω (f y) (f x)
  have closed {a b c : V} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
      f a ∈ closedSocietyInterval U.Ω (f b) (f c) ↔ a ∈ closedSocietyInterval S.Ω b c :=
    order.closedInterval rfl rfl order.clockwise ha hb hc
  refine ⟨Z', Or.inr ⟨f x, f y, P, Q, (closed hx hu hv).2 posX, (closed hy hu hv).2 posY,
    hp, hq, meet, rfl, rfl⟩, ?_⟩
  intro z hz
  rw [oldZ]
  by_cases hxy : x = y
  · have he : f x = f y := congrArg f hxy
    simpa only [Z', ite_eq_left he, ite_eq_left hxy, mem_singleton_iff] using order.injective.eq_iff hz hx
  · have hxy' := (order.injective.ne_iff hx hy).2 hxy
    have direction : (U.Ω.IsClockwise3 (f u) (f x) (f y) ∨ f x = f u ∨ f y = f v) ↔
        (S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v) :=
      or_congr (order.clockwise [u, x, y] (by simpa using ⟨hu, hx, hy⟩))
        (or_congr (order.injective.eq_iff hx hu) (order.injective.eq_iff hy hv))
    by_cases cw : S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v
    · simpa only [Z', ite_eq_right hxy, ite_eq_right hxy', ite_eq_left cw, ite_eq_left (direction.2 cw)] using closed hz hx hy
    · simpa only [Z', ite_eq_right hxy, ite_eq_right hxy', ite_eq_right cw,
        ite_eq_right (fun h => cw (direction.1 h))] using closed hz hy hx

end ReceiverObstructionOrder

/-- The one or two bumps of a pruned neck, with their exact support
and forbidden boundary condition under labelled replay. -/
structure ReceiverTurtleNeckPaths (S : Society V E) (u v : V) (L : Graph V E) (Z : Set V) where
  n : ℕ
  small : n ≤ 2
  a : Fin n → V
  b : Fin n → V
  P : Fin n → Graph V E
  bump : ∀ i, IsBump S (P i) (a i) (b i)
  footU : u ∈ range a ∪ range b
  footV : v ∈ range a ∪ range b
  cover : L.vertexSet = ⋃ i, (P i).vertexSet
  meet : ∀ i j, i ≠ j → (P i).vertexSet ∩ (P j).vertexSet ⊆ {b i} ∩ {b j}
  replay : ∀ {W F : Type} (U : Society W F) (X : Set V) (f : V → W),
    ReceiverObstructionOrder S.Ω U.Ω X f → (range a ∪ range b) ⊆ X →
    ∀ R : Fin n → Graph W F, (∀ i, IsBump U (R i) (f (a i)) (f (b i))) →
    (∀ i j, i ≠ j → (R i).vertexSet ∩ (R j).vertexSet = f '' ((P i).vertexSet ∩ (P j).vertexSet)) →
    ∃ (K : Graph W F) (Z' : Set W), IsTurtleNeck U (f u) (f v) K Z' ∧
      (∀ x ∈ X, f x ∈ Z' → x ∈ Z) ∧ K.vertexSet = ⋃ i, (R i).vertexSet

private theorem receiver_union_fin_two {W : Type} (A : Fin 2 → Set W) :
    (⋃ i, A i) = A 0 ∪ A 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact mem_iUnion.2 ⟨0, h⟩
    · exact mem_iUnion.2 ⟨1, h⟩

/-- Choose an acyclic neck from a registered turtle neck, keeping all
of its primary feet and allowing more starts if a redundant bump is dropped. -/
theorem receiver_turtle_neck_paths {S : Society V E} {u v : V} {L : Graph V E} {Z : Set V}
    (uv : u ≠ v) (neck : IsTurtleNeck S u v L Z) :
    ∃ (K : Graph V E) (Z' : Set V), K ≤ L ∧ Z' ⊆ Z ∧ IsTurtleNeck S u v K Z' ∧
      Nonempty (ReceiverTurtleNeckPaths S u v K Z') := by
  classical
  obtain ⟨K, Z', sub, subZ, original, shape⟩ := receiver_prune_turtle_neck uv neck
  refine ⟨K, Z', sub, subZ, original, ?_⟩
  rcases shape with h | ⟨x, y, P, Q, hx, hy, hp, hq, xv, _, cross, eq, ZEq⟩
  · refine ⟨{
      n := 1, small := by decide, a := fun _ => u, b := fun _ => v, P := fun _ => K,
      bump := fun _ => h, footU := Or.inl (mem_range_self 0), footV := Or.inr (mem_range_self 0),
      cover := (iUnion_const _).symm,
      meet := fun i j h => (h (Subsingleton.elim i j)).elim, replay := ?_ }⟩
    intro W F U X f _ _ R bump _
    refine ⟨R 0, ∅, Or.inl ⟨bump 0, rfl⟩, fun _ _ hz => hz.elim, ?_⟩
    exact (iUnion_const _).symm.trans (iUnion_congr fun i =>
      congrArg (fun j => (R j).vertexSet) (Subsingleton.elim (0 : Fin 1) i))
  · have xyMeet : P.vertexSet ∩ Q.vertexSet ⊆ ({x} : Set V) ∩ {y} := by
      intro w hw
      have wx : w = x := cross hw
      have wy : w = y := by
        have wbar : w ∈ S.Ω.bar := wx.symm ▸ hp.1.2.2.2
        exact (hq.2 ⟨hw.2, wbar⟩).resolve_left (fun e => xv (wx.symm.trans e))
      exact ⟨wx, wy⟩
    let A : Fin 2 → V := Fin.cases u (fun _ => v)
    let B : Fin 2 → V := Fin.cases x (fun _ => y)
    let N : Fin 2 → Graph V E := Fin.cases P (fun _ => Q)
    refine ⟨{
      n := 2, small := le_rfl, a := A, b := B, P := N,
      bump := ?_, footU := Or.inl ⟨0, rfl⟩, footV := Or.inl ⟨1, rfl⟩, cover := ?_, meet := ?_, replay := ?_ }⟩
    · intro i
      fin_cases i
      · exact hp
      · exact hq
    · rw [eq, vertexSet_subgraphUnion, receiver_union_fin_two]
      rfl
    · intro i j ne w hw
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact xyMeet hw
      · obtain ⟨h, h'⟩ := xyMeet ⟨hw.2, hw.1⟩
        exact ⟨h', h⟩
      · exact (ne rfl).elim
    · intro W F U X f perm labels R bump meets
      have hx' : x ∈ X := labels (Or.inr ⟨0, rfl⟩)
      have hy' : y ∈ X := labels (Or.inr ⟨1, rfl⟩)
      have hu' : u ∈ X := labels (Or.inl ⟨0, rfl⟩)
      have hv' : v ∈ X := labels (Or.inl ⟨1, rfl⟩)
      have both : (R 0).vertexSet ∩ (R 1).vertexSet ⊆ ({f u, f x} : Set W) ∩ {f v, f y} := by
        intro z hz
        have source : z ∈ f '' (P.vertexSet ∩ Q.vertexSet) := meets 0 1 (by decide) ▸ hz
        obtain ⟨w, hw, rfl⟩ := source
        obtain ⟨h, h'⟩ := xyMeet hw
        exact ⟨Or.inr (congrArg f h), Or.inr (congrArg f h')⟩
      obtain ⟨M, N, excluded⟩ := perm.splitNeck hu' hv' hx' hy' hx hy (bump 0) (bump 1) both ZEq
      refine ⟨subgraphUnion U.G (R 0) (R 1), M, N, fun z hz => (excluded z hz).1, ?_⟩
      rw [vertexSet_subgraphUnion, receiver_union_fin_two]

/-- Recover the turtle in the labelled replay, using the exact old
leg attachments and the full retained body, including its fork. -/
theorem receiver_replay_turtle {S : Society V E} {W F : Type} {U : Society W F}
    {X : Set V} {f : V → W} (perm : ReceiverObstructionOrder S.Ω U.Ω X f)
    {u v : Fin 3 → V} {P : Fin 2 → Graph V E} {L : Graph V E} {Z : Set V} {b : Fin 2 → V}
    (D : ReceiverRetainedTurtleBody S u v P L Z b)
    (hu : ∀ i, u i ∈ X) (hv : ∀ i, v i ∈ X) (ha : ∀ i, D.a i ∈ X) (hb : ∀ i, b i ∈ X) (hd : D.d ∈ X)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (bne : b 0 ≠ b 1)
    (finish : ∀ i, b i ∈ ((P 0).vertexSet ∪ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (different₀ : ¬ ({b 0, b 1} : Set V) ⊆ (P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (different₁ : ¬ ({b 0, b 1} : Set V) ⊆ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 2))
    (P' : Fin 2 → Graph W F) (L' Q' R' : Graph W F) (Z' : Set W)
    (legs : ∀ i : Fin 2, IsBump U (P' i) (f (u (Fin.castSucc i))) (f (v (Fin.castSucc i))))
    (neck : IsTurtleNeck U (f (u 2)) (f (v 2)) L' Z') (avoidZ : ∀ z ∈ X, f z ∈ Z' → z ∈ Z)
    (apart : Disjoint (P' 0).vertexSet (P' 1).vertexSet)
    (legNeck : ∀ i, Disjoint (P' i).vertexSet L'.vertexSet)
    (pathQ : IsGraphPathWithEnds U.G Q' (f (D.a 0)) (f (b 0)))
    (pathR : IsGraphPathWithEnds U.G R' (f D.d) (f (b 1)))
    (bodyNeck : Disjoint Q'.vertexSet L'.vertexSet ∧ Disjoint R'.vertexSet L'.vertexSet)
    (incLeg : ∀ i, (P' i).vertexSet ∩ f '' X = f '' ((P i).vertexSet ∩ X))
    (incQ : Q'.vertexSet ∩ f '' X = f '' (D.Q.vertexSet ∩ X))
    (incR : R'.vertexSet ∩ f '' X = f '' (D.R.vertexSet ∩ X))
    (meetLegQ : ∀ i, Q'.vertexSet ∩ (P' i).vertexSet = f '' (D.Q.vertexSet ∩ (P i).vertexSet))
    (meetLegR : ∀ i, R'.vertexSet ∩ (P' i).vertexSet = f '' (D.R.vertexSet ∩ (P i).vertexSet))
    (meet : Q'.vertexSet ∩ R'.vertexSet = f '' (D.Q.vertexSet ∩ D.R.vertexSet)) : HasTurtle U := by
  have closed {a b c : V} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
      f a ∈ closedSocietyInterval U.Ω (f b) (f c) ↔ a ∈ closedSocietyInterval S.Ω b c :=
    perm.closedInterval rfl rfl perm.clockwise ha hb hc
  let F₀ := (P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar
  let F₁ := (P' 0).vertexSet ∪ (P' 1).vertexSet ∪ L'.vertexSet ∪ U.Ω.bar
  have away {A : Graph V E} {A' : Graph W F} {x y : V}
      (old : Disjoint (A.vertexSet \ {x, y}) F₀) (neckAway : Disjoint A'.vertexSet L'.vertexSet)
      (inc : A'.vertexSet ∩ f '' X = f '' (A.vertexSet ∩ X))
      (meetLeg : ∀ i, A'.vertexSet ∩ (P' i).vertexSet = f '' (A.vertexSet ∩ (P i).vertexSet)) :
      Disjoint (A'.vertexSet \ {f x, f y}) F₁ := by
    refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
      neckAway.mono_left sdiff_subset⟩, perm.awayFromBoundary inc (old.mono_right subset_union_right)⟩
    · exact ReceiverObstructionOrder.awayFromPath (meetLeg 0)
        (old.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    · exact ReceiverObstructionOrder.awayFromPath (meetLeg 1)
        (old.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  let body : ReceiverRetainedTurtleBody U (f ∘ u) (f ∘ v) P' L' Z' (f ∘ b) :=
    { a := f ∘ D.a, d := f D.d, Q := Q', R := R', start := fun i =>
        ⟨(perm.interval (ha i) (hu 2) (hv 2)).2 (D.start i).1, fun h => (D.start i).2 (avoidZ _ (ha i) h)⟩,
      pathQ := pathQ, pathR := pathR,
      neQ := (perm.injective.ne_iff (ha 0) (hb 0)).2 D.neQ,
      neR := (perm.injective.ne_iff hd (hb 1)).2 D.neR,
      meeting := by
        rcases D.meeting with ⟨sep, eq⟩ | ⟨share, neq, eq⟩
        · refine Or.inl ⟨?_, congrArg f eq⟩
          rw [disjoint_iff_inter_eq_empty, meet, disjoint_iff_inter_eq_empty.1 sep, image_empty]
        · exact Or.inr ⟨by rw [meet, share, image_singleton], (perm.injective.ne_iff hd (hb 0)).2 neq, congrArg f eq⟩,
      offQ := away D.offQ bodyNeck.1 incQ meetLegQ,
      offR := away D.offR bodyNeck.2 incR meetLegR }
  obtain ⟨Q'', _, paths⟩ := body.bodyPaths
  have keep : ∀ z ∈ [u 0, u 1, v 0, v 1, u 2, v 2], z ∈ X := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
  refine ⟨f ∘ u, f ∘ v, P', L', Z', body.a, f ∘ b, Q'', (perm.clockwise _ keep).2 order,
    legs 0, legs 1, neck, apart, legNeck 0, legNeck 1, (perm.injective.ne_iff (hb 0) (hb 1)).2 bne,
    ?_, ?_, ?_, paths⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rcases (finish i).1 with (h | h) | h
      · exact Or.inl (Or.inl ((perm.pathIncidence (incLeg 0) (hb i)).2 h))
      · exact Or.inl (Or.inr ((perm.pathIncidence (incLeg 1) (hb i)).2 h))
      · exact Or.inr ((closed (hb i) (hv 2) (hu 2)).2 h)
    · rintro (h | h)
      · exact (finish i).2 (Or.inl (perm.injective (hb i) (hu 2) h))
      · exact (finish i).2 (Or.inr (perm.injective (hb i) (hv 2) h))
  · intro all
    apply different₀
    have pos₀ (i : Fin 2) : b i ∈ (P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 0) := by
      have yes := all (show f (b i) ∈ ({f (b 0), f (b 1)} : Set W) from by fin_cases i <;> simp)
      exact yes.imp (fun h => (perm.pathIncidence (incLeg 0) (hb i)).1 h)
        (fun h => (closed (hb i) (hv 2) (hu 0)).1 h)
    rintro _ (rfl | rfl)
    · exact pos₀ 0
    · exact pos₀ 1
  · intro all
    apply different₁
    have pos₁ (i : Fin 2) : b i ∈ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 2) := by
      have yes := all (show f (b i) ∈ ({f (b 0), f (b 1)} : Set W) from by fin_cases i <;> simp)
      exact yes.imp (fun h => (perm.pathIncidence (incLeg 1) (hb i)).1 h)
        (fun h => (closed (hb i) (hv 1) (hu 2)).1 h)
    rintro _ (rfl | rfl)
    · exact pos₁ 0
    · exact pos₁ 1

/-- The registered paths from which the obstruction's chains are cut.
Every shared vertex is labelled, and path order certifies a forest. -/
structure ReceiverObstructionPaths (S : Society V E) where
  n : ℕ
  a : Fin n → V
  b : Fin n → V
  P : Fin n → Graph V E
  labels : Set V
  labelOnPath : labels ⊆ ⋃ i, (P i).vertexSet
  ends : ∀ i, a i ∈ labels ∧ b i ∈ labels
  real : ∀ i, a i ≠ b i
  path : ∀ i, IsGraphPathWithEnds S.G (P i) (a i) (b i)
  chainBound : (∑ i, ((labels ∩ (P i).vertexSet).ncard + 1)) ≤ 40
  toeLower : 3 ≤ (S.Ω.bar ∩ labels).ncard
  toeBound : (S.Ω.bar ∩ labels).ncard ≤ 12
  contact : ∀ i j, i ≠ j → (P i).vertexSet ∩ (P j).vertexSet ⊆ labels
  attach : ∀ i, ∃ x, ∀ j < i, (P i).vertexSet ∩ (P j).vertexSet ⊆ {x}
  branches : Set V
  branchBound : branches.ncard ≤ 3
  branchDegree : ∀ x,
    (∀ i, x ∉ (P i).vertexSet) ∨
    (∃ i, ∀ j, x ∈ (P j).vertexSet → j = i) ∨
    (∃ i j, (x ∈ branches ∨ x = a i ∨ x = b i) ∧ (x = a j ∨ x = b j) ∧
      ∀ k, x ∈ (P k).vertexSet → k = i ∨ k = j)
  replay : ∀ {W F : Type} (U : Society W F) (f : V → W),
    ReceiverObstructionOrder S.Ω U.Ω labels f → ∀ R : Fin n → Graph W F,
    (∀ i, IsGraphPathWithEnds U.G (R i) (f (a i)) (f (b i))) →
    (∀ i, (R i).vertexSet ∩ f '' labels = f '' ((P i).vertexSet ∩ labels)) →
    (∀ i j, i ≠ j → (R i).vertexSet ∩ (R j).vertexSet = f '' ((P i).vertexSet ∩ (P j).vertexSet)) →
    HasSocietyObstruction U

namespace ReceiverObstructionPaths

/-- Uniformly mark every path at all possible contacts and all witness
boundary labels. -/
theorem chains [Finite V] {S : Society V E} (D : ReceiverObstructionPaths S) :
    ∃ C : ReceiverWitnessChains D.P D.a D.b (fun i => D.labels ∩ (D.P i).vertexSet), Nat.card C.index ≤ 40 := by
  classical
  obtain ⟨C⟩ := receiver_witness_chains D.P D.a D.b (fun i => D.labels ∩ (D.P i).vertexSet) D.path D.real
    (fun i j ne _ h => ⟨Or.inl ⟨D.contact i j ne h, h.1⟩, Or.inl ⟨D.contact i j ne h, h.2⟩⟩)
  exact ⟨C, C.count.trans D.chainBound⟩

/-- Acyclicity and the component leaf bound depend only on labelled
contacts of the paths. -/
theorem replayForest [Finite V] {S : Society V E} (D : ReceiverObstructionPaths S) {W : Type} [Finite W]
    {H : SimpleGraph W} (f : V → W) (inj : InjOn f D.labels)
    (R : ∀ i, H.Walk (f (D.a i)) (f (D.b i))) (path : ∀ i, (R i).IsPath)
    (incidence : ∀ i, walkVertices (R i) ∩ f '' D.labels = f '' ((D.P i).vertexSet ∩ D.labels))
    (meet : ∀ i j, i ≠ j → walkVertices (R i) ∩ walkVertices (R j) =
      f '' ((D.P i).vertexSet ∩ (D.P j).vertexSet)) :
    let B : SimpleGraph W := SimpleGraph.fromEdgeSet {e | ∃ i, e ∈ (R i).edges}
    B.IsAcyclic ∧ ∀ C : B.ConnectedComponent, {x ∈ C.supp | Paper2.degree B x = 1}.ncard ≤ 5 := by
  intro B
  classical
  have oldHit (i : Fin D.n) {x : V} (hx : x ∈ D.labels) (hit : f x ∈ (R i).support) :
      x ∈ (D.P i).vertexSet := by
    have hi : f x ∈ f '' ((D.P i).vertexSet ∩ D.labels) := incidence i ▸ ⟨hit, mem_image_of_mem _ hx⟩
    obtain ⟨y, hy, eq⟩ := hi
    exact inj hy.2 hx eq ▸ hy.1
  have acyclic : B.IsAcyclic := receiver_successive_paths_acyclic R path (by
    rintro i x y hi hi' ⟨j, hj, hx⟩ ⟨k, hk, hy⟩
    obtain ⟨p, earlier⟩ := D.attach i
    have hx' : x ∈ f '' ((D.P i).vertexSet ∩ (D.P j).vertexSet) := meet i j (ne_of_gt hj) ▸ ⟨hi, hx⟩
    have hy' : y ∈ f '' ((D.P i).vertexSet ∩ (D.P k).vertexSet) := meet i k (ne_of_gt hk) ▸ ⟨hi', hy⟩
    obtain ⟨v, hv, rfl⟩ := hx'
    obtain ⟨w, hw, rfl⟩ := hy'
    have hv' : v = p := earlier j hj hv
    have hw' : w = p := earlier k hk hw
    rw [hv', hw'])
  have ne (i : Fin D.n) : f (D.a i) ≠ f (D.b i) :=
    (inj.ne_iff (D.ends i).1 (D.ends i).2).2 (D.real i)
  obtain ⟨degree, branch⟩ := receiver_path_union_subcubic R path ne (f '' D.branches) (by
    intro x
    by_cases two : ∃ i j, i ≠ j ∧ x ∈ (R i).support ∧ x ∈ (R j).support
    · obtain ⟨i, j, neij, hi, hj⟩ := two
      have old : x ∈ f '' ((D.P i).vertexSet ∩ (D.P j).vertexSet) := meet i j neij ▸ ⟨hi, hj⟩
      obtain ⟨v, hv, rfl⟩ := old
      have hv' := D.contact i j neij hv
      rcases D.branchDegree v with off | ⟨k, only⟩ | ⟨k, l, inBranches, endpoint, owners⟩
      · exact (off i hv.1).elim
      · exact (neij ((only i hv.1).trans (only j hv.2).symm)).elim
      · exact Or.inr (Or.inr ⟨k, l, inBranches.imp (mem_image_of_mem _) (fun h => h.imp (congrArg f) (congrArg f)),
          endpoint.imp (congrArg f) (congrArg f), fun m hm => owners m (oldHit m hv' hm)⟩)
    · by_cases one : ∃ i, x ∈ (R i).support
      · obtain ⟨i, hi⟩ := one
        exact Or.inr (Or.inl ⟨i, fun j hj => by_contra fun h => two ⟨j, i, h, hj, hi⟩⟩)
      · exact Or.inl fun i hi => one ⟨i, hi⟩)
  have imageBound : (f '' D.branches).ncard ≤ D.branches.ncard := ncard_image_le
  exact ⟨acyclic, fun C => (receiver_subcubic_component_leaves acyclic degree branch C).trans
    (Nat.add_le_add_right (imageBound.trans D.branchBound) 2)⟩

end ReceiverObstructionPaths

open SimpleGraph in
/-- Distinct edge-disjoint paths in an acyclic graph have distinct
unordered pairs of ends. -/
theorem receiver_forest_path_end_pairs {G H : SimpleGraph V} {a b : I → V}
    (P : ∀ i, G.Walk (a i) (b i)) (paths : ∀ i, (P i).IsPath) (ends : ∀ i, a i ≠ b i)
    (forest : H.IsAcyclic) (inside : ∀ i, (P i).edgeSet ⊆ H.edgeSet)
    (apart : Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet) :
    Function.Injective (fun i => s(a i, b i)) := by
  intro i j same
  by_contra different
  let Q (i : I) := (P i).transfer H (fun e he => inside i he)
  have simple (i : I) : (Q i).IsPath := (Walk.isPath_def _).2
    (by simpa only [Q, Walk.support_transfer] using (paths i).support_nodup)
  let e := s(a i, (P i).snd)
  have first : e ∈ (P i).edgeSet := Walk.mk_start_snd_mem_edges ((P i).not_nil_of_ne (ends i))
  have firstQ : e ∈ (Q i).edges := by simpa only [Q, Walk.edges_transfer] using Walk.mem_edgeSet.1 first
  have other : e ∈ (P j).edgeSet := by
    rcases Sym2.eq_iff.1 same with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · let R := (Q j).copy ha.symm hb.symm
      have rs : R.IsPath := (Walk.isPath_def _).2
        (by simpa only [R, Walk.support_copy] using (simple j).support_nodup)
      have eq : Q i = R := congrArg Subtype.val ((forest.subsingleton_path (a i) (b i)).elim
        (⟨Q i, simple i⟩ : H.Path (a i) (b i)) ⟨R, rs⟩)
      have mem : e ∈ R.edges := eq ▸ firstQ
      exact Walk.mem_edgeSet.2 (by simpa only [R, Walk.edges_copy, Q, Walk.edges_transfer] using mem)
    · let R := (Q j).reverse.copy ha.symm hb.symm
      have rs : R.IsPath := (Walk.isPath_def _).2
        (by simpa only [R, Walk.support_copy] using (simple j).reverse.support_nodup)
      have eq : Q i = R := congrArg Subtype.val ((forest.subsingleton_path (a i) (b i)).elim
        (⟨Q i, simple i⟩ : H.Path (a i) (b i)) ⟨R, rs⟩)
      have mem : e ∈ R.edges := eq ▸ firstQ
      exact Walk.mem_edgeSet.2 (by
        simpa only [R, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse, Q, Walk.edges_transfer] using mem)
  exact disjoint_left.1 (apart different) first other

open SimpleGraph in
/-- The registered chain paths have literal host edges, and the
entire marked set is exactly their set of junctions. -/
theorem ReceiverObstructionPaths.literalChains [Finite V] {G : SimpleGraph V} {S : Society V (Sym2 V)}
    (D : ReceiverObstructionPaths S) (host : S.G ≤ Graph.ofSimpleGraph G) :
    ∃ C : ReceiverWitnessChains D.P D.a D.b (fun i => D.labels ∩ (D.P i).vertexSet),
      Nat.card C.index ≤ 40 ∧
      ∃ W : ∀ i, G.Walk (C.first i) (C.last i),
        (∀ i, (W i).IsPath) ∧
        (∀ i, walkVertices (W i) = (C.chain i).vertexSet) ∧
        (∀ i, (W i).edgeSet = (C.chain i).edgeSet) ∧
        Function.Injective (fun i => s(C.first i, C.last i)) ∧
        range C.first ∪ range C.last = D.labels := by
  classical
  obtain ⟨C, count⟩ := D.chains
  choose W simple support edges using fun i => receiver_literal_chain_walk
    ((C.path i).mono ((D.path (C.parent i)).le.trans host))
  choose P simpleP supportP edgesP using fun i => receiver_literal_chain_walk ((D.path i).mono host)
  have pointBound (i j : Fin D.n) (ne : i ≠ j) : ∃ x, (D.P i).vertexSet ∩ (D.P j).vertexSet ⊆ {x} := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · obtain ⟨x, h⟩ := D.attach j
      exact ⟨x, fun _ hx => h i lt ⟨hx.2, hx.1⟩⟩
    · obtain ⟨x, h⟩ := D.attach i
      exact ⟨x, h j gt⟩
  have edgeApart : Pairwise fun i j => Disjoint (W i).edgeSet (W j).edgeSet := by
    intro i j ne
    have ei : (W i).edgeSet = (C.chain i).edgeSet := edges i
    have ej : (W j).edgeSet = (C.chain j).edgeSet := edges j
    rw [ei, ej]
    by_cases eq : C.parent i = C.parent j
    · exact C.edgeApartWithinParent i j ne eq
    · refine disjoint_left.2 ?_
      rintro e ei ej
      obtain ⟨x, bound⟩ := pointBound (C.parent i) (C.parent j) eq
      obtain ⟨u, v, hlink⟩ := (C.chain i).exists_isLink_of_mem_edgeSet ei
      obtain ⟨p, q, hlink'⟩ := (C.chain j).exists_isLink_of_mem_edgeSet ej
      have link := hlink.mono (((C.path i).le.trans (D.path (C.parent i)).le).trans host)
      have link' := hlink'.mono (((C.path j).le.trans (D.path (C.parent j)).le).trans host)
      rw [Graph.ofSimpleGraph_isLink] at link link'
      have pairs : s(u, v) = s(p, q) := link.1.symm.trans link'.1
      have uJ : u ∈ (C.chain j).vertexSet := (Sym2.eq_iff.1 pairs).elim
        (fun h => h.1.symm ▸ hlink'.left_mem) (fun h => h.1.symm ▸ hlink'.right_mem)
      have vJ : v ∈ (C.chain j).vertexSet := (Sym2.eq_iff.1 pairs).elim
        (fun h => h.2.symm ▸ hlink'.right_mem) (fun h => h.2.symm ▸ hlink'.left_mem)
      have hx : u = x := bound ⟨(C.path i).le.vertexSet_mono hlink.left_mem, (C.path j).le.vertexSet_mono uJ⟩
      have hy : v = x := bound ⟨(C.path i).le.vertexSet_mono hlink.right_mem, (C.path j).le.vertexSet_mono vJ⟩
      exact (G.mem_edgeSet.1 (link.1 ▸ link.2)).ne (hx.trans hy.symm)
  let H : SimpleGraph V := fromEdgeSet {e | ∃ i, e ∈ (P i).edges}
  have forest : H.IsAcyclic := (D.replayForest id (fun _ _ _ _ h => h) P simpleP
    (by intro i; simp only [walkVertices, supportP, image_id])
    (by intro i j h; simp only [walkVertices, supportP, image_id])).1
  have inside (i : C.index) : (W i).edgeSet ⊆ H.edgeSet := by
    intro e he
    have eq : (W i).edgeSet = (C.chain i).edgeSet := edges i
    have owned : e ∈ (D.P (C.parent i)).edgeSet := (C.path i).le.edgeSet_mono (eq ▸ he)
    have hs : (P (C.parent i)).edgeSet = (D.P (C.parent i)).edgeSet := edgesP (C.parent i)
    rw [edgeSet_fromEdgeSet]
    exact ⟨⟨C.parent i, Walk.mem_edgeSet.1 (hs.symm ▸ owned)⟩, G.edgeSet_subset_compl_diagSet ((W i).edges_subset_edgeSet he)⟩
  refine ⟨C, count, W, simple, support, edges, receiver_forest_path_end_pairs W simple C.nontrivial forest inside edgeApart, ?_⟩
  refine subset_antisymm ?_ ?_
  · rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (C.endLabels j).1.elim And.left (fun h => h.elim
        (fun e => e.symm ▸ (D.ends _).1) (fun e => e.symm ▸ (D.ends _).2))
    · exact (C.endLabels j).2.elim And.left (fun h => h.elim
        (fun e => e.symm ▸ (D.ends _).1) (fun e => e.symm ▸ (D.ends _).2))
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (D.labelOnPath hx)
    obtain ⟨j, e, hj⟩ := mem_iUnion₂.1 ((C.vertices i).symm ▸ hi)
    have h := C.inside j ⟨hj, Or.inl ⟨hx, e.symm ▸ hi⟩⟩
    exact h.elim (fun e => Or.inl ⟨j, e.symm⟩) (fun e => Or.inr ⟨j, e.symm⟩)

private theorem receiver_ncard_finite_range {n : ℕ} (f : Fin n → V) : (range f).ncard ≤ n := by
  rw [← image_univ]
  exact Nat.le_trans ncard_image_le (by simp)

private theorem receiver_toe_lower {Ω : CyclicPerm V} {X : Set V} {L : List V}
    (h : Ω.IsClockwiseSeq L) (keep : ∀ x ∈ L, x ∈ X) (length : 3 ≤ L.length) :
    3 ≤ (Ω.bar ∩ X).ncard := by
  classical
  have sub : (L.toFinset : Set V) ⊆ Ω.bar ∩ X := by
    intro x hx
    have hm : x ∈ L := List.mem_toFinset.1 hx
    exact ⟨h.2.1 x hm, keep x hm⟩
  have count := ncard_le_ncard sub (Ω.finite_bar.subset inter_subset_left)
  rw [ncard_coe_finset, List.toFinset_card_of_nodup h.1] at count
  exact length.trans count

/-- Register the turtle's two retained body paths, its two legs, and
its one or two neck bumps in the order in which they form a forest. -/
theorem receiver_turtle_obstruction_paths {S : Society V E} (h : HasTurtle S) :
    Nonempty (ReceiverObstructionPaths S) := by
  classical
  obtain ⟨u, v, P, L, Z, s, b, Q, cw, leg₀, leg₁, neck, apart, pn₀, pn₁, bne, finish,
    only₀, only₁, body⟩ := h
  have uv : u 2 ≠ v 2 := fun eq => (by decide : (4 : ℕ) ≠ 5)
    (cw.1.eq_of_getElem_eq (i := 4) (j := 5) (by simp) (by simp) eq)
  obtain ⟨K, Z', subK, subZ, neck', ⟨N⟩⟩ := receiver_turtle_neck_paths uv neck
  have leg (i : Fin 2) : IsBump S (P i) (u (Fin.castSucc i)) (v (Fin.castSucc i)) := by
    fin_cases i
    · exact leg₀
    · exact leg₁
  have legNeck (i : Fin 2) : Disjoint (P i).vertexSet K.vertexSet := by
    fin_cases i
    · exact pn₀.mono_right subK.vertexSet_mono
    · exact pn₁.mono_right subK.vertexSet_mono
  have pruneBody (i : Fin 2) : s i ∈ S.Ω.interval (u 2) (v 2) \ Z' ∧
      IsGraphPathWithEnds S.G (Q i) (s i) (b i) ∧
      Disjoint ((Q i).vertexSet \ {s i, b i}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ K.vertexSet ∪ S.Ω.bar) :=
    ⟨⟨(body i).1.1, fun h => (body i).1.2 (subZ h)⟩, (body i).2.1,
      (body i).2.2.mono_right (union_subset_union_left _ (union_subset_union_right _ subK.vertexSet_mono))⟩
  obtain ⟨D, _, _⟩ := receiver_retain_turtle_body S u v P K Z' s b Q cw leg neck' legNeck bne finish only₀ only₁ pruneBody
  obtain ⟨qLeg, rLeg, qNeck, rNeck, _, sep⟩ := D.contacts cw leg neck' legNeck finish only₀ only₁
  obtain ⟨coreAttach, coreMeet, coreOwners, coreEnd⟩ := receiver_turtle_core_path_properties
    (a := D.a 0) P D.Q D.R apart qLeg rLeg sep
      (D.meeting.imp And.left fun h => ⟨h.1, h.2.1⟩)
  let I := Fin (4 + N.n)
  let l : Fin 4 → I := Fin.castAdd N.n
  let r : Fin N.n → I := Fin.natAdd 4
  let coreA : Fin 4 → V := Fin.cases (D.a 0) (Fin.cases D.d (u ∘ Fin.castSucc))
  let coreB : Fin 4 → V := Fin.cases (b 0) (Fin.cases (b 1) (v ∘ Fin.castSucc))
  let coreP : Fin 4 → Graph V E := Fin.cases D.Q (Fin.cases D.R P)
  let A : I → V := Fin.addCases coreA N.a
  let B : I → V := Fin.addCases coreB N.b
  let F : I → Graph V E := Fin.addCases coreP N.P
  let X := range A ∪ range B
  let Z₀ : Set V := {b 0, b 1, D.d}
  have splitI (i : I) : (∃ j, i = l j) ∨ ∃ j, i = r j :=
    Fin.addCases (fun j => Or.inl ⟨j, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i
  have lA (i : Fin 4) : A (l i) = coreA i := Fin.addCases_left i
  have lB (i : Fin 4) : B (l i) = coreB i := Fin.addCases_left i
  have lP (i : Fin 4) : F (l i) = coreP i := Fin.addCases_left i
  have rA (i : Fin N.n) : A (r i) = N.a i := Fin.addCases_right i
  have rB (i : Fin N.n) : B (r i) = N.b i := Fin.addCases_right i
  have rP (i : Fin N.n) : F (r i) = N.P i := Fin.addCases_right i
  have allLeft (i : Fin 4) (j : Fin N.n) : l i < r j := by
    change i.val < 4 + j.val
    omega
  have lInj : Function.Injective l := fun _ _ h => Fin.ext (congrArg (fun x : I => x.val) h)
  have rInj : Function.Injective r := fun i j h => Fin.ext (by
    have e : 4 + i.val = 4 + j.val := congrArg Fin.val h
    omega)
  have aX (i : I) : A i ∈ X := Or.inl (mem_range_self i)
  have bX (i : I) : B i ∈ X := Or.inr (mem_range_self i)
  have coreAX (i : Fin 4) : coreA i ∈ X := lA i ▸ aX (l i)
  have coreBX (i : Fin 4) : coreB i ∈ X := lB i ▸ bX (l i)
  have zX : Z₀ ⊆ X := by
    rintro _ (rfl | rfl | rfl)
    · exact coreBX 0
    · exact coreBX 1
    · exact coreAX 1
  have corePath (i : Fin 4) : IsGraphPathWithEnds S.G (coreP i) (coreA i) (coreB i) := by
    fin_cases i
    · exact D.pathQ
    · exact D.pathR
    · exact leg₀.1.1
    · exact leg₁.1.1
  have coreReal (i : Fin 4) : coreA i ≠ coreB i := by
    fin_cases i
    · exact D.neQ
    · exact D.neR
    · exact leg₀.1.2.1
    · exact leg₁.1.2.1
  have path (i : I) : IsGraphPathWithEnds S.G (F i) (A i) (B i) := by
    rcases splitI i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simpa only [lP, lA, lB] using corePath j
    · simpa only [rP, rA, rB] using (N.bump j).1.1
  have real (i : I) : A i ≠ B i := by
    rcases splitI i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simpa only [lA, lB] using coreReal j
    · simpa only [rA, rB] using (N.bump j).1.2.1
  have coreNeck (i : Fin 4) (j : Fin N.n) : Disjoint (F (l i)).vertexSet (F (r j)).vertexSet := by
    have sub : (N.P j).vertexSet ⊆ K.vertexSet := N.cover.symm ▸ subset_iUnion (fun i => (N.P i).vertexSet) j
    rw [lP, rP]
    fin_cases i
    · exact qNeck.mono_right sub
    · exact rNeck.mono_right sub
    · exact (legNeck 0).mono_right sub
    · exact (legNeck 1).mono_right sub
  have meetLabels (i j : I) (ne : i ≠ j) : (F i).vertexSet ∩ (F j).vertexSet ⊆ Z₀ ∪ {B i} := by
    rcases splitI i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases splitI j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [lP, lP]
      exact fun _ hx => Or.inl (coreMeet i j (fun e => ne (congrArg l e)) hx)
    · exact fun _ hx => (disjoint_left.1 (coreNeck i j) hx.1 hx.2).elim
    · exact fun _ hx => (disjoint_left.1 (coreNeck j i) hx.2 hx.1).elim
    · rw [rP, rP, rB]
      exact fun _ hx => Or.inr (N.meet i j (fun e => ne (congrArg r e)) hx).1
  have labelF (i : I) : X ∩ (F i).vertexSet ⊆ ({A i, B i} : Set V) ∪ Z₀ := by
    rintro x ⟨(⟨j, rfl⟩ | ⟨j, rfl⟩), hi⟩
    · by_cases he : i = j
      · exact Or.inl (Or.inl (congrArg A he.symm))
      · exact (meetLabels i j he ⟨hi, (path j).left_mem⟩).elim Or.inr (fun h => Or.inl (Or.inr h))
    · by_cases he : i = j
      · exact Or.inl (Or.inr (congrArg B he.symm))
      · exact (meetLabels i j he ⟨hi, (path j).right_mem⟩).elim Or.inr (fun h => Or.inl (Or.inr h))
  have zSmall : Z₀.ncard ≤ 3 := by
    have count := ncard_insert_le (b 0) ({b 1, D.d} : Set V)
    have count' := ncard_insert_le (b 1) ({D.d} : Set V)
    rw [ncard_singleton] at count'
    change (insert (b 0) ({b 1, D.d} : Set V)).ncard ≤ _
    omega
  have attach (i : I) : ∃ x, ∀ j < i, (F i).vertexSet ∩ (F j).vertexSet ⊆ {x} := by
    rcases splitI i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨x, hx⟩ := coreAttach i
      refine ⟨x, ?_⟩
      intro j lt
      rcases splitI j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simpa only [lP] using hx j (show j < i from lt)
      · exact ((not_lt_of_ge (allLeft i j).le) lt).elim
    · refine ⟨N.b i, ?_⟩
      intro j lt x hx
      rcases splitI j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (disjoint_left.1 (coreNeck j i) hx.2 hx.1).elim
      · rw [rP, rP] at hx
        exact (N.meet i j (fun e => (ne_of_gt lt) (congrArg r e)) hx).1
  have owners (i j k : I) (ne : i ≠ j) {x : V}
      (hi : x ∈ (F i).vertexSet) (hj : x ∈ (F j).vertexSet) (hk : x ∈ (F k).vertexSet) : k = i ∨ k = j := by
    rcases splitI i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases splitI j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rcases splitI k with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simp only [lP] at hi hj hk
        exact (coreOwners i j k (fun e => ne (congrArg l e)) x ⟨hi, hj⟩ hk).imp (congrArg l) (congrArg l)
      · exact (disjoint_left.1 (coreNeck i k) hi hk).elim
    · exact (disjoint_left.1 (coreNeck i j) hi hj).elim
    · exact (disjoint_left.1 (coreNeck j i) hj hi).elim
    · rcases splitI k with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact (disjoint_left.1 (coreNeck k i) hk hi).elim
      · have nij : i.val ≠ j.val := fun h => ne (congrArg r (Fin.ext h))
        by_contra h
        obtain ⟨ni, nj⟩ := not_or.1 h
        have a : k.val ≠ i.val := fun h => ni (congrArg r (Fin.ext h))
        have b : k.val ≠ j.val := fun h => nj (congrArg r (Fin.ext h))
        have size := N.small
        have ii := i.isLt
        have jj := j.isLt
        have kk := k.isLt
        omega
  have atEnd (i j : I) (ne : i ≠ j) {x : V}
      (hi : x ∈ (F i).vertexSet) (hj : x ∈ (F j).vertexSet) :
      ((x ∈ Z₀ ∨ x = A i ∨ x = B i) ∧ (x = A j ∨ x = B j)) ∨
      ((x ∈ Z₀ ∨ x = A j ∨ x = B j) ∧ (x = A i ∨ x = B i)) := by
    rcases splitI i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases splitI j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [lP] at hi hj
      have both := coreEnd i j (fun e => ne (congrArg l e)) x ⟨hi, hj⟩
      rcases both with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e | e⟩ | ⟨rfl, e | e⟩
      · exact Or.inr ⟨Or.inl (Or.inl e), Or.inr (e.trans (lB 0).symm)⟩
      · exact Or.inl ⟨Or.inl (Or.inl e), Or.inr (e.trans (lB 0).symm)⟩
      · exact Or.inr ⟨Or.inl (Or.inr (Or.inr e)), Or.inl (e.trans (lA 1).symm)⟩
      · exact Or.inr ⟨Or.inl (Or.inr (Or.inl e)), Or.inr (e.trans (lB 1).symm)⟩
      · exact Or.inl ⟨Or.inl (Or.inr (Or.inr e)), Or.inl (e.trans (lA 1).symm)⟩
      · exact Or.inl ⟨Or.inl (Or.inr (Or.inl e)), Or.inr (e.trans (lB 1).symm)⟩
    · exact (disjoint_left.1 (coreNeck i j) hi hj).elim
    · exact (disjoint_left.1 (coreNeck j i) hj hi).elim
    · simp only [rP] at hi hj
      obtain ⟨h, h'⟩ := N.meet i j (fun e => ne (congrArg r e)) ⟨hi, hj⟩
      exact Or.inl ⟨Or.inr (Or.inr ((show x = N.b i from h).trans (rB i).symm)),
        Or.inr ((show x = N.b j from h').trans (rB j).symm)⟩
  have neckX : range N.a ∪ range N.b ⊆ X := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact rA i ▸ aX (r i)
    · exact rB i ▸ bX (r i)
  have hu (i : Fin 3) : u i ∈ X := by
    fin_cases i
    · exact coreAX 2
    · exact coreAX 3
    · exact neckX N.footU
  have hv (i : Fin 3) : v i ∈ X := by
    fin_cases i
    · exact coreBX 2
    · exact coreBX 3
    · exact neckX N.footV
  have toes : 3 ≤ (S.Ω.bar ∩ X).ncard := by
    apply receiver_toe_lower cw ?_ (by change 3 ≤ 6; decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
  refine ⟨{
    n := 4 + N.n, a := A, b := B, P := F, labels := X, labelOnPath := ?_, ends := fun i => ⟨aX i, bX i⟩,
    real := real, path := path, chainBound := ?_, toeLower := toes, toeBound := ?_, contact := ?_, attach := attach,
    branches := Z₀, branchBound := zSmall, branchDegree := ?_, replay := ?_ }⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_iUnion.2 ⟨i, (path i).left_mem⟩
    · exact mem_iUnion.2 ⟨i, (path i).right_mem⟩
  · have bound (i : I) : (X ∩ (F i).vertexSet).ncard + 1 ≤ 6 := by
      have h := ncard_union_le ({A i, B i} : Set V) Z₀
      rw [ncard_pair (real i)] at h
      have sub := ncard_le_ncard (labelF i) (((finite_singleton (B i)).insert (A i)).union
        (((finite_singleton D.d).insert (b 1)).insert (b 0)))
      omega
    have card := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => bound i)
    simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at card
    have size : Fintype.card I = 4 + N.n := Fintype.card_fin _
    rw [size] at card
    have n := N.small
    exact card.trans (by omega)
  · have t := ncard_union_le (range A) (range B)
    have a := receiver_ncard_finite_range A
    have b := receiver_ncard_finite_range B
    have n := N.small
    exact (ncard_le_ncard inter_subset_right ((finite_range A).union (finite_range B))).trans (t.trans (by omega))
  · exact fun i j ne x hx => (meetLabels i j ne hx).elim (fun h => zX h) (fun h => (show x = B i from h).symm ▸ bX i)
  · intro x
    by_cases two : ∃ i j, i ≠ j ∧ x ∈ (F i).vertexSet ∧ x ∈ (F j).vertexSet
    · obtain ⟨i, j, ne, hi, hj⟩ := two
      apply Or.inr ∘ Or.inr
      rcases atEnd i j ne hi hj with h | h
      · exact ⟨i, j, h.1, h.2, fun k hk => owners i j k ne hi hj hk⟩
      · exact ⟨j, i, h.1, h.2, fun k hk => (owners i j k ne hi hj hk).symm⟩
    · by_cases one : ∃ i, x ∈ (F i).vertexSet
      · obtain ⟨i, hi⟩ := one
        exact Or.inr (Or.inl ⟨i, fun j hj => by_contra fun h => two ⟨j, i, h, hj, hi⟩⟩)
      · exact Or.inl fun i hi => one ⟨i, hi⟩
  · intro W E' U f perm R path' inc meet
    have ha (i : Fin 2) : D.a i ∈ X := by
      fin_cases i
      · exact coreAX 0
      · rcases D.meeting with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact h ▸ (show D.d ∈ X from coreAX 1)
        · exact h.symm ▸ (show D.a 0 ∈ X from coreAX 0)
    have hb (i : Fin 2) : b i ∈ X := by
      fin_cases i
      · exact coreBX 0
      · exact coreBX 1
    have right (i : Fin N.n) : IsBump U (R (r i)) (f (N.a i)) (f (N.b i)) :=
      perm.bump (neckX (Or.inl (mem_range_self i))) (neckX (Or.inr (mem_range_self i))) (N.bump i)
        (by simpa only [rA, rB] using path' (r i)) (by simpa only [rP] using inc (r i))
    obtain ⟨K', M, neckNew, avoid, support⟩ := N.replay U X f perm neckX (fun j => R (r j)) right
      (fun i j neq => by simpa only [rP] using meet (r i) (r j) (fun e => neq (rInj e)))
    have leftClear (i : Fin 4) : Disjoint (R (l i)).vertexSet K'.vertexSet := by
      rw [support]
      refine disjoint_iUnion_right.2 fun j => ?_
      rw [disjoint_iff_inter_eq_empty, meet (l i) (r j) (allLeft i j).ne,
        disjoint_iff_inter_eq_empty.1 (coreNeck i j), image_empty]
    let P' (i : Fin 2) := R (l i.succ.succ)
    have leftPath (i : Fin 4) : IsGraphPathWithEnds U.G (R (l i)) (f (coreA i)) (f (coreB i)) := by
      simpa only [lA, lB] using path' (l i)
    have leftInc (i : Fin 4) : (R (l i)).vertexSet ∩ f '' X = f '' ((coreP i).vertexSet ∩ X) := by
      simpa only [lP] using inc (l i)
    have hP (i : Fin 2) : IsBump U (P' i) (f (u (Fin.castSucc i))) (f (v (Fin.castSucc i))) :=
      perm.bump (hu _) (hv _) (leg i) (leftPath i.succ.succ) (leftInc i.succ.succ)
    have legsApart : Disjoint (P' 0).vertexSet (P' 1).vertexSet := by
      change Disjoint (R (l 2)).vertexSet (R (l 3)).vertexSet
      rw [disjoint_iff_inter_eq_empty, meet (l 2) (l 3) (fun h => (by decide : (2 : Fin 4) ≠ 3) (lInj h)), lP 2, lP 3]
      change f '' ((P 0).vertexSet ∩ (P 1).vertexSet) = ∅
      rw [disjoint_iff_inter_eq_empty.1 apart, image_empty]
    have exactMeet (i j : Fin 4) (ne : i ≠ j) : (R (l i)).vertexSet ∩ (R (l j)).vertexSet =
        f '' ((coreP i).vertexSet ∩ (coreP j).vertexSet) := by
      simpa only [lP] using meet (l i) (l j) (fun h => ne (lInj h))
    apply Or.inl
    exact receiver_replay_turtle perm D hu hv ha hb (coreAX 1) cw bne finish only₀ only₁
      P' K' (R (l 0)) (R (l 1)) M hP neckNew avoid legsApart (fun i => leftClear i.succ.succ)
      (leftPath 0) (leftPath 1) ⟨leftClear 0, leftClear 1⟩ (fun i => leftInc i.succ.succ)
      (leftInc 0) (leftInc 1)
      (fun i => exactMeet 0 i.succ.succ (by
        intro eq
        have h : (0 : ℕ) = i.val + 1 + 1 := congrArg (fun k : Fin 4 => k.val) eq
        omega))
      (fun i => exactMeet 1 i.succ.succ (by
        intro eq
        have h : (1 : ℕ) = i.val + 1 + 1 := congrArg (fun k : Fin 4 => k.val) eq
        omega)) (exactMeet 0 1 (by decide))

/-- The three crossed paths can be registered without any additional
contacts or internal marks. -/
theorem receiver_three_crossed_obstruction_paths {S : Society V E} (h : HasThreeCrossedPaths S) :
    Nonempty (ReceiverObstructionPaths S) := by
  classical
  obtain ⟨u, v, P, order, bumps, apart⟩ := h
  let X := range u ∪ range v
  have hu (i : Fin 3) : u i ∈ X := Or.inl (mem_range_self i)
  have hv (i : Fin 3) : v i ∈ X := Or.inr (mem_range_self i)
  have small : X.ncard ≤ 6 := by
    have bound (g : Fin 3 → V) : (range g).ncard ≤ 3 := by
      rw [← image_univ]
      exact Nat.le_trans ncard_image_le (by simp)
    have l := bound u
    have r := bound v
    exact (ncard_union_le _ _).trans (by omega)
  have keep : ∀ x ∈ [u 0, u 1, u 2, v 0, v 1, v 2], x ∈ X := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
  refine ⟨{
    n := 3, a := u, b := v, P := P, labels := X,
    labelOnPath := ?_, ends := fun i => ⟨hu i, hv i⟩, real := fun i => (bumps i).1.2.1,
    path := fun i => (bumps i).1.1, chainBound := ?_, toeLower := receiver_toe_lower order keep (by change 3 ≤ 6; decide),
    toeBound := ?_, contact := ?_, attach := ?_,
    branches := ∅, branchBound := by simp, branchDegree := ?_, replay := ?_ }⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_iUnion.2 ⟨i, (bumps i).1.1.left_mem⟩
    · exact mem_iUnion.2 ⟨i, (bumps i).1.1.right_mem⟩
  · have hbound (i : Fin 3) : (X ∩ (P i).vertexSet).ncard + 1 ≤ 7 := by
      have le := (ncard_le_ncard (s := X ∩ (P i).vertexSet) inter_subset_left
        ((finite_range u).union (finite_range v))).trans small
      omega
    exact (Finset.sum_le_sum fun i _ => hbound i).trans (by decide : (∑ _ : Fin 3, 7) ≤ 40)
  · exact (ncard_le_ncard inter_subset_right ((finite_range u).union (finite_range v))).trans
      (small.trans (by decide))
  · exact fun i j ne _ h => (disjoint_left.1 (apart ne) h.1 h.2).elim
  · exact fun i => ⟨u i, fun j lt _ h => (disjoint_left.1 (apart (ne_of_gt lt)) h.1 h.2).elim⟩
  · intro x
    by_cases occupied : ∃ i, x ∈ (P i).vertexSet
    · obtain ⟨i, hi⟩ := occupied
      exact Or.inr (Or.inl ⟨i, fun j hj => by_contra fun h => disjoint_left.1 (apart h) hj hi⟩)
    · exact Or.inl fun i hi => occupied ⟨i, hi⟩
  · intro W F U f perm R path incidence meet
    refine Or.inr (Or.inl ⟨f ∘ u, f ∘ v, R, ?_, fun i => perm.bump (hu i) (hv i) (bumps i) (path i) (incidence i), ?_⟩)
    · exact (perm.clockwise _ keep).2 order
    · intro i j ne
      rw [disjoint_iff_inter_eq_empty, meet i j ne, disjoint_iff_inter_eq_empty.1 (apart ne), image_empty]

/-- Retain both incident bumps and their registered common toe in
the shared-foot gridlet case. -/
theorem receiver_gridlet_obstruction_paths {S : Society V E} (h : HasGridlet S) :
    Nonempty (ReceiverObstructionPaths S) := by
  classical
  obtain ⟨u, v, P, order, bumps, meeting⟩ := h
  let X := range u ∪ range v
  have hu (i : Fin 4) : u i ∈ X := Or.inl (mem_range_self i)
  have hv (i : Fin 4) : v i ∈ X := Or.inr (mem_range_self i)
  have finiteX : X.Finite := (finite_range u).union (finite_range v)
  have small : X.ncard ≤ 8 := by
    have bound (g : Fin 4 → V) : (range g).ncard ≤ 4 := by
      rw [← image_univ]
      exact Nat.le_trans ncard_image_le (by simp)
    have l := bound u
    have r := bound v
    exact (ncard_union_le _ _).trans (by omega)
  have toes : 3 ≤ (S.Ω.bar ∩ X).ncard := by
    rcases order with h | h | ⟨_, h⟩
    · apply receiver_toe_lower h ?_ (by change 3 ≤ 8; decide)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
    · apply receiver_toe_lower h ?_ (by change 3 ≤ 8; decide)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
    · apply receiver_toe_lower h ?_ (by change 3 ≤ 7; decide)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
  refine ⟨{
    n := 4, a := u, b := v, P := P, labels := X,
    labelOnPath := ?_, ends := fun i => ⟨hu i, hv i⟩, real := fun i => (bumps i).1.2.1,
    path := fun i => (bumps i).1.1, chainBound := ?_, toeLower := toes, toeBound := ?_, contact := ?_, attach := ?_,
    branches := {v 1}, branchBound := by simp, branchDegree := ?_, replay := ?_ }⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_iUnion.2 ⟨i, (bumps i).1.1.left_mem⟩
    · exact mem_iUnion.2 ⟨i, (bumps i).1.1.right_mem⟩
  · have hbound (i : Fin 4) : (X ∩ (P i).vertexSet).ncard + 1 ≤ 9 := by
      have le := (ncard_le_ncard (s := X ∩ (P i).vertexSet) inter_subset_left finiteX).trans small
      omega
    exact (Finset.sum_le_sum fun i _ => hbound i).trans (by decide : (∑ _ : Fin 4, 9) ≤ 40)
  · exact (ncard_le_ncard inter_subset_right finiteX).trans (small.trans (by decide))
  · exact fun i j ne x h => (meeting i j ne x h).1.symm ▸ hv 1
  · exact fun i => ⟨v 1, fun j lt x h => (meeting i j (ne_of_gt lt) x h).1⟩
  · intro x
    by_cases two : ∃ i j, i ≠ j ∧ x ∈ (P i).vertexSet ∧ x ∈ (P j).vertexSet
    · obtain ⟨i, j, ne, hi, hj⟩ := two
      obtain ⟨eq, _, info⟩ := meeting i j ne x ⟨hi, hj⟩
      have h₁ : x ∈ (P 1).vertexSet := info.elim (fun h => h.1 ▸ hi) (fun h => h.2 ▸ hj)
      refine Or.inr (Or.inr ⟨3, 1, Or.inl eq, Or.inr eq, ?_⟩)
      intro k hk
      by_cases k₁ : k = 1
      · exact Or.inr k₁
      · exact Or.inl (((meeting k 1 k₁ x ⟨hk, h₁⟩).2.2).resolve_left
          (fun h => k₁ h.1)).1
    · by_cases one : ∃ i, x ∈ (P i).vertexSet
      · obtain ⟨i, hi⟩ := one
        exact Or.inr (Or.inl ⟨i, fun j hj => by_contra fun h => two ⟨j, i, h, hj, hi⟩⟩)
      · exact Or.inl fun i hi => one ⟨i, hi⟩
  · intro W F U f perm R path incidence meet
    refine Or.inr (Or.inr (Or.inl ⟨f ∘ u, f ∘ v, R, ?_,
      fun i => perm.bump (hu i) (hv i) (bumps i) (path i) (incidence i), ?_⟩))
    · rcases order with order | order | ⟨eq, order⟩
      · apply Or.inl ((perm.clockwise _ ?_).2 order)
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
      · apply Or.inr (Or.inl ((perm.clockwise _ ?_).2 order))
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
      · refine Or.inr (Or.inr ⟨congrArg f eq, (perm.clockwise _ ?_).2 order⟩)
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
    · intro i j ne z hz
      obtain ⟨x, hx, rfl⟩ := meet i j ne ▸ hz
      obtain ⟨hv', hu', which⟩ := meeting i j ne x hx
      exact ⟨congrArg f hv', congrArg f hu', which⟩

/-- Register the doublecross connector before the four bumps. Each
bump can meet the connector only at its designated end. -/
theorem receiver_doublecross_obstruction_paths {S : Society V E} (h : HasSeparatedDoublecross S) :
    Nonempty (ReceiverObstructionPaths S) := by
  classical
  obtain ⟨u, v, P, Q, a, b, Ω, orientation, cw, bump, apart, pathQ, ha, hb, away⟩ := h
  let X := (range u ∪ range v) ∪ {a, b}
  let A : Fin 5 → V := Fin.cases a u
  let B : Fin 5 → V := Fin.cases b v
  let F : Fin 5 → Graph V E := Fin.cases Q P
  have hu (i : Fin 4) : u i ∈ X := Or.inl (Or.inl (mem_range_self i))
  have hv (i : Fin 4) : v i ∈ X := Or.inl (Or.inr (mem_range_self i))
  have aX : a ∈ X := Or.inr (Or.inl rfl)
  have bX : b ∈ X := Or.inr (Or.inr rfl)
  have bar : Ω.bar = S.Ω.bar := orientation.elim (fun eq => eq ▸ rfl) (fun eq => eq ▸ rfl)
  let T : Society V E := {S with Ω := Ω, bar_subset := bar.symm ▸ S.bar_subset}
  have bT (i : Fin 4) : IsBump T (P i) (u i) (v i) := by
    have h := bump i
    exact ⟨⟨h.1.1, h.1.2.1, bar.symm ▸ h.1.2.2.1, bar.symm ▸ h.1.2.2.2⟩,
      fun _ z => h.2 ⟨z.1, bar ▸ z.2⟩⟩
  obtain ⟨ab, awhere, bwhere⟩ := receiver_clockwise_doublecross_contacts T u v P bT apart cw a b ha hb
  have hit (i : Fin 4) {x : V} (hq : x ∈ Q.vertexSet) (hp : x ∈ (P i).vertexSet) : x ∈ ({a, b} : Set V) := by
    by_contra none
    exact disjoint_left.1 away ⟨hq, none⟩ (mem_iUnion.2 ⟨i, hp⟩)
  have finiteX : X.Finite := ((finite_range u).union (finite_range v)).union ((finite_singleton b).insert a)
  have small : X.ncard ≤ 10 := by
    have bound (g : Fin 4 → V) : (range g).ncard ≤ 4 := by
      rw [← image_univ]
      exact Nat.le_trans ncard_image_le (by simp)
    have l := bound u
    have r := bound v
    have h := ncard_union_le (range u) (range v)
    have h' := ncard_union_le (range u ∪ range v) ({a, b} : Set V)
    rw [ncard_pair ab] at h'
    exact h'.trans (by omega)
  have bumpLabels (i : Fin 4) : X ∩ (P i).vertexSet ⊆ ({u i, v i} : Set V) ∪ {a, b} := by
    rintro x ⟨(⟨j, rfl⟩ | ⟨j, rfl⟩) | hx, hp⟩
    · exact Or.inl ((bump i).2 ⟨hp, (bump j).1.2.2.1⟩)
    · exact Or.inl ((bump i).2 ⟨hp, (bump j).1.2.2.2⟩)
    · exact Or.inr hx
  have connectorLabels : X ∩ Q.vertexSet ⊆ ({a, b} : Set V) := by
    rintro x ⟨(⟨i, rfl⟩ | ⟨i, rfl⟩) | hx, hq⟩
    · exact hit i hq (bump i).1.1.left_mem
    · exact hit i hq (bump i).1.1.right_mem
    · exact hx
  have bumpBound (i : Fin 4) : (X ∩ (P i).vertexSet).ncard ≤ 4 := by
    have card := ncard_union_le ({u i, v i} : Set V) ({a, b} : Set V)
    rw [ncard_pair (bump i).1.2.1, ncard_pair ab] at card
    exact (ncard_le_ncard (bumpLabels i) (((finite_singleton (v i)).insert (u i)).union
      ((finite_singleton b).insert a))).trans card
  have keep : ∀ x ∈ [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3], x ∈ X := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | apply hu | apply hv
  refine ⟨{
    n := 5, a := A, b := B, P := F, labels := X,
    labelOnPath := ?_, ends := ?_, real := ?_, path := ?_, chainBound := ?_,
    toeLower := bar ▸ receiver_toe_lower cw keep (by change 3 ≤ 8; decide), toeBound := ?_, contact := ?_, attach := ?_,
    branches := {a, b}, branchBound := by rw [ncard_pair ab]; decide, branchDegree := ?_, replay := ?_ }⟩
  · rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl)
    · exact mem_iUnion.2 ⟨i.succ, (bump i).1.1.left_mem⟩
    · exact mem_iUnion.2 ⟨i.succ, (bump i).1.1.right_mem⟩
    · exact mem_iUnion.2 ⟨0, pathQ.left_mem⟩
    · exact mem_iUnion.2 ⟨0, pathQ.right_mem⟩
  · exact fun i => Fin.cases ⟨aX, bX⟩ (fun j => ⟨hu j, hv j⟩) i
  · exact fun i => Fin.cases ab (fun j => (bump j).1.2.1) i
  · exact fun i => Fin.cases pathQ (fun j => (bump j).1.1) i
  · have each (i : Fin 5) : (X ∩ (F i).vertexSet).ncard + 1 ≤ 5 := by
      induction i using Fin.cases with
      | zero =>
        have h := (ncard_le_ncard connectorLabels ((finite_singleton b).insert a)).trans (ncard_pair ab).le
        change (X ∩ Q.vertexSet).ncard + 1 ≤ 5
        omega
      | succ j => exact Nat.add_le_add_right (bumpBound j) 1
    exact (Finset.sum_le_sum fun i _ => each i).trans (by decide : (∑ _ : Fin 5, 5) ≤ 40)
  · exact (ncard_le_ncard inter_subset_right finiteX).trans (small.trans (by decide))
  · intro i j ne x hx
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact Or.inr (hit j hx.1 hx.2)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact Or.inr (hit i hx.2 hx.1)
      | succ j => exact (disjoint_left.1 (apart (fun e => ne (congrArg Fin.succ e))) hx.1 hx.2).elim
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨a, fun j lt => (not_lt_of_ge (Fin.zero_le j) lt).elim⟩
    | succ i =>
      refine ⟨if i = 0 then a else b, ?_⟩
      intro j lt x hx
      induction j using Fin.cases with
      | zero =>
        rcases hit i hx.2 hx.1 with rfl | rfl
        · exact ite_eq_left (awhere i hx.1) |>.symm
        · exact ite_eq_right (fun e => (by decide : (0 : Fin 4) ≠ 2) (e.symm.trans (bwhere i hx.1))) |>.symm
      | succ j =>
        exact (disjoint_left.1 (apart (fun e => (ne_of_gt lt) (congrArg Fin.succ e))) hx.1 hx.2).elim
  · intro x
    by_cases onQ : x ∈ Q.vertexSet
    · by_cases hitP : ∃ j, x ∈ (P j).vertexSet
      · obtain ⟨j, hj⟩ := hitP
        have endpoint := hit j onQ hj
        refine Or.inr (Or.inr ⟨j.succ, 0, Or.inl endpoint, endpoint, ?_⟩)
        intro k hk
        induction k using Fin.cases with
        | zero => exact Or.inr rfl
        | succ k =>
          exact Or.inl (congrArg Fin.succ (by_contra fun ne => disjoint_left.1 (apart ne) hk hj))
      · refine Or.inr (Or.inl ⟨0, ?_⟩)
        intro k hk
        induction k using Fin.cases with
        | zero => rfl
        | succ j => exact (hitP ⟨j, hk⟩).elim
    · by_cases hitP : ∃ j, x ∈ (P j).vertexSet
      · obtain ⟨j, hj⟩ := hitP
        refine Or.inr (Or.inl ⟨j.succ, ?_⟩)
        intro k hk
        induction k using Fin.cases with
        | zero => exact (onQ hk).elim
        | succ k => exact congrArg Fin.succ (by_contra fun ne => disjoint_left.1 (apart ne) hk hj)
      · refine Or.inl ?_
        intro k
        induction k using Fin.cases with
        | zero => exact onQ
        | succ k => exact fun h => hitP ⟨k, h⟩
  · intro W E U f perm R path incidence meet
    obtain ⟨Ψ, orient', bar', clock⟩ : ∃ Ψ : CyclicPerm W, (Ψ = U.Ω ∨ Ψ = U.Ω.reverse) ∧
        Ψ.bar = U.Ω.bar ∧ ∀ l : List V, (∀ x ∈ l, x ∈ X) →
          (Ψ.IsClockwiseSeq (l.map f) ↔ Ω.IsClockwiseSeq l) := by
      rcases orientation with eq | eq
      · exact ⟨U.Ω, Or.inl rfl, rfl, eq.symm ▸ perm.clockwise⟩
      · exact ⟨U.Ω.reverse, Or.inr rfl, rfl, eq.symm ▸ perm.counterclockwise⟩
    have memBump (i : Fin 4) {x : V} (hx : x ∈ X) (hp : x ∈ (P i).vertexSet) :
        f x ∈ (R i.succ).vertexSet := by
      have h : f x ∈ (R i.succ).vertexSet ∩ f '' X := (incidence i.succ).symm ▸ mem_image_of_mem _ ⟨hp, hx⟩
      exact h.1
    refine Or.inr (Or.inr (Or.inr ⟨f ∘ u, f ∘ v, (fun i => R i.succ), R 0, f a, f b,
      Ψ, orient', (clock _ keep).2 cw, fun i => perm.bump (hu i) (hv i) (bump i) (path i.succ) (incidence i.succ),
      ?_, path 0, ?_, ?_, ?_⟩))
    · intro i j ne
      rw [disjoint_iff_inter_eq_empty, meet i.succ j.succ (fun e => ne (Fin.succ_injective _ e))]
      change f '' ((P i).vertexSet ∩ (P j).vertexSet) = ∅
      rw [disjoint_iff_inter_eq_empty.1 (apart ne), image_empty]
    · refine ⟨ha.1.imp (memBump 0 aX) ((perm.closedInterval bar bar' clock aX (hv 3) (hu 1)).2), ?_⟩
      rintro (e | e | e)
      exact ha.2 (Or.inl (perm.injective aX (hu 1) e))
      exact ha.2 (Or.inr (Or.inl (perm.injective aX (hv 0) e)))
      exact ha.2 (Or.inr (Or.inr (perm.injective aX (hv 3) e)))
    · refine ⟨hb.1.imp (memBump 2 bX) ((perm.closedInterval bar bar' clock bX (hv 1) (hu 3)).2), ?_⟩
      rintro (e | e | e)
      exact hb.2 (Or.inl (perm.injective bX (hv 1) e))
      exact hb.2 (Or.inr (Or.inl (perm.injective bX (hv 2) e)))
      exact hb.2 (Or.inr (Or.inr (perm.injective bX (hu 3) e)))
    · refine disjoint_left.2 ?_
      rintro z ⟨hz, notEnd⟩ hlegs
      obtain ⟨i, hi⟩ := mem_iUnion.1 hlegs
      have source : z ∈ f '' (Q.vertexSet ∩ (P i).vertexSet) :=
        meet 0 i.succ (Ne.symm (Fin.succ_ne_zero i)) ▸ ⟨hz, hi⟩
      obtain ⟨x, hx, rfl⟩ := source
      exact notEnd ((hit i hx.1 hx.2).imp (congrArg f) (congrArg f))

/-- Register all four types of society obstruction as replayable
path forests with the same uniform bounds. -/
theorem receiver_obstruction_paths {S : Society V E} (h : HasSocietyObstruction S) :
    Nonempty (ReceiverObstructionPaths S) := by
  rcases h with turtle | three | gridlet | doublecross
  · exact receiver_turtle_obstruction_paths turtle
  · exact receiver_three_crossed_obstruction_paths three
  · exact receiver_gridlet_obstruction_paths gridlet
  · exact receiver_doublecross_obstruction_paths doublecross

end Paper2.HighTangle
