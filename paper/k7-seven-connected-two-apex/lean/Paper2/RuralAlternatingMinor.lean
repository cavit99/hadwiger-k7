module

public import Paper2.RuralCycleCuts
public import Paper2.ClawEuler

/-! A planar facial fan excludes alternating connections across its
rim. The obstruction is a literal five-clique minor in the fan graph. -/

@[expose] public section

namespace Paper2.RuralStrip

open Set SimpleGraph

variable {V : Type} {J : SimpleGraph V} {v : V}

def rimEnumeration {c : J.Walk v v} (hc : c.IsCycle) : Fin c.length ↪ V :=
  ⟨fun i => c.getVert i.val,fun i j he => Fin.ext
    (hc.getVert_injOn' (show i.val ≤ c.length-1 by have := i.isLt; omega)
      (show j.val ≤ c.length-1 by have := j.isLt; omega) he)⟩

theorem rimEnumeration_range {c : J.Walk v v} (hc : c.IsCycle) :
    range (rimEnumeration hc) = walkVertices c := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact c.getVert_mem_support i.val
  · intro hx
    obtain ⟨i,hi,hl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hl' : i < c.length
    · exact ⟨⟨i,hl'⟩,hi⟩
    · have he : i = c.length := by omega
      refine ⟨⟨0,Walk.not_nil_iff_lt_length.mp hc.not_nil⟩,?_⟩
      change c.getVert 0 = x
      rw [he,Walk.getVert_length] at hi
      exact c.getVert_zero.trans hi

namespace FourRimArcs

def next (i : Fin 4) : Fin 4 := ⟨(i.val + 1) % 4, by omega⟩

theorem next_val {i : Fin 4} (h : i.val < 3) : (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt (by omega)

def region (pos : Fin 4 → ℕ) (i : Fin 4) (k : ℕ) : Prop :=
  if i.val < 3 then pos i ≤ k ∧ k < pos (next i) else pos i ≤ k ∨ k < pos (next i)

theorem no_intersection {pos : Fin 4 → ℕ} (order : StrictMono pos)
    {i j : Fin 4} (hij : i ≠ j) {k : ℕ} (hi : region pos i k) (hj : region pos j k) : False := by
  have step {i j : Fin 4} (h : i < j) (hi : region pos i k) (hj : region pos j k) : False := by
    have h₀ : i.val < 3 := by have := j.isLt; change i.val < j.val at h; omega
    have next_le : next i ≤ j := by
      change (next i).val ≤ j.val
      rw [next_val h₀]
      exact h
    rw [region,ite_eq_left h₀] at hi
    by_cases h₁ : j.val < 3
    · rw [region,ite_eq_left h₁] at hj
      exact (not_lt_of_ge (order.monotone next_le)) (hj.1.trans_lt hi.2)
    · rw [region,ite_eq_right h₁] at hj
      rcases hj with hj | hj
      · exact (not_lt_of_ge (order.monotone next_le)) (hj.trans_lt hi.2)
      · have hn : next j = 0 := Fin.ext (by change (j.val+1)%4=0; have := j.isLt; omega)
        have hlt : k < pos 0 := hn ▸ hj
        exact (not_lt_of_ge (order.monotone (Fin.zero_le i))) (hi.1.trans_lt hlt)
  rcases lt_or_gt_of_ne hij with h | h
  · exact step h hi hj
  · exact step h hj hi

def bag {c : J.Walk v v} (hc : c.IsCycle) (pos : Fin 4 → ℕ) (i : Fin 4) : Set V :=
  rimEnumeration hc '' {k : Fin c.length | region pos i k.val}

theorem bag_within {c : J.Walk v v} (hc : c.IsCycle) (pos : Fin 4 → ℕ) (i : Fin 4) :
    bag hc pos i ⊆ walkVertices c := by
  rw [← rimEnumeration_range hc]
  exact Set.image_subset_range _ _

theorem origin {c : J.Walk v v} (hc : c.IsCycle) (pos : Fin 4 → ℕ)
    (order : StrictMono pos) (valid : ∀ i, pos i < c.length) (i : Fin 4) :
    c.getVert (pos i) ∈ bag hc pos i := by
  refine ⟨⟨pos i,valid i⟩,?_,rfl⟩
  change region pos i (pos i)
  by_cases h : i.val < 3
  · rw [region,ite_eq_left h]
    have hn : i < next i := by change i.val < (next i).val; rw [next_val h]; omega
    exact ⟨le_rfl,order hn⟩
  · rw [region,ite_eq_right h]
    exact Or.inl le_rfl

theorem bags_disjoint {c : J.Walk v v} (hc : c.IsCycle) {pos : Fin 4 → ℕ} (order : StrictMono pos) :
    Pairwise (fun i j => Disjoint (bag hc pos i) (bag hc pos j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  obtain rfl := (rimEnumeration hc).injective he
  exact no_intersection order ne ha hb

theorem bag_connected {c : J.Walk v v} (hc : c.IsCycle) (pos : Fin 4 → ℕ)
    (order : StrictMono pos) (valid : ∀ i, pos i < c.length) (i : Fin 4) :
    (J.induce (bag hc pos i)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨c.getVert (pos i),origin hc pos order valid i⟩,?_⟩
  rintro ⟨x,⟨k,hk,rfl⟩⟩
  let left : bag hc pos i := ⟨c.getVert (pos i),origin hc pos order valid i⟩
  let right : bag hc pos i := ⟨c.getVert k.val, ⟨k,hk,rfl⟩⟩
  change (J.induce (bag hc pos i)).Reachable left right
  change region pos i k.val at hk
  have reach (P : J.Walk (c.getVert (pos i)) (c.getVert k.val))
      (sub : walkVertices P ⊆ bag hc pos i) : (J.induce (bag hc pos i)).Reachable left right :=
    (P.induce (bag hc pos i) (fun _ h => sub h)).reachable
  by_cases hi : i.val < 3
  · rw [region,ite_eq_left hi] at hk
    apply reach (walkInterval c _ _ hk.1)
    intro y hy
    obtain ⟨l,hl₁,hl₂,rfl⟩ := walkInterval_support c _ _ _ hy
    refine ⟨⟨l,hl₂.trans_lt k.isLt⟩,?_,rfl⟩
    change region pos i l
    rw [region,ite_eq_left hi]
    exact ⟨hl₁,hl₂.trans_lt hk.2⟩
  · rw [region,ite_eq_right hi] at hk
    rcases hk with hk | hk
    · apply reach (walkInterval c _ _ hk)
      intro y hy
      obtain ⟨l,hl₁,hl₂,rfl⟩ := walkInterval_support c _ _ _ hy
      refine ⟨⟨l,hl₂.trans_lt k.isLt⟩,?_,rfl⟩
      change region pos i l
      rw [region,ite_eq_right hi]
      exact Or.inl hl₁
    · apply reach (cycleWrap c k.val (pos i))
      intro y hy
      rcases ((c.drop (pos i)).mem_support_append_iff (c.take k.val)).mp hy with hz | hz
      · obtain ⟨l,hEq,hl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        rw [Walk.drop_getVert] at hEq
        have bound : pos i + l ≤ c.length := by rw [Walk.drop_length] at hl; have := valid i; omega
        by_cases hLast : pos i+l = c.length
        · have he : c.getVert 0 = y := (c.getVert_zero.trans c.getVert_length.symm).trans
            ((congrArg c.getVert hLast).symm.trans hEq)
          refine ⟨⟨0,Walk.not_nil_iff_lt_length.mp hc.not_nil⟩,?_,he⟩
          change region pos i 0
          rw [region,ite_eq_right hi]
          exact Or.inr (Nat.zero_le _ |>.trans_lt hk)
        · refine ⟨⟨pos i+l,lt_of_le_of_ne bound hLast⟩,?_,hEq⟩
          change region pos i (pos i+l)
          rw [region,ite_eq_right hi]
          exact Or.inl (Nat.le_add_right _ _)
      · obtain ⟨l,hEq,hl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        rw [Walk.take_getVert, Nat.min_eq_right (by rw [Walk.take_length] at hl; exact hl.trans (Nat.min_le_left _ _))] at hEq
        have bound : l ≤ k.val := by rw [Walk.take_length] at hl; exact hl.trans (Nat.min_le_left _ _)
        refine ⟨⟨l,bound.trans_lt k.isLt⟩,?_,hEq⟩
        change region pos i l
        rw [region,ite_eq_right hi]
        exact Or.inr (bound.trans_lt hk)

theorem contact_next {c : J.Walk v v} (hc : c.IsCycle) (pos : Fin 4 → ℕ)
    (order : StrictMono pos) (valid : ∀ i, pos i < c.length) (i : Fin 4) :
    ∃ x ∈ bag hc pos i, ∃ y ∈ bag hc pos (next i), J.Adj x y := by
  have nextIn := origin hc pos order valid (next i)
  by_cases hi : i.val < 3
  · have hgt : pos i < pos (next i) := order (by change i.val < (next i).val; rw [next_val hi]; omega)
    let k := pos (next i) - 1
    have hk : k < c.length := by have := valid (next i); omega
    refine ⟨c.getVert k,⟨⟨k,hk⟩,?_,rfl⟩,c.getVert (pos (next i)),nextIn,?_⟩
    · change region pos i k
      rw [region,ite_eq_left hi]
      exact ⟨by omega,by omega⟩
    · simpa only [show k+1 = pos (next i) by omega] using c.adj_getVert_succ hk
  · by_cases hp : 0 < pos (next i)
    · let k := pos (next i)-1
      have hk : k < c.length := by have := valid (next i); omega
      refine ⟨c.getVert k,⟨⟨k,hk⟩,?_,rfl⟩,c.getVert (pos (next i)),nextIn,?_⟩
      · change region pos i k
        rw [region,ite_eq_right hi]
        exact Or.inr (by omega)
      · simpa only [show k+1 = pos (next i) by omega] using c.adj_getVert_succ hk
    · let k := c.length-1
      have hlen := Walk.not_nil_iff_lt_length.mp hc.not_nil
      have hk : k < c.length := by omega
      refine ⟨c.getVert k,⟨⟨k,hk⟩,?_,rfl⟩,c.getVert (pos (next i)),nextIn,?_⟩
      · change region pos i k
        rw [region,ite_eq_right hi]
        exact Or.inl (by have := valid i; omega)
      · simpa only [show k+1 = c.length by omega,show pos (next i) = 0 by omega,
          Walk.getVert_length,Walk.getVert_zero] using c.adj_getVert_succ hk

end FourRimArcs

/-- The internal vertices of a connection between two rim points.
The starting point is included to retain connectedness even for a
single-edge chord. -/
structure RimChord (J : SimpleGraph V) (rim : Set V) (a b : V) where
  extra : Set V
  outside : Disjoint extra rim
  connected : (J.induce (insert a extra)).Connected
  contact : ∃ x ∈ insert a extra, J.Adj x b
  reverseConnected : (J.induce (insert b extra)).Connected
  reverseContact : ∃ x ∈ insert b extra, J.Adj x a

theorem singleton_induce_connected (J : SimpleGraph V) (x : V) :
    (J.induce ({x} : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨x,rfl⟩,?_⟩
  intro y
  obtain rfl : y = ⟨x,rfl⟩ := Subtype.ext y.property
  exact Reachable.rfl

def RimChord.of_edge {rim : Set V} {a b : V} (h : J.Adj a b) : RimChord J rim a b :=
  ⟨∅,by simp,by rw [insert_empty_eq]; exact singleton_induce_connected J a,⟨a,Or.inl rfl,h⟩,
    by rw [insert_empty_eq]; exact singleton_induce_connected J b,⟨b,Or.inl rfl,h.symm⟩⟩

def RimChord.reverse {rim : Set V} {a b : V} (P : RimChord J rim a b) : RimChord J rim b a :=
  ⟨P.extra,P.outside,P.reverseConnected,P.reverseContact,P.connected,P.contact⟩

theorem RimChord.extend_bag {rim B : Set V} {a b : V} (P : RimChord J rim a b)
    (ha : a ∈ B) (hB : (J.induce B).Connected) :
    (J.induce (B ∪ P.extra)).Connected := by
  have he : B ∪ P.extra = B ∪ insert a P.extra := by
    ext x
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl ha
      · exact Or.inr h
  exact he.symm ▸ J.induce_union_connected hB.preconnected P.connected.preconnected ⟨a,ha,Or.inl rfl⟩

/-- Add the fan tip as the fifth branch to a four-clique minor whose
four bags each retain an actual rim vertex. -/
theorem add_facial_tip {rim : Set V} (M : MinorModel (clique 4) J)
    (roots : ∀ i, ∃ x ∈ M.bag i, x ∈ rim) :
    IsMinor (clique 5) (ClawAugmentation.exteriorFan J rim) := by
  let F := ClawAugmentation.exteriorFan J rim
  let tip : V ⊕ Unit := .inr ()
  let f : V → V ⊕ Unit := Sum.inl
  let bag : Fin 5 → Set (V ⊕ Unit) := Fin.lastCases {tip} (fun i => f '' M.bag i)
  have tipBag : bag (Fin.last 4) = {tip} :=
    @Fin.lastCases_last 4 (fun _ => Set (V ⊕ Unit)) _ _
  have realBag (i : Fin 4) : bag i.castSucc = f '' M.bag i :=
    @Fin.lastCases_castSucc 4 (fun _ => Set (V ⊕ Unit)) _ _ i
  refine ⟨⟨bag,?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [tipBag]; exact singleton_induce_connected F tip
    | cast i =>
      let incl : J.induce (M.bag i) →g F.induce (f '' M.bag i) :=
        ⟨fun x => ⟨f x.val,mem_image_of_mem _ x.property⟩,fun h => h⟩
      obtain ⟨x,hx,_⟩ := roots i
      rw [realBag]
      apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨incl ⟨x,hx⟩,?_⟩
      rintro ⟨y,⟨z,hz,rfl⟩⟩
      exact ((M.connected i).preconnected ⟨x,hx⟩ ⟨z,hz⟩).map incl
  · intro i j ne
    apply Set.disjoint_left.mpr
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [tipBag,realBag]
    · exact (ne rfl).elim
    · rintro y rfl ⟨w,_,he⟩
      change Sum.inl w = Sum.inr () at he
      cases he
    · rintro y ⟨w,_,rfl⟩ he
      change Sum.inl w = Sum.inr () at he
      cases he
    · rintro y ⟨u,hu,rfl⟩ ⟨w,hw,he⟩
      obtain rfl := Sum.inl_injective he
      exact Set.disjoint_left.mp (M.disjoint (fun h => ne (congrArg Fin.castSucc h))) hu hw
  · intro i j e
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [tipBag,realBag]
    · exact (e.ne rfl).elim
    · obtain ⟨u,hu,hr⟩ := roots _
      exact ⟨tip,rfl,f u,⟨u,hu,rfl⟩,hr⟩
    · obtain ⟨u,hu,hr⟩ := roots _
      exact ⟨f u,⟨u,hu,rfl⟩,tip,rfl,hr⟩
    · have ne : _ ≠ _ := fun h => e.ne (congrArg Fin.castSucc h)
      obtain ⟨u,hu,w,hw,he⟩ := M.contact (show (clique 4).Adj _ _ from ne)
      exact ⟨f u,⟨u,hu,rfl⟩,f w,⟨w,hw,rfl⟩,he⟩

/-- The four rim arcs supply the cycle edges, and the two chord
supports belong to the first two bags. -/
theorem alternating_rim_has_k5 {c : J.Walk v v} (hc : c.IsCycle) (pos : Fin 4 → ℕ)
    (order : StrictMono pos) (valid : ∀ i, pos i < c.length)
    (P : RimChord J (walkVertices c) (c.getVert (pos 0)) (c.getVert (pos 2)))
    (Q : RimChord J (walkVertices c) (c.getVert (pos 1)) (c.getVert (pos 3)))
    (separate : Disjoint P.extra Q.extra) :
    IsMinor (clique 5) (ClawAugmentation.exteriorFan J (walkVertices c)) := by
  classical
  let B := FourRimArcs.bag hc pos
  let D (i : Fin 4) := if i = 0 then P.extra else if i = 1 then Q.extra else ∅
  let T (i : Fin 4) := B i ∪ D i
  have roots (i : Fin 4) : c.getVert (pos i) ∈ B i := FourRimArcs.origin hc pos order valid i
  have dOutside (i j : Fin 4) : Disjoint (D i) (B j) := by
    by_cases hi : i = 0
    · simpa only [D,ite_eq_left hi] using P.outside.mono_right (FourRimArcs.bag_within hc pos j)
    · by_cases hi' : i = 1
      · simpa [D,hi,hi'] using Q.outside.mono_right (FourRimArcs.bag_within hc pos j)
      · simp [D,hi,hi']
  have dDisj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j ne
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => ne (hi.trans h.symm)
      by_cases hj' : j = 1
      · simpa only [D,ite_eq_left hi,ite_eq_right hj,ite_eq_left hj'] using separate
      · simp [D,hj,hj']
    · by_cases hi' : i = 1
      · have hj' : j ≠ 1 := fun h => ne (hi'.trans h.symm)
        by_cases hj : j = 0
        · simpa only [D,ite_eq_right hi,ite_eq_left hi',ite_eq_left hj] using separate.symm
        · simp [D,hi',hj,hj']
      · simp [D,hi,hi']
  let C (i j : Fin 4) := ∃ x ∈ T i, ∃ y ∈ T j, J.Adj x y
  have Csymm {i j} : C i j → C j i := by
    rintro ⟨x,hx,y,hy,e⟩
    exact ⟨y,hy,x,hx,e.symm⟩
  have ringContact (i : Fin 4) : C i (FourRimArcs.next i) := by
    obtain ⟨x,hx,y,hy,e⟩ := FourRimArcs.contact_next hc pos order valid i
    exact ⟨x,Or.inl hx,y,Or.inl hy,e⟩
  have e02 : C 0 2 := by
    obtain ⟨x,hx,he⟩ := P.contact
    exact ⟨x,hx.elim (fun e => Or.inl (e.symm ▸ roots 0)) (fun h => Or.inr (by simpa [D] using h)),
      _,Or.inl (roots 2),he⟩
  have e13 : C 1 3 := by
    obtain ⟨x,hx,he⟩ := Q.contact
    exact ⟨x,hx.elim (fun e => Or.inl (e.symm ▸ roots 1)) (fun h => Or.inr (by simpa [D] using h)),
      _,Or.inl (roots 3),he⟩
  have contacts (i j : Fin 4) (h : i ≠ j) : C i j := by
    fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact ringContact _
    | exact Csymm (ringContact _)
    | exact e02
    | exact Csymm e02
    | exact e13
    | exact Csymm e13
  let M : MinorModel (clique 4) J := {
    bag := T
    connected := by
      intro i
      have hc' := FourRimArcs.bag_connected hc pos order valid i
      change (J.induce (T i)).Connected
      by_cases hi : i = 0
      · subst i
        simpa [T,D] using P.extend_bag (roots 0) hc'
      · by_cases hj : i = 1
        · subst i
          simpa [T,D] using Q.extend_bag (roots 1) hc'
        · have hempty : D i = ∅ := by
            unfold D
            rw [ite_eq_right hi,ite_eq_right hj]
          change (J.induce (B i ∪ D i)).Connected
          rw [hempty, Set.union_empty]
          exact hc'
    disjoint := by
      intro i j ne
      simp only [T,Set.disjoint_union_left,Set.disjoint_union_right]
      exact ⟨⟨FourRimArcs.bags_disjoint hc order ne,dOutside i j⟩,⟨(dOutside j i).symm,dDisj ne⟩⟩
    contact := fun {i j} h => contacts i j h.ne }
  exact add_facial_tip M (fun i => ⟨_,Or.inl (roots i),c.getVert_mem_support (pos i)⟩)

end Paper2.RuralStrip
