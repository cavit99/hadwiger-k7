module

public import Paper2.ReturnArms

/-! Literal edge support of the Return Lemma. An edge outside both
enlarged ends must belong to one unprotected rail's middle segment. -/

@[expose] public section

namespace Paper2

open GraphMinor Set SimpleGraph

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q m : ℕ}
variable (D : RailDecomp G q m)

theorem route_edges {a b : Fin m} (hab : a ≤ b) (r : Fin q) :
    (D.route hab r).edges =
      ((D.rail r).walk.edges.drop (D.position r a)).take (D.position r b - D.position r a) := by
  simp only [route, Walk.edges_copy, Walk.edges_take, Walk.edges_drop]

theorem route_edge_position {a b : Fin m} (hab : a ≤ b) (r : Fin q)
    {e : Sym2 V} (he : e ∈ (D.route hab r).edges) :
    ∃ (k : ℕ) (hk : k < (D.rail r).walk.edges.length),
      D.position r a ≤ k ∧ k < D.position r b ∧ (D.rail r).walk.edges[k] = e := by
  classical
  rw [D.route_edges hab r] at he
  obtain ⟨i, hi, hE⟩ := List.mem_iff_getElem.mp he
  have hLen : D.position r b ≤ (D.rail r).walk.edges.length := by
    rw [Walk.length_edges]
    exact D.position_le_length r b
  have hi' : i < D.position r b - D.position r a := by
    have := List.length_take_le (l := (D.rail r).walk.edges.drop (D.position r a))
      (i := D.position r b - D.position r a)
    omega
  have hPos : D.position r a ≤ D.position r b := D.ordered r hab
  refine ⟨D.position r a + i, by omega, by omega, by omega, ?_⟩
  simpa only [List.getElem_take, List.getElem_drop] using hE

theorem edge_mem_route_of_position {a b : Fin m} (hab : a ≤ b) (r : Fin q)
    {k : ℕ} (hka : D.position r a ≤ k) (hkb : k < D.position r b)
    (hk : k < (D.rail r).walk.edges.length) :
    (D.rail r).walk.edges[k] ∈ (D.route hab r).edges := by
  rw [D.route_edges hab r, List.mem_iff_getElem]
  refine ⟨k - D.position r a, ?_, ?_⟩
  · rw [List.length_take, List.length_drop, Nat.lt_min]
    exact ⟨by omega, by omega⟩
  · simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hka]

theorem route_edges_mono {a b c d : Fin m} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : a ≤ c) (hb : d ≤ b) (r : Fin q) {e : Sym2 V}
    (he : e ∈ (D.route hcd r).edges) : e ∈ (D.route hab r).edges := by
  classical
  obtain ⟨k, hk, hkc, hkd, rfl⟩ := D.route_edge_position hcd r he
  exact D.edge_mem_route_of_position hab r ((D.ordered r ha).trans hkc)
    (hkd.trans_le (D.ordered r hb)) hk

theorem route_edges_union {a b c : Fin m} (hab : a ≤ b) (hbc : b ≤ c) (r : Fin q) :
    (D.route (hab.trans hbc) r).edgeSet =
      (D.route hab r).edgeSet ∪ (D.route hbc r).edgeSet := by
  apply Set.Subset.antisymm
  · intro e he
    obtain ⟨k, hk, hka, hkc, rfl⟩ := D.route_edge_position (hab.trans hbc) r he
    by_cases hkb : k < D.position r b
    · exact Or.inl (D.edge_mem_route_of_position hab r hka hkb hk)
    · exact Or.inr (D.edge_mem_route_of_position hbc r (le_of_not_gt hkb) hkc hk)
  · exact Set.union_subset
      (fun _ he => D.route_edges_mono (hab.trans hbc) hab le_rfl hbc r he)
      (fun _ he => D.route_edges_mono (hab.trans hbc) hbc hab le_rfl r he)

end RailDecomp

namespace ReturnFrame

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}
variable {D : RailDecomp G q (n + 1)} (F : ReturnFrame q (n + 1))
variable {held nominated : Set (Fin q)} {deleted : Set V}

theorem Contact.railArm_edges (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) :
    (t.railArm F s i).edgeSet = (D.route (t.armBounds_le F s i) t.label).edgeSet := by
  have edge_eq {a b c d : Fin (n + 1)} (hab : a ≤ b) (hcd : c ≤ d)
      (ha : a = c) (hb : b = d) :
      (D.route hab t.label).edgeSet = (D.route hcd t.label).edgeSet := by
    subst c
    subst d
    rfl
  unfold Contact.railArm Contact.vertex
  by_cases h : t.position F s ≤ t.tipIndex F s i
  · rw [dite_eq_left h]
    exact edge_eq h (t.armBounds_le F s i) (min_eq_left h).symm (max_eq_right h).symm
  · rw [dite_eq_right h]
    have he : t.tipIndex F s i ≤ t.position F s := le_of_not_ge h
    have hSupport := edge_eq he (t.armBounds_le F s i) (min_eq_right he).symm (max_eq_left he).symm
    ext e
    change e ∈ (D.route he t.label).reverse.edges ↔ e ∈ (D.route (t.armBounds_le F s i) t.label).edges
    rw [Walk.edges_reverse, List.mem_reverse]
    exact Set.ext_iff.mp hSupport e

/-- The edges allowed by the Return Lemma, before applying its vertex
deletion restrictions. -/
def EdgeInReturn (F : ReturnFrame q (n + 1)) (D : RailDecomp G q (n + 1)) (held : Set (Fin q))
    (x y : V) : Prop :=
  (x ∈ D.cuts.left F.innerLeft ∧ y ∈ D.cuts.left F.innerLeft) ∨
    (x ∈ D.cuts.right F.innerRight ∧ y ∈ D.cuts.right F.innerRight) ∨
    ∃ r ∉ held, s(x, y) ∈ (D.route F.middleOrder r).edges

theorem EdgeInReturn.symm {x y : V} (h : F.EdgeInReturn D held x y) : F.EdgeInReturn D held y x := by
  rcases h with h | h | ⟨r, hr, he⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr ⟨r, hr, Sym2.eq_swap ▸ he⟩)

def returnSupportGraph (F : ReturnFrame q (n + 1)) (D : RailDecomp G q (n + 1))
    (held nominated : Set (Fin q)) (deleted : Set V) : SimpleGraph V where
  Adj x y := (returnGraph G (F.retainedVertices D held nominated deleted)).Adj x y ∧
    F.EdgeInReturn D held x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem returnSupportGraph_le : F.returnSupportGraph D held nominated deleted ≤ G :=
  fun _ _ h => h.1.1

theorem Contact.railArm_edge_scope (s : Bool) (i : Fin q) (t : Contact D held nominated deleted)
    {u v : V} (he : s(u, v) ∈ (t.railArm F s i).edges) : F.EdgeInReturn D held u v := by
  change s(u, v) ∈ (t.railArm F s i).edgeSet at he
  rw [t.railArm_edges] at he
  let a := t.armLower F s i
  let b := t.armUpper F s i
  let hab : a ≤ b := t.armBounds_le F s i
  change s(u, v) ∈ (D.route hab t.label).edges at he
  have left {a b : Fin (n + 1)} (hab : a ≤ b) (hb : b ≤ F.innerLeft) (r : Fin q)
      (he : s(u, v) ∈ (D.route hab r).edges) : F.EdgeInReturn D held u v := by
    have leftIn (x : V) (hx : x ∈ (D.route hab r).support) : x ∈ D.cuts.left F.innerLeft :=
      D.cuts.left_mono hb (D.route_in_slab hab r hx).2
    exact Or.inl ⟨leftIn u ((D.route hab r).fst_mem_support_of_mem_edges he),
      leftIn v ((D.route hab r).snd_mem_support_of_mem_edges he)⟩
  have right {a b : Fin (n + 1)} (hab : a ≤ b) (ha : F.innerRight ≤ a) (r : Fin q)
      (he : s(u, v) ∈ (D.route hab r).edges) : F.EdgeInReturn D held u v := by
    have rightIn (x : V) (hx : x ∈ (D.route hab r).support) : x ∈ D.cuts.right F.innerRight :=
      D.cuts.right_anti ha (D.route_in_slab hab r hx).1
    exact Or.inr (Or.inl ⟨rightIn u ((D.route hab r).fst_mem_support_of_mem_edges he),
      rightIn v ((D.route hab r).snd_mem_support_of_mem_edges he)⟩)
  have hEvenL : F.evenFinish false i < F.innerLeft := F.after_even false i
  have hEvenR : F.innerRight < F.evenStart true i := F.before_even true i
  cases t with
  | stationary r _ _ =>
    have hIdx : a = b := rfl
    have hLen : (D.route hab r).edges.length = 0 := by
      rw [Walk.length_edges, D.route_length]
      simp only [hIdx, Nat.sub_self]
    have he' : s(u, v) ∈ (D.route hab r).edges := he
    rw [List.length_eq_zero_iff.mp hLen] at he'
    exact (List.not_mem_nil he').elim
  | outside r hr =>
    cases s
    · have hb : b ≤ F.innerLeft := by
        have ho : F.outerLeft < F.evenStart false i := F.before_even false i
        simp [b, Contact.armUpper, Contact.position, Contact.tipIndex, ReturnFrame.outside, max_eq_right ho.le]
        exact ((F.even_nonempty false i).trans hEvenL).le
      exact left hab hb r he
    · have ha : F.innerRight ≤ a := by
        have ho : F.evenFinish true i < F.outerRight := F.after_even true i
        simp [a, Contact.armLower, Contact.position, Contact.tipIndex, ReturnFrame.outside, min_eq_right ho.le]
        exact (hEvenR.trans (F.even_nonempty true i)).le
      exact right hab ha r he
  | nominated r hr =>
    cases s
    · have hb : b = F.innerLeft := by
        simp [b, Contact.armUpper, Contact.position, Contact.tipIndex, inside, max_eq_left hEvenL.le]
      exact left hab hb.le r he
    · have ha : a = F.innerRight := by
        simp [a, Contact.armLower, Contact.position, Contact.tipIndex, inside, min_eq_left hEvenR.le]
      exact right hab ha.ge r he
  | middle r hr hKeep =>
    cases s
    · have ha : a = F.evenFinish false i := by
        simp [a, Contact.armLower, Contact.position, Contact.tipIndex,
          min_eq_right (hEvenL.trans F.before_middle).le]
      have hb : b = F.middle := by
        simp [b, Contact.armUpper, Contact.position, Contact.tipIndex,
          max_eq_left (hEvenL.trans F.before_middle).le]
      have he' : s(u, v) ∈ (D.route (hEvenL.le.trans F.middleOrder) r).edgeSet :=
        D.route_edges_mono _ hab ha.ge (hb.trans_le F.after_middle.le) r he
      rw [D.route_edges_union hEvenL.le F.middleOrder r] at he'
      exact he'.elim (fun he => left hEvenL.le le_rfl r he)
        (fun he => Or.inr (Or.inr ⟨r, hKeep, he⟩))
    · have ha : a = F.middle := by
        simp [a, Contact.armLower, Contact.position, Contact.tipIndex,
          min_eq_left (F.after_middle.trans hEvenR).le]
      have hb : b = F.evenStart true i := by
        simp [b, Contact.armUpper, Contact.position, Contact.tipIndex,
          max_eq_right (F.after_middle.trans hEvenR).le]
      have he' : s(u, v) ∈ (D.route (F.middleOrder.trans hEvenR.le) r).edgeSet :=
        D.route_edges_mono _ hab (F.before_middle.le.trans_eq ha.symm) hb.le r he
      rw [D.route_edges_union F.middleOrder hEvenR.le r] at he'
      exact he'.elim (fun he => Or.inr (Or.inr ⟨r, hKeep, he⟩))
        (fun he => right hEvenR.le le_rfl r he)

/-- Lemma 5.5 with both its vertex exclusions and its literal allowed
edges. The two paths use only the enlarged end graphs and actual edges
of the unprotected middle segments. -/
theorem linkage_exact [Finite V] (hG : IsSevenConnected G) (h : D.Homogeneous)
    (hHeld : held ⊆ D.movingRails) (hNom : nominated ⊆ held) (hNomSize : nominated.ncard = 2)
    (hDeleted : deleted ⊆ D.stationaryVertices) (budget : deleted.ncard + held.ncard + 2 ≤ 7) :
    HasDisjointPaths (F.returnSupportGraph D held nominated deleted)
      (F.nominatedVertices D nominated false) (F.nominatedVertices D nominated true) 2 := by
  have left {j : Fin (n + 1)} (hj : j < F.innerLeft) {x y : V} (he : G.Adj x y)
      (hx : x ∈ D.cuts.left j) (hy : y ∈ D.cuts.left j)
      (hxD : x ∉ deleted) (hyD : y ∉ deleted) :
      (F.returnSupportGraph D held nominated deleted).Adj x y := by
    refine ⟨⟨he, F.retain_left D h hHeld hj hx hxD, F.retain_left D h hHeld hj hy hyD⟩, Or.inl ?_⟩
    exact ⟨D.cuts.left_mono hj.le hx, D.cuts.left_mono hj.le hy⟩
  have right {j : Fin (n + 1)} (hj : F.innerRight < j) {x y : V} (he : G.Adj x y)
      (hx : x ∈ D.cuts.right j) (hy : y ∈ D.cuts.right j)
      (hxD : x ∉ deleted) (hyD : y ∉ deleted) :
      (F.returnSupportGraph D held nominated deleted).Adj x y := by
    refine ⟨⟨he, F.retain_right D h hHeld hj hx hxD, F.retain_right D h hHeld hj hy hyD⟩, Or.inr (Or.inl ?_)⟩
    exact ⟨D.cuts.right_anti hj.le hx, D.cuts.right_anti hj.le hy⟩
  have arms : F.Arms D held nominated deleted (F.returnSupportGraph D held nominated deleted) := by
    refine F.railArmsIn D h hHeld hNom hDeleted (fun s i t e => ?_)
    induction e using Sym2.inductionOn with
    | hf u v =>
      intro he
      let p := t.railArm F s i
      have kept := t.railArm_retained D F h hHeld hNom hDeleted s i
      exact ⟨⟨p.edges_subset_edgeSet he, kept (p.fst_mem_support_of_mem_edges he),
        kept (p.snd_mem_support_of_mem_edges he)⟩, t.railArm_edge_scope F s i he⟩
  apply F.linkage_with_arms D held nominated deleted hG h (hNom.trans hHeld) hNomSize hDeleted budget arms
  · intro s x y hxy
    have hxD : x ∉ deleted := fun hd => hxy.2.1.2 (Or.inl hd)
    have hyD : y ∉ deleted := fun hd => hxy.2.2.2 (Or.inl hd)
    cases s
    · exact left F.left_order hxy.1 hxy.2.1.1 hxy.2.2.1 hxD hyD
    · exact right F.right_order hxy.1 hxy.2.1.1 hxy.2.2.1 hxD hyD
  · intro s i x y hxy
    cases s
    · have he : F.evenFinish false i < F.innerLeft := F.after_even false i
      exact left he hxy.1 hxy.2.1.1.2 hxy.2.2.1.2 hxy.2.1.2 hxy.2.2.2
    · have he : F.innerRight < F.evenStart true i := F.before_even true i
      exact right he hxy.1 hxy.2.1.1.1 hxy.2.2.1.1 hxy.2.1.2 hxy.2.2.2

end ReturnFrame

end Paper2
