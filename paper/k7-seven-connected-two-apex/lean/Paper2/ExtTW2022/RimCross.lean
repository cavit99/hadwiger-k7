module

public import Paper2.ExtTW2022.RimCycleDrawing
public import Paper2.ExtTW2022.TwoPaths
public import Paper2.ExtTW2022.OrderOne
public import Paper2.ExtTW2022.VortexFreeSide
import GraphMinor.Compute.Bridge13
import all GraphMinor.HP25.Society
import Mathlib.Data.Fin.VecNotation

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- Extract the two disjoint simple-graph walks from a Graph Minors IX
society cross. The walks preserve the four endpoints. -/
theorem exists_cross_walks {V : Type} [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (h : ∃ P Q, (simpleGraphSociety G Ω).IsCross P Q) :
    ∃ a c b d : V, ∃ p : G.Walk a c, ∃ q : G.Walk b d,
      p.IsPath ∧ q.IsPath ∧ Disjoint (twWalkVertices p) (twWalkVertices q) ∧ Ω.Crosses a c b d := by
  obtain ⟨P, Q, hdisj, a, c, b, d, ⟨hP, _, _, _⟩, ⟨hQ, _, _, _⟩, hCross⟩ := h
  obtain ⟨hP, p, hp, hVP, _⟩ := hP
  obtain ⟨hQ, q, hq, hVQ, _⟩ := hQ
  change P ≤ Graph.ofSimpleGraph G at hP
  change Q ≤ Graph.ofSimpleGraph G at hQ
  obtain ⟨p', hp', _⟩ := exists_walk_up_of_le hP p
  obtain ⟨q', hq', _⟩ := exists_walk_up_of_le hQ q
  have hpSimple : p'.IsSimple := by unfold GraphWalk.IsSimple; rw [hp']; exact hp
  have hqSimple : q'.IsSimple := by unfold GraphWalk.IsSimple; rw [hq']; exact hq
  refine ⟨a, c, b, d, p'.toSimpleGraphWalk, q'.toSimpleGraphWalk,
    GraphWalk.isPath_toSimpleGraphWalk hpSimple, GraphWalk.isPath_toSimpleGraphWalk hqSimple,
    Set.disjoint_left.mpr fun x hxP hxQ => ?_, hCross⟩
  change x ∈ p'.toSimpleGraphWalk.support at hxP
  change x ∈ q'.toSimpleGraphWalk.support at hxQ
  rw [p'.support_toSimpleGraphWalk, hp'] at hxP
  rw [q'.support_toSimpleGraphWalk, hq'] at hxQ
  exact Set.disjoint_left.mp hdisj (by rw [hVP]; exact hxP) (by rw [hVQ]; exact hxQ)

private theorem exists_walk_section_aux {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), (p.IsPath → q.IsPath) ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧
      ∀ x, x ∈ q.support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = x := by
  let r := (p.drop i).take (j - i)
  have hEq : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  refine ⟨r.copy rfl hEq, ?_, ?_, fun x => ?_⟩
  · rw [Walk.isPath_copy]
    exact fun hp => (hp.drop i).take (j - i)
  · intro e he
    rw [Walk.edges_copy, Walk.edges_take, Walk.edges_drop] at he
    exact List.mem_of_mem_drop (List.mem_of_mem_take he)
  · rw [Walk.support_copy, Walk.mem_support_iff_exists_getVert]
    have hLen : r.length = j - i := by
      rw [Walk.take_length, Walk.drop_length, min_eq_left (by omega)]
    simp only [r, Walk.take_getVert, Walk.drop_getVert]
    constructor
    · rintro ⟨k, hk, hk'⟩
      have hk₀ : k ≤ j - i := hLen ▸ hk'
      exact ⟨i + k, by omega, by omega, by simpa only [min_eq_right hk₀] using hk⟩
    · rintro ⟨k, hik, hkj, hk⟩
      refine ⟨k - i, ?_, ?_⟩
      · rw [min_eq_right (by omega : k - i ≤ j - i), Nat.add_sub_of_le hik]
        exact hk
      · change k - i ≤ r.length
        omega

/-- The section between two positions of a walk has precisely the vertices
at the intervening positions and uses only edges of the walk. -/
theorem exists_walk_section {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), (∀ e ∈ q.edges, e ∈ p.edges) ∧
      ∀ x, x ∈ q.support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = x := by
  obtain ⟨q, _, hq, hSupport⟩ := exists_walk_section_aux p hij hj
  exact ⟨q, hq, hSupport⟩

/-- The section of a path between two positions is also a path. -/
theorem exists_path_section {V : Type} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.IsPath ∧ (∀ e ∈ q.edges, e ∈ p.edges) ∧
      ∀ x, x ∈ q.support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = x := by
  obtain ⟨q, hPath, hq, hSupport⟩ := exists_walk_section_aux p hij hj
  exact ⟨q, hPath hp, hq, hSupport⟩

/-- Index the rim cycle from the first endpoint of a society cross.
Exactly one endpoint of the other path precedes its opposite endpoint. -/
theorem exists_rim_cycle_indices_of_cross {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (hRim : C.vertices = Ω.bar) {a c b d : V}
    (hCross : Ω.Crosses a c b d) :
    ∃ w : G.Walk a a, w.IsCycle ∧ twWalkVertices w = Ω.bar ∧
    ∃ ib ic id : ℕ, 0 < ib ∧ 0 < ic ∧ 0 < id ∧ ib < w.length ∧ ic < w.length ∧ id < w.length ∧
      w.getVert ib = b ∧ w.getVert ic = c ∧ w.getVert id = d ∧
      (ib < ic ∧ ic < id ∨ id < ic ∧ ic < ib) := by
  classical
  obtain ⟨ha, hc, hb, hd, hac, hbd⟩ := Compute.crosses_mem_and_ne hCross
  have hDiff : b ≠ a ∧ d ≠ a ∧ b ≠ c ∧ d ≠ c := by
    rcases hCross with h | h
    · obtain ⟨hab, _, had, hbc, _, hcd, _⟩ := Ω.isClockwise4_iff.mp h
      exact ⟨hab.symm, had.symm, hbc, hcd.symm⟩
    · obtain ⟨hdc, _, hda, hcb, _, hba, _⟩ := Ω.isClockwise4_iff.mp h
      exact ⟨hba, hda, hcb.symm, hdc⟩
  have haC : a ∈ C.vertices := hRim.symm ▸ ha
  let w := C.cycle.rotate a haC
  have hw : w.IsCycle := C.isCycle.rotate _
  have hVertices : twWalkVertices w = Ω.bar :=
    (Set.ext fun x => C.cycle.mem_support_rotate_iff a _).trans hRim
  have hIndex {x : V} (hx : x ∈ Ω.bar) (hne : x ≠ a) :
      ∃ i, 0 < i ∧ i < w.length ∧ w.getVert i = x := by
    obtain ⟨i, hi, hLe⟩ := Walk.mem_support_iff_exists_getVert.mp (hVertices.symm ▸ hx)
    refine ⟨i, ?_, ?_, hi⟩
    · by_contra! h
      have hi₀ : i = 0 := by omega
      exact hne (hi.symm.trans (hi₀ ▸ w.getVert_zero))
    · by_contra! h
      have hi₁ : i = w.length := by omega
      exact hne (hi.symm.trans (hi₁ ▸ w.getVert_length))
  obtain ⟨ib, hb0, hbL, hbEq⟩ := hIndex hb hDiff.1
  obtain ⟨ic, hc0, hcL, hcEq⟩ := hIndex hc hac.symm
  obtain ⟨id, hd0, hdL, hdEq⟩ := hIndex hd hDiff.2.1
  refine ⟨w, hw, hVertices, ib, ic, id, hb0, hc0, hd0, hbL, hcL, hdL, hbEq, hcEq, hdEq, ?_⟩
  have hBC : ib ≠ ic := fun h => hDiff.2.2.1 (hbEq.symm.trans (h ▸ hcEq))
  have hDC : id ≠ ic := fun h => hDiff.2.2.2 (hdEq.symm.trans (h ▸ hcEq))
  have hEdge (e : Sym2 V) (he : e ∈ w.edges) : e ∈ C.cycle.edges :=
    (C.cycle.rotate_edges a _).perm.mem_iff.mp he
  have hSep {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) (hj : j ≤ w.length) (hl : l ≤ w.length)
      (hNo : ∀ x y : ℕ, i ≤ x → x ≤ j → k ≤ y → y ≤ l → w.getVert x ≠ w.getVert y) :
      ¬ Ω.Crosses (w.getVert i) (w.getVert j) (w.getVert k) (w.getVert l) := by
    obtain ⟨p, hp, hps⟩ := exists_walk_section w hij hj
    obtain ⟨q, hq, hqs⟩ := exists_walk_section w hkl hl
    apply rim_cycle_walks_do_not_cross C hRim.le p q (fun e he => hEdge e (hp e he))
      (fun e he => hEdge e (hq e he))
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u, hiu, huj, rfl⟩ := (hps x).mp hx
    obtain ⟨v, hkv, hvl, he⟩ := (hqs _).mp hy
    exact hNo u v hiu huj hkv hvl he.symm
  have hOne {k l : ℕ} (h₁ : ic < k) (h₂ : k ≤ l) (h₃ : l < w.length)
      (hc' : Ω.Crosses a c (w.getVert k) (w.getVert l)) : False := by
    exact hSep (i := 0) (j := ic) (k := k) (l := l) (by omega) h₂ hcL.le h₃.le
      (fun x y _ hx hy hy' he => by
        have := hw.getVert_injOn' (by change x ≤ w.length - 1; omega)
          (by change y ≤ w.length - 1; omega) he
        omega) (by simpa only [w.getVert_zero, hcEq] using hc')
  have hOther {k l : ℕ} (hk : 0 < k) (h₁ : k ≤ l) (h₂ : l < ic)
      (hc' : Ω.Crosses c a (w.getVert k) (w.getVert l)) : False := by
    exact hSep (i := ic) (j := w.length) (k := k) (l := l) hcL.le h₁ le_rfl (by omega)
      (fun x y hx hx' hy hy' he => by
        have := hw.getVert_injOn (by change 1 ≤ x ∧ x ≤ w.length; omega)
          (by change 1 ≤ y ∧ y ≤ w.length; omega) he
        omega) (by simpa only [hcEq, w.getVert_length] using hc')
  rcases lt_or_gt_of_ne hBC with hBC | hBC <;> rcases lt_or_gt_of_ne hDC with hDC | hDC
  · exact False.elim (le_total ib id |>.elim
      (fun h => hOther hb0 h hDC (by simpa only [hbEq, hdEq] using hCross.swap_left))
      (fun h => hOther hd0 h hBC (by simpa only [hbEq, hdEq] using hCross.swap_left.swap_right)))
  · exact Or.inl ⟨hBC, hDC⟩
  · exact Or.inr ⟨hDC, hBC⟩
  · exact False.elim (le_total ib id |>.elim
      (fun h => hOne hBC h hdL (by simpa only [hbEq, hdEq] using hCross))
      (fun h => hOne hDC h hbL (by simpa only [hbEq, hdEq] using hCross.swap_right)))

/-- Trim a society cross to two paths with no interior vertices on the
rim cycle, retaining alternation in the order of that cycle. -/
theorem exists_crossed_cycle_support {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (hRim : C.vertices = Ω.bar)
    (hCross : ∃ P Q, (simpleGraphSociety G Ω).IsCross P Q) :
    ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ HP25.IsCrossed G w.support.dropLast := by
  obtain ⟨a, c, b, d, p, q, hp, hq, hDis, hCross⟩ := exists_cross_walks hCross
  obtain ⟨w, hw, _, ib, ic, id, hb₀, hc₀, hd₀, hbL, hcL, hdL, hb, hc, hd, hAlt⟩ :=
    exists_rim_cycle_indices_of_cross C hRim hCross
  let T := w.support.dropLast
  have hT : T.length = w.length := by simp [T]
  have hGet (i : ℕ) (hi : i < T.length) : T[i] = w.getVert i := by
    simp only [T, List.getElem_dropLast]
    exact (w.getVert_eq_support_getElem (by omega)).symm
  have h0 := (hGet 0 (by omega)).trans w.getVert_zero
  have hb' := (hGet ib (by omega)).trans hb
  have hc' := (hGet ic (by omega)).trans hc
  have hd' := (hGet id (by omega)).trans hd
  have hAlt' : HP25.Alt T a c b d := by
    rcases hAlt with ⟨hbc, hcd⟩ | ⟨hdc, hcb⟩
    · exact Or.inl (by simpa only [h0, hb', hc', hd'] using
        (HP25.alternate_of_idx (T := T) hb₀ hbc hcd (by omega)))
    · exact Or.inr (by simpa only [h0, hb', hc', hd'] using
        (HP25.alternate_of_idx (T := T) hd₀ hdc hcb (by omega)))
  refine ⟨a, w, hw, HP25.isCrossed_of_alt_paths _ p q le_rfl hp hq ?_ hAlt'⟩
  exact List.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hDis h₁ h₂

set_option maxHeartbeats 800000 in
/-- The four consecutive sections of a crossed cycle, extended along
the two crossing paths, form a `K₄` minor model. -/
theorem isMinor_clique_four_of_crossed_cycle {V : Type} {G : SimpleGraph V}
    {u : V} (w : G.Walk u u) (hw : w.IsCycle) (hCross : HP25.IsCrossed G w.support.dropLast) :
    IsMinor (clique 4) G := by
  classical
  let T := w.support.dropLast
  have hT : T.length = w.length := by simp [T]
  obtain ⟨a, c, b, d, p, q, ⟨i, j, k, l, hij, hjk, hkl, ha, hb, hc, hd⟩,
    hp, hq, hDis⟩ := hCross
  have hGet {n : ℕ} {z : V} (h : T[n]? = some z) : n < w.length ∧ w.getVert n = z := by
    obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.mp h
    have hn' : n < w.length := hT ▸ hn
    refine ⟨hn', ?_⟩
    rw [w.getVert_eq_support_getElem hn'.le]
    simpa only [T, List.getElem_dropLast] using he
  obtain ⟨hi, hiA⟩ := hGet ha
  obtain ⟨hj, hjB⟩ := hGet hb
  obtain ⟨hk, hkC⟩ := hGet hc
  obtain ⟨hl, hlD⟩ := hGet hd
  let v := w.append w
  have hLen : v.length = w.length + w.length := w.length_append w
  have hAcross (m : ℕ) :
      v.getVert m = w.getVert (if m < w.length then m else m - w.length) := by
    rw [Walk.getVert_append]
    split <;> rfl
  have hInj {m n : ℕ} (hm : i ≤ m) (hm' : m < i + w.length)
      (hn : i ≤ n) (hn' : n < i + w.length) (he : v.getVert m = v.getVert n) : m = n := by
    rw [hAcross, hAcross] at he
    split_ifs at he <;>
      have := hw.getVert_injOn' (by change _ ≤ w.length - 1; omega)
        (by change _ ≤ w.length - 1; omega) he <;> omega
  let s : Fin 4 → ℕ := ![i,j,k,l]
  let e : Fin 4 → ℕ := ![j,k,l,i + w.length]
  let X (r : Fin 4) : Set V := {z | ∃ m, s r ≤ m ∧ m < e r ∧ v.getVert m = z}
  let root (r : Fin 4) : V := v.getVert (s r)
  have hBounds (r : Fin 4) : i ≤ s r ∧ s r < e r ∧ e r ≤ i + w.length := by
    fin_cases r <;> simp [s,e] <;> omega
  have hRoots : root 0 = a ∧ root 1 = b ∧ root 2 = c ∧ root 3 = d := by
    simp [root, s, v, Walk.getVert_append, hi, hj, hk, hl, hiA, hjB, hkC, hlD]
  have hRoot (r : Fin 4) : root r ∈ X r := ⟨s r, le_rfl, (hBounds r).2.1, rfl⟩
  have hXDis : Pairwise fun r t => Disjoint (X r) (X t) := by
    intro r t hrt
    refine Set.disjoint_left.mpr fun z ⟨m, hm, hm', heq⟩ ⟨n, hn, hn', heq'⟩ => ?_
    have hmn := hInj ((hBounds r).1.trans hm) (hm'.trans_le (hBounds r).2.2)
      ((hBounds t).1.trans hn) (hn'.trans_le (hBounds t).2.2) (heq.trans heq'.symm)
    subst n
    fin_cases r <;> fin_cases t <;> simp [s,e] at * <;> omega
  have hXT (r : Fin 4) : X r ⊆ {z | z ∈ T} := by
    rintro z ⟨m, hm, hm', rfl⟩
    have hmL : m < w.length + w.length := by have := (hBounds r).2.2; omega
    have hOn (n : ℕ) (hn : n < w.length) : w.getVert n ∈ T := by
      have hnT : n < T.length := by omega
      have he : T[n] = w.getVert n := by
        simp only [T, List.getElem_dropLast]
        exact (w.getVert_eq_support_getElem hn.le).symm
      exact he ▸ List.getElem_mem hnT
    rw [hAcross]
    split <;> apply hOn <;> omega
  have hXConn (r : Fin 4) : (G.induce (X r)).Connected := by
    obtain ⟨z, _, hz⟩ := exists_walk_section v (i := s r) (j := e r - 1)
      (by have := (hBounds r).2.1; omega) (by have := (hBounds r).2.2; omega)
    have heq : twWalkVertices z = X r := by
      ext x
      change x ∈ z.support ↔ ∃ m, s r ≤ m ∧ m < e r ∧ v.getVert m = x
      rw [hz]
      constructor <;> rintro ⟨m, hm, hm', he⟩ <;>
        exact ⟨m, hm, by have := (hBounds r).2.1; omega, he⟩
    exact heq ▸ z.connected_induce_support
  let P := twWalkVertices p.dropLast
  let Q := twWalkVertices q.dropLast
  have hpEnd : a ≠ c := fun he => by
    have he' := hw.getVert_injOn' (by change i ≤ w.length - 1; omega)
      (by change k ≤ w.length - 1; omega) (hiA.trans (he ▸ hkC.symm))
    omega
  have hqEnd : b ≠ d := fun he => by
    have he' := hw.getVert_injOn' (by change j ≤ w.length - 1; omega)
      (by change l ≤ w.length - 1; omega) (hjB.trans (he ▸ hlD.symm))
    omega
  have hPNil : ¬ p.Nil := fun h => hpEnd h.eq
  have hQNil : ¬ q.Nil := fun h => hqEnd h.eq
  have hStem {a c : V} {p : G.Walk a c} (hp : HP25.IsTPath G T p) (hn : ¬ p.Nil) :
      ∀ x ∈ twWalkVertices p.dropLast, x ∈ T → x = a := by
    intro x hx hxT
    have hSupport := p.support_dropLast_concat hn
    have hxP : x ∈ p.support := hSupport ▸ List.mem_append_left _ hx
    by_contra hne
    have hxC : x ≠ c := by
      have hn' := hp.1.support_nodup
      rw [← hSupport] at hn'
      exact fun he => (List.nodup_append.mp hn').2.2 _ hx _ (by simp) he
    exact (hp.2.2.2 x hxP hne hxC).1 hxT
  have hPQ : Disjoint P Q := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hx' : x ∈ p.support := (p.support_dropLast_concat hPNil) ▸ List.mem_append_left _ hx
    have hy' : x ∈ q.support := (q.support_dropLast_concat hQNil) ▸ List.mem_append_left _ hy
    exact List.disjoint_left.mp hDis hx' hy'
  have hA : a ∈ X 0 := hRoots.1 ▸ hRoot 0
  have hB : b ∈ X 1 := hRoots.2.1 ▸ hRoot 1
  have hPD {r : Fin 4} (hr : r ≠ 0) : Disjoint P (X r) :=
    Set.disjoint_left.mpr fun x hx hz =>
      Set.disjoint_left.mp (hXDis (Ne.symm hr)) (hStem hp hPNil x hx (hXT r hz) ▸ hA) hz
  have hQD {r : Fin 4} (hr : r ≠ 1) : Disjoint Q (X r) :=
    Set.disjoint_left.mpr fun x hx hz =>
      Set.disjoint_left.mp (hXDis (Ne.symm hr)) (hStem hq hQNil x hx (hXT r hz) ▸ hB) hz
  let extra (r : Fin 4) : Set V := if r = 0 then P else if r = 1 then Q else ∅
  let Y (r : Fin 4) : Set V := X r ∪ extra r
  have hYX (r : Fin 4) : X r ⊆ Y r := subset_union_left
  have hConn (r : Fin 4) : (G.induce (Y r)).Connected := by
    fin_cases r
    · simpa [Y, extra, P, twWalkVertices] using induce_union_connected (hXConn 0).preconnected
        p.dropLast.connected_induce_support.preconnected ⟨a, hA, p.dropLast.start_mem_support⟩
    · simpa [Y, extra, Q, twWalkVertices] using induce_union_connected (hXConn 1).preconnected
        q.dropLast.connected_induce_support.preconnected ⟨b, hB, q.dropLast.start_mem_support⟩
    · change (G.induce (X 2 ∪ ∅)).Connected
      rw [Set.union_empty]
      exact hXConn 2
    · change (G.induce (X 3 ∪ ∅)).Connected
      rw [Set.union_empty]
      exact hXConn 3
  have hExtraX {r t : Fin 4} (hrt : r ≠ t) : Disjoint (extra r) (X t) := by
    dsimp [extra]
    split
    · next h => subst r; exact hPD (Ne.symm hrt)
    · split
      · next h => subst r; exact hQD (Ne.symm hrt)
      · exact empty_disjoint _
  have hDisjoint : Pairwise fun r t => Disjoint (Y r) (Y t) := by
    intro r t hrt
    have hEE : Disjoint (extra r) (extra t) := by
      dsimp [extra]
      split_ifs with hr ht ht <;> first
        | exact hPQ
        | exact hPQ.symm
        | exact empty_disjoint _
        | exact disjoint_empty _
        | exact (hrt (by omega)).elim
    exact ((hXDis hrt).union_right (hExtraX (Ne.symm hrt)).symm).union_left
      ((hExtraX hrt).union_right hEE)
  have hCyc (r : Fin 4) : ∃ x ∈ Y r, ∃ y ∈ Y (r + 1), G.Adj x y := by
    have hNext : v.getVert (e r) = root (r + 1) := by
      fin_cases r <;> simp [e, root, s, v, Walk.getVert_append, hi, hj, hk, hl, hiA, hjB, hkC, hlD]
    have hPos : 0 < e r := by have := (hBounds r).2.1; omega
    have hlt : e r - 1 < v.length := by have := (hBounds r).2.2; omega
    refine ⟨v.getVert (e r - 1), hYX r ⟨e r - 1, ?_, by omega, rfl⟩,
      v.getVert (e r), hYX _ (hNext.symm ▸ hRoot _), ?_⟩
    · have := (hBounds r).2.1; omega
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ e r)] using v.adj_getVert_succ hlt
  have h02 : ∃ x ∈ Y 0, ∃ y ∈ Y 2, G.Adj x y :=
    ⟨_, Or.inr (by exact p.dropLast.end_mem_support), c,
      hYX 2 (hRoots.2.2.1 ▸ hRoot 2), p.adj_penultimate hPNil⟩
  have h13 : ∃ x ∈ Y 1, ∃ y ∈ Y 3, G.Adj x y :=
    ⟨_, Or.inr (by exact q.dropLast.end_mem_support), d,
      hYX 3 (hRoots.2.2.2 ▸ hRoot 3), q.adj_penultimate hQNil⟩
  have hSymm {r t : Fin 4} (h : ∃ x ∈ Y r, ∃ y ∈ Y t, G.Adj x y) :
      ∃ y ∈ Y t, ∃ x ∈ Y r, G.Adj y x := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨y, hy, x, hx, hxy.symm⟩
  refine ⟨{bag := Y, connected := hConn, disjoint := hDisjoint, contact := ?_}⟩
  intro r t h
  have hrt : r ≠ t := h.ne
  fin_cases r <;> fin_cases t <;> first
    | contradiction
    | exact h02
    | exact h13
    | exact hSymm h02
    | exact hSymm h13
    | exact hCyc _
    | exact hSymm (hCyc _)

/-- Lemma 31 at order one. The rim cycle supplies the four sides of the
minor whenever the society has a cross. A cross-free society gives the
vortex-free shore of order zero by the two-paths theorem. -/
theorem twLemma31_orderOne {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {n θ : ℕ}
    (R : TWCylindricalRendition (S := S) G Ω) (C : R.Nest n) (hC : C.IsRendition) :
    TWVortexFreeSide S G Ω (12 * θ * (1 - 1)) ∨ IsMinor (shallowVortexGrid 1) G := by
  by_cases hCross : ∃ P Q, (simpleGraphSociety G Ω).IsCross P Q
  · obtain ⟨hn, hRim⟩ := hC
    let i : Fin n := (Fin.last (n - 1)).cast (by omega)
    obtain ⟨_, w, hw, hCrossed⟩ := exists_crossed_cycle_support (C.cycle i) hRim hCross
    exact Or.inr (shallowVortexGrid_one_isMinor_iff.mpr (isMinor_clique_four_of_crossed_cycle w hw hCrossed))
  · exact Or.inl (vortexFreeSide_orderOne_of_no_cross R.rendition.isDisc hCross)

end Paper2.ExtTW2022
