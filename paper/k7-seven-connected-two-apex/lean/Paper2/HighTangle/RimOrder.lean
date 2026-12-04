module

public import Paper2.HighTangle.AnnularOrder
public import Paper2.HighTangle.DiscRouting
public import Paper2.HighTangle.MarkedCycle
import GraphMinor.Surface.ChartCells

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

theorem cycle_list_get {v : V} (C : G.Walk v v) (i : ℕ) (hi : i < C.support.dropLast.length) :
    C.support.dropLast[i] = C.getVert i := by
  rw [show C.support.dropLast[i] = C.support[i]'(by simp at hi ⊢; omega) from List.getElem_dropLast hi,
    Walk.support_getElem_eq_getVert]

/-- The cyclic list records a cycle walk before its repeated endpoint. -/
theorem cycle_list_of_walk {v : V} (C : G.Walk v v) (hc : C.IsCycle) :
    IsCycleList G C.support.dropLast := by
  let L := C.support.dropLast
  have hlen : L.length = C.length := by simp [L]
  refine ⟨hlen.symm ▸ hc.three_le_length, ?_, ?_⟩
  · apply List.nodup_iff_injective_get.2
    intro a b h
    rw [List.get_eq_getElem, List.get_eq_getElem, cycle_list_get, cycle_list_get] at h
    exact Fin.ext (cycle_vertex_inj hc (hlen ▸ a.isLt) (hlen ▸ b.isLt) h)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hiL : i < L.length := by simpa [L, List.length_zip] using hi
    have hmod : (i + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
    rw [List.getElem_zip, List.getElem_rotate, cycle_list_get C i hiL, cycle_list_get C _ hmod]
    have he := C.adj_getVert_succ (hlen ▸ hiL)
    by_cases hs : i + 1 < L.length
    · rwa [Nat.mod_eq_of_lt hs]
    · have hh : i + 1 = L.length := by omega
      rw [hh, Nat.mod_self, Walk.getVert_zero]
      rwa [hh, hlen, Walk.getVert_length] at he

private theorem cycle_tail_rotate {v : V} (C : G.Walk v v) (hc : C.IsCycle) :
    C.support.tail = C.support.dropLast.rotate 1 := by
  have hn : C.support.dropLast ≠ [] := List.ne_nil_of_length_pos (by
    have := hc.three_le_length
    simp
    omega)
  obtain ⟨u, L, hu⟩ := List.exists_cons_of_ne_nil hn
  have h := List.dropLast_concat_getLast C.support_ne_nil
  rw [C.getLast_support, hu] at h
  have huv : u = v := by
    have hv : C.support.head? = some v := by cases C <;> simp
    have he := congrArg List.head? h
    simpa [hv] using he
  subst u
  calc
    C.support.tail = ((v :: L) ++ [v]).tail := congrArg List.tail h.symm
    _ = (v :: L).rotate 1 := by simp
    _ = C.support.dropLast.rotate 1 := congrArg (fun l => l.rotate 1) hu.symm

/-- Rebasing a literal cycle does not move its drawn circle. -/
theorem cycle_image_rotate_walk [DecidableEq V] (φ : PlaneEmbedding G univ) {v : V}
    (C : G.Walk v v) (hc : C.IsCycle) {u : V} (hu : u ∈ C.support) :
    φ.cycleImage (C.rotate u hu).support.dropLast = φ.cycleImage C.support.dropLast := by
  have h' (v : V) (D : G.Walk v v) (hd : D.IsCycle) :
      φ.cycleImage D.support.tail = φ.cycleImage D.support.dropLast := by
    rw [cycle_tail_rotate D hd, φ.cycleImage_rotate]
  obtain ⟨j, hj⟩ := C.support_rotate u hu
  rw [← h' _ _ (hc.rotate hu), ← h' _ C hc, ← hj, φ.cycleImage_rotate]

private theorem pathImage_line {R : Set V} (φ : PlaneEmbedding G R) {L : List V}
    (hL : IsPathList G R L) (hlen : 2 ≤ L.length) :
    IsLineWithEnds (φ.pathImage L) (φ.pt (L[0]'(by omega))) (φ.pt (L[L.length - 1]'(by omega))) := by
  cases L with
  | nil => simp at hlen
  | cons x l =>
    have hl : l ≠ [] := by rintro rfl; simp at hlen
    have he : (x :: l)[(x :: l).length - 1]'(by omega) = l.getLast hl := by
      rw [← List.getLast_eq_getElem (List.cons_ne_nil _ _), List.getLast_cons hl]
    rw [he]
    exact φ.isLine_pathImage hl hL

/-- After cutting a plane cycle at its first vertex and at position `c`,
alternating feet at `b` and `d` are on opposite sides of position `c`. -/
theorem crossing_at_first_vertex_between {R : Set V} (φ : PlaneEmbedding G R)
    {C : List V} (hC : IsCycleList G C) (hR : ∀ v ∈ C, v ∈ R) {b c d : ℕ}
    (hb : b < C.length) (hc : c < C.length) (hd : d < C.length)
    (h0 : 0 < C.length)
    (h : PairsCrossOn (φ.cycleImage C) (φ.pt C[0]) (φ.pt C[c]) (φ.pt C[b]) (φ.pt C[d])) :
    b < c ∧ c < d ∨ d < c ∧ c < b := by
  obtain ⟨_, _, _, _, h0c, _, h0b, h0d, hcb, hcd, hsplit⟩ := h
  have hc0 : 0 < c := by
    by_contra! hz
    have he : c = 0 := by omega
    subst c
    exact h0c rfl
  have hbc : b ≠ c := by rintro rfl; exact hcb rfl
  have hdc : d ≠ c := by rintro rfl; exact hcd rfl
  have hn : C ≠ [] := List.ne_nil_of_length_pos h0
  let L := C ++ [C.head hn]
  obtain ⟨hP, hQ, hUnion, _⟩ :=
    φ.cycleImage_split hC hR hn hc0 hc
  let P := φ.pathImage (L.take (c + 1))
  let Q := φ.pathImage (L.drop c)
  let ends : Set ℂ := {φ.pt C[0], φ.pt C[c]}
  have hU : φ.cycleImage C = P ∪ Q := hUnion
  have hLlen : L.length = C.length + 1 := by simp [L]
  have hPL : 2 ≤ (L.take (c + 1)).length := by simp only [List.length_take, hLlen]; omega
  have hQL : 2 ≤ (L.drop c).length := by simp only [List.length_drop, hLlen]; omega
  have hget (k : ℕ) (hk : k < C.length) : L[k]'(by omega) = C[k] := List.getElem_append_left hk
  have hpart (k : ℕ) (hk : k < C.length) :
      (k ≤ c → φ.pt C[k] ∈ P) ∧ (c ≤ k → φ.pt C[k] ∈ Q) := by
    refine ⟨fun hs => φ.pt_mem_pathImage (l := L.take (c + 1)) hP hPL ?_,
      fun hs => φ.pt_mem_pathImage (l := L.drop c) hQ hQL ?_⟩
    · exact List.mem_iff_getElem.2 ⟨k, by simp only [List.length_take, hLlen]; omega,
        by rw [List.getElem_take]; exact hget k hk⟩
    · exact List.mem_iff_getElem.2 ⟨k - c, by simp only [List.length_drop, hLlen]; omega,
        by simpa only [List.getElem_drop, Nat.add_sub_of_le hs] using hget k hk⟩
  have same {A : Set ℂ} (hA : A ⊆ φ.cycleImage C)
      (hArc : IsLineWithEnds A (φ.pt C[0]) (φ.pt C[c]))
      (hB : φ.pt C[b] ∈ A) (hD : φ.pt C[d] ∈ A) : False := by
    have hConn : IsPreconnected (A \ ends) := hArc.isPreconnected_diff
    have hB' : φ.pt C[b] ∈ A \ ends := ⟨hB, fun h => h.elim h0b.symm hcb.symm⟩
    have hD' : φ.pt C[d] ∈ A \ ends := ⟨hD, fun h => h.elim h0d.symm hcd.symm⟩
    exact hsplit (connectedComponentIn_eq
      (hConn.subset_connectedComponentIn hB' (sdiff_subset_sdiff_left hA) hD'))
  by_contra! hbad
  have hsame : (b < c ∧ d < c) ∨ (c < b ∧ c < d) := by omega
  rcases hsame with ⟨hbk, hdk⟩ | ⟨hkb, hkd⟩
  · have hlast : (L.take (c + 1)).length - 1 = c := by
      rw [List.length_take, hLlen, min_eq_left (by omega)]
      omega
    have hLine : IsLineWithEnds P (φ.pt C[0]) (φ.pt C[c]) := by
      simpa only [P, List.getElem_take, hlast, hget 0 h0, hget c hc] using
        pathImage_line φ (L := L.take (c + 1)) hP hPL
    exact same (hU.symm ▸ subset_union_left) hLine ((hpart b hb).1 hbk.le) ((hpart d hd).1 hdk.le)
  · have hlast : c + ((L.drop c).length - 1) = C.length := by
      rw [List.length_drop, hLlen]
      omega
    have hlast' : L[C.length]'(by omega) = C[0] := by
      simp [L, List.getElem_append_right, List.head_eq_getElem]
    have hLine : IsLineWithEnds Q (φ.pt C[c]) (φ.pt C[0]) := by
      simpa only [Q, List.getElem_drop, hlast, Nat.add_zero, hget c hc, hlast'] using
        pathImage_line φ (L := L.drop c) hQ hQL
    exact same (hU.symm ▸ subset_union_right) hLine.symm ((hpart b hb).2 hkb.le) ((hpart d hd).2 hkd.le)

/-- Betweenness on a finite list of distinct ordered values determines its
direction after the base index. -/
theorem chain_of_between {A : Type} [LinearOrder A] {k : ℕ} (q : Fin (k + 3) → A)
    (hbetween : ∀ i j l, 0 < i → i < j → j < l →
      q i < q j ∧ q j < q l ∨ q l < q j ∧ q j < q i)
    (hne : q 1 ≠ q (Fin.last (k + 2))) :
    StrictMonoOn q (Ioi 0) ∨ StrictAntiOn q (Ioi 0) := by
  let last := Fin.last (k + 2)
  have h1 : (0 : Fin (k + 3)) < 1 := by simp
  rcases hne.lt_or_gt with increasing | decreasing
  · left
    have fromFirst (j : Fin (k + 3)) (hj : 1 < j) : q 1 < q j := by
      rcases (Fin.le_last j).eq_or_lt with he | hjlast
      · exact he ▸ increasing
      · exact ((hbetween 1 j last h1 hj hjlast).resolve_right
          (fun h => increasing.asymm (h.1.trans h.2))).1
    intro i hi j _ hij
    have h1i : 1 ≤ i := Fin.one_le_of_ne_zero (Fin.pos_iff_ne_zero.1 hi)
    have h1j : 1 < j := h1i.trans_lt hij
    rcases h1i.eq_or_lt with he | hlt
    · exact he ▸ fromFirst j h1j
    · exact ((hbetween 1 i j h1 hlt hij).resolve_right
        (fun h => (fromFirst j h1j).asymm (h.1.trans h.2))).2
  · right
    have fromFirst (j : Fin (k + 3)) (hj : 1 < j) : q j < q 1 := by
      rcases (Fin.le_last j).eq_or_lt with he | hjlast
      · exact he ▸ decreasing
      · exact ((hbetween 1 j last h1 hj hjlast).resolve_left
          (fun h => decreasing.asymm (h.1.trans h.2))).2
    intro i hi j _ hij
    have h1i : 1 ≤ i := Fin.one_le_of_ne_zero (Fin.pos_iff_ne_zero.1 hi)
    have h1j : 1 < j := h1i.trans_lt hij
    rcases h1i.eq_or_lt with he | hlt
    · exact he ▸ fromFirst j h1j
    · exact ((hbetween 1 i j h1 hlt hij).resolve_left
        (fun h => (fromFirst j h1j).asymm (h.1.trans h.2))).1

/-- Cut the second rim at the foot corresponding to the first foot of
the first rim. Registration orders the remaining feet up to reversal. -/
theorem order_of_registered_rim_feet (φ : PlaneEmbedding G univ)
    {C D : List V} (hC : IsCycleList G C) (hD : IsCycleList G D)
    {k : ℕ} (p q : Fin (k + 3) → ℕ) (hp : StrictMono p) (hq : Function.Injective q)
    (hpL : ∀ i, p i < C.length) (hqL : ∀ i, q i < D.length) (hq0 : q 0 = 0)
    (register : ∀ a c b d : Fin (k + 3),
      PairsCrossOn (φ.cycleImage C) (φ.pt (C[p a]'(hpL a))) (φ.pt (C[p c]'(hpL c)))
        (φ.pt (C[p b]'(hpL b))) (φ.pt (C[p d]'(hpL d))) →
      PairsCrossOn (φ.cycleImage D) (φ.pt (D[q a]'(hqL a))) (φ.pt (D[q c]'(hqL c)))
        (φ.pt (D[q b]'(hqL b))) (φ.pt (D[q d]'(hqL d)))) :
    StrictMono q ∨ StrictAntiOn q (Ioi 0) := by
  have hb i j l (hi : 0 < i) (hij : i < j) (hjl : j < l) :=
    register 0 j i l (φ.pairsCrossOn_cycleImage hC (fun _ _ => mem_univ _)
      (hp hi) (hp hij) (hp hjl) (hpL l))
  have hlen : 0 < D.length := by simpa only [hq0] using hqL 0
  have hb' i j l (hi : 0 < i) (hij : i < j) (hjl : j < l) :=
    crossing_at_first_vertex_between φ hD (fun _ _ => mem_univ _) (hqL i) (hqL j) (hqL l) hlen
      (by simpa only [hq0] using hb i j l hi hij hjl)
  have he : q 1 ≠ q (Fin.last (k + 2)) := hq.ne (Fin.one_lt_last (n := k + 1)).ne
  rcases chain_of_between q hb' he with h | h
  · left
    intro i j hij
    by_cases hi : i = 0
    · subst i
      have hne := hq.ne hij.ne.symm
      rw [hq0] at hne ⊢
      exact Nat.pos_of_ne_zero hne
    · have hip := Fin.pos_iff_ne_zero.2 hi
      exact h hip (hip.trans hij) hij
  · exact Or.inr h

/-- Orient a rebased cycle so a set of registered feet occurs in increasing
index order, keeping the first foot at the base vertex. -/
private theorem orient_registered_rim_with_edges {v : V} (D : G.Walk v v) (hD : D.IsCycle)
    {k : ℕ} (q : Fin (k + 3) → ℕ) (hq : Function.Injective q)
    (hlen : ∀ i, q i < D.length) (hzero : q 0 = 0)
    (horder : StrictMono q ∨ StrictAntiOn q (Ioi 0)) :
    ∃ (E : G.Walk v v) (p : Fin (k + 3) → ℕ), E.IsCycle ∧
      walkVertices E = walkVertices D ∧ (∀ e, e ∈ E.edges ↔ e ∈ D.edges) ∧
      StrictMono p ∧ p 0 = 0 ∧
      ∀ i, p i < E.length ∧ E.getVert (p i) = D.getVert (q i) := by
  rcases horder with h | h
  · exact ⟨D, q, hD, rfl, fun _ => Iff.rfl, h, hzero, fun i => ⟨hlen i, rfl⟩⟩
  let p (i : Fin (k + 3)) := if i = 0 then 0 else D.length - q i
  have hpos {i : Fin (k + 3)} (hi : i ≠ 0) : 0 < q i :=
    Nat.pos_of_ne_zero fun he => hi (hq (he.trans hzero.symm))
  refine ⟨D.reverse, p, hD.reverse, ?_, fun _ => by rw [Walk.edges_reverse, List.mem_reverse], ?_, by simp [p], ?_⟩
  · ext z
    simp [walkVertices]
  · intro i j hij
    have hjp := (Fin.zero_le i).trans_lt hij
    have hj : j ≠ 0 := hjp.ne.symm
    by_cases hi : i = 0
    · have := hlen j
      simp only [p, hi, hj, ite_true, ite_false]
      omega
    · have hlt := h (Fin.pos_iff_ne_zero.2 hi) hjp hij
      have := hlen i
      simp only [p, hi, hj, ite_false]
      omega
  · intro i
    by_cases hi : i = 0
    · subst i
      simpa [p, hzero] using hlen 0
    · have hle := hlen i
      have hqpos := hpos hi
      simp only [p, hi, ite_false, Walk.length_reverse, Walk.getVert_reverse]
      refine ⟨by omega, ?_⟩
      rw [show D.length - (D.length - q i) = q i by omega]

/-- Orient a rebased cycle while keeping the first registered foot fixed. -/
theorem orient_registered_rim {v : V} (D : G.Walk v v) (hD : D.IsCycle)
    {k : ℕ} (q : Fin (k + 3) → ℕ) (hq : Function.Injective q)
    (hlen : ∀ i, q i < D.length) (hzero : q 0 = 0)
    (horder : StrictMono q ∨ StrictAntiOn q (Ioi 0)) :
    ∃ (E : G.Walk v v) (p : Fin (k + 3) → ℕ), E.IsCycle ∧
      walkVertices E = walkVertices D ∧ StrictMono p ∧ p 0 = 0 ∧
      ∀ i, p i < E.length ∧ E.getVert (p i) = D.getVert (q i) := by
  obtain ⟨E, p, hc, hv, _, hp, h0, hf⟩ := orient_registered_rim_with_edges D hD q hq hlen hzero horder
  exact ⟨E, p, hc, hv, hp, h0, hf⟩

/-- Rebase and orient the second cycle using the crossing relation on the
drawn rims. The indexing refers to exactly the original feet. -/
private theorem orient_cycle_from_annular_registration_with_edges (φ : PlaneEmbedding G univ)
    {u v : V} (C : G.Walk u u) (D : G.Walk v v) (hc : C.IsCycle) (hd : D.IsCycle)
    {k : ℕ} (p : Fin (k + 3) → ℕ) (hp : StrictMono p) (hpL : ∀ i, p i < C.length)
    (w : Fin (k + 3) ↪ V) (hw : ∀ i, w i ∈ walkVertices D)
    (register : ∀ a c b d : Fin (k + 3),
      PairsCrossOn (φ.cycleImage C.support.dropLast) (φ.pt (C.getVert (p a)))
        (φ.pt (C.getVert (p c))) (φ.pt (C.getVert (p b))) (φ.pt (C.getVert (p d))) →
      PairsCrossOn (φ.cycleImage D.support.dropLast) (φ.pt (w a)) (φ.pt (w c)) (φ.pt (w b)) (φ.pt (w d))) :
    ∃ (E : G.Walk (w 0) (w 0)) (q : Fin (k + 3) → ℕ), E.IsCycle ∧
      walkVertices E = walkVertices D ∧ (∀ e, e ∈ E.edges ↔ e ∈ D.edges) ∧ StrictMono q ∧ q 0 = 0 ∧
      ∀ i, q i < E.length ∧ E.getVert (q i) = w i := by
  classical
  have hw0 : w 0 ∈ D.support := hw 0
  let D' := D.rotate (w 0) hw0
  have hd' := hd.rotate hw0
  have hVD : walkVertices D' = walkVertices D := Set.ext fun _ => Walk.mem_support_rotate_iff ..
  have positions (i) : ∃ q < D'.length, D'.getVert q = w i := by
    have h := hw i
    rw [← hVD, cycle_support D' hd'] at h
    exact h
  choose q hq hqV using positions
  have hq0 : q 0 = 0 := cycle_vertex_inj hd' (hq 0) (by have := hd'.three_le_length; omega)
    ((hqV 0).trans (D'.getVert_zero).symm)
  have hqInj : Function.Injective q := fun a b he => w.injective
    ((hqV a).symm.trans ((congrArg D'.getVert he).trans (hqV b)))
  have hDC : φ.cycleImage D'.support.dropLast = φ.cycleImage D.support.dropLast :=
    cycle_image_rotate_walk φ D hd hw0
  have horder := order_of_registered_rim_feet φ (cycle_list_of_walk C hc) (cycle_list_of_walk D' hd')
    p q hp hqInj (fun i => by simpa using hpL i) (fun i => by simpa using hq i) hq0 (by
      intro a c b d h
      simp only [cycle_list_get] at h ⊢
      rw [hDC, hqV, hqV, hqV, hqV]
      exact register a c b d h)
  obtain ⟨E, r, he, hEV, hEE, hr, hr0, hrD⟩ := orient_registered_rim_with_edges D' hd' q hqInj hq hq0 horder
  exact ⟨E, r, he, hEV.trans hVD, fun e => (hEE e).trans (D.rotate_edges (w 0) hw0).mem_iff,
    hr, hr0, fun i => ⟨(hrD i).1, (hrD i).2.trans (hqV i)⟩⟩

/-- Rebase and orient the second cycle using the crossing relation on the
drawn rims. -/
theorem orient_cycle_from_annular_registration (φ : PlaneEmbedding G univ)
    {u v : V} (C : G.Walk u u) (D : G.Walk v v) (hc : C.IsCycle) (hd : D.IsCycle)
    {k : ℕ} (p : Fin (k + 3) → ℕ) (hp : StrictMono p) (hpL : ∀ i, p i < C.length)
    (w : Fin (k + 3) ↪ V) (hw : ∀ i, w i ∈ walkVertices D)
    (register : ∀ a c b d : Fin (k + 3),
      PairsCrossOn (φ.cycleImage C.support.dropLast) (φ.pt (C.getVert (p a)))
        (φ.pt (C.getVert (p c))) (φ.pt (C.getVert (p b))) (φ.pt (C.getVert (p d))) →
      PairsCrossOn (φ.cycleImage D.support.dropLast) (φ.pt (w a)) (φ.pt (w c)) (φ.pt (w b)) (φ.pt (w d))) :
    ∃ (E : G.Walk (w 0) (w 0)) (q : Fin (k + 3) → ℕ), E.IsCycle ∧
      walkVertices E = walkVertices D ∧ StrictMono q ∧ q 0 = 0 ∧
      ∀ i, q i < E.length ∧ E.getVert (q i) = w i := by
  obtain ⟨E, q, hE, hV, _, hq, hz, hfeet⟩ :=
    orient_cycle_from_annular_registration_with_edges φ C D hc hd p hp hpL w hw register
  exact ⟨E, q, hE, hV, hq, hz, hfeet⟩

/-- Register a finite set of annular paths indexed by their original labels.
Sorting the feet on the first rim gives compatible indices on the other rim. -/
theorem orient_finite_rim_with_edges {ι : Type} [Fintype ι] (hsize : 3 ≤ Fintype.card ι)
    (φ : PlaneEmbedding G univ) {u v : V} (C : G.Walk u u) (D : G.Walk v v)
    (hc : C.IsCycle) (hd : D.IsCycle)
    (p : ι → ℕ) (hp : Function.Injective p) (hpL : ∀ i, p i < C.length)
    (w : ι ↪ V) (hw : ∀ i, w i ∈ walkVertices D)
    (register : ∀ a c b d : ι,
      PairsCrossOn (φ.cycleImage C.support.dropLast) (φ.pt (C.getVert (p a)))
        (φ.pt (C.getVert (p c))) (φ.pt (C.getVert (p b))) (φ.pt (C.getVert (p d))) →
      PairsCrossOn (φ.cycleImage D.support.dropLast) (φ.pt (w a)) (φ.pt (w c)) (φ.pt (w b)) (φ.pt (w d))) :
    ∃ (i : ι) (E : G.Walk (w i) (w i)) (q : ι → ℕ), E.IsCycle ∧ walkVertices E = walkVertices D ∧
      (∀ e, e ∈ E.edges ↔ e ∈ D.edges) ∧ q i = 0 ∧
      (∀ a b, p a < p b → q a < q b) ∧ ∀ a, q a < E.length ∧ E.getVert (q a) = w a := by
  classical
  let k := Fintype.card ι - 3
  have hk : Fintype.card ι = k + 3 := by dsimp [k]; omega
  let P := Finset.univ.image p
  have hP : P.card = k + 3 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, hk]
  let order := P.orderEmbOfFin hP
  have horder (i : Fin (k + 3)) : ∃ a, p a = order i := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (P.orderEmbOfFin_mem hP i)
    exact ⟨a, ha⟩
  choose f hf using horder
  have hfInj : Function.Injective f := fun a b h => order.injective ((hf a).symm.trans ((congrArg p h).trans (hf b)))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hfInj, by simpa only [Fintype.card_fin] using hk.symm⟩)
  have hmono : StrictMono (p ∘ e) := by
    intro a b hab
    change p (f a) < p (f b)
    rw [hf, hf]
    exact order.strictMono hab
  obtain ⟨E, q, hE, hEV, hEE, hq, hq0, hqE⟩ := orient_cycle_from_annular_registration_with_edges φ C D hc hd
    (p ∘ e) hmono (fun i => hpL (e i)) (e.toEmbedding.trans w) (fun i => hw (e i))
    (fun a c b d => register (e a) (e c) (e b) (e d))
  refine ⟨e 0, E, q ∘ e.symm, hE, hEV, hEE, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hq0, ?_, ?_⟩
  · intro a b h
    have he : e.symm a < e.symm b := hmono.lt_iff_lt.1 (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h)
    exact hq he
  · intro a
    exact ⟨(hqE (e.symm a)).1, (hqE (e.symm a)).2.trans (congrArg w (e.apply_symm_apply a))⟩

/-- Sort the feet on the second rim compatibly with their first-rim indices. -/
theorem orient_finite_rim_from_registration {ι : Type} [Fintype ι] (hsize : 3 ≤ Fintype.card ι)
    (φ : PlaneEmbedding G univ) {u v : V} (C : G.Walk u u) (D : G.Walk v v)
    (hc : C.IsCycle) (hd : D.IsCycle)
    (p : ι → ℕ) (hp : Function.Injective p) (hpL : ∀ i, p i < C.length)
    (w : ι ↪ V) (hw : ∀ i, w i ∈ walkVertices D)
    (register : ∀ a c b d : ι,
      PairsCrossOn (φ.cycleImage C.support.dropLast) (φ.pt (C.getVert (p a)))
        (φ.pt (C.getVert (p c))) (φ.pt (C.getVert (p b))) (φ.pt (C.getVert (p d))) →
      PairsCrossOn (φ.cycleImage D.support.dropLast) (φ.pt (w a)) (φ.pt (w c)) (φ.pt (w b)) (φ.pt (w d))) :
    ∃ (i : ι) (E : G.Walk (w i) (w i)) (q : ι → ℕ), E.IsCycle ∧ walkVertices E = walkVertices D ∧
      (∀ a b, p a < p b → q a < q b) ∧ ∀ a, q a < E.length ∧ E.getVert (q a) = w a := by
  obtain ⟨i, E, q, hE, hV, _, _, hq, hf⟩ := orient_finite_rim_with_edges hsize φ C D hc hd p hp hpL w hw register
  exact ⟨i, E, q, hE, hV, hq, hf⟩

private def rebasedIndex (n a j : ℕ) : ℕ := if a ≤ j then j - a else n - a + j

private theorem rebasedIndex_lt {n a j : ℕ} (ha : a < n) (hj : j < n) : rebasedIndex n a j < n := by
  unfold rebasedIndex
  split <;> omega

private theorem getElem_rebased {α : Type} (L : List α) (a j : ℕ) (ha : a < L.length) (hj : j < L.length) :
    (L.rotate a)[rebasedIndex L.length a j]'(by rw [List.length_rotate]; exact rebasedIndex_lt ha hj) = L[j] := by
  rw [List.getElem_rotate]
  congr 1
  by_cases h : a ≤ j
  · simp only [rebasedIndex, h, ite_true]
    rw [show j - a + a = j by omega, Nat.mod_eq_of_lt hj]
  · simp only [rebasedIndex, h, ite_false]
    rw [show L.length - a + j + a = L.length + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

/-- Alternation at four positions of a cycle is intrinsic to the list of
vertices. It survives any reembedding and any relabelling of the cycle. -/
theorem cycle_crossing_is_invariant {W : Type} {H : SimpleGraph W} {R : Set V} {T : Set W}
    (φ : PlaneEmbedding G R) (ψ : PlaneEmbedding H T) {C : List V} {D : List W}
    (hC : IsCycleList G C) (hD : IsCycleList H D) (hR : ∀ v ∈ C, v ∈ R) (hT : ∀ w ∈ D, w ∈ T)
    (hlen : C.length = D.length) (a c b d : Fin C.length) :
    PairsCrossOn (φ.cycleImage C) (φ.pt C[a.val]) (φ.pt C[c.val]) (φ.pt C[b.val]) (φ.pt C[d.val]) →
    PairsCrossOn (ψ.cycleImage D) (ψ.pt (D[a.val]'(hlen ▸ a.isLt))) (ψ.pt (D[c.val]'(hlen ▸ c.isLt)))
      (ψ.pt (D[b.val]'(hlen ▸ b.isLt))) (ψ.pt (D[d.val]'(hlen ▸ d.isLt))) := by
  intro h
  let C' := C.rotate a.val
  let D' := D.rotate a.val
  let p (i : Fin C.length) := rebasedIndex C.length a.val i.val
  have pos (i : Fin C.length) : p i < C.length := rebasedIndex_lt a.isLt i.isLt
  have posC (i : Fin C.length) : p i < C'.length := by simpa [C'] using pos i
  have posD (i : Fin C.length) : p i < D'.length := by simpa [D', ← hlen] using pos i
  have pzero : p a = 0 := by simp [p, rebasedIndex]
  have getC (i : Fin C.length) : C'[p i]'(posC i) = C[i.val] := getElem_rebased C _ _ a.isLt i.isLt
  have getD (i : Fin C.length) : D'[p i]'(posD i) = D[i.val]'(hlen ▸ i.isLt) := by
    simpa only [D', p, ← hlen] using getElem_rebased D a.val i.val (hlen ▸ a.isLt) (hlen ▸ i.isLt)
  have hzeroC : 0 < C'.length := pzero ▸ posC a
  have hzeroD : 0 < D'.length := pzero ▸ posD a
  have getC₀ : C'[0]'hzeroC = C[a.val] := by simpa only [pzero] using getC a
  have getD₀ : D'[0]'hzeroD = D[a.val]'(hlen ▸ a.isLt) := by simpa only [pzero] using getD a
  have hR' : ∀ v ∈ C', v ∈ R := fun v hv => hR v (List.mem_rotate.1 hv)
  have hT' : ∀ v ∈ D', v ∈ T := fun v hv => hT v (List.mem_rotate.1 hv)
  have cross : PairsCrossOn (φ.cycleImage C') (φ.pt C'[0]) (φ.pt (C'[p c]'(posC c)))
      (φ.pt (C'[p b]'(posC b))) (φ.pt (C'[p d]'(posC d))) := by
    simpa only [getC₀, getC, C', φ.cycleImage_rotate] using h
  obtain ⟨_, _, _, _, _, _, hab, had, _, _, _⟩ := id h
  have positive (i : Fin C.length) (hne : φ.pt C[a.val] ≠ φ.pt C[i.val]) : 0 < p i := by
    have hne' : i.val ≠ a.val := fun hi => hne (by have he := Fin.ext hi; subst i; rfl)
    change 0 < rebasedIndex _ _ _
    unfold rebasedIndex
    split <;> have := a.isLt <;> omega
  rcases crossing_at_first_vertex_between φ (hC.rotate _) hR' (posC b) (posC c) (posC d) hzeroC cross with h | h
  · have h' := ψ.pairsCrossOn_cycleImage (hD.rotate _) hT' (positive b hab) h.1 h.2 (posD d)
    simpa only [getD₀, getD, D', ψ.cycleImage_rotate] using h'
  · have h' := ψ.pairsCrossOn_cycleImage (hD.rotate _) hT' (positive d had) h.1 h.2 (posD b)
    have opposite : PairsCrossOn (ψ.cycleImage D') (ψ.pt D'[0]) (ψ.pt (D'[p c]'(posD c)))
        (ψ.pt (D'[p b]'(posD b))) (ψ.pt (D'[p d]'(posD d))) := by
      obtain ⟨ha, hd, hc, hb, hac, hdb, had, hab, hcd, hcb, hsep⟩ := h'
      exact ⟨ha, hb, hc, hd, hac, hdb.symm, hab, had, hcb, hcd, hsep.symm⟩
    simpa only [getD₀, getD, D', ψ.cycleImage_rotate] using opposite

end Paper2.HighTangle
