module

public import Paper2.HexagonK33

/-! Subarcs of a simple cycle, with their precise position bounds. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {u v : V}

def walkInterval (c : G.Walk u v) (a b : ℕ) (h : a ≤ b) :
    G.Walk (c.getVert a) (c.getVert b) :=
  ((c.drop a).take (b - a)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le h])

theorem walkInterval_support (c : G.Walk u v) (a b : ℕ) (h : a ≤ b)
    {x : V} (hx : x ∈ walkVertices (walkInterval c a b h)) :
    ∃ j : ℕ, a ≤ j ∧ j ≤ b ∧ c.getVert j = x := by
  change x ∈ (walkInterval c a b h).support at hx
  simp only [walkInterval, Walk.support_copy] at hx
  obtain ⟨j, hj, hjLen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.take_getVert, Walk.drop_getVert] at hj
  have hb := Nat.min_le_left (b - a) j
  exact ⟨a + min (b - a) j, by omega, by omega, hj⟩

theorem walkInterval_vertex (c : G.Walk u v) {a b j : ℕ} (h : a ≤ b)
    (ha : a ≤ j) (hb : j ≤ b) : c.getVert j ∈ walkVertices (walkInterval c a b h) := by
  change c.getVert j ∈ (walkInterval c a b h).support
  simp only [walkInterval, Walk.support_copy]
  have hh := ((c.drop a).take (b - a)).getVert_mem_support (j - a)
  have he : ((c.drop a).take (b - a)).getVert (j - a) = c.getVert j := by
    rw [Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right (Nat.sub_le_sub_right hb a), Nat.add_sub_of_le ha]
  exact he ▸ hh

theorem WalkInterval.isPath (c : G.Walk u v) (hp : c.IsPath) {a b : ℕ} (h : a ≤ b) :
    (walkInterval c a b h).IsPath := by
  simpa [walkInterval] using (hp.drop a).take (b - a)

theorem cycleArc_isPath {c : G.Walk u u} (hc : c.IsCycle) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ c.length) (hi : 0 < a ∨ b < c.length) : (walkInterval c a b hab).IsPath := by
  have hd : 0 < c.length := Walk.not_nil_iff_lt_length.mp hc.not_nil
  rw [Walk.isPath_def]
  apply List.nodup_iff_injective_getElem.mpr
  intro i j hij
  have hi' : i.val ≤ (walkInterval c a b hab).length := by
    exact Nat.lt_succ_iff.mp (i.isLt.trans_le (Walk.length_support _).le)
  have hj' : j.val ≤ (walkInterval c a b hab).length := by
    exact Nat.lt_succ_iff.mp (j.isLt.trans_le (Walk.length_support _).le)
  have hlen : (walkInterval c a b hab).length = b - a := by
    rw [walkInterval, Walk.length_copy, Walk.take_length, Walk.drop_length, Nat.min_eq_left
      (Nat.sub_le_sub_right hb _)]
  have he : c.getVert (a + i.val) = c.getVert (a + j.val) := by
    have evaluate (k : ℕ) (hk : k ≤ b - a) : (walkInterval c a b hab).getVert k = c.getVert (a + k) := by
      rw [walkInterval, Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right hk]
    have he : (walkInterval c a b hab).getVert i.val = (walkInterval c a b hab).getVert j.val := by
      simpa only [Walk.support_getElem_eq_getVert] using hij
    exact (evaluate i.val (hlen ▸ hi')).symm.trans (he.trans (evaluate j.val (hlen ▸ hj')))
  have h₀ : a + i.val ≤ b := by omega
  have h₁ : a + j.val ≤ b := by omega
  apply Fin.ext
  rcases hi with hi | hi
  · have h := hc.getVert_injOn (show 1 ≤ a + i.val ∧ a + i.val ≤ c.length by omega)
      (show 1 ≤ a + j.val ∧ a + j.val ≤ c.length by omega) he
    omega
  · have h := hc.getVert_injOn' (show a + i.val ≤ c.length - 1 by omega)
      (show a + j.val ≤ c.length - 1 by omega) he
    omega


namespace SixCycle

def next (i : Fin 6) : Fin 6 := ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

theorem next_val {i : Fin 6} (hi : i.val < 5) : (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)

def interval (pos : Fin 6 → ℕ) (i : Fin 6) (k : ℕ) : Prop :=
  if i.val < 5 then pos i ≤ k ∧ k ≤ pos (next i) else pos i ≤ k ∨ k ≤ pos (next i)

theorem interval_of_vertex {pos : Fin 6 → ℕ} (hm : StrictMono pos) {i j : Fin 6}
    (h : interval pos i (pos j)) : j = i ∨ j = next i := by
  by_cases hi : i.val < 5
  · rw [interval, ite_eq_left hi] at h
    have hl := hm.le_iff_le.mp h.1
    have hr := hm.le_iff_le.mp h.2
    have hn := next_val hi
    change i.val ≤ j.val at hl
    change j.val ≤ (next i).val at hr
    exact (show j.val = i.val ∨ j.val = (next i).val by omega).imp Fin.ext Fin.ext
  · rw [interval, ite_eq_right hi] at h
    have he : i.val = 5 := by have := i.isLt; omega
    have hn : next i = 0 := by apply Fin.ext; change (i.val + 1) % 6 = 0; omega
    rcases h with hl | hr
    · have hl := hm.le_iff_le.mp hl
      change i.val ≤ j.val at hl
      exact Or.inl (Fin.ext (by have := j.isLt; omega))
    · have hr := hm.le_iff_le.mp hr
      simpa [hn] using Or.inr (a := j = i) (le_antisymm (hn ▸ hr) (Fin.zero_le j))

theorem common_interval {pos : Fin 6 → ℕ} (hm : StrictMono pos) {i j : Fin 6} (hne : i ≠ j)
    {k : ℕ} (hi : interval pos i k) (hj : interval pos j k) :
    ∃ a, k = pos a ∧ (a = i ∨ a = next i) ∧ (a = j ∨ a = next j) := by
  have order {i j : Fin 6} (h : i < j) (hi : interval pos i k) (hj : interval pos j k) :
      ∃ a, k = pos a := by
    have hi' : i.val < 5 := by have := j.isLt; change i.val < j.val at h; omega
    rw [interval, ite_eq_left hi'] at hi
    by_cases hj' : j.val < 5
    · rw [interval, ite_eq_left hj'] at hj
      have hle : next i ≤ j := by
        change (next i).val ≤ j.val
        rw [next_val hi']
        exact h
      exact ⟨j, le_antisymm (hi.2.trans (hm.monotone hle)) hj.1⟩
    · rw [interval, ite_eq_right hj'] at hj
      have he : j.val = 5 := by have := j.isLt; omega
      have hn : next j = 0 := by apply Fin.ext; change (j.val + 1) % 6 = 0; omega
      rcases hj with hj | hj
      · have hle : next i ≤ j := by
          change (next i).val ≤ j.val
          rw [next_val hi']
          exact h
        exact ⟨j, le_antisymm (hi.2.trans (hm.monotone hle)) hj⟩
      · rw [hn] at hj
        exact ⟨0, le_antisymm hj ((hm.monotone (Fin.zero_le i)).trans hi.1)⟩
  have posOf : ∃ a, k = pos a := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact order h hi hj
    · exact order h hj hi
  obtain ⟨a, rfl⟩ := posOf
  exact ⟨a, rfl, interval_of_vertex hm hi, interval_of_vertex hm hj⟩

private theorem append_end {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ w ∈ p.support, w ∈ q.support → w = y) : (p.append q).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  intro w hp' hq'
  have hw := h w hp' (List.mem_of_mem_tail hq')
  have hn := hq.support_nodup
  rw [← q.cons_tail_support] at hn
  exact (List.nodup_cons.mp hn).1 (hw ▸ hq')

theorem arcs {c : G.Walk u u} (hc : c.IsCycle) (pos : Fin 6 → ℕ)
    (hm : StrictMono pos) (hlen : ∀ i, pos i < c.length) (i : Fin 6) :
    ∃ p : G.Walk (c.getVert (pos i)) (c.getVert (pos (next i))), p.IsPath ∧
      ∀ x ∈ walkVertices p, ∃ k, k < c.length ∧ interval pos i k ∧ c.getVert k = x := by
  by_cases hi : i.val < 5
  · have hle : i ≤ next i := by
      change i.val ≤ (next i).val
      rw [next_val hi]
      omega
    have hc' := (hlen (next i))
    let p := walkInterval c (pos i) (pos (next i)) (hm.monotone hle)
    refine ⟨p, cycleArc_isPath hc _ hc'.le (Or.inr hc'), ?_⟩
    intro x hx
    obtain ⟨k, h₁, h₂, he⟩ := walkInterval_support c _ _ _ hx
    exact ⟨k, h₂.trans_lt hc', by rw [interval, ite_eq_left hi]; exact ⟨h₁, h₂⟩, he⟩
  · have hi' : i.val = 5 := by have := i.isLt; omega
    have hn : next i = 0 := by apply Fin.ext; change (i.val + 1) % 6 = 0; omega
    have hpos : 0 < pos i := by
      have h := hm (show (0 : Fin 6) < i from by change 0 < i.val; omega)
      omega
    let p := (walkInterval c (pos i) c.length (hlen i).le).copy rfl c.getVert_length
    let q := (walkInterval c 0 (pos (next i)) (Nat.zero_le _)).copy c.getVert_zero rfl
    have hp : p.IsPath := by
      simpa only [p, Walk.isPath_copy] using (cycleArc_isPath hc (hlen i).le le_rfl (Or.inl hpos))
    have hq : q.IsPath := by
      simpa only [q, Walk.isPath_copy] using
        (cycleArc_isPath hc (Nat.zero_le (pos (next i))) (hlen (next i)).le (Or.inr (hlen (next i))))
    have p_mem {x : V} (h : x ∈ walkVertices p) :
        ∃ k, pos i ≤ k ∧ k ≤ c.length ∧ c.getVert k = x := by
      exact walkInterval_support c _ _ _ (by simpa only [walkVertices, p, Walk.support_copy] using h)
    have q_mem {x : V} (h : x ∈ walkVertices q) :
        ∃ k, 0 ≤ k ∧ k ≤ pos (next i) ∧ c.getVert k = x :=
      walkInterval_support c _ _ _ (by simpa only [walkVertices, q, Walk.support_copy] using h)
    have meet (x : V) (hx : x ∈ p.support) (hy : x ∈ q.support) : x = u := by
      obtain ⟨k, hk, hk', he⟩ := p_mem hx
      obtain ⟨l, _, hl, hf⟩ := q_mem hy
      by_cases hLast : k = c.length
      · exact he.symm.trans (hLast ▸ c.getVert_length)
      have hklen : k ≤ c.length - 1 := by omega
      have hllen : l ≤ c.length - 1 := by have := hlen (next i); omega
      have eq := hc.getVert_injOn' hklen hllen (he.trans hf.symm)
      have hlt : pos (next i) < pos i := by rw [hn]; exact hm (show (0 : Fin 6) < i from by change 0 < i.val; omega)
      omega
    refine ⟨p.append q, append_end hp hq meet, ?_⟩
    intro x hx
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · obtain ⟨k, hk, hl, he⟩ := p_mem h
      by_cases hLast : k = c.length
      · refine ⟨0, Walk.not_nil_iff_lt_length.mp hc.not_nil, ?_, c.getVert_zero.trans (c.getVert_length.symm.trans ((congrArg c.getVert hLast).symm.trans he))⟩
        rw [interval, ite_eq_right hi]
        exact Or.inr (Nat.zero_le _)
      · exact ⟨k, lt_of_le_of_ne hl hLast, by rw [interval, ite_eq_right hi]; exact Or.inl hk, he⟩
    · obtain ⟨k, _, hl, he⟩ := q_mem h
      exact ⟨k, hl.trans_lt (hlen _), by rw [interval, ite_eq_right hi]; exact Or.inr hl, he⟩



def first (i : Fin 3) : Fin 6 := i.castLE (by decide)

def opposite (i : Fin 3) : Fin 6 := ⟨i.val + 3, by have := i.isLt; omega⟩

private def chordEdge (i : Fin 3) : Fin 9 := ⟨i.val + 6, by have := i.isLt; omega⟩

private theorem perimeter_labels : ∀ i : Fin 6,
    K33Subdivision.hexStart (i.castLE (by decide)) = i ∧
      K33Subdivision.hexFinish (i.castLE (by decide)) = next i := by decide

private theorem chord_labels : ∀ i : Fin 3,
    K33Subdivision.hexStart (chordEdge i) = first i ∧
      K33Subdivision.hexFinish (chordEdge i) = opposite i := by decide

/-- Opposite chords on six ordered vertices of a literal cycle form
a subdivision of the complete bipartite obstruction. -/
theorem exists_K33_in {c : G.Walk u u} (hc : c.IsCycle) (pos : Fin 6 → ℕ)
    (hm : StrictMono pos) (hlen : ∀ i, pos i < c.length)
    (chord : ∀ i : Fin 3, G.Walk (c.getVert (pos (first i))) (c.getVert (pos (opposite i))))
    (path : ∀ i, (chord i).IsPath)
    (disj : Pairwise fun i j => Disjoint (walkVertices (chord i)) (walkVertices (chord j)))
    (clean : ∀ i x, x ∈ walkVertices (chord i) → x ∈ walkVertices c →
      x = c.getVert (pos (first i)) ∨ x = c.getVert (pos (opposite i)))
    (A : Set V) (inside_c : walkVertices c ⊆ A) (inside_chord : ∀ i, walkVertices (chord i) ⊆ A) :
    ∃ S : K33Subdivision G, ∀ i j, walkVertices (S.walk i j) ⊆ A := by
  classical
  have point (i j : ℕ) (hi : i < c.length) (hj : j < c.length) :
      c.getVert i = c.getVert j → i = j :=
    hc.getVert_injOn' (by omega : i ≤ c.length - 1) (by omega : j ≤ c.length - 1)
  let v : Fin 6 ↪ V := ⟨fun i => c.getVert (pos i), fun i j h =>
    hm.injective (point _ _ (hlen i) (hlen j) h)⟩
  have build (e : Fin 9) :
      ∃ p : G.Walk (v (K33Subdivision.hexStart e)) (v (K33Subdivision.hexFinish e)), p.IsPath ∧
        ∀ x ∈ walkVertices p,
          (∃ i : Fin 6, e = i.castLE (by decide) ∧ ∃ j < c.length, interval pos i j ∧ c.getVert j = x) ∨
            ∃ i : Fin 3, e = chordEdge i ∧ x ∈ walkVertices (chord i) := by
    by_cases he : e.val < 6
    · let i : Fin 6 := ⟨e.val, he⟩
      have hei : e = i.castLE (by decide) := Fin.ext rfl
      rw [hei]
      obtain ⟨p, hp, hpinfo⟩ := arcs hc pos hm hlen i
      refine ⟨p.copy (congrArg v (perimeter_labels i).1.symm) (congrArg v (perimeter_labels i).2.symm),
        by simpa using hp, ?_⟩
      intro x hx
      exact Or.inl ⟨i, rfl, hpinfo x (by simpa only [walkVertices, Walk.support_copy] using hx)⟩
    · let i : Fin 3 := ⟨e.val - 6, by have := e.isLt; omega⟩
      have hei : e = chordEdge i := Fin.ext (by change e.val = e.val - 6 + 6; omega)
      rw [hei]
      refine ⟨(chord i).copy (congrArg v (chord_labels i).1.symm) (congrArg v (chord_labels i).2.symm),
        by simpa using path i, ?_⟩
      intro x hx
      exact Or.inr ⟨i, rfl, by simpa only [walkVertices, Walk.support_copy] using hx⟩
  choose p hp using build
  refine K33Subdivision.exists_of_hexagon_in v p (fun e => (hp e).1) ?_ A ?_
  swap
  · intro e x hx
    rcases (hp e).2 x hx with ⟨_, _, j, _, _, he⟩ | ⟨i, _, h⟩
    · exact inside_c (he ▸ c.getVert_mem_support j)
    · exact inside_chord i h
  intro e f hne x hx hy
  have mixed {i : Fin 6} {j : Fin 3} {k : ℕ} (hk : k < c.length) (hki : interval pos i k)
      (he : c.getVert k = x) (hj : x ∈ walkVertices (chord j)) :
      ∃ a : Fin 6, x = v a ∧ (a = i ∨ a = next i) ∧ (a = first j ∨ a = opposite j) := by
    rcases clean j x hj (he ▸ c.getVert_mem_support k) with h | h
    · have hl := point _ _ hk (hlen (first j)) (he.trans h)
      exact ⟨first j, h, interval_of_vertex hm (hl ▸ hki), Or.inl rfl⟩
    · have hl := point _ _ hk (hlen (opposite j)) (he.trans h)
      exact ⟨opposite j, h, interval_of_vertex hm (hl ▸ hki), Or.inr rfl⟩
  rcases (hp e).2 x hx with ⟨i, rfl, a, ha, hi, hix⟩ | ⟨i, rfl, hi⟩ <;>
    rcases (hp f).2 x hy with ⟨j, rfl, b, hb, hj, hjx⟩ | ⟨j, rfl, hj⟩
  · have he := point _ _ ha hb (hix.trans hjx.symm)
    subst b
    obtain ⟨k, rfl, h₁, h₂⟩ := common_interval hm (fun he => hne (congrArg (Fin.castLE (by decide : 6 ≤ 9)) he)) hi hj
    exact ⟨k, hix.symm, by simpa only [perimeter_labels] using h₁, by simpa only [perimeter_labels] using h₂⟩
  · obtain ⟨k, h, h₁, h₂⟩ := mixed ha hi hix hj
    exact ⟨k, h, by simpa only [perimeter_labels] using h₁, by simpa only [chord_labels] using h₂⟩
  · obtain ⟨k, h, h₁, h₂⟩ := mixed hb hj hjx hi
    exact ⟨k, h, by simpa only [chord_labels] using h₂, by simpa only [perimeter_labels] using h₁⟩
  · exact (Set.disjoint_left.mp (disj (fun he => hne (congrArg chordEdge he))) hi hj).elim


theorem exists_K33 {c : G.Walk u u} (hc : c.IsCycle) (pos : Fin 6 → ℕ)
    (hm : StrictMono pos) (hlen : ∀ i, pos i < c.length)
    (chord : ∀ i : Fin 3, G.Walk (c.getVert (pos (first i))) (c.getVert (pos (opposite i))))
    (path : ∀ i, (chord i).IsPath)
    (disj : Pairwise fun i j => Disjoint (walkVertices (chord i)) (walkVertices (chord j)))
    (clean : ∀ i x, x ∈ walkVertices (chord i) → x ∈ walkVertices c →
      x = c.getVert (pos (first i)) ∨ x = c.getVert (pos (opposite i))) :
    Nonempty (K33Subdivision G) := by
  obtain ⟨S, _⟩ := exists_K33_in hc pos hm hlen chord path disj clean univ (subset_univ _) (fun _ => subset_univ _)
  exact ⟨S⟩

end SixCycle

end Paper2
