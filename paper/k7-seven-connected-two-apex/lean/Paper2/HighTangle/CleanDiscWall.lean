module

public import GraphMinor.GM16.Section4Wall
public import Paper2.HighTangle.CycleSplice

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Set SimpleGraph

/-- Lattice coordinates of the finite rectangular wall. -/
abbrev WallVertex (n : ℕ) := Fin (2 * n + 1) × Fin n

/-- A horizontal interval of a wall is a path through exactly its lattice
vertices. -/
theorem wall_row_path_ordered {n lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < 2 * n + 1) (row : Fin n) :
    ∃ P : (sphereWallSimpleGraph n).Walk (⟨lo, hlo.trans_lt hhi⟩, row) (⟨hi, hhi⟩, row),
      P.IsPath ∧ walkVertices P = {v | v.2 = row ∧ lo ≤ v.1.val ∧ v.1.val ≤ hi} ∧
      P.length = hi - lo ∧ ∀ i ≤ P.length, (P.getVert i).1.val = lo + i ∧ (P.getVert i).2 = row := by
  induction hi, hlo using Nat.le_induction with
  | base =>
    refine ⟨.nil, Walk.IsPath.nil, ?_, (Nat.sub_self _).symm, ?_⟩
    · ext v
      refine ⟨?_, ?_⟩
      · intro h
        have he : v = (⟨lo, hhi⟩, row) := List.mem_singleton.1 h
        subst v
        exact ⟨rfl, le_rfl, le_rfl⟩
      · rintro ⟨he, ha, hb⟩
        exact List.mem_singleton.2 (Prod.ext (Fin.ext (Nat.le_antisymm hb ha)) he)
    · intro i hi
      have he : i = 0 := Nat.eq_zero_of_le_zero hi
      simp [he]
  | succ i hli ih =>
    have hi : i < 2 * n + 1 := by omega
    obtain ⟨P, hp, hP, hlen, hvert⟩ := ih hi
    let x : WallVertex n := (⟨i, hi⟩, row)
    let y : WallVertex n := (⟨i + 1, hhi⟩, row)
    have hxy : (sphereWallSimpleGraph n).Adj x y := Or.inl ⟨rfl, Or.inl rfl⟩
    let e := hxy.toWalk
    have he : e.IsPath := cons_isPath Walk.IsPath.nil (fun h => hxy.ne (List.mem_singleton.1 h))
    refine ⟨P.append e, append_isPath hp he ?_, ?_, ?_, ?_⟩
    · intro v hv hve
      change v ∈ [x, y] at hve
      rcases List.mem_cons.1 hve with he | he
      · exact he
      · have hyP : y ∈ walkVertices P := List.mem_singleton.1 he ▸ hv
        have hh := (hP ▸ hyP).2.2
        exact False.elim (Nat.not_succ_le_self i hh)
    · ext v
      change v ∈ (P.append e).support ↔ _
      rw [Walk.mem_support_append_iff]
      change v ∈ walkVertices P ∨ v ∈ [x, y] ↔ _
      rw [hP]
      constructor
      · rintro (⟨hr, hl, hh⟩ | h)
        · exact ⟨hr, hl, hh.trans (Nat.le_succ i)⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact ⟨rfl, hli, Nat.le_succ i⟩
          · obtain rfl := List.mem_singleton.1 h
            exact ⟨rfl, hli.trans (Nat.le_succ i), le_rfl⟩
      · rintro ⟨hr, hl, hh⟩
        by_cases hn : v.1.val ≤ i
        · exact Or.inl ⟨hr, hl, hn⟩
        · have hv : v.1.val = i + 1 := by omega
          exact Or.inr (List.mem_cons.2 (Or.inr (List.mem_singleton.2 (Prod.ext (Fin.ext hv) hr))))
    · rw [Walk.length_append, hlen]
      change i - lo + 1 = i + 1 - lo
      omega
    · intro j hj
      have heLen : e.length = 1 := rfl
      rw [Walk.length_append, heLen] at hj
      by_cases hjP : j ≤ P.length
      · rw [Walk.getVert_append', ite_eq_left hjP]
        exact hvert j hjP
      · have hlast : j = (P.append e).length := by rw [Walk.length_append, heLen]; omega
        have hget : (P.append e).getVert j = y := by rw [hlast, Walk.getVert_length]
        rw [hget]
        exact ⟨by change i + 1 = lo + j; omega, rfl⟩

/-- A horizontal interval of a wall is a path through exactly its lattice vertices. -/
theorem wall_row_path {n lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < 2 * n + 1) (row : Fin n) :
    ∃ P : (sphereWallSimpleGraph n).Walk (⟨lo, hlo.trans_lt hhi⟩, row) (⟨hi, hhi⟩, row),
      P.IsPath ∧ walkVertices P = {v | v.2 = row ∧ lo ≤ v.1.val ∧ v.1.val ≤ hi} := by
  obtain ⟨P, hP, hv, _, _⟩ := wall_row_path_ordered hlo hhi row
  exact ⟨P, hP, hv⟩

/-- Join two wall vertices through a different row, using the specified
vertical edges at the ends. -/
theorem wall_row_detour {n a c : ℕ} (hac : a < c) (hc : c < 2 * n + 1)
    (row middle : Fin n) (hne : row ≠ middle)
    (haEdge : (sphereWallSimpleGraph n).Adj (⟨a, hac.le.trans_lt hc⟩, row) (⟨a, hac.le.trans_lt hc⟩, middle))
    (hcEdge : (sphereWallSimpleGraph n).Adj (⟨c, hc⟩, row) (⟨c, hc⟩, middle)) :
    ∃ P : (sphereWallSimpleGraph n).Walk (⟨a, hac.le.trans_lt hc⟩, row) (⟨c, hc⟩, row),
      P.IsPath ∧ walkVertices P =
        {(⟨a, hac.le.trans_lt hc⟩, row), (⟨c, hc⟩, row)} ∪
          {v | v.2 = middle ∧ a ≤ v.1.val ∧ v.1.val ≤ c} := by
  obtain ⟨Q, hQ, hQV⟩ := wall_row_path hac.le hc middle
  let p : WallVertex n := (⟨a, hac.le.trans_lt hc⟩, row)
  let q : WallVertex n := (⟨c, hc⟩, row)
  have hrow (v : WallVertex n) (hv : v ∈ Q.support) : v.2 = middle :=
    (hQV ▸ (show v ∈ walkVertices Q from hv)).1
  let T := Walk.cons haEdge Q
  have hT : T.IsPath := cons_isPath hQ (fun hp => hne (hrow p hp))
  have hq : q ∉ T.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    intro h
    rcases List.mem_cons.1 h with he | he
    · exact hac.ne' (congrArg (fun v : WallVertex n => v.1.val) he)
    · exact hne (hrow q he)
  let P := (Walk.cons hcEdge T.reverse).reverse
  refine ⟨P, (cons_isPath hT.reverse hq).reverse, ?_⟩
  ext v
  change v ∈ P.support ↔ _
  simp only [P, T, Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons,
    mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  have hv : v ∈ Q.support ↔ v.2 = middle ∧ a ≤ v.1.val ∧ v.1.val ≤ c := by
    change v ∈ walkVertices Q ↔ _
    rw [hQV]
    rfl
  rw [hv]
  tauto

/-- Two adjacent wall columns form a strip with a bottom-to-top path
starting and ending in either chosen column. -/
theorem wall_strip_path {n col : ℕ} (hcol : col + 1 < 2 * n + 1)
    (bot top : Fin n) (hrow : bot ≤ top) (offset : Fin 2) :
    ∃ P : (sphereWallSimpleGraph n).Walk
        (⟨col + offset.val, by have := offset.isLt; omega⟩, bot)
        (⟨col + offset.val, by have := offset.isLt; omega⟩, top),
      P.IsPath ∧ ∀ v ∈ P.support, col ≤ v.1.val ∧ v.1.val ≤ col + 1 ∧ bot ≤ v.2 ∧ v.2 ≤ top := by
  let G := sphereWallSimpleGraph n
  let X : Set (WallVertex n) := {v | col ≤ v.1.val ∧ v.1.val ≤ col + 1 ∧ bot ≤ v.2 ∧ v.2 ≤ top}
  have hbot : bot.val ≤ top.val := hrow
  let point (x : Fin 2) (j : ℕ) (hlo : bot.val ≤ j) (hhi : j ≤ top.val) : X := by
    have := x.isLt
    refine ⟨(⟨col + x.val, by omega⟩, ⟨j, hhi.trans_lt top.isLt⟩), ?_⟩
    change col ≤ col + x.val ∧ col + x.val ≤ col + 1 ∧ bot.val ≤ j ∧ j ≤ top.val
    exact ⟨by omega, by omega, hlo, hhi⟩
  have hor (j : ℕ) (hlo : bot.val ≤ j) (hhi : j ≤ top.val) :
      (G.induce X).Adj (point 0 j hlo hhi) (point 1 j hlo hhi) := Or.inl ⟨rfl, Or.inl rfl⟩
  have vert (x : Fin 2) (j : ℕ) (hlo : bot.val ≤ j) (hhi : j + 1 ≤ top.val)
      (hev : Even (col + x.val + j)) :
      (G.induce X).Adj (point x j hlo (by omega)) (point x (j + 1) (by omega) hhi) :=
    Or.inr ⟨rfl, Or.inl ⟨rfl, hev⟩⟩
  have step (j : ℕ) (hlo : bot.val ≤ j) (hhi : j + 1 ≤ top.val) :
      (G.induce X).Reachable (point 0 j hlo (by omega)) (point 0 (j + 1) (by omega) hhi) := by
    by_cases hp : Even (col + j)
    · exact (vert 0 j hlo hhi (by simpa using hp)).reachable
    · have hp' : Even (col + 1 + j) := by
        rw [show col + 1 + j = col + j + 1 by omega, Nat.even_add_one]
        exact hp
      exact ((hor j hlo (by omega)).reachable.trans
        (vert 1 j hlo hhi (by simpa using hp')).reachable).trans
        (hor (j + 1) (by omega) hhi).symm.reachable
  have reachLow (j : ℕ) (hlo : bot.val ≤ j) : ∀ hhi : j ≤ top.val,
      (G.induce X).Reachable (point 0 bot.val le_rfl hbot) (point 0 j hlo hhi) := by
    induction j, hlo using Nat.le_induction with
    | base => intro _; exact .rfl
    | succ j hlo ih => intro hhi; exact (ih (by omega)).trans (step j hlo hhi)
  have conn : (G.induce X).Reachable (point offset bot.val le_rfl hbot) (point offset top.val hbot le_rfl) := by
    have hm := reachLow top.val hbot le_rfl
    fin_cases offset
    · exact hm
    · exact ((hor bot.val le_rfl hbot).symm.reachable.trans hm).trans
        (hor top.val hbot le_rfl).reachable
  obtain ⟨P, hp⟩ := conn.exists_isPath
  let j : G.induce X ↪g G := SimpleGraph.Embedding.induce X
  refine ⟨P.map j.toHom, hp.map j.injective, ?_⟩
  intro v hv
  have hv' : v ∈ P.support.map j.toHom := Walk.support_map j.toHom P ▸ hv
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hv'
  exact u.property

/-- A rectangular enclosure in the wall. Both horizontal sides are complete
row intervals; the vertical sides stay in their two-column strips. -/
theorem wall_rectangle_cycle_ordered {n l r : ℕ} (hgap : l + 1 < r) (hr : r + 1 < 2 * n + 1)
    (b t : Fin n) (hbt : b < t) :
    ∃ C : (sphereWallSimpleGraph n).Walk (⟨l + 1, by omega⟩, b) (⟨l + 1, by omega⟩, b),
      C.IsCycle ∧
      {v | (v.2 = b ∨ v.2 = t) ∧ l + 1 ≤ v.1.val ∧ v.1.val ≤ r} ⊆ walkVertices C ∧
      walkVertices C ⊆ {v | l ≤ v.1.val ∧ v.1.val ≤ r + 1 ∧ b ≤ v.2 ∧ v.2 ≤ t ∧
        (v.2 = b ∨ v.2 = t ∨ v.1.val ≤ l + 1 ∨ r ≤ v.1.val)} ∧
      ∃ k, k + (r - (l + 1)) < C.length ∧
        ∀ i ≤ r - (l + 1), (C.getVert (k + i)).1.val = r - i ∧ (C.getVert (k + i)).2 = t := by
  obtain ⟨B, hB, hBv⟩ := wall_row_path hgap.le (by omega) b
  obtain ⟨A, hA, hAv, hAlen, hAvert⟩ := wall_row_path_ordered hgap.le (by omega) t
  obtain ⟨L, hL, hLv⟩ := wall_strip_path (col := l) (by omega) b t hbt.le 1
  obtain ⟨R, hR, hRv⟩ := wall_strip_path (col := r) hr b t hbt.le 0
  have hbl (v : WallVertex n) (hvB : v ∈ B.support) (hvL : v ∈ L.support) :
      v = (⟨l + 1, by omega⟩, b) := by
    obtain ⟨hrow, hlo, _⟩ := hBv ▸ (show v ∈ walkVertices B from hvB)
    exact Prod.ext (Fin.ext (Nat.le_antisymm (hLv v hvL).2.1 hlo)) hrow
  have hbr (v : WallVertex n) (hvB : v ∈ B.support) (hvR : v ∈ R.support) :
      v = (⟨r, by omega⟩, b) := by
    obtain ⟨hrow, _, hhi⟩ := hBv ▸ (show v ∈ walkVertices B from hvB)
    exact Prod.ext (Fin.ext (Nat.le_antisymm hhi (hRv v hvR).1)) hrow
  have hal (v : WallVertex n) (hvA : v ∈ A.support) (hvL : v ∈ L.support) :
      v = (⟨l + 1, by omega⟩, t) := by
    obtain ⟨hrow, hlo, _⟩ := hAv ▸ (show v ∈ walkVertices A from hvA)
    exact Prod.ext (Fin.ext (Nat.le_antisymm (hLv v hvL).2.1 hlo)) hrow
  have har (v : WallVertex n) (hvA : v ∈ A.support) (hvR : v ∈ R.support) :
      v = (⟨r, by omega⟩, t) := by
    obtain ⟨hrow, _, hhi⟩ := hAv ▸ (show v ∈ walkVertices A from hvA)
    exact Prod.ext (Fin.ext (Nat.le_antisymm hhi (hRv v hvR).1)) hrow
  let P := B.append R
  let Q := A.reverse.append L.reverse
  have hP := append_isPath hB hR hbr
  have hQ := append_isPath hA.reverse hL.reverse (fun v hvA hvL =>
    hal v (by simpa using hvA) (by simpa using hvL))
  refine ⟨P.append Q, join_isCycle hP hQ ?_ (Or.inl ?_), ?_, ?_, P.length, ?_, ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro v ⟨hvP, hn⟩ ⟨hvQ, _⟩
    have hvP' : v ∈ B.support ∨ v ∈ R.support := (Walk.mem_support_append_iff _ _).1 hvP
    have hvQ' : v ∈ A.support ∨ v ∈ L.support := by
      change v ∈ Q.support at hvQ
      simpa only [Q, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] using hvQ
    rcases hvP' with hvB | hvR <;> rcases hvQ' with hvA | hvL
    · have h₁ := (hBv ▸ (show v ∈ walkVertices B from hvB)).1
      have h₂ := (hAv ▸ (show v ∈ walkVertices A from hvA)).1
      exact hbt.ne (h₁.symm.trans h₂)
    · exact hn (Or.inl (hbl v hvB hvL))
    · exact hn (Or.inr (har v hvA hvR))
    · exact (not_le_of_gt hgap) ((hRv v hvR).1.trans (hLv v hvL).2.1)
  · apply proper_length_of_three (x := (⟨r, by omega⟩, b))
    · exact (Walk.mem_support_append_iff _ _).2 (Or.inl B.end_mem_support)
    · exact fun he => hgap.ne' (congrArg (fun v : WallVertex n => v.1.val) he)
    · exact fun he => hbt.ne (congrArg Prod.snd he)
  · rintro v ⟨hrow, hlo, hhi⟩
    change v ∈ (P.append Q).support
    rw [Walk.mem_support_append_iff]
    rcases hrow with hrow | hrow
    · have hm : v ∈ walkVertices B := by rw [hBv]; exact ⟨hrow, hlo, hhi⟩
      exact Or.inl ((Walk.mem_support_append_iff _ _).2 (Or.inl hm))
    · have hm : v ∈ walkVertices A := by rw [hAv]; exact ⟨hrow, hlo, hhi⟩
      refine Or.inr ((Walk.mem_support_append_iff _ _).2 (Or.inl ?_))
      rw [Walk.support_reverse, List.mem_reverse]
      exact hm
  · intro v hv
    have hrow (y : Fin n) (hy : b ≤ y ∧ y ≤ t) (hside : y = b ∨ y = t)
        (hmem : v.2 = y ∧ l + 1 ≤ v.1.val ∧ v.1.val ≤ r) :
        l ≤ v.1.val ∧ v.1.val ≤ r + 1 ∧ b ≤ v.2 ∧ v.2 ≤ t ∧
        (v.2 = b ∨ v.2 = t ∨ v.1.val ≤ l + 1 ∨ r ≤ v.1.val) :=
      ⟨(Nat.le_succ l).trans hmem.2.1, hmem.2.2.trans (Nat.le_succ r), hmem.1.symm ▸ hy.1,
        hmem.1.symm ▸ hy.2, hside.elim (fun h => Or.inl (hmem.1.trans h))
          (fun h => Or.inr (Or.inl (hmem.1.trans h)))⟩
    change v ∈ (P.append Q).support at hv
    have hv' : v ∈ B.support ∨ v ∈ R.support ∨ v ∈ A.support ∨ v ∈ L.support := by
      simpa only [P, Q, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, or_assoc] using hv
    rcases hv' with hvB | hvR | hvA | hvL
    · have hm : v ∈ walkVertices B := hvB
      rw [hBv] at hm
      exact hrow b ⟨le_rfl, hbt.le⟩ (Or.inl rfl) hm
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hRv v hvR
      exact ⟨(Nat.le_succ l).trans (hgap.le.trans h₁), h₂, h₃, h₄, Or.inr (Or.inr (Or.inr h₁))⟩
    · have hm : v ∈ walkVertices A := hvA
      rw [hAv] at hm
      exact hrow t ⟨hbt.le, le_rfl⟩ (Or.inr rfl) hm
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hLv v hvL
      exact ⟨h₁, h₂.trans (hgap.le.trans (Nat.le_succ r)), h₃, h₄, Or.inr (Or.inr (Or.inl h₂))⟩
  · have hLpos : 0 < L.length := by
      exact Nat.pos_of_ne_zero fun h => hbt.ne (congrArg Prod.snd (Walk.eq_of_length_eq_zero h))
    simp only [Walk.length_append, Q, Walk.length_reverse, hAlen]
    omega
  · intro i hi
    rw [Walk.getVert_append, ite_eq_right (by omega), show P.length + i - P.length = i by omega]
    have hi' : i ≤ A.reverse.length := by simpa only [Walk.length_reverse, hAlen]
    change ((A.reverse.append L.reverse).getVert i).1.val = r - i ∧
      ((A.reverse.append L.reverse).getVert i).2 = t
    rw [Walk.getVert_append', ite_eq_left hi', Walk.getVert_reverse]
    obtain ⟨hc, ht⟩ := hAvert (A.length - i) (Nat.sub_le _ _)
    exact ⟨by omega, ht⟩

/-- A rectangular enclosure in the wall contains both complete row intervals
and stays in its prescribed boundary bands. -/
theorem wall_rectangle_cycle {n l r : ℕ} (hgap : l + 1 < r) (hr : r + 1 < 2 * n + 1)
    (b t : Fin n) (hbt : b < t) :
    ∃ C : (sphereWallSimpleGraph n).Walk (⟨l + 1, by omega⟩, b) (⟨l + 1, by omega⟩, b),
      C.IsCycle ∧
      {v | (v.2 = b ∨ v.2 = t) ∧ l + 1 ≤ v.1.val ∧ v.1.val ≤ r} ⊆ walkVertices C ∧
      walkVertices C ⊆ {v | l ≤ v.1.val ∧ v.1.val ≤ r + 1 ∧ b ≤ v.2 ∧ v.2 ≤ t ∧
        (v.2 = b ∨ v.2 = t ∨ v.1.val ≤ l + 1 ∨ r ≤ v.1.val)} := by
  obtain ⟨C, hC, hrows, hband, _, _, _⟩ := wall_rectangle_cycle_ordered hgap hr b t hbt
  exact ⟨C, hC, hrows, hband⟩

/-- Coordinate-separated rectangle bands give vertex-disjoint circuits.
The complete row intervals remain available as four alternating feet. -/
theorem wall_nested_rectangle_cycles {n k : ℕ} (l r : Fin k → ℕ) (b t : Fin k → Fin n)
    (hgap : ∀ i, l i + 1 < r i) (hr : ∀ i, r i + 1 < 2 * n + 1)
    (hbt : ∀ i, b i < t i)
    (hsep : ∀ ⦃i j⦄, i < j → l i + 1 < l j ∧ r j + 1 < r i ∧ b i < b j ∧ t j < t i) :
    ∃ (a : Fin k → WallVertex n) (C : ∀ i, (sphereWallSimpleGraph n).Walk (a i) (a i)),
      (∀ i, (C i).IsCycle ∧
        {v | (v.2 = b i ∨ v.2 = t i) ∧ l i + 1 ≤ v.1.val ∧ v.1.val ≤ r i} ⊆ walkVertices (C i)) ∧
      Pairwise (fun i j => Disjoint (walkVertices (C i)) (walkVertices (C j))) := by
  classical
  choose C hC hrows hband using fun i => wall_rectangle_cycle (hgap i) (hr i) (b i) (t i) (hbt i)
  refine ⟨fun i => (⟨l i + 1, by have := hgap i; have := hr i; omega⟩, b i),
    C, fun i => ⟨hC i, hrows i⟩, ?_⟩
  have sep {i j : Fin k} (hij : i < j) : Disjoint (walkVertices (C i)) (walkVertices (C j)) := by
    refine Set.disjoint_left.2 ?_
    intro v hv hj
    obtain ⟨hl, hh, hb, ht⟩ := hsep hij
    obtain ⟨hjl, hjr, hjb, hjt, _⟩ := hband j hj
    rcases (hband i hv).2.2.2.2 with he | he | he | he
    · exact (hb.trans_le hjb).ne' he
    · exact (hjt.trans_lt ht).ne he
    · exact (hl.trans_le hjl).not_ge he
    · exact (hjr.trans_lt hh).not_ge he
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim sep (fun h => (sep h).symm)

/-- In a wall, four consecutive feet on the top side of a rectangle
have detours joining alternating pairs on its two different sides. -/
theorem wall_alternating_top_detours {n l r a : ℕ} (hlo : l + 1 < a) (hhi : a + 3 < r)
    (hr : r < 2 * n + 1) (b t : Fin n) (hBelow : b.val + 1 < t.val) (hAbove : t.val + 1 < n)
    (hev : Even (a + t.val)) :
    let foot (i : Fin 4) : WallVertex n := (⟨a + i.val, by have := i.isLt; omega⟩, t)
    ∃ (P : (sphereWallSimpleGraph n).Walk (foot 1) (foot 3))
      (Q : (sphereWallSimpleGraph n).Walk (foot 0) (foot 2)), P.IsPath ∧ Q.IsPath ∧
      Disjoint (walkVertices P) (walkVertices Q) ∧
      walkVertices P \ {foot 1, foot 3} ⊆ {v | l + 1 < v.1.val ∧ v.1.val < r ∧ b < v.2 ∧ v.2 < t} ∧
      walkVertices Q \ {foot 0, foot 2} ⊆ {v | t < v.2} := by
  intro foot
  let u : Fin n := ⟨t.val + 1, hAbove⟩
  let d : Fin n := ⟨t.val - 1, by have := t.isLt; omega⟩
  have up (i : Fin 4) (h : Even (a + i.val + t.val)) :
      (sphereWallSimpleGraph n).Adj (foot i) ((foot i).1, u) := Or.inr ⟨rfl, Or.inl ⟨rfl, h⟩⟩
  have down (i : Fin 4) (h : Even (a + i.val + d.val)) :
      (sphereWallSimpleGraph n).Adj (foot i) ((foot i).1, d) :=
    Or.inr ⟨rfl, Or.inr ⟨by change t.val - 1 + 1 = t.val; omega, h⟩⟩
  have he₂ : Even (a + 2 + t.val) := by
    obtain ⟨k, hk⟩ := hev
    exact ⟨k + 1, by omega⟩
  have hd₁ : Even (a + 1 + d.val) := by
    have he : a + 1 + d.val = a + t.val := by dsimp [d]; omega
    exact he.symm ▸ hev
  have hd₃ : Even (a + 3 + d.val) := by
    have he : a + 3 + d.val = a + 2 + t.val := by dsimp [d]; omega
    exact he.symm ▸ he₂
  have htD : t ≠ d := by intro he; have hh := congrArg Fin.val he; dsimp [d] at hh; omega
  have htU : t ≠ u := by intro he; have hh := congrArg Fin.val he; dsimp [u] at hh; omega
  obtain ⟨P, hP, hPv⟩ := wall_row_detour (a := a + 1) (c := a + 3) (by omega) (by omega) t d htD
    (down 1 hd₁) (down 3 hd₃)
  obtain ⟨Q, hQ, hQv⟩ := wall_row_detour (a := a) (c := a + 2) (by omega) (by omega) t u htU
    (up 0 (by simpa using hev)) (up 2 he₂)
  change walkVertices P = {foot 1, foot 3} ∪ _ at hPv
  change walkVertices Q = {foot 0, foot 2} ∪ _ at hQv
  refine ⟨P, Q, hP, hQ, Set.disjoint_left.2 ?_, ?_, ?_⟩
  · intro v hvP hvQ
    rw [hPv] at hvP
    rw [hQv] at hvQ
    rcases hvP with hp | hp <;> rcases hvQ with hq | hq
    · rcases hp with hp | hp <;> rcases hq with hq | hq <;>
        have he := congrArg (fun x : WallVertex n => x.1.val) (hp.symm.trans hq) <;>
        dsimp [foot] at he <;> omega
    · exact htU (Or.elim hp (fun h => (congrArg Prod.snd h).symm.trans hq.1)
        (fun h => (congrArg Prod.snd h).symm.trans hq.1))
    · exact htD (Or.elim hq (fun h => (congrArg Prod.snd h).symm.trans hp.1)
        (fun h => (congrArg Prod.snd h).symm.trans hp.1))
    · have he := congrArg Fin.val (hp.1.symm.trans hq.1)
      dsimp [d, u] at he
      omega
  · rintro v ⟨hv, hn⟩
    rw [hPv] at hv
    obtain ⟨hy, hv₁, hv₂⟩ := hv.resolve_left hn
    refine ⟨by omega, by omega, ?_, ?_⟩
    · change b.val < v.2.val
      rw [hy]
      dsimp [d]
      omega
    · change v.2.val < t.val
      rw [hy]
      dsimp [d]
      omega
  · rintro v ⟨hv, hn⟩
    rw [hQv] at hv
    change t < v.2
    exact (hv.resolve_left hn).1.symm ▸ (show t < u from Nat.lt_succ_self _)

/-- Even translations preserve the brick pattern. A smaller rectangular wall
therefore occurs as an induced subwall on any sufficiently large even offset. -/
theorem wall_translate_embedding {n m a b : ℕ}
    (ha : a + 2 * m < 2 * n + 1) (hb : b + m ≤ n) (he : Even (a + b)) :
    ∃ f : sphereWallSimpleGraph m ↪g sphereWallSimpleGraph n,
      ∀ v, (f v).1.val = a + v.1.val ∧ (f v).2.val = b + v.2.val := by
  let f (v : WallVertex m) : WallVertex n :=
    (⟨a + v.1.val, by have := v.1.isLt; omega⟩, ⟨b + v.2.val, by have := v.2.isLt; omega⟩)
  have h₁ (u v : WallVertex m) : (f u).1 = (f v).1 ↔ u.1 = v.1 := by
    simp only [f, Nat.add_left_cancel_iff, Fin.ext_iff]
  have h₂ (u v : WallVertex m) : (f u).2 = (f v).2 ↔ u.2 = v.2 := by
    simp only [f, Nat.add_left_cancel_iff, Fin.ext_iff]
  have hs₁ (u v : WallVertex m) : (f u).1.val + 1 = (f v).1.val ↔ u.1.val + 1 = v.1.val := by
    dsimp [f]
    omega
  have hs₂ (u v : WallVertex m) : (f u).2.val + 1 = (f v).2.val ↔ u.2.val + 1 = v.2.val := by
    dsimp [f]
    omega
  have hp (v : WallVertex m) : Even ((f v).1.val + (f v).2.val) ↔ Even (v.1.val + v.2.val) := by
    change Even (a + v.1.val + (b + v.2.val)) ↔ _
    rw [show a + v.1.val + (b + v.2.val) = (a + b) + (v.1.val + v.2.val) by omega, Nat.even_add]
    exact ⟨fun h => h.1 he, fun h => ⟨fun _ => h, fun _ => he⟩⟩
  refine ⟨⟨⟨f, fun u v h => Prod.ext ((h₁ u v).1 (congrArg Prod.fst h))
    ((h₂ u v).1 (congrArg Prod.snd h))⟩, ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  intro u v
  change (sphereWallSimpleGraph n).Adj (f u) (f v) ↔ (sphereWallSimpleGraph m).Adj u v
  simp only [sphereWallSimpleGraph, h₁, h₂, hs₁, hs₂, hp]

end Paper2.HighTangle
