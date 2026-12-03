module

public import Paper2.ExtHT2018.FreeRim

/-! Index the three segments of a subdivided triangle from an escape vertex. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem dropUntil_append_left [DecidableEq V] {a b c d : V}
    (p : G.Walk a b) (q : G.Walk b c) (hd : d ∈ p.support) :
    (p.append q).dropUntil d (p.support_subset_support_append_left q hd) = (p.dropUntil d hd).append q := by
  induction p with
  | nil =>
    have he := Walk.mem_support_nil_iff.mp hd
    subst d
    simp [Walk.dropUntil]
  | @cons a b t h p ih =>
    by_cases he : a = d
    · subst d
      simp [Walk.dropUntil]
    · have hm : d ∈ p.support := (List.mem_cons.mp hd).resolve_left (Ne.symm he)
      simpa only [Walk.cons_append, Walk.dropUntil, dite_eq_right he] using ih q hm

private theorem support_view {d x y : V} {P : G.Walk d d} (h : P.IsCycle)
    (p : G.Walk x y) {k : ℕ} (hk : k + p.length ≤ P.length)
    (hh : ∀ j ≤ p.length, P.getVert (k + j) = p.getVert j)
    (i : Fin P.length) :
    P.getVert i.val ∈ p.support ↔
      (k ≤ i.val ∧ i.val ≤ k + p.length) ∨ (k + p.length = P.length ∧ i.val = 0) := by
  have hinj {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
      (he : P.getVert i = P.getVert j) : i = j :=
    h.getVert_injOn' (show i ≤ P.length - 1 by omega) (show j ≤ P.length - 1 by omega) he
  constructor
  · intro hi
    obtain ⟨j, hj, hj'⟩ := Walk.mem_support_iff_exists_getVert.mp hi
    have he : P.getVert i.val = P.getVert (k + j) := hj.symm.trans (hh j hj').symm
    by_cases hk' : k + j < P.length
    · have hi' := hinj i.isLt hk' he
      exact Or.inl ⟨by omega, by omega⟩
    · have heng : k + j = P.length := by omega
      have hi' : i.val = 0 := hinj i.isLt (by have := i.isLt; omega) (by
        simpa only [heng, Walk.getVert_length, Walk.getVert_zero] using he)
      exact Or.inr ⟨by omega, hi'⟩
  · rintro (⟨hi, hi'⟩ | ⟨h₁,h₂⟩)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      exact hj.symm ▸ hh j (by omega) ▸ p.getVert_mem_support j
    · have hh' := hh p.length le_rfl
      rw [h₁, Walk.getVert_length, Walk.getVert_length] at hh'
      rw [h₂, Walk.getVert_zero, hh']
      exact p.end_mem_support

/-- The cyclic list with its repeated last vertex removed commutes
with concatenating walk segments. -/
theorem support_dropLast_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append,
    List.dropLast_append_of_ne_nil (by simp)]

/-- A cyclic indexing of a subdivided triangular face, starting at an
interior point of the segment from the third branch to the first. -/
theorem exists_triangle_rim [Finite U] (M : Subdivision F G)
    {a b c : U} (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a)
    {d : V} (hd : d ∈ (M.path hca).support) (hda : d ≠ M.branch a) (hdc : d ≠ M.branch c) :
    ∃ (n : ℕ) (f : Fin n ↪ V) (ia ib ic id : Fin n),
      List.ofFn (fun i => f i) ~r (((M.path hab).append (M.path hbc)).append (M.path hca)).support.dropLast ∧
      range f = (M.image (inducedSubgraph F {a, b, c})).verts ∧
      (∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j)) ∧
      (∀ i j : Fin n, i.val + 1 = n → j.val = 0 → G.Adj (f i) (f j)) ∧
      id.val = 0 ∧ 0 < ia.val ∧ ia < ib ∧ ib < ic ∧
      f ia = M.branch a ∧ f ib = M.branch b ∧ f ic = M.branch c ∧ f id = d ∧
      (∀ i : Fin n, f i ∈ (M.path hab).support ↔ ia.val ≤ i.val ∧ i.val ≤ ib.val) ∧
      (∀ i : Fin n, f i ∈ (M.path hbc).support ↔ ib.val ≤ i.val ∧ i.val ≤ ic.val) ∧
      ∀ i : Fin n, f i ∈ (M.path hca).support ↔ ic.val ≤ i.val ∨ i.val ≤ ia.val := by
  classical
  let p := M.path hab
  let q := M.path hbc
  let r := M.path hca
  let l := r.dropUntil d hd
  let t := r.takeUntil d hd
  let W := ((r.append p).append q)
  have hdRP : d ∈ (r.append p).support := r.support_subset_support_append_left p hd
  have hdW : d ∈ W.support := (r.append p).support_subset_support_append_left q hdRP
  have hW : W.IsCycle := (M.triangle_walk hca hab hbc).1
  have hWI : W.toSubgraph = M.image (inducedSubgraph F {a, b, c}) := by
    have hEq : ({c,a,b} : Set U) = {a,b,c} := by ext x; simp [or_comm, or_left_comm]
    simpa only [hEq] using (M.triangle_walk hca hab hbc).2
  let P := ((l.append p).append q).append t
  have heP : W.rotate d hdW = P := by
    dsimp only [Walk.rotate, W, P, l, t]
    rw [dropUntil_append_left (r.append p) q hdRP, dropUntil_append_left r p hd,
      Walk.takeUntil_append_of_mem_left (r.append p) q hdRP, Walk.takeUntil_append_of_mem_left r p hd]
  have hP : P.IsCycle := heP ▸ hW.rotate hdW
  have hl0 : 0 < l.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hda)
  have hp0 : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (M.branch.injective.ne hab.ne))
  have hq0 : 0 < q.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (M.branch.injective.ne hbc.ne))
  have ht0 : 0 < t.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hdc.symm)
  have hLen : P.length = l.length + p.length + q.length + t.length := by simp [P]
  let f : Fin P.length ↪ V :=
    ⟨fun i => P.getVert i.val, fun i j e => Fin.ext
      (hP.getVert_injOn' (show i.val ≤ P.length - 1 by have := i.isLt; omega)
        (show j.val ≤ P.length - 1 by have := j.isLt; omega) e)⟩
  let ia : Fin P.length := ⟨l.length, by omega⟩
  let ib : Fin P.length := ⟨l.length+p.length, by omega⟩
  let ic : Fin P.length := ⟨l.length+p.length+q.length, by omega⟩
  let id : Fin P.length := ⟨0, by omega⟩
  have hL j (hj : j ≤ l.length) : P.getVert j = l.getVert j := by
    dsimp only [P]
    simp only [Walk.getVert_append', Walk.length_append]
    rw [ite_eq_left (show j ≤ l.length + p.length + q.length by omega),
      ite_eq_left (show j ≤ l.length + p.length by omega), ite_eq_left hj]
  have hA j (hj : j ≤ p.length) : P.getVert (l.length + j) = p.getVert j := by
    by_cases hz : j = 0
    · subst j
      simp [hL l.length le_rfl]
    · dsimp only [P]
      simp only [Walk.getVert_append', Walk.length_append]
      rw [ite_eq_left (show l.length+j ≤ l.length+p.length+q.length by omega),
        ite_eq_left (show l.length+j ≤ l.length+p.length by omega),
        ite_eq_right (show ¬l.length+j ≤ l.length by omega), Nat.add_sub_cancel_left]
  have hB j (hj : j ≤ q.length) : P.getVert (l.length+p.length+j) = q.getVert j := by
    by_cases hz : j = 0
    · subst j
      simp [hA p.length le_rfl]
    · dsimp only [P]
      simp only [Walk.getVert_append', Walk.length_append]
      rw [ite_eq_left (show l.length+p.length+j ≤ l.length+p.length+q.length by omega),
        ite_eq_right (show ¬l.length+p.length+j ≤ l.length+p.length by omega), Nat.add_sub_cancel_left]
  have hT j (hj : j ≤ t.length) : P.getVert (l.length+p.length+q.length+j) = t.getVert j := by
    by_cases hz : j = 0
    · subst j
      simp [hB q.length le_rfl]
    · dsimp only [P]
      simp only [Walk.getVert_append', Walk.length_append]
      rw [ite_eq_right (show ¬l.length+p.length+q.length+j ≤ l.length+p.length+q.length by omega),
        Nat.add_sub_cancel_left]
  have hRange : range f = (M.image (inducedSubgraph F {a, b, c})).verts := by
    have hS : {x | x ∈ P.support} = (M.image (inducedSubgraph F {a, b, c})).verts := by
      rw [← hWI]
      ext x
      rw [Walk.mem_verts_toSubgraph]
      change x ∈ P.support ↔ x ∈ W.support
      rw [← heP, Walk.mem_support_rotate_iff]
    rw [← hS]
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact P.getVert_mem_support _
    · intro hx
      obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hh : i < P.length
      · exact ⟨⟨i,hh⟩, hi⟩
      · have hh' : i = P.length := by omega
        subst i
        refine ⟨id, ?_⟩
        change P.getVert 0 = x
        simpa only [Walk.getVert_zero, Walk.getVert_length] using hi
  have hFinList : List.ofFn (fun i => f i) = P.support.dropLast := by
    apply List.ext_getElem (by simp [Walk.length_support])
    intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_dropLast, Walk.support_getElem_eq_getVert]
    rfl
  have hJoin : (t.append l) = r := r.take_spec hd
  have hRot : List.ofFn (fun i => f i) ~r ((p.append q).append r).support.dropLast := by
    rw [hFinList, ← hJoin]
    simp only [P, support_dropLast_append, List.append_assoc]
    simpa only [List.append_assoc] using List.isRotated_append (l := l.support.dropLast)
      (l' := p.support.dropLast ++ q.support.dropLast ++ t.support.dropLast)
  refine ⟨P.length, f, ia, ib, ic, id, hRot, hRange, ?_, ?_, rfl, hl0, by change l.length < l.length+p.length; omega,
    by change l.length+p.length < l.length+p.length+q.length; omega, ?_, ?_, ?_, P.getVert_zero, ?_, ?_, ?_⟩
  · intro i j h
    change G.Adj (P.getVert i.val) (P.getVert j.val)
    rw [← h]
    exact P.adj_getVert_succ i.isLt
  · intro i j hi hj
    change G.Adj (P.getVert i.val) (P.getVert j.val)
    have h := P.adj_getVert_succ i.isLt
    rw [hi] at h
    simpa only [hj, Walk.getVert_zero, Walk.getVert_length] using h
  · exact (hL l.length le_rfl).trans l.getVert_length
  · exact (hA p.length le_rfl).trans p.getVert_length
  · exact (hB q.length le_rfl).trans q.getVert_length
  · intro i
    have he := support_view hP p (k := l.length) (by omega) hA i
    change P.getVert i.val ∈ p.support ↔ l.length ≤ i.val ∧ i.val ≤ l.length+p.length
    rw [he]
    omega
  · intro i
    have he := support_view hP q (k := l.length+p.length) (by omega) hB i
    change P.getVert i.val ∈ q.support ↔ l.length+p.length ≤ i.val ∧ i.val ≤ l.length+p.length+q.length
    rw [he]
    omega
  · intro i
    have h₁ := support_view hP l (k := 0) (by omega) (fun j hj => by simpa using hL j hj) i
    have h₂ := support_view hP t (k := l.length+p.length+q.length) (by omega) hT i
    change P.getVert i.val ∈ r.support ↔ l.length+p.length+q.length ≤ i.val ∨ i.val ≤ l.length
    have hjoin : (t.append l) = r := r.take_spec hd
    rw [← hjoin, Walk.mem_support_append_iff, h₁, h₂]
    have := i.isLt
    omega

end Paper2.Surfaces.HegdeThomas.Subdivision
