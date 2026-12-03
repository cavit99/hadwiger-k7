module

public import Paper2.ExtHT2018.RimArcs

/-! Factor a segment through ordered vertices of its path. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem walk_split_at_index {a b x : V} (p : G.Walk a b) (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) (hix : p.getVert i = x) :
    ∃ (l : G.Walk a x) (r : G.Walk x b), l.append r = p ∧ r.IsPath ∧ r.length = p.length-i ∧
      ∀ j, i ≤ j → r.getVert (j-i) = p.getVert j := by
  classical
  have hx : x ∈ p.support := hix ▸ p.getVert_mem_support i
  let l := p.takeUntil x hx
  let r := p.dropUntil x hx
  have hl : l.length = i := hp.getVert_injOn
    (show l.length ≤ p.length from p.length_takeUntil_le_length hx) hi
    ((p.getVert_length_takeUntil hx).trans hix.symm)
  have hsum : l.length + r.length = p.length := by
    rw [← Walk.length_append,p.take_spec]
  have hlen : r.length = p.length-i := by omega
  refine ⟨l,r,p.take_spec hx,hp.dropUntil hx,hlen,?_⟩
  intro j hij
  conv_rhs => rw [← p.take_spec hx,Walk.getVert_append,show (p.takeUntil x hx).length = i from hl,
    ite_eq_right (not_lt_of_ge hij)]

private theorem walk_factor_two_ordered {a b x y : V} (p : G.Walk a b) (hp : p.IsPath)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) (hix : p.getVert i = x) (hjy : p.getVert j = y) :
    ∃ (p₀ : G.Walk a x) (p₁ : G.Walk x y) (p₂ : G.Walk y b), (p₀.append p₁).append p₂ = p := by
  obtain ⟨p₀,r,he,hr,hlen,hget⟩ := walk_split_at_index p hp (hij.le.trans hj) hix
  obtain ⟨p₁,p₂,he',_,_,_⟩ := walk_split_at_index r hr (show j-i ≤ r.length by omega)
    ((hget j hij.le).trans hjy)
  exact ⟨p₀,p₁,p₂,by rw [← Walk.append_assoc,he',he]⟩

/-- Factor a segment through three marks in increasing path order. -/
theorem walk_factor_three_ordered {a b x y z : V} (p : G.Walk a b) (hp : p.IsPath)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ p.length)
    (hix : p.getVert i = x) (hjy : p.getVert j = y) (hkz : p.getVert k = z) :
    ∃ (p₀ : G.Walk a x) (p₁ : G.Walk x y) (p₂ : G.Walk y z) (p₃ : G.Walk z b),
      ((p₀.append p₁).append p₂).append p₃ = p := by
  obtain ⟨p₀,r,he,hr,hlen,hget⟩ := walk_split_at_index p hp (hij.le.trans (hjk.le.trans hk)) hix
  obtain ⟨p₁,p₂,p₃,he'⟩ := walk_factor_two_ordered r hr (show j-i < k-i by omega)
    (show k-i ≤ r.length by omega) ((hget j hij.le).trans hjy) ((hget k (hij.trans hjk).le).trans hkz)
  refine ⟨p₀,p₁,p₂,p₃,?_⟩
  calc
    ((p₀.append p₁).append p₂).append p₃ = p₀.append ((p₁.append p₂).append p₃) := by
      simp only [← Walk.append_assoc]
    _ = p := by rw [he',he]

/-- Factor a segment through four marks in increasing path order. -/
theorem walk_factor_four_ordered {a b w x y z : V} (p : G.Walk a b) (hp : p.IsPath)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ p.length)
    (hiw : p.getVert i = w) (hjx : p.getVert j = x) (hky : p.getVert k = y) (hlz : p.getVert l = z) :
    ∃ (p₀ : G.Walk a w) (p₁ : G.Walk w x) (p₂ : G.Walk x y) (p₃ : G.Walk y z) (p₄ : G.Walk z b),
      (((p₀.append p₁).append p₂).append p₃).append p₄ = p := by
  obtain ⟨p₀,r,he,hr,hlen,hget⟩ := walk_split_at_index p hp (hij.le.trans (hjk.le.trans (hkl.le.trans hl))) hiw
  obtain ⟨p₁,p₂,p₃,p₄,he'⟩ := walk_factor_three_ordered r hr
    (show j-i < k-i by omega) (show k-i < l-i by omega) (show l-i ≤ r.length by omega)
    ((hget j hij.le).trans hjx) ((hget k (hij.trans hjk).le).trans hky)
    ((hget l (hij.trans (hjk.trans hkl)).le).trans hlz)
  refine ⟨p₀,p₁,p₂,p₃,p₄,?_⟩
  calc
    (((p₀.append p₁).append p₂).append p₃).append p₄ = p₀.append (((p₁.append p₂).append p₃).append p₄) := by
      simp only [← Walk.append_assoc]
    _ = p := by rw [he',he]

/-- A mark on the initial arc occurs at its original index in the
whole circuit's vertex list. -/
theorem cycle_initial_path_mark {a b x : V} (p : G.Walk a b) (q : G.Walk b a)
    (hab : a ≠ b) {i : ℕ} (hi : i ≤ p.length) (hx : p.getVert i = x) :
    (p.append q).support.dropLast[i]? = some x := by
  have hq : 0 < q.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hab.symm)
  have hi' : i < (p.append q).length := by rw [Walk.length_append]; omega
  refine List.getElem?_eq_some_iff.mpr ⟨by simpa [Walk.length_support] using hi',?_⟩
  rw [List.getElem_dropLast,Walk.support_getElem_eq_getVert,Walk.getVert_append',ite_eq_left hi]
  exact hx

end Paper2.Surfaces.HegdeThomas
