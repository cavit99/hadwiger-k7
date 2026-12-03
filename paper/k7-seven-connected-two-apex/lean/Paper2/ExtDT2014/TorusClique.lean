module

public import Paper2.ExtDT2014.ControlledMinor
public import GraphMinor.GM17.Defs
import GraphMinor.Surface.DiscGrow
import GraphMinor.Surface.ArcTools
import GraphMinor.Surface.Polygon

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM17 GraphMinor.Surface

private noncomputable def turn (t : ℝ) : Circle :=
  Circle.exp ((2 * Real.pi) * t)

private theorem turn_eq {s t : ℝ} : turn s = turn t ↔ ∃ k : ℤ, s = t + k := by
  unfold turn
  rw [Circle.exp_eq_exp]
  refine exists_congr (fun k => ⟨?_, ?_⟩)
  · intro h
    apply mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    linarith only [h, (show 2 * Real.pi * (t + (k : ℝ)) =
      2 * Real.pi * t + (k : ℝ) * (2 * Real.pi) by ring)]
  · rintro rfl
    ring

private theorem eq_zero_of_int_between {k : ℤ} (h₁ : (-1 : ℝ) < k) (h₂ : (k : ℝ) < 1) :
    k = 0 := by
  have hk₁ : (-1 : ℤ) < k := by exact_mod_cast h₁
  have hk₂ : k < 1 := by exact_mod_cast h₂
  omega

private def head (i : Fin 7) (d : Fin 3) : Fin 7 :=
  ⟨(i.val + d.val + 1) % 7, Nat.mod_lt _ (by decide)⟩

private theorem head_ne (i : Fin 7) (d : Fin 3) : head i d ≠ i := by
  have h : ∀ i : Fin 7, ∀ d : Fin 3, head i d ≠ i := by decide
  exact h i d

private noncomputable def torusVertex (i : Fin 7) : Circle × Circle :=
  (turn ((i.val : ℝ) / 7), turn 0)

private noncomputable def torusArc (i : Fin 7) (d : Fin 3) (t : unitInterval) : Circle × Circle :=
  (turn (((i.val : ℝ) + (d.val + 1) * (t : ℝ)) / 7), turn (if d = 0 then 0 else t))

private theorem torusVertex_inj : Function.Injective torusVertex := by
  intro i j h
  obtain ⟨k, hk⟩ := turn_eq.mp (congrArg Prod.fst h)
  have hi : (i.val : ℝ) < 7 := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < 7 := by exact_mod_cast j.isLt
  have hi₀ : 0 ≤ (i.val : ℝ) := by positivity
  have hj₀ : 0 ≤ (j.val : ℝ) := by positivity
  have h₁ : (-1 : ℝ) < k := by linarith
  have h₂ : (k : ℝ) < 1 := by linarith
  rw [eq_zero_of_int_between h₁ h₂, Int.cast_zero, add_zero] at hk
  exact Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith))

private theorem torusArc_zero (i : Fin 7) (d : Fin 3) :
    torusArc i d 0 = torusVertex i := by simp [torusArc, torusVertex]

private theorem torusArc_one (i : Fin 7) (d : Fin 3) :
    torusArc i d 1 = torusVertex (head i d) := by
  apply Prod.ext
  · apply turn_eq.mpr
    let n := i.val + d.val + 1
    refine ⟨(n / 7 : ℕ), ?_⟩
    have h := Nat.mod_add_div n 7
    have h' : ((n % 7 : ℕ) : ℝ) + 7 * ((n / 7 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
    change ((i.val : ℝ) + ((d.val : ℝ) + 1) * 1) / 7 =
      ((n % 7 : ℕ) : ℝ) / 7 + ((n / 7 : ℕ) : ℝ)
    simp only [n, Nat.cast_add, Nat.cast_one] at h'
    linarith only [h']
  · by_cases hd : d = 0
    · simp [torusArc, torusVertex, hd]
    · change turn (if d = 0 then 0 else 1) = turn 0
      rw [ite_eq_right hd]
      exact turn_eq.mpr ⟨1, by norm_num⟩

private theorem one_turn_inside {t s : unitInterval} (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (h : turn t = turn s) : t = s := by
  obtain ⟨k, hk⟩ := turn_eq.mp h
  have hl : (-1 : ℝ) < k := by linarith [s.2.2]
  have hu : (k : ℝ) < 1 := by linarith [s.2.1]
  rw [eq_zero_of_int_between hl hu, Int.cast_zero, add_zero] at hk
  exact Subtype.ext hk

private theorem integer_difference {i j : Fin 7} {x : ℝ} {k : ℤ} (hl : -1 < x) (hu : x < 1)
    (h : (i.val : ℝ) - j.val + x = 7 * k) : x = 0 ∧ i = j := by
  let m : ℤ := 7 * k - (i.val : ℤ) + j.val
  have hm : (m : ℝ) = x := by push_cast [m]; linarith
  have hm₀ := eq_zero_of_int_between (hm.symm ▸ hl) (hm.symm ▸ hu)
  have h₀ : x = 0 := by rw [← hm, hm₀, Int.cast_zero]
  have hi : (i.val : ℤ) < 7 := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < 7 := by exact_mod_cast j.isLt
  have hi₀ : 0 ≤ (i.val : ℤ) := by positivity
  have hj₀ : 0 ≤ (j.val : ℤ) := by positivity
  change 7 * k - (i.val : ℤ) + j.val = 0 at hm₀
  have hij : (i.val : ℤ) = j.val := by omega
  exact ⟨h₀, Fin.ext (by exact_mod_cast hij)⟩

private theorem torusArc_inner_unique {i j : Fin 7} {d e : Fin 3} {t s : unitInterval}
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (h : torusArc i d t = torusArc j e s) :
    i = j ∧ d = e ∧ t = s := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change turn (((i.val : ℝ) + (d.val + 1) * (t : ℝ)) / 7) =
    turn (((j.val : ℝ) + (e.val + 1) * (s : ℝ)) / 7) at hx
  change turn (if d = 0 then 0 else (t : ℝ)) = turn (if e = 0 then 0 else (s : ℝ)) at hy
  obtain ⟨k, hk⟩ := turn_eq.mp hx
  by_cases hd : d = 0
  · subst d
    have heq : turn 0 = turn (if e = 0 then 0 else (s : ℝ)) := by simpa using hy
    by_cases he : e = 0
    · subst e
      norm_num at hk
      have ⟨hts, hij⟩ := integer_difference (i := i) (j := j) (x := (t : ℝ) - s) (k := k)
        (by linarith [s.2.2]) (by linarith [s.2.1]) (by linarith only [hk])
      exact ⟨hij, rfl, Subtype.ext (sub_eq_zero.mp hts)⟩
    · rw [ite_eq_right he] at heq
      obtain ⟨l, hl⟩ := turn_eq.mp heq.symm
      have hs₀ : (0 : ℤ) ≤ l := by exact_mod_cast (show (0 : ℝ) ≤ l by linarith [s.2.1])
      have hs₁ : l ≤ (1 : ℤ) := by exact_mod_cast (show (l : ℝ) ≤ 1 by linarith [s.2.2])
      have hl' : l = 0 ∨ l = 1 := by omega
      have hsn : ∃ n : ℤ, (e.val + 1) * (s : ℝ) = n := by
        rcases hl' with rfl | rfl
        · exact ⟨0, by rw [hl]; simp⟩
        · exact ⟨(e.val : ℤ) + 1, by rw [hl]; push_cast; ring⟩
      obtain ⟨n, hn⟩ := hsn
      have hh' : (t : ℝ) = (((j.val : ℤ) + n + 7 * k - i.val : ℤ) : ℝ) := by
        norm_num at hk
        push_cast
        linarith only [hk, hn]
      have := eq_zero_of_int_between (hh' ▸ (show (-1 : ℝ) < t by linarith))
        (hh' ▸ ht₁)
      rw [this, Int.cast_zero] at hh'
      exact (ne_of_gt ht₀ hh').elim
  · rw [ite_eq_right hd] at hy
    by_cases he : e = 0
    · rw [ite_eq_left he] at hy
      have hh : t = (0 : unitInterval) := one_turn_inside ht₀ ht₁ hy
      exact (ne_of_gt ht₀ (congrArg Subtype.val hh)).elim
    · rw [ite_eq_right he] at hy
      obtain rfl := one_turn_inside ht₀ ht₁ hy
      have hd₁ : 1 ≤ d.val := Nat.pos_of_ne_zero (fun h => hd (Fin.ext h))
      have he₁ : 1 ≤ e.val := Nat.pos_of_ne_zero (fun h => he (Fin.ext h))
      have hd₂ := d.isLt
      have he₂ := e.isLt
      have hδ₁ : (-1 : ℝ) ≤ (d.val : ℝ) - e.val := by
        have : (-1 : ℤ) ≤ (d.val : ℤ) - e.val := by omega
        exact_mod_cast this
      have hδ₂ : (d.val : ℝ) - e.val ≤ (1 : ℝ) := by
        have : (d.val : ℤ) - e.val ≤ (1 : ℤ) := by omega
        exact_mod_cast this
      obtain ⟨hz, hij⟩ :=
        integer_difference (i := i) (j := j) (x := ((d.val : ℝ) - e.val) * t) (k := k)
          (by nlinarith [mul_le_mul_of_nonneg_right hδ₁ ht₀.le])
          (by nlinarith [mul_le_mul_of_nonneg_right hδ₂ ht₀.le]) (by linarith only [hk])
      have hde := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt ht₀))
      exact ⟨hij, Fin.ext (by exact_mod_cast hde), rfl⟩

private theorem torusArc_injective (i : Fin 7) (d : Fin 3) : Function.Injective (torusArc i d) := by
  intro t s h
  rcases lt_trichotomy (t : ℝ) 1 with ht₁ | ht₁ | ht₁
  · by_cases ht₀ : 0 < (t : ℝ)
    · exact (torusArc_inner_unique ht₀ ht₁ h).2.2
    · have ht : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt ht₀) t.2.1)
      subst t
      have hcase : s = 0 ∨ s = 1 ∨ (0 < (s : ℝ) ∧ (s : ℝ) < 1) := by
        rcases eq_or_lt_of_le s.2.1 with hs | hs
        · exact Or.inl (Subtype.ext hs.symm)
        · rcases eq_or_lt_of_le s.2.2 with hs' | hs'
          · exact Or.inr (Or.inl (Subtype.ext hs'))
          · exact Or.inr (Or.inr ⟨hs, hs'⟩)
      rcases hcase with rfl | rfl | ⟨hs, hs'⟩
      · rfl
      · exact (head_ne i d (torusVertex_inj (by simpa only [torusArc_zero, torusArc_one] using h.symm))).elim
      · exact (torusArc_inner_unique hs hs' h.symm).2.2.symm
  · have ht : t = 1 := Subtype.ext ht₁
    subst t
    rcases eq_or_lt_of_le s.2.1 with hs | hs
    · have hs₀ : s = 0 := Subtype.ext hs.symm
      subst s
      exact (head_ne i d (torusVertex_inj (by simpa only [torusArc_zero, torusArc_one] using h))).elim
    · rcases eq_or_lt_of_le s.2.2 with hs' | hs'
      · exact Subtype.ext hs'.symm
      · exact (torusArc_inner_unique hs hs' h.symm).2.2.symm
  · exact (not_lt_of_ge t.2.2 ht₁).elim

private def edgeCode (p : Fin 7 × Fin 3) : Sym2 (Fin 7) := s(p.1, head p.1 p.2)

private theorem edgeCode_inj : Function.Injective edgeCode := by
  have h : ∀ p q : Fin 7 × Fin 3, edgeCode p = edgeCode q → p = q := by decide
  exact h

private theorem edgeCode_covers (u v : Fin 7) (hne : u ≠ v) :
    ∃ p, edgeCode p = s(u, v) := by
  have h : ∀ u v : Fin 7, u ≠ v → ∃ p : Fin 7 × Fin 3, edgeCode p = s(u, v) := by decide
  exact h u v hne

/-- A drawing of the complete graph on seven vertices in the product of two
circles. The edges use shifts of one along a circle and shifts of two or
three along arcs making one turn in the other circle. -/
theorem canBeDrawn_K7_circleProduct :
    CanBeDrawn (Circle × Circle) (asHypergraph (⊤ : SimpleGraph (Fin 7))) := by
  classical
  let H := asHypergraph (⊤ : SimpleGraph (Fin 7))
  have hePair (f : Sym2 (Fin 7)) (hf : f ∈ H.edgeSet) : ∃ p, edgeCode p = f := by
    induction f using Sym2.inductionOn with
    | _ u v => exact edgeCode_covers u v ((⊤ : SimpleGraph (Fin 7)).mem_edgeSet.mp hf)
  choose! p hp using hePair
  refine ⟨torusVertex, fun e => range (torusArc (p e).1 (p e).2),
    torusVertex_inj.injOn, ?_, ?_, ?_, ?_⟩
  · intro e he u v hu hv hne
    have hpair : e = s(u, v) := (Sym2.mem_and_mem_iff hne).mp
      ⟨by obtain ⟨w, hw, _⟩ := hu; exact hw ▸ Sym2.mem_mk_left _ _,
       by obtain ⟨w, hw, _⟩ := hv; exact hw ▸ Sym2.mem_mk_left _ _⟩
    have hcode : (p e).1 = u ∧ head (p e).1 (p e).2 = v ∨
        (p e).1 = v ∧ head (p e).1 (p e).2 = u :=
      Sym2.eq_iff.mp ((hp e he).trans hpair)
    have hArc : IsArcMap (torusArc (p e).1 (p e).2) := by
      refine ⟨?_, torusArc_injective _ _⟩
      exact (Circle.exp.continuous.comp (by fun_prop)).prodMk
        (Circle.exp.continuous.comp (by by_cases h : (p e).2 = 0 <;> simp [h] <;> fun_prop))
    have hL := hArc.isLineWithEnds
    rw [torusArc_zero, torusArc_one] at hL
    exact hcode.elim (fun h => h.1 ▸ h.2 ▸ hL) (fun h => h.1 ▸ h.2 ▸ hL.symm)
  · intro e he v hv
    have he' := hp e he
    unfold edgeCode at he'
    have h₀ : (p e).1 ∈ H.ends e :=
      ⟨head (p e).1 (p e).2, he'.symm, he⟩
    have h₁ : head (p e).1 (p e).2 ∈ H.ends e :=
      ⟨(p e).1, he'.symm.trans Sym2.eq_swap, he⟩
    exact (head_ne _ _ ((mem_singleton_iff.mp (hv ▸ h₁)).trans
      (mem_singleton_iff.mp (hv ▸ h₀)).symm)).elim
  · rintro e he f hf hne z ⟨⟨t, rfl⟩, s, hs⟩
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have ht₀ : t = 0 := Subtype.ext ht.symm
      rw [ht₀, torusArc_zero]
      exact mem_image_of_mem _ (mem_univ _)
    · rcases eq_or_lt_of_le t.2.2 with ht' | ht'
      · have ht₁ : t = 1 := Subtype.ext ht'
        rw [ht₁, torusArc_one]
        exact mem_image_of_mem _ (mem_univ _)
      · obtain ⟨hi, hd, _⟩ := torusArc_inner_unique ht ht' hs.symm
        exact (hne ((hp e he).symm.trans ((congrArg edgeCode (Prod.ext hi hd)).trans (hp f hf)))).elim
  · rintro e he v hv ⟨t, ht⟩
    have he' := hp e he
    unfold edgeCode at he'
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have ht₀ : t = 0 := Subtype.ext h.symm
      rw [ht₀, torusArc_zero] at ht
      exact torusVertex_inj ht ▸ ⟨head (p e).1 (p e).2, he'.symm, he⟩
    · rcases eq_or_lt_of_le t.2.2 with h' | h'
      · have ht₁ : t = 1 := Subtype.ext h'
        rw [ht₁, torusArc_one] at ht
        exact torusVertex_inj ht ▸ ⟨(p e).1, he'.symm.trans Sym2.eq_swap, he⟩
      · have hh := (torusArc_zero v 0).symm
        exact (ne_of_gt h (congrArg Subtype.val (torusArc_inner_unique h h' (ht.trans hh)).2.2)).elim

end Paper2.ExtDT2014
