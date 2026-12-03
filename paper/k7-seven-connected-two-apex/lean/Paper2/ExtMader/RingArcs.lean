module

public import Paper2.ExtMader.RingLayout
import Paper2.CylinderRegistration
import GraphMinor.Surface.ArcTools

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph Topology GraphMinor.Surface CylinderAngle

/-- The edges of the cylindrical drawing, oriented in the coordinate chart. -/
inductive RingEdge (n : ℕ)
  | ring (r : Fin (n + 1)) (c : Fin 5)
  | rung (r : Fin n) (c : Fin 5)
  | diagonal (r : Fin n) (c : Fin 5)
  | inner (c : Fin 5)
  | outer (c : Fin 5)

namespace RingEdge

variable {n : ℕ}

def start : RingEdge n → RingVertex n
  | .ring r c => .inr (r,c)
  | .rung r c => .inr (r.castSucc,c)
  | .diagonal r c => .inr (r.castSucc,c+1)
  | .inner _ => .inl false
  | .outer _ => .inl true

def finish : RingEdge n → RingVertex n
  | .ring r c => .inr (r,c+1)
  | .rung r c | .diagonal r c => .inr (r.succ,c)
  | .inner c => .inr (0,c)
  | .outer c => .inr (Fin.last n,c)

theorem adj (e : RingEdge n) : (ringGraph n).Adj e.start e.finish := by
  cases e with
  | ring r c => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | rung r c => exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  | diagonal r c => exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
  | inner | outer => rfl

theorem exists_edge {a b : RingVertex n} (h : (ringGraph n).Adj a b) :
    ∃ e : RingEdge n, s(e.start, e.finish) = s(a,b) := by
  rcases a with a | ⟨r,a⟩
  · rcases b with b | ⟨q,b⟩
    · exact h.elim
    · cases a
      · rw [show q = 0 from Fin.ext h]
        exact ⟨.inner b, rfl⟩
      · rw [show q = Fin.last n from Fin.ext h]
        exact ⟨.outer b, rfl⟩
  · rcases b with b | ⟨q,b⟩
    · cases b
      · rw [show r = 0 from Fin.ext h]
        exact ⟨.inner a, Sym2.eq_swap⟩
      · rw [show r = Fin.last n from Fin.ext h]
        exact ⟨.outer a, Sym2.eq_swap⟩
    · rcases h with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · rcases h with h | h
        · subst b
          exact ⟨.ring r a, rfl⟩
        · subst a
          exact ⟨.ring r b, Sym2.eq_swap⟩
      · let k : Fin n := ⟨r.val, by omega⟩
        have hr : k.castSucc = r := Fin.ext rfl
        have hs : k.succ = q := Fin.ext h
        rcases h' with h' | h'
        · subst b
          exact ⟨.rung k a, by simp [start, finish, hr, hs]⟩
        · subst a
          exact ⟨.diagonal k b, by simp [start, finish, hr, hs]⟩
      · let k : Fin n := ⟨q.val, by omega⟩
        have hr : k.succ = r := Fin.ext h
        have hs : k.castSucc = q := Fin.ext rfl
        rcases h' with h' | h'
        · subst b
          exact ⟨.rung k a, by simp [start, finish, hr, hs]⟩
        · subst b
          exact ⟨.diagonal k a, by simp [start, finish, hr, hs]⟩

private theorem endpoint_injective : Function.Injective (fun e : RingEdge n => s(e.start, e.finish)) := by
  have step_ne : ∀ c : Fin 5, c + 1 ≠ c := by decide
  have steps_ne : ∀ c : Fin 5, c + 1 + 1 ≠ c := by decide
  intro e f h
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases e <;> cases f <;>
    simp only [start, finish, Sum.inr.injEq, Sum.inl.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false] at h₁ h₂
  all_goals grind [Fin.ext_iff, Fin.val_castSucc]

private def edgeIndex (n : ℕ) : RingEdge n ≃
    (Fin (n + 1) × Fin 5) ⊕ (Fin n × Fin 5) ⊕ (Fin n × Fin 5) ⊕ Fin 5 ⊕ Fin 5 where
  toFun
    | .ring r c => .inl (r,c)
    | .rung r c => .inr (.inl (r,c))
    | .diagonal r c => .inr (.inr (.inl (r,c)))
    | .inner c => .inr (.inr (.inr (.inl c)))
    | .outer c => .inr (.inr (.inr (.inr c)))
  invFun
    | .inl (r,c) => .ring r c
    | .inr (.inl (r,c)) => .rung r c
    | .inr (.inr (.inl (r,c))) => .diagonal r c
    | .inr (.inr (.inr (.inl c))) => .inner c
    | .inr (.inr (.inr (.inr c))) => .outer c
  left_inv e := by cases e <;> rfl
  right_inv := by rintro (⟨r,c⟩ | ⟨r,c⟩ | ⟨r,c⟩ | c | c) <;> rfl

theorem edgeCount_ringGraph (n : ℕ) : edgeCount (ringGraph n) = 15 * n + 15 := by
  have he : (ringGraph n).edgeSet = range (fun e : RingEdge n => s(e.start,e.finish)) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      exact ⟨fun he => exists_edge ((ringGraph n).mem_edgeSet.1 he), fun ⟨e, he⟩ =>
        he ▸ (ringGraph n).mem_edgeSet.2 e.adj⟩
  rw [edgeCount, he, Set.ncard_range_of_injective endpoint_injective, Nat.card_congr (edgeIndex n)]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
  omega

end RingEdge

namespace RingDrawing

variable {n : ℕ}

private noncomputable def pol (r x : ℝ) := polar r (turn * x / 5)

private theorem pol_norm {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : ‖pol r x‖ = r := polar_norm hr _

private theorem pol_continuous : Continuous (fun p : ℝ × ℝ => pol p.1 p.2) :=
  polar_continuous.comp (show Continuous (fun p : ℝ × ℝ => (p.1, turn * p.2 / 5)) by fun_prop)

private theorem pol_eq {r s x y : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : x ∈ Ico (0 : ℝ) 5)
    (hy : y ∈ Ico (0 : ℝ) 5) (h : pol r x = pol s y) : r = s ∧ x = y := by
  have hrs : r = s := by simpa only [pol_norm hr.le, pol_norm hs.le] using congrArg norm h
  subst s
  obtain ⟨j, hj⟩ := (polar_angles hr).1 h
  have hj' : x - y - 5 * (j : ℝ) = 0 := by
    have hm : (turn / 5) * (x - y - 5 * (j : ℝ)) = 0 := by
      calc
        _ = turn * x / 5 - (turn * y / 5 + (j : ℝ) * turn) := by ring
        _ = 0 := sub_eq_zero.mpr hj
    exact (mul_eq_zero.1 hm).resolve_left (div_ne_zero turn_pos.ne' (by norm_num))
  obtain ⟨hx₀,hx₅⟩ := hx
  obtain ⟨hy₀,hy₅⟩ := hy
  have hlo : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith)
  have hhi : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  have hz : j = 0 := by omega
  exact ⟨rfl, by simp [hz] at hj'; linarith⟩

private theorem col_range (c : Fin 5) : (c.val : ℝ) ∈ Ico (0 : ℝ) 5 :=
  ⟨Nat.cast_nonneg _, by exact_mod_cast c.isLt⟩

private theorem pol_col_succ (r : ℝ) (hr : 0 < r) (c : Fin 5) :
    pol r (c.val + 1) = pol r (c+1 : Fin 5).val := by
  have hc : (c+1 : Fin 5).val = (c.val+1) % 5 := rfl
  rw [hc, ← Nat.cast_one, ← Nat.cast_add]
  by_cases h : c.val + 1 = 5
  · rw [h, Nat.mod_self]
    apply (polar_angles hr).2
    exact ⟨1, by norm_num⟩
  · rw [Nat.mod_eq_of_lt (by omega)]

private noncomputable def gap (n : ℕ) : ℂ := pol (n + 2) (1 / 2)

private noncomputable def puncture (n : ℕ) (z : ℂ) : ℂ := (z - gap n)⁻¹

private theorem gap_nonzero (n : ℕ) : gap n ≠ 0 := by
  intro h
  have hh := congrArg norm h
  rw [gap, pol_norm (by positivity), norm_zero] at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem avoid_gap_of_norm {z : ℂ} (hz : ‖z‖ ≤ (n : ℝ) + 1) : z ≠ gap n := by
  intro h
  rw [h, gap, pol_norm (by positivity)] at hz
  linarith

private theorem avoid_gap_on_ray {r : ℝ} (hr : 0 < r) (c : Fin 5) : pol r c.val ≠ gap n := by
  intro h
  have hq := (pol_eq hr (by positivity) (col_range c) (by norm_num [mem_Ico]) h).2
  have h₀ : c.val = 0 ∨ 1 ≤ c.val := by omega
  rcases h₀ with h₀ | h₀
  · simp [h₀] at hq
  · have hh : (1 : ℝ) ≤ c.val := by exact_mod_cast h₀
    linarith

private theorem outer_denom_ne (n : ℕ) (c : Fin 5) (t : unitInterval) :
    pol (n + 1) c.val - gap n * (t.val : ℂ) ≠ 0 := by
  intro h
  by_cases ht : t.val = 0
  · simp [ht] at h
    have hh := congrArg norm h
    rw [pol_norm (by positivity), norm_zero] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht' : 0 < t.val := lt_of_le_of_ne t.2.1 (fun he => ht he.symm)
  have hcast : (t.val : ℂ) ≠ 0 := by exact_mod_cast ht
  have he : pol ((n + 1) / t.val) c.val = gap n := by
    have h' := sub_eq_zero.1 h
    apply (mul_right_inj' hcast).1
    calc
      _ = pol (n + 1) c.val := by simp only [pol, polar, Complex.ofReal_div]; field_simp
      _ = _ := h'.trans (mul_comm _ _)
  exact avoid_gap_on_ray (n := n) (by positivity) c he

private noncomputable def point (n : ℕ) : RingVertex n → ℂ
  | .inl false => puncture n 0
  | .inl true => 0
  | .inr (r,c) => puncture n (pol (r.val + 1) c.val)

private theorem point_injective (n : ℕ) : Function.Injective (point n) := by
  have nonzero (r : Fin (n+1)) (c : Fin 5) : point n (.inr (r,c)) ≠ 0 := by
    exact inv_ne_zero (sub_ne_zero.2 (avoid_gap_on_ray (by positivity) c))
  have ht : point n (.inl false) ≠ 0 := inv_ne_zero (sub_ne_zero.2 (gap_nonzero n).symm)
  rintro ((_ | _) | ⟨r,c⟩) ((_ | _) | ⟨s,d⟩) h
  · rfl
  · exact (ht h).elim
  · have hz : pol (s.val + 1) d.val = 0 := by
      change puncture n 0 = puncture n (pol (s.val + 1) d.val) at h
      have he := inv_injective h.symm
      exact sub_left_inj.1 he
    have hn := congrArg norm hz
    rw [pol_norm (by positivity), norm_zero] at hn
    linarith [Nat.cast_nonneg (α := ℝ) s.val]
  · exact (ht h.symm).elim
  · rfl
  · exact (nonzero s d h.symm).elim
  · have hz : pol (r.val + 1) c.val = 0 := by
      change puncture n (pol (r.val + 1) c.val) = puncture n 0 at h
      exact sub_left_inj.1 (inv_injective h)
    have hn := congrArg norm hz
    rw [pol_norm (by positivity), norm_zero] at hn
    linarith [Nat.cast_nonneg (α := ℝ) r.val]
  · exact (nonzero r c h).elim
  · change puncture n (pol (r.val + 1) c.val) = puncture n (pol (s.val + 1) d.val) at h
    have he := sub_left_inj.1 (inv_injective h)
    obtain ⟨hrs, hcd⟩ := pol_eq (by positivity) (by positivity) (col_range c) (col_range d) he
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by exact_mod_cast add_right_cancel hrs))
      (Fin.ext (by exact_mod_cast hcd)))

private noncomputable def coordinates (e : RingEdge n) (t : ℝ) : ℝ × ℝ := match e with
  | .ring r c => (r.val + 1, c.val + t)
  | .rung r c => (r.val + 1 + t, c.val)
  | .diagonal r c => (r.val + 1 + t, c.val + 1 - t)
  | .inner c => (t, c.val)
  | .outer c => ((n + 1) / t, c.val)

private noncomputable def raw (e : RingEdge n) (t : ℝ) :=
  pol (coordinates e t).1 (coordinates e t).2

private noncomputable def curve (e : RingEdge n) (t : unitInterval) : ℂ := match e with
  | .outer c => (t.val : ℂ) / (pol (n + 1) c.val - gap n * (t.val : ℂ))
  | _ => puncture n (raw e t.val)

private theorem curve_eq_of_pos (e : RingEdge n) (t : unitInterval) (ht : 0 < t.val) :
    curve e t = puncture n (raw e t.val) := by
  cases e with
  | outer c =>
    have hct : (t.val : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hq : raw (.outer c : RingEdge n) t.val ≠ gap n := avoid_gap_on_ray (by unfold coordinates; positivity) c
    simp only [curve, puncture, raw, coordinates, pol, polar, Complex.ofReal_div]
    field_simp [outer_denom_ne n c t, sub_ne_zero.2 hq]
  | _ => rfl

private theorem curve_continuous (e : RingEdge n) : Continuous (curve e) := by
  have hbase (f : unitInterval → ℝ × ℝ) (hf : Continuous f)
      (hb : ∀ t, 0 ≤ (f t).1 ∧ (f t).1 ≤ (n : ℝ) + 1) :
      Continuous (fun t => puncture n (pol (f t).1 (f t).2)) := by
    unfold puncture
    exact ((pol_continuous.comp hf).sub continuous_const).inv₀ fun t => sub_ne_zero.2
      (avoid_gap_of_norm (by change ‖pol (f t).1 (f t).2‖ ≤ _; rw [pol_norm (hb t).1]; exact (hb t).2))
  cases e with
  | ring r c =>
    apply hbase
    · unfold coordinates; fun_prop
    · intro t
      have hr : (r.val : ℝ) ≤ n := by exact_mod_cast (show r.val ≤ n by omega)
      dsimp [coordinates]
      exact ⟨by positivity, by linarith⟩
  | rung r c | diagonal r c =>
    apply hbase
    · unfold coordinates; fun_prop
    · intro t
      have hr : (r.val : ℝ) + 1 ≤ n := by exact_mod_cast r.isLt
      have ht := t.2
      dsimp [coordinates]
      constructor <;> linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) r.val]
  | inner c =>
    apply hbase
    · unfold coordinates; fun_prop
    · intro t
      exact ⟨t.2.1, t.2.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  | outer c =>
    unfold curve
    apply Continuous.div _ _ (outer_denom_ne n c)
    · fun_prop
    · fun_prop

private theorem curve_zero (e : RingEdge n) : curve e 0 = point n e.start := by
  cases e with
  | ring r c | rung r c => simp [curve, raw, coordinates, point, RingEdge.start]
  | diagonal r c =>
    change puncture n (pol (r.val + 1 + 0) (c.val + 1 - 0)) =
      puncture n (pol (r.val + 1) (c+1 : Fin 5).val)
    simp [pol_col_succ _ (by positivity : 0 < (r.val : ℝ) + 1)]
  | inner c => simp [curve, raw, coordinates, point, RingEdge.start, pol, polar]
  | outer c => simp [curve, point, RingEdge.start]

private theorem curve_one (e : RingEdge n) : curve e 1 = point n e.finish := by
  cases e with
  | ring r c =>
    change puncture n (pol (r.val + 1) (c.val + 1)) =
      puncture n (pol (r.val + 1) (c+1 : Fin 5).val)
    rw [pol_col_succ _ (by positivity)]
  | rung r c => simp [curve, raw, coordinates, point, RingEdge.finish, Nat.cast_add]
  | diagonal r c => simp [curve, raw, coordinates, point, RingEdge.finish, Nat.cast_add]
  | inner c => simp [curve, raw, coordinates, point, RingEdge.finish]
  | outer c => simp [curve, puncture, point, RingEdge.finish, one_div]

/-- Even labels mark integral coordinates, odd labels the open intervals between them. -/
private noncomputable def cell (x : ℝ) : ℤ :=
  if x = (⌊x⌋ : ℝ) then 2 * ⌊x⌋ else 2 * ⌊x⌋ + 1

private theorem cell_int (k : ℤ) : cell (k : ℝ) = 2 * k := by simp [cell]

private theorem cell_interval {x : ℝ} {k : ℤ} (h₁ : (k : ℝ) < x) (h₂ : x < (k : ℝ) + 1) :
    cell x = 2 * k + 1 := by
  have hf : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨h₁.le, h₂⟩
  simp [cell, hf, h₁.ne']

private noncomputable def radialCell (n : ℕ) (r : ℝ) : ℤ :=
  if (n : ℝ) + 1 < r then 2 * (n : ℤ) + 3 else cell r

private def signature : RingEdge n → ℤ × ℤ
  | .ring r c => (2 * r.val + 2, 2 * c.val + 1)
  | .rung r c => (2 * r.val + 3, 2 * c.val)
  | .diagonal r c => (2 * r.val + 3, 2 * c.val + 1)
  | .inner c => (1, 2 * c.val)
  | .outer c => (2 * (n : ℤ) + 3, 2 * c.val)

private theorem signature_injective : Function.Injective (signature (n := n)) := by
  intro e f h
  cases e <;> cases f <;> simp only [signature, Prod.mk.injEq] at h <;> try omega
  all_goals congr 1 <;> apply Fin.ext <;> omega

private theorem signature_coordinates (e : RingEdge n) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    (radialCell n (coordinates e t).1, cell (coordinates e t).2) = signature e := by
  cases e with
  | ring r c =>
    have hr : (r.val : ℝ) ≤ n := by exact_mod_cast (show r.val ≤ n by omega)
    have he (k : ℕ) : cell ((k : ℝ) + 1) = 2 * (k : ℤ) + 2 := by
      simpa [Int.cast_add, mul_add] using cell_int (k+1)
    have hc : cell ((c.val : ℝ) + t) = 2 * (c.val : ℤ) + 1 :=
      cell_interval (k := c.val) (by simp; linarith) (by push_cast; linarith)
    simp [coordinates, signature, radialCell, show ¬ ((n : ℝ) + 1 < r.val + 1) by linarith, he, hc]
  | rung r c | diagonal r c =>
    have hr : (r.val : ℝ) + 1 ≤ n := by exact_mod_cast r.isLt
    have hrc : cell ((r.val : ℝ) + 1 + t) = 2 * (r.val : ℤ) + 3 := by
      have h := cell_interval (k := (r.val : ℤ)+1) (x := r.val + 1 + t)
        (by push_cast; linarith) (by push_cast; linarith)
      convert h using 1
      ring
    have hc₁ : cell (c.val : ℝ) = 2 * (c.val : ℤ) := by simpa using cell_int (c.val : ℤ)
    have hc₂ : cell ((c.val : ℝ) + 1 - t) = 2 * (c.val : ℤ) + 1 :=
      cell_interval (k := c.val) (by push_cast; linarith) (by push_cast; linarith)
    have hn : ¬ ((n : ℝ) + 1 < r.val + 1 + t) := by linarith
    first | simpa [coordinates, signature, radialCell, hn, hrc] using hc₁ |
      simp [coordinates, signature, radialCell, hn, hrc, hc₂]
  | inner c =>
    have hr : cell t = 1 := by
      simpa using cell_interval (k := 0) (by simpa using ht₀) (by simpa using ht₁)
    have hc : cell (c.val : ℝ) = 2 * (c.val : ℤ) := by simpa using cell_int (c.val : ℤ)
    simp [coordinates, signature, radialCell, show ¬ ((n : ℝ) + 1 < t) by
      linarith [Nat.cast_nonneg (α := ℝ) n], hr, hc]
  | outer c =>
    have hr : (n : ℝ) + 1 < ((n : ℝ) + 1) / t := by
      rw [lt_div_iff₀ ht₀]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc : cell (c.val : ℝ) = 2 * (c.val : ℤ) := by simpa using cell_int (c.val : ℤ)
    simp [coordinates, signature, radialCell, hr, hc]

private theorem coordinates_interior (e : RingEdge n) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    0 < (coordinates e t).1 ∧ (coordinates e t).2 ∈ Ico (0 : ℝ) 5 := by
  have bounds (c : Fin 5) : (0 : ℝ) ≤ c.val ∧ (c.val : ℝ) + 1 ≤ 5 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast c.isLt⟩
  cases e with
  | ring r c =>
    obtain ⟨h₀,h₅⟩ := bounds c
    exact ⟨by unfold coordinates; positivity, by unfold coordinates; exact ⟨by linarith, by linarith⟩⟩
  | rung r c => exact ⟨by unfold coordinates; positivity, col_range c⟩
  | diagonal r c =>
    obtain ⟨h₀,h₅⟩ := bounds c
    exact ⟨by unfold coordinates; positivity, by unfold coordinates; exact ⟨by linarith, by linarith⟩⟩
  | inner c => exact ⟨ht₀, col_range c⟩
  | outer c => exact ⟨by unfold coordinates; positivity, col_range c⟩

private theorem curve_coords_eq {e f : RingEdge n} {s t : unitInterval}
    (hs : s.val ∈ Ioo (0 : ℝ) 1) (ht : t.val ∈ Ioo (0 : ℝ) 1) (h : curve e s = curve f t) :
    coordinates e s.val = coordinates f t.val := by
  rw [curve_eq_of_pos e s hs.1, curve_eq_of_pos f t ht.1] at h
  have he : raw e s.val = raw f t.val := sub_left_inj.1 (inv_injective h)
  obtain ⟨hr, ha⟩ := coordinates_interior e hs.1 hs.2
  obtain ⟨hr', ha'⟩ := coordinates_interior f ht.1 ht.2
  exact Prod.ext (pol_eq hr hr' ha ha' he).1 (pol_eq hr hr' ha ha' he).2

private theorem curve_injective_interior (e : RingEdge n) {s t : unitInterval}
    (hs : s.val ∈ Ioo (0 : ℝ) 1) (ht : t.val ∈ Ioo (0 : ℝ) 1) (h : curve e s = curve e t) : s = t := by
  have hc := curve_coords_eq hs ht h
  apply Subtype.ext
  cases e with
  | ring r c => exact add_left_cancel (congrArg Prod.snd hc)
  | rung r c | diagonal r c => exact add_left_cancel (congrArg Prod.fst hc)
  | inner c => exact congrArg Prod.fst hc
  | outer c =>
    have he : ((n : ℝ) + 1) / s.val = ((n : ℝ) + 1) / t.val := congrArg Prod.fst hc
    have hp : 0 < (n : ℝ) + 1 := by positivity
    field_simp [hs.1.ne', ht.1.ne'] at he
    nlinarith

private theorem interior_ne_vertex (e : RingEdge n) (t : unitInterval) (ht : t.val ∈ Ioo (0 : ℝ) 1)
    (v : RingVertex n) : curve e t ≠ point n v := by
  have ⟨hr, ha⟩ := coordinates_interior e ht.1 ht.2
  rw [curve_eq_of_pos e t ht.1]
  intro h
  rcases v with (_ | _) | ⟨r,c⟩
  · have he : raw e t.val = 0 := sub_left_inj.1 (inv_injective h)
    have hh := congrArg norm he
    rw [raw, pol_norm hr.le, norm_zero] at hh
    exact hr.ne' hh
  · have hg : raw e t.val ≠ gap n := by
      cases e with
      | outer j => exact avoid_gap_on_ray hr j
      | ring k j =>
        apply avoid_gap_of_norm
        rw [raw, pol_norm hr.le]
        have hk : (k.val : ℝ) ≤ n := by exact_mod_cast (show k.val ≤ n by omega)
        unfold coordinates
        linarith
      | rung k j | diagonal k j =>
        apply avoid_gap_of_norm
        rw [raw, pol_norm hr.le]
        have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
        unfold coordinates
        linarith [ht.2]
      | inner j =>
        apply avoid_gap_of_norm
        rw [raw, pol_norm hr.le]
        unfold coordinates
        linarith [ht.2, Nat.cast_nonneg (α := ℝ) n]
    exact inv_ne_zero (sub_ne_zero.2 hg) h
  · have he : raw e t.val = pol (r.val + 1) c.val := sub_left_inj.1 (inv_injective h)
    obtain ⟨hr',hc'⟩ := pol_eq hr (by positivity) ha (col_range c) he
    have hs := signature_coordinates e ht.1 ht.2
    rw [hr', hc'] at hs
    have hrb : (r.val : ℝ) ≤ n := by exact_mod_cast (show r.val ≤ n by omega)
    have hrCell : radialCell n ((r.val : ℝ) + 1) = 2 * (r.val : ℤ) + 2 := by
      have he := cell_int ((r.val : ℤ) + 1)
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, mul_add, mul_one] at he
      simpa [radialCell, show ¬ ((n : ℝ) + 1 < r.val + 1) by linarith] using he
    have hcCell : cell (c.val : ℝ) = 2 * (c.val : ℤ) := by simpa using cell_int (c.val : ℤ)
    rw [hrCell, hcCell] at hs
    cases e <;> simp only [signature, Prod.mk.injEq] at hs <;> omega

private theorem parameter_cases (t : unitInterval) : t = 0 ∨ t = 1 ∨ t.val ∈ Ioo (0 : ℝ) 1 := by
  rcases t.2.1.eq_or_lt with h | h
  · exact Or.inl (Subtype.ext h.symm)
  · rcases t.2.2.eq_or_lt with hh | hh
    · exact Or.inr (Or.inl (Subtype.ext hh))
    · exact Or.inr (Or.inr ⟨h,hh⟩)

private theorem curve_injective (e : RingEdge n) : Function.Injective (curve e) := by
  intro s t h
  rcases parameter_cases s with rfl | rfl | hs <;> rcases parameter_cases t with rfl | rfl | ht
  · rfl
  · rw [curve_zero, curve_one] at h
    exact (e.adj.ne (point_injective n h)).elim
  · rw [curve_zero] at h
    exact (interior_ne_vertex e t ht e.start h.symm).elim
  · rw [curve_one, curve_zero] at h
    exact (e.adj.ne (point_injective n h.symm)).elim
  · rfl
  · rw [curve_one] at h
    exact (interior_ne_vertex e t ht e.finish h.symm).elim
  · rw [curve_zero] at h
    exact (interior_ne_vertex e s hs e.start h).elim
  · rw [curve_one] at h
    exact (interior_ne_vertex e s hs e.finish h).elim
  · exact curve_injective_interior e hs ht h

private theorem vertex_on_curve (e : RingEdge n) (v : RingVertex n)
    (h : point n v ∈ range (curve e)) : v ∈ ({e.start, e.finish} : Set (RingVertex n)) := by
  obtain ⟨t, ht⟩ := h
  rcases parameter_cases t with rfl | rfl | ht'
  · exact Or.inl (point_injective n ((curve_zero e).symm.trans ht)).symm
  · exact Or.inr (point_injective n ((curve_one e).symm.trans ht)).symm
  · exact (interior_ne_vertex e t ht' v ht).elim

private theorem line_curve (e : RingEdge n) :
    IsLineWithEnds (range (curve e)) (point n e.start) (point n e.finish) :=
  ⟨((curve_continuous e).isClosedEmbedding (curve_injective e)).isEmbedding.toHomeomorph,
    curve_zero e, curve_one e⟩

private theorem curves_meet {e f : RingEdge n} (hef : e ≠ f) {z : ℂ}
    (he : z ∈ range (curve e)) (hf : z ∈ range (curve f)) :
    z ∈ point n '' ({e.start, e.finish} ∩ {f.start, f.finish}) := by
  have meet_vertex {v : RingVertex n} (hv : v ∈ ({e.start,e.finish} : Set (RingVertex n)))
      (heq : point n v = z) :=
    mem_image_of_mem (point n) (show v ∈ {e.start,e.finish} ∩ {f.start,f.finish} from
      ⟨hv, vertex_on_curve f v (heq.symm ▸ hf)⟩)
  obtain ⟨s, hs⟩ := he
  obtain ⟨t, ht⟩ := hf
  rcases parameter_cases s with rfl | rfl | hs'
  · have h := (curve_zero e).symm.trans hs
    exact h ▸ meet_vertex (Or.inl rfl) h
  · have h := (curve_one e).symm.trans hs
    exact h ▸ meet_vertex (Or.inr rfl) h
  · rcases parameter_cases t with rfl | rfl | ht'
    · exact (interior_ne_vertex e s hs' f.start (hs.trans (ht.symm.trans (curve_zero f)))).elim
    · exact (interior_ne_vertex e s hs' f.finish (hs.trans (ht.symm.trans (curve_one f)))).elim
    · have heq := curve_coords_eq hs' ht' (hs.trans ht.symm)
      have h₁ := signature_coordinates e hs'.1 hs'.2
      have h₂ := signature_coordinates f ht'.1 ht'.2
      rw [heq] at h₁
      exact (hef (signature_injective (h₁.symm.trans h₂))).elim

private theorem endpoints_of_sym2 {a b u v : RingVertex n} (h : s(a,b) = s(u,v)) :
    ({a,b} : Set (RingVertex n)) = {u,v} := by
  rcases Sym2.eq_iff.1 h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact pair_comm _ _

theorem ringGraph_planar (n : ℕ) : IsPlanar (ringGraph n) := by
  classical
  let find (p : Sym2 (RingVertex n)) : Option (RingEdge n) :=
    if h : ∃ e : RingEdge n, s(e.start,e.finish) = p then some h.choose else none
  let L (p : Sym2 (RingVertex n)) : Set ℂ := (find p).elim ∅ fun e => range (curve e)
  have use {a b} (h : (ringGraph n).Adj a b) : ∃ e : RingEdge n,
      s(e.start,e.finish) = s(a,b) ∧ L s(a,b) = range (curve e) := by
    have he := RingEdge.exists_edge h
    refine ⟨he.choose, he.choose_spec, ?_⟩
    simp only [L, find, dite_eq_left he, Option.elim_some]
  refine ⟨{
    pt := point n
    line := fun a b => L s(a,b)
    finite := finite_univ
    injOn := (point_injective n).injOn
    line_comm := fun _ _ => congrArg L Sym2.eq_swap
    isLine := ?_
    inter := ?_
    avoid := ?_ }⟩
  · intro a _ b _ hab
    obtain ⟨e, he, hl⟩ := use hab
    rw [hl]
    have h := line_curve e
    rcases Sym2.eq_iff.1 he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rwa [ha,hb] at h
    · rw [ha,hb] at h
      exact h.symm
  · intro a _ b _ c _ d _ hab hcd hne z hz
    obtain ⟨e, he, hl⟩ := use hab
    obtain ⟨f, hf, hl'⟩ := use hcd
    have hef : e ≠ f := fun h => hne (he.symm.trans (h ▸ hf))
    have h := curves_meet hef (hl ▸ hz.1) (hl' ▸ hz.2)
    rwa [endpoints_of_sym2 he, endpoints_of_sym2 hf] at h
  · intro a _ b _ hab v _ hv
    obtain ⟨e, he, hl⟩ := use hab
    have h := vertex_on_curve e v (hl ▸ hv)
    rwa [endpoints_of_sym2 he] at h

end RingDrawing

end Paper2.ExtMader
