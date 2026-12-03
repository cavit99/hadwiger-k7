module

public import Paper2.Surfaces.ArcDrawing
public import Paper2.Surfaces.SquareQuotients
public import Paper2.Surfaces.Templates

/-! Straight arcs for the Klein-bottle mesh after shearing alternate rows.
The seams lie on the rectangular grid, and the diagonal changes direction
between successive rows. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Topology SimpleGraph

namespace KleinSquareMesh

noncomputable section

abbrev Vertex (j : ℕ) := Fin j × Fin (2 * j)

/-- The first index selects a horizontal, vertical or diagonal segment. -/
abbrev Segment (j : ℕ) := Fin 3 × Vertex j

variable {j : ℕ}

def scaled (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) n) : Interval :=
  ⟨x / n, div_nonneg hx.1 (by positivity),
    (div_le_one (by exact_mod_cast hn)).mpr hx.2⟩

private theorem scaled_injective {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (h : x / n = y / n) : x = y :=
  (div_left_inj' (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).mp h

private theorem scaled_ne_one {n : ℕ} (hn : 0 < n) {x : ℝ} {hx}
    (hlt : x < n) : scaled n hn x hx ≠ 1 := by
  intro h
  have he : x / n = 1 := congrArg Subtype.val h
  exact (ne_of_lt hlt) ((div_eq_iff (by exact_mod_cast hn.ne')).mp he |>.trans (one_mul _))

def gridPoint (hj : 0 < j) (x y : ℕ) (hx : x ≤ j) (hy : y ≤ 2 * j) : Square :=
  (scaled j hj x ⟨by positivity, by exact_mod_cast hx⟩,
    scaled (2 * j) (by omega) y ⟨by positivity, by exact_mod_cast hy⟩)

def represented (hj : 0 < j) (u : Vertex j) : Square :=
  gridPoint hj u.1 u.2 u.1.isLt.le u.2.isLt.le

private theorem represented_halfOpen (hj : 0 < j) (u : Vertex j) :
    (represented hj u).1 ≠ 1 ∧ (represented hj u).2 ≠ 1 := by
  constructor
  · exact scaled_ne_one hj (hx := ⟨by positivity, by exact_mod_cast u.1.isLt.le⟩)
      (by exact_mod_cast u.1.isLt)
  · exact scaled_ne_one (show 0 < 2 * j by omega)
      (hx := ⟨by positivity, by exact_mod_cast u.2.isLt.le⟩) (by exact_mod_cast u.2.isLt)

def vertexPoint (hj : 0 < j) : Vertex j ↪ SurfaceKind.klein.Space where
  toFun := fun u => kleinPoint (represented hj u)
  inj' := by
    intro u v huv
    have he := kleinPoint_injOn_halfOpen (represented_halfOpen hj u) (represented_halfOpen hj v) huv
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · have h : (u.1.val : ℝ) = v.1.val :=
        scaled_injective hj (congrArg (fun p : Square => p.1.val) he)
      exact_mod_cast h
    · have h : (u.2.val : ℝ) = v.2.val :=
        scaled_injective (show 0 < 2 * j by omega) (congrArg (fun p : Square => p.2.val) he)
      exact_mod_cast h

def canonicalVertex (hj : 0 < j) (x y : ℕ) : Vertex j :=
  (⟨(if y = 2 * j then j - x else x) % j, Nat.mod_lt _ hj⟩,
    ⟨y % (2 * j), Nat.mod_lt _ (by omega)⟩)

private theorem gridPoint_wrap_x (hj : 0 < j) {x y : ℕ} (hx : x ≤ j) (hy : y ≤ 2 * j) :
    kleinPoint (gridPoint hj x y hx hy) =
      kleinPoint (gridPoint hj (x % j) y (Nat.mod_lt _ hj).le hy) := by
  rcases hx.lt_or_eq with hx | hEq
  · have hEq := Nat.mod_eq_of_lt hx
    simp only [hEq]
  · subst x
    have h₁ : (gridPoint hj j y le_rfl hy).1 = 1 := Subtype.ext (div_self (by positivity))
    have h₀ : (gridPoint hj (j % j) y (Nat.mod_lt _ hj).le hy).1 = 0 := by
      apply Subtype.ext
      change (↑(j % j) : ℝ) / j = 0
      simp
    have hLeft : gridPoint hj j y le_rfl hy = (1, (gridPoint hj j y le_rfl hy).2) :=
      Prod.ext h₁ rfl
    have hRight : gridPoint hj (j % j) y (Nat.mod_lt _ hj).le hy =
        (0, (gridPoint hj j y le_rfl hy).2) := Prod.ext h₀ rfl
    rw [hLeft, hRight]
    exact kleinPoint_wrap_right _

private theorem gridPoint_reflect_y (hj : 0 < j) {x : ℕ} (hx : x ≤ j) :
    kleinPoint (gridPoint hj x (2 * j) hx le_rfl) =
      kleinPoint (gridPoint hj (j - x) 0 (Nat.sub_le ..) (Nat.zero_le _)) := by
  have hTop : (gridPoint hj x (2 * j) hx le_rfl).2 = 1 :=
    Subtype.ext (div_self (by positivity))
  have hBot : (gridPoint hj (j - x) 0 (Nat.sub_le ..) (Nat.zero_le _)).2 = 0 := by
    apply Subtype.ext
    simp [gridPoint, scaled]
  have hRef : (gridPoint hj (j - x) 0 (Nat.sub_le ..) (Nat.zero_le _)).1 =
      unitInterval.symm (gridPoint hj x (2 * j) hx le_rfl).1 := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    change (↑(j - x) : ℝ) / j = 1 - (x : ℝ) / j
    rw [Nat.cast_sub hx]
    field_simp
  let p := gridPoint hj x (2 * j) hx le_rfl
  let q := gridPoint hj (j - x) 0 (Nat.sub_le ..) (Nat.zero_le _)
  calc
    kleinPoint p = kleinPoint (p.1, 1) := congrArg kleinPoint (Prod.ext rfl hTop)
    _ = kleinPoint (unitInterval.symm p.1, 0) := kleinPoint_reflect_top _
    _ = kleinPoint q := congrArg kleinPoint (Prod.ext hRef hBot).symm

private theorem gridPoint_normalises (hj : 0 < j) {x y : ℕ} (hx : x ≤ j) (hy : y ≤ 2 * j) :
    kleinPoint (gridPoint hj x y hx hy) = vertexPoint hj (canonicalVertex hj x y) := by
  rcases hy.lt_or_eq with hy | rfl
  · refine (gridPoint_wrap_x hj hx hy.le).trans (congrArg kleinPoint ?_)
    apply Prod.ext <;> apply Subtype.ext
    · change (↑(x % j) : ℝ) / j = ↑((if y = 2 * j then j - x else x) % j) / j
      rw [ite_eq_right hy.ne]
    · change (y : ℝ) / ↑(2 * j) = ↑(y % (2 * j)) / ↑(2 * j)
      rw [Nat.mod_eq_of_lt hy]
  · refine (gridPoint_reflect_y hj hx).trans
      ((gridPoint_wrap_x hj (Nat.sub_le ..) (Nat.zero_le _)).trans (congrArg kleinPoint ?_))
    apply Prod.ext <;> apply Subtype.ext
    · change (↑((j - x) % j) : ℝ) / j =
        ↑((if 2 * j = 2 * j then j - x else x) % j) / j
      rw [ite_eq_left rfl]
    · simp [gridPoint, represented, canonicalVertex, scaled]

def startX (e : Segment j) : ℕ :=
  if e.1 = 2 ∧ e.2.2.val % 2 = 0 then e.2.1.val + 1 else e.2.1.val

def endX (e : Segment j) : ℕ :=
  if e.1 = 0 ∨ (e.1 = 2 ∧ e.2.2.val % 2 ≠ 0) then e.2.1.val + 1 else e.2.1.val

def endY (e : Segment j) : ℕ := if e.1 = 0 then e.2.2.val else e.2.2.val + 1

theorem startX_le (e : Segment j) : startX e ≤ j := by
  unfold startX
  split <;> have := e.2.1.isLt <;> omega

theorem endX_le (e : Segment j) : endX e ≤ j := by
  unfold endX
  split <;> have := e.2.1.isLt <;> omega

theorem endY_le (e : Segment j) : endY e ≤ 2 * j := by
  unfold endY
  split <;> have := e.2.2.isLt <;> omega

def first (hj : 0 < j) (e : Segment j) : Vertex j := canonicalVertex hj (startX e) e.2.2.val

def last (hj : 0 < j) (e : Segment j) : Vertex j := canonicalVertex hj (endX e) (endY e)

def affine (a b : ℕ) (t : Interval) : ℝ := (1 - t.val) * a + t.val * b

theorem affine_mem {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (t : Interval) :
    affine a b t ∈ Icc (0 : ℝ) n := by
  have ht0 : 0 ≤ t.val := t.property.1
  have ht1 : t.val ≤ 1 := t.property.2
  have ha' : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ n := by exact_mod_cast hb
  unfold affine
  constructor
  · positivity
  · calc
      (1 - t.val) * a + t.val * b ≤ (1 - t.val) * n + t.val * n :=
        add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left hb' ht0)
      _ = n := by ring

def squareArc (hj : 0 < j) (e : Segment j) (t : Interval) : Square :=
  (scaled j hj (affine (startX e) (endX e) t) (affine_mem (startX_le e) (endX_le e) t),
    scaled (2 * j) (by omega) (affine e.2.2.val (endY e) t)
      (affine_mem e.2.2.isLt.le (endY_le e) t))

/-- A straight grid segment followed by the quotient map. -/
def arc (hj : 0 < j) (e : Segment j) (t : Interval) : SurfaceKind.klein.Space :=
  kleinPoint (squareArc hj e t)

theorem arc_continuous (hj : 0 < j) (e : Segment j) : Continuous (arc hj e) := by
  apply continuous_kleinPoint.comp
  apply Continuous.prodMk <;> apply Continuous.subtype_mk
  · unfold affine
    fun_prop
  · unfold affine
    fun_prop

theorem arc_at_first (hj : 0 < j) (e : Segment j) : arc hj e 0 = vertexPoint hj (first hj e) := by
  refine (congrArg kleinPoint (show squareArc hj e 0 =
    gridPoint hj (startX e) e.2.2.val (startX_le e) e.2.2.isLt.le from ?_)).trans
    (gridPoint_normalises hj _ _)
  apply Prod.ext <;> apply Subtype.ext <;> simp [squareArc, gridPoint, scaled, affine]

theorem arc_at_last (hj : 0 < j) (e : Segment j) : arc hj e 1 = vertexPoint hj (last hj e) := by
  refine (congrArg kleinPoint (show squareArc hj e 1 =
    gridPoint hj (endX e) (endY e) (endX_le e) (endY_le e) from ?_)).trans
    (gridPoint_normalises hj _ _)
  apply Prod.ext <;> apply Subtype.ext <;> simp [squareArc, gridPoint, scaled, affine]

private theorem affine_const (a : ℕ) (t : Interval) : affine a a t = a := by
  unfold affine
  ring

private theorem affine_succ (a : ℕ) (t : Interval) : affine a (a + 1) t = a + t.val := by
  unfold affine
  push_cast
  ring

private theorem affine_succ_rev (a : ℕ) (t : Interval) : affine (a + 1) a t = a + (1 - t.val) := by
  unfold affine
  push_cast
  ring

private abbrev xCoord (e : Segment j) (t : Interval) := affine (startX e) (endX e) t

private abbrev yCoord (e : Segment j) (t : Interval) := affine e.2.2.val (endY e) t

private theorem cellCoord_up {t : Interval} (ht : t ∈ arcInterior) (a : ℕ) :
    (a : ℝ) ≤ a + t.val ∧ a + t.val < (a : ℝ) + 1 ∧ a + t.val ≠ a :=
  ⟨by linarith [ht.1], by linarith [ht.2], by linarith [ht.1]⟩

private theorem cellCoord_down {t : Interval} (ht : t ∈ arcInterior) (a : ℕ) :
    (a : ℝ) ≤ a + (1 - t.val) ∧ a + (1 - t.val) < (a : ℝ) + 1 ∧ a + (1 - t.val) ≠ a :=
  ⟨by linarith [ht.2], by linarith [ht.1], by linarith [ht.2]⟩

private theorem xCoord_cell (e : Segment j) {t : Interval} (ht : t ∈ arcInterior) :
    (e.2.1.val : ℝ) ≤ xCoord e t ∧ xCoord e t < (e.2.1.val : ℝ) + 1 ∧
      (xCoord e t = e.2.1.val ↔ e.1 = 1) := by
  rcases e with ⟨k, c, r⟩
  fin_cases k
  · simpa [xCoord, startX, endX, affine_succ] using cellCoord_up ht c.val
  · simp [xCoord, startX, endX, affine_const]
  · by_cases h : r.val % 2 = 0
    · simpa [xCoord, startX, endX, h, affine_succ_rev] using cellCoord_down ht c.val
    · simpa [xCoord, startX, endX, h, affine_succ] using cellCoord_up ht c.val

private theorem yCoord_cell (e : Segment j) {t : Interval} (ht : t ∈ arcInterior) :
    (e.2.2.val : ℝ) ≤ yCoord e t ∧ yCoord e t < (e.2.2.val : ℝ) + 1 ∧
      (yCoord e t = e.2.2.val ↔ e.1 = 0) := by
  by_cases h : e.1 = 0
  · simp [yCoord, endY, h, affine_const]
  · simpa [yCoord, endY, h, affine_succ] using cellCoord_up ht e.2.2.val

private theorem squareArc_halfOpen (hj : 0 < j) (e : Segment j) {t : Interval}
    (ht : t ∈ arcInterior) : (squareArc hj e t).1 ≠ 1 ∧ (squareArc hj e t).2 ≠ 1 := by
  constructor
  · exact scaled_ne_one hj (hx := affine_mem (startX_le e) (endX_le e) t)
      ((xCoord_cell e ht).2.1.trans_le (by exact_mod_cast e.2.1.isLt))
  · exact scaled_ne_one (show 0 < 2 * j by omega)
      (hx := affine_mem e.2.2.isLt.le (endY_le e) t)
      ((yCoord_cell e ht).2.1.trans_le (by exact_mod_cast e.2.2.isLt))

private theorem xCoord_floor (e : Segment j) {t : Interval} (ht : t ∈ arcInterior) :
    ⌊xCoord e t⌋₊ = e.2.1.val := by
  have h := xCoord_cell e ht
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).mpr ⟨h.1, h.2.1⟩

private theorem yCoord_floor (e : Segment j) {t : Interval} (ht : t ∈ arcInterior) :
    ⌊yCoord e t⌋₊ = e.2.2.val := by
  have h := yCoord_cell e ht
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).mpr ⟨h.1, h.2.1⟩

theorem arcInterior_avoids_vertices (hj : 0 < j) (e : Segment j) :
    Disjoint (arc hj e '' arcInterior) (range (vertexPoint hj)) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨t, ht, rfl⟩ ⟨u, hu⟩
  have h := kleinPoint_injOn_halfOpen (represented_halfOpen hj u) (squareArc_halfOpen hj e ht) hu
  have hx : (u.1.val : ℝ) = xCoord e t :=
    scaled_injective hj (congrArg (fun p : Square => p.1.val) h)
  have hy : (u.2.val : ℝ) = yCoord e t :=
    scaled_injective (show 0 < 2 * j by omega) (congrArg (fun p : Square => p.2.val) h)
  have hcol : u.1.val = e.2.1.val := by simpa [← hx] using xCoord_floor e ht
  have hrow : u.2.val = e.2.2.val := by simpa [← hy] using yCoord_floor e ht
  have h₁ := (xCoord_cell e ht).2.2.mp (hx.symm.trans (congrArg Nat.cast hcol))
  have h₀ := (yCoord_cell e ht).2.2.mp (hy.symm.trans (congrArg Nat.cast hrow))
  exact one_ne_zero (h₁.symm.trans h₀)

theorem arcInteriors_disjoint (hj : 0 < j) :
    Pairwise fun e f : Segment j => Disjoint (arc hj e '' arcInterior) (arc hj f '' arcInterior) := by
  intro e f hne
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
  have h := kleinPoint_injOn_halfOpen (squareArc_halfOpen hj e ht) (squareArc_halfOpen hj f hu) he.symm
  have hx : xCoord e t = xCoord f u :=
    scaled_injective hj (congrArg (fun p : Square => p.1.val) h)
  have hy : yCoord e t = yCoord f u :=
    scaled_injective (show 0 < 2 * j by omega) (congrArg (fun p : Square => p.2.val) h)
  have hcol : e.2.1.val = f.2.1.val := (xCoord_floor e ht).symm.trans (hx.symm ▸ xCoord_floor f hu)
  have hrow : e.2.2.val = f.2.2.val := (yCoord_floor e ht).symm.trans (hy.symm ▸ yCoord_floor f hu)
  have h₁ : e.1 = 1 ↔ f.1 = 1 := by
    rw [← (xCoord_cell e ht).2.2, ← (xCoord_cell f hu).2.2, hx, hcol]
  have h₀ : e.1 = 0 ↔ f.1 = 0 := by
    rw [← (yCoord_cell e ht).2.2, ← (yCoord_cell f hu).2.2, hy, hrow]
  have sameKind : ∀ (a b : Fin 3), (a = 1 ↔ b = 1) → (a = 0 ↔ b = 0) → a = b := by decide
  exact hne (Prod.ext (sameKind _ _ h₁ h₀) (Prod.ext (Fin.ext hcol) (Fin.ext hrow)))

private theorem arc_injective_inside (hj : 0 < j) (e : Segment j) {t u : Interval}
    (ht : t ∈ arcInterior) (hu : u ∈ arcInterior) (h : arc hj e t = arc hj e u) : t = u := by
  have he := kleinPoint_injOn_halfOpen (squareArc_halfOpen hj e ht) (squareArc_halfOpen hj e hu) h
  by_cases hKind : e.1 = 0
  · have hx : xCoord e t = xCoord e u :=
      scaled_injective hj (congrArg (fun p : Square => p.1.val) he)
    simp [xCoord, startX, endX, hKind, affine_succ] at hx
    exact Subtype.ext hx
  · have hy : yCoord e t = yCoord e u :=
      scaled_injective (show 0 < 2 * j by omega) (congrArg (fun p : Square => p.2.val) he)
    simp [yCoord, endY, hKind, affine_succ] at hy
    exact Subtype.ext hy

theorem arc_injective (hj : 0 < j) (e : Segment j) (hne : first hj e ≠ last hj e) :
    Function.Injective (arc hj e) := by
  have endpoint (t : Interval) : t = 0 ∨ t = 1 ∨ t ∈ arcInterior := by
    by_cases ht : t = 0
    · exact Or.inl ht
    by_cases hu : t = 1
    · exact Or.inr (Or.inl hu)
    exact Or.inr (Or.inr ⟨lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h => hu (Subtype.ext h))⟩)
  have hzero : arc hj e 0 ∈ range (vertexPoint hj) := ⟨_, (arc_at_first hj e).symm⟩
  have hone : arc hj e 1 ∈ range (vertexPoint hj) := ⟨_, (arc_at_last hj e).symm⟩
  have h01 : arc hj e 0 ≠ arc hj e 1 := by
    rw [arc_at_first, arc_at_last]
    exact fun h => hne ((vertexPoint hj).injective h)
  have noContact (t : Interval) (ht : t ∈ arcInterior) (x : SurfaceKind.klein.Space)
      (hx : x ∈ range (vertexPoint hj)) : arc hj e t ≠ x :=
    fun he => Set.disjoint_left.mp (arcInterior_avoids_vertices hj e) ⟨t, ht, rfl⟩ (he.symm ▸ hx)
  intro t u h
  rcases endpoint t with rfl | rfl | ht <;> rcases endpoint u with rfl | rfl | hu
  · rfl
  · exact (h01 h).elim
  · exact (noContact u hu _ hzero h.symm).elim
  · exact (h01 h.symm).elim
  · rfl
  · exact (noContact u hu _ hone h.symm).elim
  · exact (noContact t ht _ hzero h).elim
  · exact (noContact t ht _ hone h).elim
  · exact arc_injective_inside hj e ht hu h

private theorem first_row (hj : 0 < j) (e : Segment j) : (first hj e).2 = e.2.2 :=
  Fin.ext (Nat.mod_eq_of_lt e.2.2.isLt)

private theorem first_col (hj : 0 < j) (e : Segment j) :
    (first hj e).1.val = startX e % j := by
  unfold first canonicalVertex
  have hn := e.2.2.isLt.ne
  simp [hn]

private theorem last_row (hj : 0 < j) (e : Segment j) :
    (last hj e).2.val = endY e % (2 * j) := rfl

private theorem last_col_horizontal (hj : 0 < j) (e : Segment j) (h : e.1 = 0) :
    (last hj e).1.val = (e.2.1.val + 1) % j := by
  have hn := e.2.2.isLt.ne
  simp [last, canonicalVertex, endY, endX, h, hn]

private def reflectCol (j x : ℕ) := (j - x) % j

private theorem reflectCol_twice {x : ℕ} (hx : x ≤ j) :
    reflectCol j (reflectCol j x) = x % j := by
  by_cases h0 : x = 0
  · simp [reflectCol, h0]
  by_cases hj : x = j
  · simp [reflectCol, hj]
  have hlt : x < j := hx.lt_of_ne hj
  have hlt' : j - x < j := by omega
  unfold reflectCol
  rw [Nat.mod_eq_of_lt hlt', Nat.sub_sub_self hx]

private def rawCol (r : Fin (2 * j)) (x : ℕ) : ℕ :=
  if r.val + 1 = 2 * j then reflectCol j x else x

private theorem rawCol_injective (r : Fin (2 * j)) :
    InjOn (rawCol r) (Iio j) := by
  intro x hx y hy he
  by_cases hr : r.val + 1 = 2 * j
  · simp only [rawCol, hr, ite_true] at he
    have hh := congrArg (reflectCol j) he
    rwa [reflectCol_twice hx.le, reflectCol_twice hy.le, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hh
  · simpa [rawCol, hr] using he

private theorem rawCol_last (hj : 0 < j) (e : Segment j) (h : e.1 ≠ 0) :
    rawCol e.2.2 (last hj e).1.val = endX e % j := by
  change rawCol e.2.2 ((if endY e = 2 * j then j - endX e else endX e) % j) = endX e % j
  rw [endY, ite_eq_right h]
  by_cases hr : e.2.2.val + 1 = 2 * j
  · simpa only [rawCol, hr, ite_true, reflectCol] using reflectCol_twice (endX_le e)
  · simp [rawCol, hr]

private theorem pred_succ_mod {x : ℕ} (hj : 0 < j) (hx : x < j) :
    (((x + j - 1) % j) + 1) % j = x := by
  rw [Nat.mod_add_mod, show x + j - 1 + 1 = x + j by omega]
  simp [Nat.mod_eq_of_lt hx]

private theorem succ_pred_mod {x : ℕ} (hx : x < j) :
    (((x + 1) % j) + j - 1) % j = x := by
  by_cases h : x + 1 = j
  · rw [h, Nat.mod_self, Nat.zero_add, show j - 1 = x by omega, Nat.mod_eq_of_lt hx]
  · have ht : x + 1 < j := by omega
    rw [Nat.mod_eq_of_lt ht, show x + 1 + j - 1 = x + j by omega]
    simp [Nat.mod_eq_of_lt hx]

theorem segment_relation (hj : 0 < j) (e : Segment j) :
    kleinMeshRelation j (first hj e) (last hj e) := by
  have h₁ := first_row hj e
  by_cases h : e.1 = 0
  · left
    have h₂ : (last hj e).2 = e.2.2 := Fin.ext (by
      rw [last_row, endY, ite_eq_left h, Nat.mod_eq_of_lt e.2.2.isLt])
    refine ⟨h₁.trans h₂.symm, ?_⟩
    rw [first_col, last_col_horizontal hj e h]
    simp [startX, h, Nat.mod_eq_of_lt e.2.1.isLt]
  · right
    change _ ∧ (rawCol (first hj e).2 (last hj e).1.val = _ ∨
      rawCol (first hj e).2 (last hj e).1.val = _)
    rw [h₁, last_row, endY, ite_eq_right h, rawCol_last hj e h, first_col]
    refine ⟨rfl, ?_⟩
    rcases e with ⟨k, c, r⟩
    fin_cases k
    · exact (h rfl).elim
    · by_cases hr : r.val % 2 = 0
      · left
        simp [startX, endX, hr, Nat.mod_eq_of_lt c.isLt]
      · right
        have hr' : r.val % 2 = 1 := by omega
        simp [startX, endX, hr', Nat.mod_eq_of_lt c.isLt, show c.val + 1 + j - 1 = c.val + j by omega]
    · by_cases hr : r.val % 2 = 0
      · right
        simpa [startX, endX, hr, Nat.mod_eq_of_lt c.isLt] using (succ_pred_mod c.isLt).symm
      · left
        have hr' : r.val % 2 = 1 := by omega
        simp [startX, endX, hr', Nat.mod_eq_of_lt c.isLt]

private theorem mod_step_ne {n x d : ℕ} (hd : 0 < d) (hdn : d < n)
    (hx : x < n) : (x + d) % n ≠ x := by
  by_cases h : x + d < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem relation_ne (hj : 4 ≤ j) {u v : Vertex j} (h : kleinMeshRelation j u v) : u ≠ v := by
  intro he
  subst v
  rcases h with ⟨_, he⟩ | ⟨he, _⟩
  · exact mod_step_ne Nat.one_pos (by omega) u.1.isLt he
  · exact mod_step_ne Nat.one_pos (by omega) u.2.isLt he

private theorem relation_asymm (hj : 4 ≤ j) {u v : Vertex j}
    (h : kleinMeshRelation j u v) (h' : kleinMeshRelation j v u) : False := by
  rcases h with ⟨hy, hx⟩ | ⟨hy, _⟩ <;> rcases h' with ⟨hy', hx'⟩ | ⟨hy', _⟩
  · have he : ((u.1.val + 1) % j + 1) % j = u.1.val := hx ▸ hx'
    exact mod_step_ne (by decide : 0 < 2) (by omega) u.1.isLt
      (by simpa only [Nat.mod_add_mod, Nat.add_assoc] using he)
  · exact mod_step_ne Nat.one_pos (by omega) v.2.isLt (hy ▸ hy')
  · exact mod_step_ne Nat.one_pos (by omega) u.2.isLt (hy' ▸ hy)
  · have he : ((u.2.val + 1) % (2 * j) + 1) % (2 * j) = u.2.val := hy ▸ hy'
    exact mod_step_ne (by decide : 0 < 2) (by omega) u.2.isLt
      (by simpa only [Nat.mod_add_mod, Nat.add_assoc] using he)

private theorem oriented_segment_exists (hj : 0 < j) {u v : Vertex j}
    (hadj : kleinMeshRelation j u v) : ∃ e : Segment j, first hj e = u ∧ last hj e = v := by
  rcases hadj with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · let e : Segment j := (0, u)
    refine ⟨e, Prod.ext (Fin.ext ?_) (first_row hj e), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · rw [first_col]
      simp [e, startX, Nat.mod_eq_of_lt u.1.isLt]
    · exact (last_col_horizontal hj e rfl).trans hc
    · rw [last_row, endY, ite_eq_left (show e.1 = 0 from rfl), Nat.mod_eq_of_lt u.2.isLt]
      exact congrArg Fin.val hr
  · change rawCol u.2 v.1.val = (u.1.val + u.2.val % 2) % j ∨
      rawCol u.2 v.1.val = (u.1.val + u.2.val % 2 + j - 1) % j at hc
    have identify (k : Fin 3) (c : Fin j) (hk : k ≠ 0)
        (hstart : startX (k, c, u.2) % j = u.1.val)
        (hend : endX (k, c, u.2) % j = rawCol u.2 v.1.val) :
        ∃ e : Segment j, first hj e = u ∧ last hj e = v := by
      let e : Segment j := (k, c, u.2)
      have hcol : (last hj e).1.val = v.1.val := rawCol_injective u.2
        (last hj e).1.isLt v.1.isLt ((rawCol_last hj e hk).trans hend)
      refine ⟨e, Prod.ext (Fin.ext ((first_col hj e).trans hstart)) (first_row hj e),
        Prod.ext (Fin.ext hcol) (Fin.ext ?_)⟩
      rwa [last_row, endY, ite_eq_right hk]
    by_cases heven : u.2.val % 2 = 0
    · rcases hc with hc | hc
      · apply identify 1 u.1 (by decide)
        · simp [startX, Nat.mod_eq_of_lt u.1.isLt]
        · simpa [endX, heven] using hc.symm
      · let c : Fin j := ⟨(u.1.val + j - 1) % j, Nat.mod_lt _ hj⟩
        apply identify 2 c (by decide)
        · simpa [startX, heven, c] using pred_succ_mod hj u.1.isLt
        · simpa [endX, heven, Nat.mod_eq_of_lt c.isLt, c] using hc.symm
    · have hodd : u.2.val % 2 = 1 := by omega
      rcases hc with hc | hc
      · apply identify 2 u.1 (by decide)
        · simp [startX, hodd, Nat.mod_eq_of_lt u.1.isLt]
        · simpa [endX, hodd] using hc.symm
      · apply identify 1 u.1 (by decide)
        · simp [startX, Nat.mod_eq_of_lt u.1.isLt]
        · simpa [endX, hodd, show u.1.val + 1 + j - 1 = u.1.val + j by omega] using hc.symm

/-- Every edge of the abstract quotient has one of the three indicated kinds
of segment in the square. -/
theorem segment_exists (hj : 4 ≤ j) (f : (kleinMesh j).edgeSet) :
    ∃ e : Segment j, f.val = s(first (by omega) e, last (by omega) e) := by
  obtain ⟨u, v, hu⟩ : ∃ u v, f.val = s(u, v) :=
    f.val.inductionOn (fun a b => ⟨a, b, rfl⟩)
  have he : (kleinMesh j).Adj u v := by
    have hf := f.property
    rw [hu] at hf
    exact hf
  obtain ⟨_, hadj | hadj⟩ := he
  · obtain ⟨e, rfl, rfl⟩ := oriented_segment_exists (by omega) hadj
    exact ⟨e, hu⟩
  · obtain ⟨e, rfl, rfl⟩ := oriented_segment_exists (by omega) hadj
    exact ⟨e, hu.trans (Sym2.eq_swap ..)⟩

private theorem sameRow_iff (hj : 4 ≤ j) (e : Segment j) :
    (first (by omega) e).2 = (last (by omega) e).2 ↔ e.1 = 0 := by
  have hp : 0 < j := by omega
  rw [first_row]
  constructor
  · intro he
    by_contra h
    have hv := congrArg Fin.val he.symm
    rw [last_row, endY, ite_eq_right h] at hv
    exact mod_step_ne Nat.one_pos (by omega) e.2.2.isLt hv
  · intro h
    apply Fin.ext
    rw [last_row, endY, ite_eq_left h, Nat.mod_eq_of_lt e.2.2.isLt]

private theorem sameCol_iff (hj : 4 ≤ j) (e : Segment j) :
    startX e % j = endX e % j ↔ e.1 = 1 := by
  rcases e with ⟨k, c, r⟩
  have hn := mod_step_ne Nat.one_pos (show 1 < j by omega) c.isLt
  fin_cases k
  · simpa [startX, endX, Nat.mod_eq_of_lt c.isLt, eq_comm] using hn
  · simp [startX, endX]
  · by_cases h : r.val % 2 = 0
    · simpa [startX, endX, h, Nat.mod_eq_of_lt c.isLt, eq_comm] using hn
    · simpa [startX, endX, h, Nat.mod_eq_of_lt c.isLt, eq_comm] using hn

private theorem orderedEnds_injective (hj : 4 ≤ j) {e f : Segment j}
    (ha : first (by omega) e = first (by omega) f) (hb : last (by omega) e = last (by omega) f) :
    e = f := by
  let hp : 0 < j := by omega
  have hrow : e.2.2 = f.2.2 := by
    have h := congrArg Prod.snd ha
    rwa [first_row, first_row] at h
  have h₀ : e.1 = 0 ↔ f.1 = 0 := by
    rw [← sameRow_iff hj e, ← sameRow_iff hj f, ha, hb]
  have hstart : startX e % j = startX f % j := by
    have h := congrArg (fun u : Vertex j => u.1.val) ha
    rwa [first_col, first_col] at h
  have hend : endX e % j = endX f % j := by
    by_cases h : e.1 = 0
    · have h' := h₀.mp h
      have he := congrArg (fun u : Vertex j => u.1.val) hb
      rw [last_col_horizontal hp e h, last_col_horizontal hp f h'] at he
      simpa [endX, h, h'] using he
    · have h' := fun h' => h (h₀.mpr h')
      rw [← rawCol_last hp e h, ← rawCol_last hp f h', hb, hrow]
  have h₁ : e.1 = 1 ↔ f.1 = 1 := by
    rw [← sameCol_iff hj e, ← sameCol_iff hj f, hstart, hend]
  have sameKind : ∀ (a b : Fin 3), (a = 1 ↔ b = 1) → (a = 0 ↔ b = 0) → a = b := by decide
  have hk := sameKind _ _ h₁ h₀
  have hcol : e.2.1 = f.2.1 := by
    apply Fin.ext
    by_cases h : e.1 = 2 ∧ e.2.2.val % 2 = 0
    · have h' : f.1 = 2 ∧ f.2.2.val % 2 = 0 := ⟨hk.symm.trans h.1, hrow ▸ h.2⟩
      have hn : e.1 ≠ 0 := fun he => (by decide : (2 : Fin 3) ≠ 0) (h.1.symm.trans he)
      have hn' : f.1 ≠ 0 := fun he => (by decide : (2 : Fin 3) ≠ 0) (h'.1.symm.trans he)
      simpa [endX, hn, hn', h.2, h'.2, Nat.mod_eq_of_lt e.2.1.isLt, Nat.mod_eq_of_lt f.2.1.isLt] using hend
    · have h' : ¬ (f.1 = 2 ∧ f.2.2.val % 2 = 0) := by simpa [hk, hrow] using h
      simpa [startX, h, h', Nat.mod_eq_of_lt e.2.1.isLt, Nat.mod_eq_of_lt f.2.1.isLt] using hstart
  exact Prod.ext hk (Prod.ext hcol hrow)

/-- The three segment families enumerate the abstract edges without
duplicates, including on the seams. -/
def edgeEquiv (hj : 4 ≤ j) : Segment j ≃ (kleinMesh j).edgeSet :=
  Equiv.ofBijective (fun e => ⟨s(first (by omega) e, last (by omega) e),
    ⟨relation_ne hj (segment_relation (by omega) e), Or.inl (segment_relation (by omega) e)⟩⟩)
    ⟨by
      intro e f he
      have h : s(first (by omega) e, last (by omega) e) =
          s(first (by omega) f, last (by omega) f) := congrArg Subtype.val he
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact orderedEnds_injective hj ha hb
      · have h' := segment_relation (show 0 < j by omega) f
        rw [← hb, ← ha] at h'
        exact (relation_asymm hj (segment_relation (by omega) e) h').elim,
     by
      intro f
      obtain ⟨e, he⟩ := segment_exists hj f
      exact ⟨e, Subtype.ext he.symm⟩⟩

theorem edgeEquiv_apply (hj : 4 ≤ j) (e : Segment j) :
    (edgeEquiv hj e).val = s(first (by omega) e, last (by omega) e) := rfl

def layout (hj : 4 ≤ j) :
    ArcLayout .klein (fun (v : Vertex j) (e : (kleinMesh j).edgeSet) => v ∈ e.val) := by
  let hpos : 0 < j := by omega
  let segment := (edgeEquiv hj).symm
  have hseg (f : (kleinMesh j).edgeSet) :
      f.val = s(first hpos (segment f), last hpos (segment f)) := by
    rw [← edgeEquiv_apply hj, Equiv.apply_symm_apply]
  exact
    { point := vertexPoint hpos
      first := fun f => first hpos (segment f)
      last := fun f => last hpos (segment f)
      incident := fun v f => by rw [hseg f, Sym2.mem_iff]
      arc := fun f => arc hpos (segment f)
      continuous := fun f => arc_continuous hpos (segment f)
      injective := fun f => arc_injective hpos _ (relation_ne hj (segment_relation hpos _))
      at_first := fun f => arc_at_first hpos _
      at_last := fun f => arc_at_last hpos _
      avoids_vertices := fun f => arcInterior_avoids_vertices hpos _
      disjoint := fun _ _ h => arcInteriors_disjoint hpos (fun he => h (segment.injective he)) }

/-- The abstract Klein mesh has a labelled geometric drawing on the square
quotient for every mesh size used by the enlargement lemma. -/
def drawing (hj : 4 ≤ j) : SimpleDrawing .klein (kleinMesh j) :=
  (layout hj).toLabelledDrawing

end

end KleinSquareMesh

end Paper2.Surfaces
