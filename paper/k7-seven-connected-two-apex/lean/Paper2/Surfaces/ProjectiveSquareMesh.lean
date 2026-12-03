module

public import Paper2.Surfaces.KleinSquareMesh
public import Paper2.Surfaces.PolygonMetric
public import Paper2.Surfaces.RobustMesh

/-! The square grid on the projective plane, with one diagonal in each
square and antipodal identification of its boundary. Closed squares
serve as the patches for minor approximation. -/

@[expose] public section

namespace Paper2.Surfaces.ProjectiveSquareMesh

open Set SimpleGraph Topology Filter

noncomputable section

abbrev Grid (j : ℕ) := Fin (j+2) × Fin (j+2)
abbrev Cell (j : ℕ) := Fin (j+1) × Fin (j+1)

def coord {j : ℕ} (i : Fin (j+2)) : unitInterval :=
  KleinSquareMesh.scaled (j+1) (by omega) i.val ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩

def square {j : ℕ} (a : Grid j) : Square := (coord a.1, coord a.2)

def point {j : ℕ} (a : Grid j) : SurfaceKind.projective.Space := projectivePoint (square a)

abbrev Vertex (j : ℕ) := ↥(Set.range (point (j := j)))

instance (j : ℕ) : Finite (Vertex j) := Set.finite_range _

def vertex {j : ℕ} (a : Grid j) : Vertex j := ⟨point a,a,rfl⟩

private theorem coord_mul {j : ℕ} (i : Fin (j+2)) :
    (coord i).val * (j+1 : ℕ) = i.val := by
  change (i.val : ℝ) / ↑(j+1 : ℕ) * ↑(j+1 : ℕ) = i.val
  exact div_mul_cancel₀ _ (by positivity)

private theorem coord_injective {j : ℕ} : Function.Injective (coord (j := j)) := by
  intro a b he
  have h := congrArg (fun s : unitInterval => s.val * (j+1 : ℕ)) he
  rw [coord_mul,coord_mul] at h
  exact Fin.ext (by exact_mod_cast h)

def opposite {j : ℕ} (a : Grid j) : Grid j :=
  (⟨j+1-a.1.val,by omega⟩,⟨j+1-a.2.val,by omega⟩)

private theorem coord_opposite {j : ℕ} (i : Fin (j+2)) :
    coord (⟨j+1-i.val,by omega⟩ : Fin (j+2)) = unitInterval.symm (coord i) := by
  have hi := Nat.le_of_lt_succ i.isLt
  apply Subtype.ext
  change ((j+1-i.val : ℕ) : ℝ) / ↑(j+1 : ℕ) = 1 - (i.val : ℝ) / ↑(j+1 : ℕ)
  rw [Nat.cast_sub hi,sub_div,div_self (by positivity : (↑(j+1 : ℕ) : ℝ) ≠ 0)]

theorem square_opposite {j : ℕ} (a : Grid j) : square (opposite a) = squareAntipode (square a) :=
  Prod.ext (coord_opposite a.1) (coord_opposite a.2)

theorem vertex_eq_iff {j : ℕ} (a b : Grid j) :
    vertex a = vertex b ↔ a = b ∨ (SquareBoundary (square a) ∧ b = opposite a) := by
  have hs : Function.Injective (square (j := j)) := fun _ _ h =>
    Prod.ext (coord_injective (congrArg Prod.fst h)) (coord_injective (congrArg Prod.snd h))
  change vertex a = vertex b ↔ _
  rw [Subtype.ext_iff,show (vertex a).val = (vertex b).val ↔ point a = point b from Iff.rfl,
    point,point,projectivePoint_eq_iff,← square_opposite]
  exact or_congr hs.eq_iff (and_congr_right fun _ => hs.eq_iff)

def reverseDiagonal (j x y : ℕ) : Prop := (x = 0 ∧ y = j) ∨ (x = j ∧ y = 0)

/-- The two corner squares at the northwest and southeast use the other
diagonal. Thus a diagonal never cuts a corner off by joining its two
boundary sides, which would duplicate an edge under the seam. -/
def Step {j : ℕ} (a b : Grid j) : Prop :=
  (b.1.val = a.1.val+1 ∧ b.2 = a.2) ∨
  (b.1 = a.1 ∧ b.2.val = a.2.val+1) ∨
  (b.1.val = a.1.val+1 ∧ b.2.val = a.2.val+1 ∧ ¬ reverseDiagonal j a.1.val a.2.val) ∨
  (b.1.val+1 = a.1.val ∧ b.2.val = a.2.val+1 ∧ reverseDiagonal j b.1.val a.2.val)

def graph (j : ℕ) : SimpleGraph (Vertex j) :=
  fromRel fun x y => ∃ a b : Grid j, vertex a = x ∧ vertex b = y ∧ Step a b

private theorem side_index {j : ℕ} (v : Fin (j+2)) (h : OnSide (coord v)) :
    v.val = 0 ∨ v.val = j+1 := by
  have hmul := coord_mul v
  rcases h with h | h
  · simp [h] at hmul
    exact Or.inl (by exact_mod_cast hmul.symm)
  · simp [h] at hmul
    exact Or.inr (by exact_mod_cast hmul.symm)

private theorem boundary_indices {j : ℕ} (a : Grid j) (ha : SquareBoundary (square a)) :
    a.1.val = 0 ∨ a.1.val = j+1 ∨ a.2.val = 0 ∨ a.2.val = j+1 := by
  rcases ha with ha | ha
  · exact (side_index a.1 ha).imp_right Or.inl
  · exact Or.inr (Or.inr (side_index a.2 ha))

private theorem step_bounds {j : ℕ} {a b : Grid j} (h : Step a b) :
    a.1.val ≤ b.1.val+1 ∧ b.1.val ≤ a.1.val+1 ∧
      a.2.val ≤ b.2.val+1 ∧ b.2.val ≤ a.2.val+1 := by
  rcases h with ⟨h₀,h'⟩ | ⟨h',h₀⟩ | ⟨h₀,h',_⟩ | ⟨h₀,h',_⟩
  · have he := congrArg Fin.val h'
    omega
  · have he := congrArg Fin.val h'
    omega
  · omega
  · omega

theorem step_endpoints_distinct {j : ℕ} (hj : 1 ≤ j) {a b : Grid j} (h : Step a b) :
    vertex a ≠ vertex b := by
  intro he
  rcases (vertex_eq_iff a b).mp he with rfl | ⟨hB,rfl⟩
  · rcases h with ⟨h,_⟩ | ⟨_,h⟩ | ⟨h,_,_⟩ | ⟨h,_,_⟩ <;> omega
  · have boundX := a.1.isLt
    have boundY := a.2.isLt
    have hb := step_bounds h
    dsimp [opposite] at hb
    rcases boundary_indices a hB with h | h | h | h <;> omega

/-- Any raw edge whose endpoints are both on the rim lies in a side.
The choice of diagonal at the two exceptional corners is essential. -/
theorem step_both_boundary_same_side {j : ℕ} (hj : 1 ≤ j) {a b : Grid j}
    (h : Step a b) (ha : SquareBoundary (square a)) (hb : SquareBoundary (square b)) :
    (a.1 = b.1 ∧ OnSide (coord a.1)) ∨ (a.2 = b.2 ∧ OnSide (coord a.2)) := by
  have hx := a.1.isLt
  have hy := a.2.isLt
  have hx' := b.1.isLt
  have hy' := b.2.isLt
  have ha' := boundary_indices a ha
  have hb' := boundary_indices b hb
  rcases h with ⟨hX,hY⟩ | ⟨hX,hY⟩ | ⟨hX,hY,hD⟩ | ⟨hX,hY,hD⟩
  · right
    refine ⟨hY.symm,?_⟩
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · have hax := side_index a.1 ha
        have hbx := side_index b.1 hb
        omega
      · exact hY ▸ hb
    · exact ha
  · left
    refine ⟨hX.symm,?_⟩
    rcases ha with ha | ha
    · exact ha
    · rcases hb with hb | hb
      · exact hX ▸ hb
      · have hay := side_index a.2 ha
        have hby := side_index b.2 hb
        omega
  · unfold reverseDiagonal at hD
    omega
  · unfold reverseDiagonal at hD
    omega

theorem graph_step {j : ℕ} (hj : 1 ≤ j) {a b : Grid j} (h : Step a b) :
    (graph j).Adj (vertex a) (vertex b) :=
  ⟨step_endpoints_distinct hj h,Or.inl ⟨a,b,rfl,rfl,h⟩⟩

private theorem opposite_opposite {j : ℕ} (v : Grid j) : opposite (opposite v) = v := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [opposite] <;> omega

private def precedes {j : ℕ} (a b : Grid j) : Prop :=
  a.2.val < b.2.val ∨ (a.2.val = b.2.val ∧ a.1.val < b.1.val)

private theorem step_precedes {j : ℕ} {a b : Grid j} (h : Step a b) : precedes a b := by
  rcases h with ⟨h₀,h'⟩ | ⟨_,h₀⟩ | ⟨_,h₀,_⟩ | ⟨_,h₀,_⟩
  · exact Or.inr ⟨(congrArg Fin.val h').symm,by omega⟩
  all_goals exact Or.inl (by omega)

private theorem precedes_opposite {j : ℕ} {a b : Grid j} (h : precedes a b) :
    precedes (opposite b) (opposite a) := by
  have ha₁ := a.1.isLt
  have ha₂ := a.2.isLt
  have hb₁ := b.1.isLt
  have hb₂ := b.2.isLt
  dsimp [precedes,opposite] at h ⊢
  omega

private theorem precedes_asymm {j : ℕ} {a b : Grid j} (h : precedes a b) : ¬ precedes b a := by
  unfold precedes at *
  omega

private theorem no_single_reflected_end {j : ℕ} (hj : 2 ≤ j) {a b : Grid j}
    (hA : SquareBoundary (square a)) (h₁ : Step a b ∨ Step b a)
    (h₂ : Step (opposite a) b ∨ Step b (opposite a)) : False := by
  have bounds {u v : Grid j} (h : Step u v ∨ Step v u) :
      u.1.val ≤ v.1.val+1 ∧ v.1.val ≤ u.1.val+1 ∧
        u.2.val ≤ v.2.val+1 ∧ v.2.val ≤ u.2.val+1 := by
    rcases h with h | h
    · exact step_bounds h
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := step_bounds h
      exact ⟨h₂,h₁,h₄,h₃⟩
  have hNear := bounds h₁
  have hFar := bounds h₂
  dsimp [opposite] at hFar
  rcases boundary_indices a hA with he | he | he | he <;> omega

/-- Coincident pairs of projected endpoints come from the same step or
opposite copies of a seam edge. In the latter case both copies run along
the sides of the square, so they can be drawn as one quotient arc. -/
theorem step_lifts {j : ℕ} (hj : 2 ≤ j) {a b c d : Grid j} (h : Step a b) (h' : Step c d)
    (he : s(vertex a,vertex b) = s(vertex c,vertex d)) :
    (a = c ∧ b = d) ∨ (c = opposite b ∧ d = opposite a ∧
      ((a.1 = b.1 ∧ OnSide (coord a.1)) ∨ (a.2 = b.2 ∧ OnSide (coord a.2)))) := by
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rcases (vertex_eq_iff a c).mp ha with rfl | ⟨hA,rfl⟩ <;>
      rcases (vertex_eq_iff b d).mp hb with rfl | ⟨hB,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact (no_single_reflected_end hj hB (Or.inr h) (Or.inr h')).elim
    · exact (no_single_reflected_end hj hA (Or.inl h) (Or.inl h')).elim
    · exact (precedes_asymm (precedes_opposite (step_precedes h)) (step_precedes h')).elim
  · rcases (vertex_eq_iff a d).mp ha with rfl | ⟨hA,rfl⟩ <;>
      rcases (vertex_eq_iff b c).mp hb with rfl | ⟨hB,rfl⟩
    · exact (precedes_asymm (step_precedes h) (step_precedes h')).elim
    · exact (no_single_reflected_end hj hB (Or.inr h) (Or.inl h')).elim
    · exact (no_single_reflected_end hj hA (Or.inl h) (Or.inr h')).elim
    · exact Or.inr ⟨rfl,rfl,step_both_boundary_same_side (by omega) h hA hB⟩

section Drawing

open KleinSquareMesh (affine affine_const affine_succ affine_succ_rev affine_mem scaled)

def rawArc {j : ℕ} (a b : Grid j) (t : unitInterval) : Square :=
  (scaled (j+1) (by omega) (affine a.1.val b.1.val t) (affine_mem (by omega) (by omega) t),
    scaled (j+1) (by omega) (affine a.2.val b.2.val t) (affine_mem (by omega) (by omega) t))

def arc {j : ℕ} (a b : Grid j) (t : unitInterval) : SurfaceKind.projective.Space :=
  projectivePoint (rawArc a b t)

theorem arc_continuous {j : ℕ} (a b : Grid j) : Continuous (arc a b) := by
  apply continuous_projectivePoint.comp
  apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> unfold affine <;> fun_prop

@[simp] theorem arc_at_first {j : ℕ} (a b : Grid j) : arc a b 0 = point a := by
  apply congrArg projectivePoint
  apply Prod.ext <;> apply Subtype.ext <;> simp [rawArc,square,coord,scaled,affine]

@[simp] theorem arc_at_last {j : ℕ} (a b : Grid j) : arc a b 1 = point b := by
  apply congrArg projectivePoint
  apply Prod.ext <;> apply Subtype.ext <;> simp [rawArc,square,coord,scaled,affine]

private def scaledValue (j : ℕ) (s : unitInterval) : ℝ := s.val * (j+1 : ℕ)

private theorem arc_scaled_x {j : ℕ} (a b : Grid j) (t : unitInterval) :
    scaledValue j (rawArc a b t).1 = affine a.1.val b.1.val t :=
  div_mul_cancel₀ _ (by positivity)

private theorem arc_scaled_y {j : ℕ} (a b : Grid j) (t : unitInterval) :
    scaledValue j (rawArc a b t).2 = affine a.2.val b.2.val t :=
  div_mul_cancel₀ _ (by positivity)

private def intervalCode (x : ℝ) : ℕ × Prop := (⌊x⌋₊, x = (⌊x⌋₊ : ℕ))

private theorem code_int (a : ℕ) : intervalCode a = (a,True) := by simp [intervalCode]

private theorem code_interior (a : ℕ) {x : ℝ} (h₀ : a < x) (h₁ : x < (a : ℝ)+1) :
    intervalCode x = (a,False) := by
  have hf := (Nat.floor_eq_iff ((Nat.cast_nonneg a).trans h₀.le)).mpr ⟨h₀.le,h₁⟩
  simp [intervalCode,hf,h₀.ne.symm]

private def Horizontal {j : ℕ} (a b : Grid j) : Prop := b.1.val = a.1.val+1 ∧ b.2 = a.2
private def Vertical {j : ℕ} (a b : Grid j) : Prop := b.1 = a.1 ∧ b.2.val = a.2.val+1

private theorem arc_codes {j : ℕ} {a b : Grid j} (h : Step a b) {t : unitInterval}
    (ht : t ∈ arcInterior) :
    let X := intervalCode (scaledValue j (rawArc a b t).1)
    let Y := intervalCode (scaledValue j (rawArc a b t).2)
    (Horizontal a b ∧ X = (a.1.val,False) ∧ Y = (a.2.val,True)) ∨
    (Vertical a b ∧ X = (a.1.val,True) ∧ Y = (a.2.val,False)) ∨
    (b.1.val = a.1.val+1 ∧ b.2.val = a.2.val+1 ∧ ¬ reverseDiagonal j a.1.val a.2.val ∧
      X = (a.1.val,False) ∧ Y = (a.2.val,False)) ∨
    (b.1.val+1 = a.1.val ∧ b.2.val = a.2.val+1 ∧ reverseDiagonal j b.1.val a.2.val ∧
      X = (b.1.val,False) ∧ Y = (a.2.val,False)) := by
  have ht₀ : 0 < t.val := ht.1
  have ht₁ : t.val < 1 := ht.2
  have hup (i : ℕ) : intervalCode (affine i (i+1) t) = (i,False) := by
    rw [affine_succ]
    exact code_interior _ (by linarith) (by linarith)
  have hdown (i : ℕ) : intervalCode (affine (i+1) i t) = (i,False) := by
    rw [affine_succ_rev]
    exact code_interior _ (by linarith) (by linarith)
  have hconstant (i : ℕ) : intervalCode (affine i i t) = (i,True) := by
    rw [affine_const,code_int]
  dsimp
  rw [arc_scaled_x,arc_scaled_y]
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy,hd⟩ | ⟨hx,hy,hd⟩
  · exact Or.inl ⟨⟨hx,hy⟩,hx.symm ▸ hup _,hy.symm ▸ hconstant _⟩
  · exact Or.inr (Or.inl ⟨⟨hx,hy⟩,hx.symm ▸ hconstant _,hy.symm ▸ hup _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx,hy,hd,hx.symm ▸ hup _,hy.symm ▸ hup _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx,hy,hd,hx ▸ hdown _,hy.symm ▸ hup _⟩))

private theorem rawArc_avoids_grid {j : ℕ} {a b : Grid j} (h : Step a b)
    {t : unitInterval} (ht : t ∈ arcInterior) (v : Grid j) :
    rawArc a b t ≠ square v := by
  intro he
  have hX : intervalCode (scaledValue j (rawArc a b t).1) = (v.1.val,True) := by
    rw [he]
    change intervalCode ((coord v.1).val * (j+1 : ℕ)) = _
    rw [coord_mul,code_int]
  have hY : intervalCode (scaledValue j (rawArc a b t).2) = (v.2.val,True) := by
    rw [he]
    change intervalCode ((coord v.2).val * (j+1 : ℕ)) = _
    rw [coord_mul,code_int]
  rcases arc_codes h ht with ⟨_,hx,_⟩ | ⟨_,_,hy⟩ | ⟨_,_,_,hx,_⟩ | ⟨_,_,_,hx,_⟩
  · exact false_of_true_eq_false (congrArg Prod.snd (hX.symm.trans hx))
  · exact false_of_true_eq_false (congrArg Prod.snd (hY.symm.trans hy))
  · exact false_of_true_eq_false (congrArg Prod.snd (hX.symm.trans hx))
  · exact false_of_true_eq_false (congrArg Prod.snd (hX.symm.trans hx))

theorem arc_avoids_vertices {j : ℕ} {a b : Grid j} (h : Step a b) :
    Disjoint (arc a b '' arcInterior) (Set.range fun v : Vertex j => v.val) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t,ht,rfl⟩ ⟨⟨_,v,rfl⟩,he⟩
  rcases (projectivePoint_eq_iff (square v) (rawArc a b t)).mp he with h | ⟨_,h⟩
  · exact rawArc_avoids_grid ‹Step a b› ht v h.symm
  · exact rawArc_avoids_grid ‹Step a b› ht (opposite v) (h.trans (square_opposite v).symm)

private theorem rawArc_inj {j : ℕ} {a b : Grid j} (h : Step a b) :
    Function.Injective (rawArc a b) := by
  intro t u he
  have hx := congrArg (fun p : Square => scaledValue j p.1) he
  have hy := congrArg (fun p : Square => scaledValue j p.2) he
  simp only [arc_scaled_x] at hx
  simp only [arc_scaled_y] at hy
  apply Subtype.ext
  rcases h with ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩
  · rw [h,affine_succ,affine_succ] at hx
    exact add_left_cancel hx
  all_goals rw [h,affine_succ,affine_succ] at hy; exact add_left_cancel hy

private theorem code_side {j : ℕ} {t : unitInterval} (h : OnSide t) :
    ∃ n : ℕ, intervalCode (scaledValue j t) = (n,True) := by
  rcases h with rfl | rfl
  · exact ⟨0,by simpa [scaledValue] using code_int 0⟩
  · exact ⟨j+1,by simpa [scaledValue] using code_int (j+1)⟩

private theorem arc_boundary_axis {j : ℕ} {a b : Grid j} (h : Step a b)
    {t : unitInterval} (ht : t ∈ arcInterior) (hside : SquareBoundary (rawArc a b t)) :
    Horizontal a b ∨ Vertical a b := by
  rcases arc_codes h ht with ⟨hh,_,_⟩ | ⟨hv,_,_⟩ | ⟨_,_,_,hx,hy⟩ | ⟨_,_,_,hx,hy⟩
  · exact Or.inl hh
  · exact Or.inr hv
  all_goals
    rcases hside with he | he
    · obtain ⟨n,hn⟩ := code_side he
      exact (false_of_true_eq_false (congrArg Prod.snd (hn.symm.trans hx))).elim
    · obtain ⟨n,hn⟩ := code_side he
      exact (false_of_true_eq_false (congrArg Prod.snd (hn.symm.trans hy))).elim

private theorem scaledValue_symm (j : ℕ) (p : unitInterval) :
    scaledValue j (unitInterval.symm p) = (j+1 : ℕ) - scaledValue j p := by
  change (1 - p.val) * (j+1 : ℕ) = (j+1 : ℕ) - p.val * (j+1 : ℕ)
  ring

private theorem scaledValue_injective (j : ℕ) : Function.Injective (scaledValue j) := by
  intro t u h
  exact Subtype.ext (mul_right_cancel₀ (by positivity : (↑(j+1 : ℕ) : ℝ) ≠ 0) h)

private theorem rawArc_opposite {j : ℕ} (a b : Grid j) (t : unitInterval) :
    rawArc (opposite b) (opposite a) (unitInterval.symm t) = squareAntipode (rawArc a b t) := by
  apply Prod.ext <;> apply scaledValue_injective j
  · change scaledValue j (rawArc (opposite b) (opposite a) (unitInterval.symm t)).1 =
      scaledValue j (unitInterval.symm (rawArc a b t).1)
    rw [scaledValue_symm,arc_scaled_x,arc_scaled_x]
    dsimp [opposite,affine]
    rw [Nat.cast_sub (by omega : a.1.val ≤ j+1),Nat.cast_sub (by omega : b.1.val ≤ j+1)]
    ring
  · change scaledValue j (rawArc (opposite b) (opposite a) (unitInterval.symm t)).2 =
      scaledValue j (unitInterval.symm (rawArc a b t).2)
    rw [scaledValue_symm,arc_scaled_y,arc_scaled_y]
    dsimp [opposite,affine]
    rw [Nat.cast_sub (by omega : a.2.val ≤ j+1),Nat.cast_sub (by omega : b.2.val ≤ j+1)]
    ring

private theorem axis_step_opposite {j : ℕ} {a b : Grid j} (h : Horizontal a b ∨ Vertical a b) :
    Step (opposite b) (opposite a) := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Or.inl ⟨by dsimp [opposite]; omega, Fin.ext (by simp [opposite,hy])⟩
  · exact Or.inr (Or.inl ⟨Fin.ext (by simp [opposite,hx]), by dsimp [opposite]; omega⟩)

private theorem rawArcs_meet {j : ℕ} {a b c d : Grid j} (h : Step a b) (h' : Step c d)
    {t u : unitInterval} (ht : t ∈ arcInterior) (hu : u ∈ arcInterior)
    (he : rawArc a b t = rawArc c d u) : a = c ∧ b = d := by
  have heX := congrArg (fun p : Square => intervalCode (scaledValue j p.1)) he
  have heY := congrArg (fun p : Square => intervalCode (scaledValue j p.2)) he
  rcases arc_codes h ht with ⟨⟨ha,hb⟩,hX,hY⟩ | ⟨⟨ha,hb⟩,hX,hY⟩ |
    ⟨ha,hb,hdiag,hX,hY⟩ | ⟨ha,hb,hdiag,hX,hY⟩ <;>
    rcases arc_codes h' hu with ⟨⟨hc,hd⟩,hX',hY'⟩ | ⟨⟨hc,hd⟩,hX',hY'⟩ |
      ⟨hc,hd,hdiag',hX',hY'⟩ | ⟨hc,hd,hdiag',hX',hY'⟩
  all_goals
    have hx := hX.symm.trans (heX.trans hX')
    have hy := hY.symm.trans (heY.trans hY')
    simp at hx hy
  · exact ⟨Prod.ext (Fin.ext hx) (Fin.ext hy),
      Prod.ext (Fin.ext (by omega)) (hb.trans ((Fin.ext hy).trans hd.symm))⟩
  · exact ⟨Prod.ext (Fin.ext hx) (Fin.ext hy),
      Prod.ext (ha.trans ((Fin.ext hx).trans hc.symm)) (Fin.ext (by omega))⟩
  · exact ⟨Prod.ext (Fin.ext hx) (Fin.ext hy),Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  · exact (hdiag (hx.symm ▸ hy.symm ▸ hdiag')).elim
  · exact (hdiag' (hx ▸ hy ▸ hdiag)).elim
  · exact ⟨Prod.ext (Fin.ext (by omega)) (Fin.ext hy),Prod.ext (Fin.ext hx) (Fin.ext (by omega))⟩

private theorem arc_boundary_endpoints {j : ℕ} {a b : Grid j} (h : Step a b)
    {t : unitInterval} (ht : t ∈ arcInterior) (hSide : SquareBoundary (rawArc a b t)) :
    SquareBoundary (square a) ∧ SquareBoundary (square b) := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  rcases arc_boundary_axis h ht hSide with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hY : (rawArc a b t).2 = coord a.2 := by
      apply scaledValue_injective j
      rw [arc_scaled_y,hy,affine_const]
      exact (coord_mul a.2).symm
    rcases hSide with hSide | hSide
    · obtain ⟨n,hn⟩ := code_side hSide
      have hX : intervalCode (scaledValue j (rawArc a b t).1) = (a.1.val,False) := by
        rw [arc_scaled_x,hx,affine_succ]
        exact code_interior _ (by linarith) (by linarith)
      exact (false_of_true_eq_false (congrArg Prod.snd (hn.symm.trans hX))).elim
    · have hs : OnSide (coord a.2) := hY ▸ hSide
      exact ⟨Or.inr hs,Or.inr (show OnSide (coord b.2) from hy.symm ▸ hs)⟩
  · have hX : (rawArc a b t).1 = coord a.1 := by
      apply scaledValue_injective j
      rw [arc_scaled_x,hx,affine_const]
      exact (coord_mul a.1).symm
    rcases hSide with hSide | hSide
    · have hs : OnSide (coord a.1) := hX ▸ hSide
      exact ⟨Or.inl hs,Or.inl (show OnSide (coord b.1) from hx.symm ▸ hs)⟩
    · obtain ⟨n,hn⟩ := code_side hSide
      have hY : intervalCode (scaledValue j (rawArc a b t).2) = (a.2.val,False) := by
        rw [arc_scaled_y,hy,affine_succ]
        exact code_interior _ (by linarith) (by linarith)
      exact (false_of_true_eq_false (congrArg Prod.snd (hn.symm.trans hY))).elim

private theorem symm_interior {t : unitInterval} (ht : t ∈ arcInterior) :
    unitInterval.symm t ∈ arcInterior := by
  change 0 < 1-t.val ∧ 1-t.val < 1
  exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

theorem arc_interiors_meet {j : ℕ} {a b c d : Grid j} (h : Step a b) (h' : Step c d)
    {t u : unitInterval} (ht : t ∈ arcInterior) (hu : u ∈ arcInterior)
    (he : arc a b t = arc c d u) : s(vertex a,vertex b) = s(vertex c,vertex d) := by
  rcases (projectivePoint_eq_iff (rawArc a b t) (rawArc c d u)).mp he with hEq | ⟨hSide,hEq⟩
  · obtain ⟨rfl,rfl⟩ := rawArcs_meet h h' ht hu hEq
    rfl
  · have hR := axis_step_opposite (arc_boundary_axis h ht hSide)
    obtain ⟨rfl,rfl⟩ := rawArcs_meet h' hR hu (symm_interior ht)
      (hEq.trans (rawArc_opposite a b t).symm)
    obtain ⟨ha,hb⟩ := arc_boundary_endpoints h ht hSide
    exact Sym2.eq_iff.mpr (Or.inr
      ⟨(vertex_eq_iff _ _).mpr (Or.inr ⟨ha,rfl⟩),(vertex_eq_iff _ _).mpr (Or.inr ⟨hb,rfl⟩)⟩)

theorem arc_injective {j : ℕ} (hj : 1 ≤ j) {a b : Grid j} (h : Step a b) :
    Function.Injective (arc a b) := by
  have h₀ : arc a b 0 ∈ Set.range (fun v : Vertex j => v.val) := ⟨vertex a,(arc_at_first a b).symm⟩
  have h₁ : arc a b 1 ∈ Set.range (fun v : Vertex j => v.val) := ⟨vertex b,(arc_at_last a b).symm⟩
  have h₀₁ : arc a b 0 ≠ arc a b 1 := by
    rw [arc_at_first,arc_at_last]
    exact fun he => step_endpoints_distinct hj h (Subtype.ext he)
  have noContact {z : SurfaceKind.projective.Space} (hz : z ∈ Set.range (fun v : Vertex j => v.val))
      {t : unitInterval} (ht : t ∈ arcInterior) : arc a b t ≠ z :=
    fun he => Set.disjoint_left.mp (arc_avoids_vertices h) ⟨t,ht,he⟩ hz
  intro t u he
  rcases ArcLayout.endpoint_or_interior t with rfl | rfl | ht <;>
    rcases ArcLayout.endpoint_or_interior u with rfl | rfl | hu
  · rfl
  · exact (h₀₁ he).elim
  · exact (noContact h₀ hu he.symm).elim
  · exact (h₀₁ he.symm).elim
  · rfl
  · exact (noContact h₁ hu he.symm).elim
  · exact (noContact h₀ ht he).elim
  · exact (noContact h₁ ht he).elim
  · rcases (projectivePoint_eq_iff _ _).mp he with hEq | ⟨hSide,hEq⟩
    · exact rawArc_inj h hEq
    · have hR := axis_step_opposite (arc_boundary_axis h ht hSide)
      obtain ⟨hA,_⟩ := rawArcs_meet h hR hu (symm_interior ht)
        (hEq.trans (rawArc_opposite a b t).symm)
      have hb := (arc_boundary_endpoints h ht hSide).2
      have heq : vertex b = vertex a := (vertex_eq_iff _ _).mpr (Or.inr ⟨hb,hA⟩)
      exact (step_endpoints_distinct hj h heq.symm).elim

theorem edge_representative {j : ℕ} (e : (graph j).edgeSet) :
    ∃ a b : Grid j, Step a b ∧ s(vertex a,vertex b) = e.val := by
  obtain ⟨⟨u,v⟩,he⟩ := e
  rcases (show (graph j).Adj u v from he).2 with ⟨a,b,rfl,rfl,h⟩ | ⟨a,b,rfl,rfl,h⟩
  · exact ⟨a,b,h,rfl⟩
  · exact ⟨a,b,h,Sym2.eq_swap ..⟩

def edgeLift {j : ℕ} (e : (graph j).edgeSet) :
    {ab : Grid j × Grid j // Step ab.1 ab.2 ∧ s(vertex ab.1,vertex ab.2) = e.val} :=
  Classical.choice (by
    obtain ⟨a,b,h,he⟩ := edge_representative e
    exact ⟨⟨(a,b),h,he⟩⟩)

def layout {j : ℕ} (hj : 1 ≤ j) :
    ArcLayout .projective (fun (v : Vertex j) (e : (graph j).edgeSet) => v ∈ e.val) := by
  let first (e : (graph j).edgeSet) := (edgeLift e).val.1
  let last (e : (graph j).edgeSet) := (edgeLift e).val.2
  have hStep (e : (graph j).edgeSet) : Step (first e) (last e) := (edgeLift e).property.1
  have hEdge (e : (graph j).edgeSet) : s(vertex (first e),vertex (last e)) = e.val :=
    (edgeLift e).property.2
  exact {
    point := ⟨Subtype.val,Subtype.val_injective⟩
    first := fun e => vertex (first e)
    last := fun e => vertex (last e)
    incident := fun v e => by rw [← hEdge e]; exact Sym2.mem_iff
    arc := fun e => arc (first e) (last e)
    continuous := fun e => arc_continuous (first e) (last e)
    injective := fun e => arc_injective hj (hStep e)
    at_first := fun e => arc_at_first (first e) (last e)
    at_last := fun e => arc_at_last (first e) (last e)
    avoids_vertices := fun e => arc_avoids_vertices (hStep e)
    disjoint := by
      intro a b hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
      exact hne (Subtype.ext ((hEdge a).symm.trans
        ((arc_interiors_meet (hStep a) (hStep b) ht hu he.symm).trans (hEdge b)))) }

/-- Straight grid edges give a simple drawing on the projective quotient.
Antipodal copies of a rim edge have the same geometric arc. -/
def drawing {j : ℕ} (hj : 1 ≤ j) : SimpleDrawing .projective (graph j) :=
  (layout hj).toLabelledDrawing

private theorem arc_on_seam {j : ℕ} (a b : Grid j)
    (h : (a.1 = b.1 ∧ OnSide (coord a.1)) ∨ (a.2 = b.2 ∧ OnSide (coord a.2)))
    (t : unitInterval) : SquareBoundary (rawArc a b t) := by
  rcases h with ⟨hx,hside⟩ | ⟨hy,hside⟩
  · left
    have he : (rawArc a b t).1 = coord a.1 := by
      apply scaledValue_injective j
      rw [arc_scaled_x,← hx,affine_const]
      exact (coord_mul a.1).symm
    exact he.symm ▸ hside
  · right
    have he : (rawArc a b t).2 = coord a.2 := by
      apply scaledValue_injective j
      rw [arc_scaled_y,← hy,affine_const]
      exact (coord_mul a.2).symm
    exact he.symm ▸ hside

private theorem seam_arcs_equal {j : ℕ} (a b : Grid j)
    (h : (a.1 = b.1 ∧ OnSide (coord a.1)) ∨ (a.2 = b.2 ∧ OnSide (coord a.2))) :
    arc a b '' arcInterior = arc (opposite b) (opposite a) '' arcInterior := by
  have he (t : unitInterval) : arc a b t = arc (opposite b) (opposite a) (unitInterval.symm t) :=
    (projectivePoint_eq_iff _ _).mpr (Or.inr ⟨arc_on_seam a b h t,rawArc_opposite a b t⟩)
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨unitInterval.symm t,symm_interior ht,(he t).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨unitInterval.symm t,symm_interior ht,by simpa only [unitInterval.symm_symm] using he (unitInterval.symm t)⟩

/-- Each raw lattice step draws exactly the open arc of its projected
edge, regardless of which representative the drawing chose. -/
theorem drawing_edge_of_step {j : ℕ} (hj : 2 ≤ j) {a b : Grid j} (h : Step a b) :
    let e : (graph j).edgeSet := ⟨s(vertex a,vertex b),graph_step (by omega) h⟩
    ((drawing (by omega : 1 ≤ j)).edge e).val = arc a b '' arcInterior := by
  let e : (graph j).edgeSet := ⟨s(vertex a,vertex b),graph_step (by omega) h⟩
  let x := (edgeLift e).val.1
  let y := (edgeLift e).val.2
  change arc x y '' arcInterior = arc a b '' arcInterior
  have hS : Step x y := (edgeLift e).property.1
  have hE : s(vertex x,vertex y) = s(vertex a,vertex b) := (edgeLift e).property.2
  rcases step_lifts hj h hS hE.symm with ⟨ha,hb⟩ | ⟨hx,hy,hside⟩
  · rw [ha,hb]
  · rw [hx,hy]
    exact (seam_arcs_equal a b hside).symm

theorem drawing_closed_edge_of_step {j : ℕ} (hj : 2 ≤ j) {a b : Grid j} (h : Step a b) :
    let e : (graph j).edgeSet := ⟨s(vertex a,vertex b),graph_step (by omega) h⟩
    closure ((drawing (by omega : 1 ≤ j)).edge e).val = range (arc a b) := by
  dsimp only
  exact (congrArg closure (drawing_edge_of_step hj h)).trans
    (closure_arcInterior_image (arc_continuous a b))

/-- The support can be read in the full fundamental square. The seam
arcs and corner vertices occur with their quotient identifications. -/
theorem drawing_support {j : ℕ} (hj : 2 ≤ j) :
    (drawing (by omega : 1 ≤ j)).drawing.U = range (point (j := j)) ∪
      ⋃ a : Grid j, ⋃ b : Grid j, ⋃ (_ : Step a b), range (arc a b) := by
  let A := layout (by omega : 1 ≤ j)
  change A.support = _
  have hp : range A.point = range (point (j := j)) := by
    ext x
    constructor
    · rintro ⟨⟨_,a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨vertex a,rfl⟩
  unfold ArcLayout.support
  rw [hp]
  apply congrArg (fun S => range (point (j := j)) ∪ S)
  ext x
  constructor
  · intro hx
    obtain ⟨e,hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(edgeLift e).val.1, mem_iUnion.mpr ⟨(edgeLift e).val.2,
      mem_iUnion.mpr ⟨(edgeLift e).property.1,hx⟩⟩⟩
  · intro hx
    obtain ⟨a,hx⟩ := mem_iUnion.mp hx
    obtain ⟨b,hx⟩ := mem_iUnion.mp hx
    obtain ⟨h,hx⟩ := mem_iUnion.mp hx
    let e : (graph j).edgeSet := ⟨s(vertex a,vertex b),graph_step (by omega) h⟩
    refine mem_iUnion.mpr ⟨e,?_⟩
    have he : closure (A.openEdge e) = range (arc a b) := drawing_closed_edge_of_step hj h
    change closure (A.arc e '' arcInterior) = range (arc a b) at he
    rw [closure_arcInterior_image (A.continuous e)] at he
    exact he.symm ▸ hx

end Drawing

def rect {j : ℕ} (c : Cell j) : Set Square :=
  {p | c.1.val ≤ p.1.val * (j+1 : ℕ) ∧ p.1.val * (j+1 : ℕ) ≤ (c.1.val : ℝ)+1 ∧
       c.2.val ≤ p.2.val * (j+1 : ℕ) ∧ p.2.val * (j+1 : ℕ) ≤ (c.2.val : ℝ)+1}

def carrier {j : ℕ} (c : Cell j) : Set SurfaceKind.projective.Space :=
  projectivePoint '' rect c

def corner {j : ℕ} (c : Cell j) (i k : Bool) : Grid j :=
  (⟨c.1.val+if i then 1 else 0,by split <;> omega⟩,
    ⟨c.2.val+if k then 1 else 0,by split <;> omega⟩)

def vertices {j : ℕ} (c : Cell j) : Set (Vertex j) :=
  Set.range fun t : Bool × Bool => vertex (corner c t.1 t.2)

theorem carrier_closed {j : ℕ} (c : Cell j) : IsClosed (carrier c) := by
  unfold carrier
  apply continuous_projectivePoint.isClosedMap
  have hx : Continuous (fun p : Square => p.1.val * (j+1 : ℕ)) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_const
  have hy : Continuous (fun p : Square => p.2.val * (j+1 : ℕ)) :=
    (continuous_subtype_val.comp continuous_snd).mul continuous_const
  exact (isClosed_le continuous_const hx).inter ((isClosed_le hx continuous_const).inter
    ((isClosed_le continuous_const hy).inter (isClosed_le hy continuous_const)))

theorem vertices_connected {j : ℕ} (hj : 1 ≤ j) (c : Cell j) :
    ((graph j).induce (vertices c)).Connected := by
  let base : vertices c := ⟨vertex (corner c false false),⟨(false,false),rfl⟩⟩
  have hReach (v : vertices c) : ((graph j).induce (vertices c)).Reachable base v := by
    obtain ⟨v,⟨⟨i,k⟩,rfl⟩⟩ := v
    cases i <;> cases k
    · exact Reachable.rfl
    · exact Adj.reachable (graph_step hj (by simp [Step,corner]))
    · exact Adj.reachable (graph_step hj (by simp [Step,corner]))
    · let side : vertices c := ⟨vertex (corner c true false),⟨(true,false),rfl⟩⟩
      have hBase : ((graph j).induce (vertices c)).Adj base side := graph_step hj (by simp [Step,corner])
      have hSide : ((graph j).induce (vertices c)).Adj side
          ⟨vertex (corner c true true),⟨(true,true),rfl⟩⟩ := graph_step hj (by simp [Step,corner])
      exact hBase.reachable.trans hSide.reachable
  exact (connected_iff_exists_forall_reachable _).mpr ⟨base,hReach⟩

private theorem corner_mem_rect {j : ℕ} (c : Cell j) (i k : Bool) : square (corner c i k) ∈ rect c := by
  change ↑c.1.val ≤ (coord (corner c i k).1).val * ↑(j+1 : ℕ) ∧
    (coord (corner c i k).1).val * ↑(j+1 : ℕ) ≤ ↑c.1.val+1 ∧
    ↑c.2.val ≤ (coord (corner c i k).2).val * ↑(j+1 : ℕ) ∧
    (coord (corner c i k).2).val * ↑(j+1 : ℕ) ≤ ↑c.2.val+1
  rw [coord_mul,coord_mul]
  cases i <;> cases k <;> simp [corner,Nat.cast_add]

theorem vertex_on_carrier {j : ℕ} (c : Cell j) {v : Vertex j} (hv : v ∈ vertices c) :
    v.val ∈ carrier c := by
  obtain ⟨⟨i,k⟩,rfl⟩ := hv
  exact ⟨square (corner c i k),corner_mem_rect c i k,rfl⟩

private theorem shared_coord {j : ℕ} (c d : Fin (j+1)) (s : ℝ)
    (hc : c.val ≤ s ∧ s ≤ (c.val : ℝ)+1)
    (hd : d.val ≤ s ∧ s ≤ (d.val : ℝ)+1) :
    ∃ (i k : Bool), (c.val+(if i then 1 else 0) : ℕ) = d.val+(if k then 1 else 0) ∧
      (s = 0 → c.val+(if i then 1 else 0) = 0) ∧
      (s = (j+1 : ℕ) → c.val+(if i then 1 else 0) = j+1) := by
  have hcd : c.val ≤ d.val+1 := by exact_mod_cast hc.1.trans hd.2
  have hdc : d.val ≤ c.val+1 := by exact_mod_cast hd.1.trans hc.2
  by_cases hTop : s = (j+1 : ℕ)
  · have hC : j+1 ≤ c.val+1 := by exact_mod_cast hTop ▸ hc.2
    have hD : j+1 ≤ d.val+1 := by exact_mod_cast hTop ▸ hd.2
    have hn : s ≠ 0 := by rw [hTop]; positivity
    refine ⟨true,true,?_,fun h => (hn h).elim,?_⟩ <;> simp <;> omega
  have lowC (hs : s = 0) : c.val = 0 := by
    have h : (c.val : ℝ) ≤ 0 := hs ▸ hc.1
    exact_mod_cast le_antisymm h (Nat.cast_nonneg c.val)
  have lowD (hs : s = 0) : d.val = 0 := by
    have h : (d.val : ℝ) ≤ 0 := hs ▸ hd.1
    exact_mod_cast le_antisymm h (Nat.cast_nonneg d.val)
  rcases lt_trichotomy c.val d.val with h | h | h
  · exact ⟨true,false,by simp; omega,fun hs => (Nat.not_lt_zero _ (lowD hs ▸ h)).elim,
      fun hs => (hTop hs).elim⟩
  · exact ⟨false,false,by simpa using h,fun hs => by simpa using lowC hs,fun hs => (hTop hs).elim⟩
  · exact ⟨false,true,by simp; omega,fun hs => by simpa using lowC hs,fun hs => (hTop hs).elim⟩

private theorem coord_eq_zero {j : ℕ} (v : Fin (j+2)) (h : v.val = 0) : coord v = 0 := by
  apply Subtype.ext
  change (v.val : ℝ) / (j+1 : ℕ) = 0
  simp [h]

private theorem coord_eq_one {j : ℕ} (v : Fin (j+2)) (h : v.val = j+1) : coord v = 1 := by
  apply Subtype.ext
  change (v.val : ℝ) / (j+1 : ℕ) = 1
  rw [h,div_self (by positivity)]

private theorem shared_corners {j : ℕ} (c d : Cell j) {p : Square}
    (hc : p ∈ rect c) (hd : p ∈ rect d) :
    ∃ i k i' k' : Bool, corner c i k = corner d i' k' ∧
      (SquareBoundary p → SquareBoundary (square (corner c i k))) := by
  obtain ⟨i,i',hx,hx₀,hx₁⟩ := shared_coord c.1 d.1 _ ⟨hc.1,hc.2.1⟩ ⟨hd.1,hd.2.1⟩
  obtain ⟨k,k',hy,hy₀,hy₁⟩ := shared_coord c.2 d.2 _ ⟨hc.2.2.1,hc.2.2.2⟩ ⟨hd.2.2.1,hd.2.2.2⟩
  refine ⟨i,k,i',k',Prod.ext (Fin.ext hx) (Fin.ext hy),?_⟩
  rintro ((h | h) | (h | h))
  · exact Or.inl (Or.inl (coord_eq_zero _ (hx₀ (by simp [h]))))
  · exact Or.inl (Or.inr (coord_eq_one _ (hx₁ (by simp [h]))))
  · exact Or.inr (Or.inl (coord_eq_zero _ (hy₀ (by simp [h]))))
  · exact Or.inr (Or.inr (coord_eq_one _ (hy₁ (by simp [h]))))

private def oppositeCell {j : ℕ} (c : Cell j) : Cell j :=
  (⟨j-c.1.val,by omega⟩,⟨j-c.2.val,by omega⟩)

private theorem opposite_corner {j : ℕ} (c : Cell j) (i k : Bool) :
    opposite (corner c i k) = corner (oppositeCell c) (!i) (!k) := by
  cases i <;> cases k <;> apply Prod.ext <;> apply Fin.ext <;>
    simp [opposite, corner, oppositeCell] <;> omega

private theorem opposite_mem_rect {j : ℕ} (c : Cell j) {p : Square} (h : p ∈ rect c) :
    squareAntipode p ∈ rect (oppositeCell c) := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  change ((j-c.1.val : ℕ) : ℝ) ≤ (1-p.1.val) * (j+1 : ℕ) ∧
    (1-p.1.val) * (j+1 : ℕ) ≤ ((j-c.1.val : ℕ) : ℝ)+1 ∧
    ((j-c.2.val : ℕ) : ℝ) ≤ (1-p.2.val) * (j+1 : ℕ) ∧
    (1-p.2.val) * (j+1 : ℕ) ≤ ((j-c.2.val : ℕ) : ℝ)+1
  rw [Nat.cast_sub (by omega : c.1.val ≤ j),Nat.cast_sub (by omega : c.2.val ≤ j)]
  push_cast at hx hx' hy hy' ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem touching_carriers_share_vertex {j : ℕ} (c d : Cell j)
    (h : (carrier c ∩ carrier d).Nonempty) : (vertices c ∩ vertices d).Nonempty := by
  obtain ⟨_,⟨p,hp,rfl⟩,⟨q,hq,he⟩⟩ := h
  rcases (projectivePoint_eq_iff p q).mp he.symm with rfl | ⟨hBoundary,rfl⟩
  · obtain ⟨i,k,i',k',hcorner,_⟩ := shared_corners c d hp hq
    exact ⟨vertex (corner c i k),⟨(i,k),rfl⟩,⟨(i',k'),congrArg vertex hcorner.symm⟩⟩
  · have hp' : p ∈ rect (oppositeCell d) := by
      simpa only [squareAntipode_antipode] using opposite_mem_rect d hq
    obtain ⟨i,k,i',k',hcorner,hcornerB⟩ := shared_corners c (oppositeCell d) hp hp'
    have hcorner' : opposite (corner d (!i') (!k')) = corner c i k := by
      rw [opposite_corner,Bool.not_not,Bool.not_not,← hcorner]
    have heq : vertex (corner c i k) = vertex (corner d (!i') (!k')) := by
      have hOpp := (opposite_opposite _).symm.trans (congrArg opposite hcorner')
      exact (vertex_eq_iff _ _).mpr (Or.inr ⟨hcornerB hBoundary,hOpp⟩)
    exact ⟨vertex (corner c i k),⟨(i,k),rfl⟩,⟨(!i',!k'),heq.symm⟩⟩

/-- The cells used for approximation include the entire boundary of each
square. Two cell carriers can meet across the antipodal seam. -/
def closedMesh {j : ℕ} (hj : 1 ≤ j) :
    ClosedMesh (X := SurfaceKind.projective.Space) (I := Cell j) (graph j) where
  carrier := carrier
  vertices := vertices
  closed := carrier_closed
  connected := vertices_connected hj
  common_vertex := touching_carriers_share_vertex

private theorem exists_subinterval (j : ℕ) (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ (j+1 : ℕ)) :
    ∃ c : Fin (j+1), (c.val : ℝ) ≤ x ∧ x ≤ (c.val : ℝ)+1 := by
  by_cases hx : x ≤ j
  · have hf : ⌊x⌋₊ < j+1 := (Nat.floor_lt h₀).mpr (by push_cast; linarith)
    exact ⟨⟨⌊x⌋₊,hf⟩,Nat.floor_le h₀,(Nat.lt_floor_add_one _).le⟩
  · exact ⟨⟨j,by omega⟩,le_of_not_ge hx,by exact_mod_cast h₁⟩

theorem carriers_cover (j : ℕ) : (⋃ c : Cell j, carrier c) = univ := by
  refine subset_antisymm (subset_univ _) ?_
  intro z _
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  let n : ℝ := (j+1 : ℕ)
  have hBounds (t : unitInterval) : 0 ≤ t.val*n ∧ t.val*n ≤ n :=
    ⟨mul_nonneg t.property.1 (by positivity),mul_le_of_le_one_left (by positivity) t.property.2⟩
  obtain ⟨c,hx,hx'⟩ := exists_subinterval j (p.1.val*n) (hBounds p.1).1 (hBounds p.1).2
  obtain ⟨r,hy,hy'⟩ := exists_subinterval j (p.2.val*n) (hBounds p.2).1 (hBounds p.2).2
  exact mem_iUnion.mpr ⟨(c,r),p,⟨hx,hx',hy,hy'⟩,rfl⟩

theorem rect_diameter {j : ℕ} (c : Cell j) {p q : Square} (hp : p ∈ rect c) (hq : q ∈ rect c) :
    dist p q ≤ 1 / (j+1 : ℕ) := by
  rcases hp with ⟨hp₁,hp₂,hp₃,hp₄⟩
  rcases hq with ⟨hq₁,hq₂,hq₃,hq₄⟩
  have bound {a u v : ℝ} (hu : a ≤ u * (j+1 : ℕ)) (hu' : u * (j+1 : ℕ) ≤ a+1)
      (hv : a ≤ v * (j+1 : ℕ)) (hv' : v * (j+1 : ℕ) ≤ a+1) :
      |u-v| ≤ 1 / (j+1 : ℕ) := by
    have hn : (0 : ℝ) < (j+1 : ℕ) := by positivity
    apply (le_div_iff₀ hn).mpr
    rw [← abs_of_nonneg hn.le,← abs_mul,sub_mul,abs_le]
    exact ⟨by linarith,by linarith⟩
  rw [Prod.dist_eq,max_le_iff]
  exact ⟨bound hp₁ hp₂ hq₁ hq₂,bound hp₃ hp₄ hq₃ hq₄⟩

theorem carriers_eventually_small {X : Type} [PseudoMetricSpace X]
    (f : SurfaceKind.projective.Space → X) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ (c : Cell j), ∀ p ∈ carrier c, ∀ q ∈ carrier c,
      dist (f p) (f q) < ε := by
  have hu : UniformContinuous (f ∘ projectivePoint) :=
    CompactSpace.uniformContinuous_of_continuous (hf.comp continuous_projectivePoint)
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n,?_⟩
  rintro j hj c _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  apply hcont
  apply (rect_diameter c hp hq).trans_lt
  have hN : 1 / δ < (j+1 : ℕ) := hn.trans_le (by exact_mod_cast (show n ≤ j+1 by omega))
  exact (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hN)

local instance : MetricSpace SurfaceKind.projective.Space := projectiveMetric
local instance : Nonempty SurfaceKind.projective.Space := ⟨projectivePoint (0,0)⟩

abbrev MeshSize := {j : ℕ // 1 ≤ j}

def meshSizeFilter : Filter MeshSize := Filter.comap Subtype.val atTop

private def meshDiameter (j : MeshSize) : ℝ :=
  (↑((Finset.univ : Finset (Cell j.val)).sup fun c => (Metric.diam (carrier c)).toNNReal) : ℝ)

private theorem dist_le_meshDiameter (j : MeshSize) (c : Cell j.val)
    {x y : SurfaceKind.projective.Space} (hx : x ∈ carrier c) (hy : y ∈ carrier c) :
    dist x y ≤ meshDiameter j := by
  have hb := (carrier_closed c).isCompact.isBounded
  apply (Metric.dist_le_diam_of_mem hb hx hy).trans
  have hs : (Metric.diam (carrier c)).toNNReal ≤
      (Finset.univ : Finset (Cell j.val)).sup (fun d => (Metric.diam (carrier d)).toNNReal) :=
    Finset.le_sup (f := fun d : Cell j.val => (Metric.diam (carrier d)).toNNReal) (Finset.mem_univ c)
  rw [← Real.coe_toNNReal _ Metric.diam_nonneg]
  exact NNReal.coe_le_coe.mpr hs

private theorem meshDiameter_tendsto : Tendsto meshDiameter meshSizeFilter (nhds 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j => ha.trans_le (NNReal.coe_nonneg _),?_⟩
  intro a ha
  obtain ⟨n,hn⟩ := carriers_eventually_small id continuous_id (half_pos ha)
  have hlarge : ∀ᶠ j in meshSizeFilter, n ≤ j.val := (eventually_ge_atTop n).comap Subtype.val
  filter_upwards [hlarge] with j hj
  have h₀ : 0 ≤ a/2 := (half_pos ha).le
  have hdiam (c : Cell j.val) : Metric.diam (carrier c) ≤ a/2 :=
    Metric.diam_le_of_forall_dist_le h₀ (fun x hx y hy => (hn _ hj c x hx y hy).le)
  have hb : meshDiameter j ≤ a/2 := by
    change (↑((Finset.univ : Finset (Cell j.val)).sup
      fun c => (Metric.diam (carrier c)).toNNReal) : ℝ) ≤ a/2
    rw [← Real.coe_toNNReal _ h₀,NNReal.coe_le_coe]
    exact Finset.sup_le (fun c _ => Real.toNNReal_mono (hdiam c))
  exact hb.trans_lt (half_lt_self ha)

/-- The concrete projective grid retains any compact template which can
be placed away from the prescribed number of points. The threshold is
uniform over the deleted vertices. -/
theorem eventually_minor_after_deletion {U : Type} [Finite U] [LinearOrder U]
    {H : SimpleGraph U} (b : ℕ)
    (hPlace : ∀ p : Fin b → SurfaceKind.projective.Space,
      ∃ T : CompactTemplate H SurfaceKind.projective.Space, Disjoint (range p) T.support) :
    ∀ᶠ j in meshSizeFilter, ∀ S : Set (Vertex j.val), S.ncard ≤ b → IsMinor H (delete (graph j.val) S) :=
  ClosedMesh.eventually_minor_after_deletion b (fun j : MeshSize => closedMesh j.property)
    (fun _ v => v.val) meshDiameter_tendsto (fun _ _ _ => vertex_on_carrier _)
    (fun j i _ hx _ hy => dist_le_meshDiameter j i hx hy) (fun j => carriers_cover j.val) hPlace

end

end Paper2.Surfaces.ProjectiveSquareMesh
