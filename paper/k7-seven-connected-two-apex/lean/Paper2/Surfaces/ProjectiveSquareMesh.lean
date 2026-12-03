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
