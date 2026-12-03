module

public import Paper2.Surfaces.ProjectiveSquareMesh
public import Paper2.Surfaces.ProjectiveRegions
import Paper2.Surfaces.InducedArcLayout
import Paper2.Surfaces.Planarity
import Paper2.Surfaces.ProjectiveCharts

/-! Clean rows and columns give persistent connected regions of the
projective mesh under bounded deletion. -/

@[expose] public section

namespace Paper2.Surfaces.ProjectiveSquareMesh

open Set SimpleGraph

noncomputable section

variable {j : ℕ}

private def representative (v : Vertex j) : Grid j := Classical.choose v.property

private theorem vertex_representative (v : Vertex j) : vertex (representative v) = v :=
  Subtype.ext (Classical.choose_spec v.property)

private theorem liftDeletion_card (Z : Set (Vertex j)) :
    (vertex ⁻¹' Z).ncard ≤ 2 * Z.ncard := by
  have hsub : vertex ⁻¹' Z ⊆
      (representative '' Z) ∪ ((opposite ∘ representative) '' Z) := by
    intro a ha
    have he := (vertex_eq_iff (representative (vertex a)) a).mp (vertex_representative (vertex a))
    rcases he with he | ⟨_, he⟩
    · exact Or.inl ⟨vertex a, ha, he⟩
    · exact Or.inr ⟨vertex a, ha, he.symm⟩
  calc
    _ ≤ ((representative '' Z) ∪ ((opposite ∘ representative) '' Z)).ncard :=
      ncard_le_ncard hsub
    _ ≤ (representative '' Z).ncard + ((opposite ∘ representative) '' Z).ncard :=
      ncard_union_le _ _
    _ ≤ 2 * Z.ncard := by
      rw [two_mul]
      exact Nat.add_le_add (ncard_image_le (f := representative))
        (ncard_image_le (f := opposite ∘ representative))

/-- Grid indices blocked by a deleted vertex, including its seam representatives. -/
def blocked (Z : Set (Vertex j)) (π : Grid j → Fin (j+2)) : Set (Fin (j+2)) :=
  π '' (vertex ⁻¹' Z)

private theorem blocked_card (Z : Set (Vertex j)) (π : Grid j → Fin (j+2)) :
    (blocked Z π).ncard ≤ 2 * Z.ncard := by
  exact (ncard_image_le (f := π) (s := vertex ⁻¹' Z)).trans (liftDeletion_card Z)

private theorem exists_clean (Z : Set (Vertex j)) (π : Grid j → Fin (j+2))
    (h : 2 * Z.ncard < j+2) : ∃ i, i ∉ blocked Z π := by
  by_contra! hnone
  have he : blocked Z π = univ := eq_univ_of_forall hnone
  have hle := blocked_card Z π
  rw [he, ncard_univ, Nat.card_fin] at hle
  exact (not_le_of_gt h) hle

/-- Union of all complete rows and columns avoiding the deleted vertices,
viewed in the projective quotient. -/
def cleanCross (Z : Set (Vertex j)) : Set (Vertex j) :=
  vertex '' {a : Grid j | a.1 ∉ blocked Z Prod.fst ∨ a.2 ∉ blocked Z Prod.snd}

theorem cleanCross_avoids (Z : Set (Vertex j)) : Disjoint (cleanCross Z) Z := by
  refine Set.disjoint_left.2 ?_
  rintro u ⟨a, ha, rfl⟩ hu
  exact ha.elim (fun h => h ⟨a, hu, rfl⟩) (fun h => h ⟨a, hu, rfl⟩)

theorem cleanCross_antitone : Antitone (cleanCross (j := j)) := by
  intro Z Z' h u hu
  obtain ⟨a, ha, rfl⟩ := hu
  have incl (π : Grid j → Fin (j+2)) : blocked Z π ⊆ blocked Z' π :=
    image_mono (preimage_mono h)
  exact ⟨a, ha.imp (fun hn hi => hn (incl _ hi)) (fun hn hi => hn (incl _ hi)), rfl⟩

private theorem reachable_of_index_line {U : Type} {G : SimpleGraph U} {n : ℕ}
    (f : Fin (n+1) → U)
    (step : ∀ i k : Fin (n+1), k.val = i.val+1 → G.Adj (f i) (f k))
    (i k : Fin (n+1)) : G.Reachable (f i) (f k) := by
  have reach : ∀ m (hm : m < n+1), G.Reachable (f 0) (f ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro hm; exact SimpleGraph.Reachable.rfl
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (step ⟨m, by omega⟩ ⟨m+1, hm⟩ rfl).reachable
  exact (reach i.val i.isLt).symm.trans (reach k.val k.isLt)

theorem cleanCross_connected (hj : 1 ≤ j) {Z : Set (Vertex j)}
    (h : 2 * Z.ncard < j+2) : ((graph j).induce (cleanCross Z)).Connected := by
  obtain ⟨i, hi⟩ := exists_clean Z Prod.fst h
  obtain ⟨k, hk⟩ := exists_clean Z Prod.snd h
  let Q := (graph j).induce (cleanCross Z)
  have row (y : Fin (j+2)) (hy : y ∉ blocked Z Prod.snd)
      (x x' : Fin (j+2)) :
      Q.Reachable ⟨vertex (x,y), (x,y), Or.inr hy, rfl⟩
        ⟨vertex (x',y), (x',y), Or.inr hy, rfl⟩ := by
    let f (u : Fin (j+2)) : cleanCross Z := ⟨vertex (u,y), (u,y), Or.inr hy, rfl⟩
    exact reachable_of_index_line (n := j+1) f
      (fun u v huv => graph_step hj (a := (u,y)) (b := (v,y)) (Or.inl ⟨huv,rfl⟩)) x x'
  have col (x : Fin (j+2)) (hx : x ∉ blocked Z Prod.fst)
      (y y' : Fin (j+2)) :
      Q.Reachable ⟨vertex (x,y), (x,y), Or.inl hx, rfl⟩
        ⟨vertex (x,y'), (x,y'), Or.inl hx, rfl⟩ := by
    let f (u : Fin (j+2)) : cleanCross Z := ⟨vertex (x,u), (x,u), Or.inl hx, rfl⟩
    exact reachable_of_index_line (n := j+1) f
      (fun u v huv => graph_step hj (a := (x,u)) (b := (x,v)) (Or.inr (Or.inl ⟨rfl,huv⟩))) y y'
  apply (connected_iff_exists_forall_reachable Q).2
  refine ⟨⟨vertex (i,k), (i,k), Or.inl hi, rfl⟩, ?_⟩
  rintro ⟨_, ⟨x,y⟩, hx | hy, rfl⟩
  · exact (row k hk i x).trans (col x hx k y)
  · exact (col i hi k y).trans (row y hy i x)

/-- For every deletion budget there is a mesh whose complete surviving
rows and columns carry nested connected regions. -/
def cleanCrossRegions (hj : 1 ≤ j) {b : ℕ} (h : 2*b < j+2) :
    PersistentRegions (graph j) b where
  region := cleanCross
  connected := fun _ hZ =>
    cleanCross_connected hj (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hZ) h)
  avoids := cleanCross_avoids
  nested := fun hZZ' _ => cleanCross_antitone hZZ'

private def reflectIndex (i : Fin (j+2)) : Fin (j+2) :=
  ⟨j+1-i.val, by omega⟩

private theorem reflectIndex_involutive : Function.Involutive (reflectIndex (j := j)) := by
  intro i
  apply Fin.ext
  change j+1-(j+1-i.val) = i.val
  omega

private theorem exists_cleanPair_in_band (Z : Set (Vertex j)) (π : Grid j → Fin (j+2))
    {l n : ℕ} (hband : l+n ≤ j+2) (hlarge : 4 * Z.ncard < n) :
    ∃ i : Fin (j+2), l ≤ i.val ∧ i.val < l+n ∧
      i ∉ blocked Z π ∧ reflectIndex i ∉ blocked Z π := by
  let B := blocked Z π
  let D := B ∪ reflectIndex '' B
  have hD : D.ncard ≤ 4 * Z.ncard := by
    calc
      _ ≤ B.ncard + (reflectIndex '' B).ncard := ncard_union_le _ _
      _ ≤ (2 * Z.ncard) + (2 * Z.ncard) := Nat.add_le_add (blocked_card Z π)
        ((ncard_image_le (f := reflectIndex) (s := B)).trans (blocked_card Z π))
      _ = _ := by omega
  let idx : Fin n → Fin (j+2) := fun i => ⟨l+i.val, by omega⟩
  have hinj : Function.Injective idx := by
    intro i k h
    apply Fin.ext
    have he := congrArg Fin.val h
    change l+i.val = l+k.val at he
    omega
  have hex : ∃ i, idx i ∉ D := by
    by_contra! hnone
    have hs : idx '' (univ : Set (Fin n)) ⊆ D := by
      rintro _ ⟨i,_,rfl⟩
      exact hnone i
    have hle := (ncard_le_ncard hs).trans hD
    rw [ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin] at hle
    exact (not_le_of_gt hlarge) hle
  obtain ⟨i, hi⟩ := hex
  refine ⟨idx i, ?_, ?_, fun h => hi (Or.inl h), ?_⟩
  · change l ≤ l+i.val
    omega
  · change l+i.val < l+n
    omega
  · intro h
    exact hi (Or.inr ⟨reflectIndex (idx i), h, reflectIndex_involutive (idx i)⟩)

/-- Three ordered rows strictly below the midline can be selected
together with their antipodal rows, all avoiding the deleted vertices.
The same selection applies to columns. -/
private theorem three_antipodal_clean_indices (Z : Set (Vertex j)) (π : Grid j → Fin (j+2))
    (h : 6 * (4 * Z.ncard + 1) < j+1) :
    ∃ a b c : Fin (j+2), 0 < a.val ∧ a < b ∧ b < c ∧ 2*c.val < j+1 ∧
      (∀ i ∈ ({a,b,c} : Set (Fin (j+2))), i ∉ blocked Z π ∧ reflectIndex i ∉ blocked Z π) := by
  let n := 4 * Z.ncard + 1
  have hn : 4 * Z.ncard < n := Nat.lt_succ_self _
  obtain ⟨a, ha, ha', haZ, haR⟩ :=
    exists_cleanPair_in_band Z π (l := 1) (n := n) (by dsimp [n] at *; omega) hn
  obtain ⟨b, hb, hb', hbZ, hbR⟩ :=
    exists_cleanPair_in_band Z π (l := n+1) (n := n) (by dsimp [n] at *; omega) hn
  obtain ⟨c, hc, hc', hcZ, hcR⟩ :=
    exists_cleanPair_in_band Z π (l := 2*n+1) (n := n) (by dsimp [n] at *; omega) hn
  refine ⟨a,b,c,by omega,by change a.val < b.val; omega,by change b.val < c.val; omega,
    by dsimp [n] at *; omega,?_⟩
  rintro i (rfl | rfl | rfl)
  · exact ⟨haZ,haR⟩
  · exact ⟨hbZ,hbR⟩
  · exact ⟨hcZ,hcR⟩

private def column (fixed : Fin (j+2)) (i : Fin (j+2)) : Grid j := (fixed,i)
private def row (fixed : Fin (j+2)) (i : Fin (j+2)) : Grid j := (i,fixed)

private def intervalLine (f : Fin (j+2) → Grid j) (lo hi : ℕ) : Set (Vertex j) :=
  (vertex ∘ f) '' {i | lo ≤ i.val ∧ i.val ≤ hi}

private theorem mem_intervalLine (f : Fin (j+2) → Grid j) (i : Fin (j+2)) {lo hi : ℕ}
    (hlo : lo ≤ i.val) (hhi : i.val ≤ hi) :
    vertex (f i) ∈ intervalLine f lo hi :=
  ⟨i,⟨hlo,hhi⟩,rfl⟩

private theorem intervalLine_connected (hj : 1 ≤ j) (f : Fin (j+2) → Grid j)
    (step : ∀ i k, k.val = i.val+1 → Step (f i) (f k))
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < j+2) :
    ((graph j).induce (intervalLine f lo hi)).Connected := by
  let n := hi - lo
  let idx (i : Fin (n+1)) : Fin (j+2) := ⟨lo+i.val,by dsimp [n] at *; omega⟩
  let F (i : Fin (n+1)) : intervalLine f lo hi :=
    ⟨vertex (f (idx i)),mem_intervalLine f (idx i) (by dsimp [idx]; omega)
      (by have := i.isLt; dsimp [idx,n] at *; omega)⟩
  have surj : Function.Surjective F := by
    rintro ⟨_,i,⟨hi₁,hi₂⟩,rfl⟩
    refine ⟨⟨i.val-lo,by dsimp [n]; omega⟩,Subtype.ext (congrArg (vertex ∘ f) (Fin.ext ?_))⟩
    change lo+(i.val-lo) = i.val
    omega
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨F 0,?_⟩
  intro v
  obtain ⟨i,rfl⟩ := surj v
  apply reachable_of_index_line F _ 0 i
  intro i₁ i₂ hstep
  show (graph j).Adj (vertex (f (idx i₁))) (vertex (f (idx i₂)))
  apply graph_step hj (step _ _ _)
  change lo+i₂.val = lo+i₁.val+1
  omega

private theorem row_connected (hj : 1 ≤ j) (y : Fin (j+2)) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < j+2) :
    ((graph j).induce (intervalLine (row y) lo hi)).Connected :=
  intervalLine_connected hj _ (fun _ _ h => Or.inl ⟨h,rfl⟩) hlo hhi

private theorem col_connected (hj : 1 ≤ j) (x : Fin (j+2)) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < j+2) :
    ((graph j).induce (intervalLine (column x) lo hi)).Connected :=
  intervalLine_connected hj _ (fun _ _ h => Or.inr (Or.inl ⟨rfl,h⟩)) hlo hhi

private theorem cleanRow_contains {Z : Set (Vertex j)} (y : Fin (j+2))
    (hy : y ∉ blocked Z Prod.snd) (lo hi : ℕ) :
    intervalLine (row y) lo hi ⊆ cleanCross Z := by
  rintro _ ⟨i,_,rfl⟩
  exact ⟨(i,y),Or.inr hy,rfl⟩

private theorem cleanCol_contains {Z : Set (Vertex j)} (x : Fin (j+2))
    (hx : x ∉ blocked Z Prod.fst) (lo hi : ℕ) :
    intervalLine (column x) lo hi ⊆ cleanCross Z := by
  rintro _ ⟨i,_,rfl⟩
  exact ⟨(x,i),Or.inl hx,rfl⟩

private structure Frame (j : ℕ) where
  left : Fin (j+2)
  right : Fin (j+2)
  low : Fin (j+2)
  middle : Fin (j+2)
  high : Fin (j+2)
  left_pos : 0 < left.val
  col_order : left.val < right.val
  right_inside : right.val < j+1
  low_pos : 0 < low.val
  low_middle : low.val < middle.val
  middle_high : middle.val < high.val
  high_below_midline : 2*high.val < j+1

private def lastIndex (j : ℕ) : Fin (j+2) := ⟨j+1,by omega⟩

private theorem left_vertex_eq_right (y : Fin (j+2)) :
    vertex (0,y) = vertex (lastIndex j, reflectIndex y) := by
  apply (vertex_eq_iff _ _).mpr
  right
  constructor
  · left
    left
    apply Subtype.ext
    change (↑((0 : Fin (j+2)).val) : ℝ) / ↑(j+1 : ℕ) = 0
    simp
  · apply Prod.ext
    · apply Fin.ext
      change j+1 = j+1-((0 : Fin (j+2)).val)
      simp
    · rfl

private def Frame.spoke (C : Frame j) (y : Fin (j+2)) : Set (Vertex j) :=
  intervalLine (row y) 0 C.left.val ∪
    intervalLine (row (reflectIndex y)) (C.right.val+1) (j+1)

private theorem Frame.spoke_connected (C : Frame j) (hj : 1 ≤ j) (y : Fin (j+2)) :
    ((graph j).induce (C.spoke y)).Connected := by
  have hright := C.right_inside
  have hl := (row_connected hj y (Nat.zero_le C.left.val) C.left.isLt).preconnected
  have hr := (row_connected hj (reflectIndex y) (by omega : C.right.val+1 ≤ j+1)
    (by omega : j+1 < j+2)).preconnected
  apply induce_union_connected hl hr
  refine ⟨vertex (0,y), mem_intervalLine (row y) 0 (by simp) (by simp), ?_⟩
  rw [left_vertex_eq_right]
  exact mem_intervalLine (row (reflectIndex y)) (lastIndex j) (by simpa [lastIndex] using hright)
    (by simp [lastIndex])

private def Frame.bag (C : Frame j) (i : Fin 6) : Set (Vertex j) :=
  let x := C.left
  let X := C.right
  let y := C.low
  let z := C.middle
  let w := C.high
  let Y := reflectIndex y
  let Z := reflectIndex z
  let W := reflectIndex w
  ![
    intervalLine (column x) y.val (z.val-1) ∪ C.spoke y,
    intervalLine (column x) z.val (w.val-1) ∪ C.spoke z,
    (intervalLine (column x) w.val Y.val ∪ C.spoke w) ∪ intervalLine (row Y) x.val (X.val-1),
    intervalLine (column X) (Z.val+1) Y.val,
    intervalLine (column X) (W.val+1) Z.val,
    intervalLine (column X) y.val W.val ∪ intervalLine (row y) (x.val+1) X.val
  ] i

private theorem Frame.bag_connected (C : Frame j) (hj : 1 ≤ j) (i : Fin 6) :
    ((graph j).induce (C.bag i)).Connected := by
  let x := C.left
  let X := C.right
  let y := C.low
  let z := C.middle
  let w := C.high
  let Y := reflectIndex y
  let Z := reflectIndex z
  let W := reflectIndex w
  have hxy := C.col_order
  have hyz := C.low_middle
  have hzw := C.middle_high
  have hw := C.high_below_midline
  have hY : Y.val = j+1-y.val := rfl
  have hZ : Z.val = j+1-z.val := rfl
  have hW : W.val = j+1-w.val := rfl
  change x.val < X.val at hxy
  change y.val < z.val at hyz
  change z.val < w.val at hzw
  change 2*w.val < j+1 at hw
  have joinSpoke (a : Fin (j+2)) (b : ℕ) (hab : a.val ≤ b) (hb : b < j+2) :
      ((graph j).induce (intervalLine (column x) a.val b ∪ C.spoke a)).Connected :=
    induce_union_connected
      (col_connected hj x hab hb).preconnected
      (C.spoke_connected hj a).preconnected
      ⟨vertex (x,a),mem_intervalLine (column x) a le_rfl hab,
        Or.inl (mem_intervalLine (row a) x (Nat.zero_le _) le_rfl)⟩
  fin_cases i
  · exact joinSpoke y (z.val-1) (by omega) (by have := z.isLt; omega)
  · exact joinSpoke z (w.val-1) (by omega) (by have := w.isLt; omega)
  · exact induce_union_connected (joinSpoke w Y.val (by omega) Y.isLt).preconnected
      (row_connected hj Y (by omega : x.val ≤ X.val-1) (by have := X.isLt; omega)).preconnected
      ⟨vertex (x,Y),Or.inl (mem_intervalLine (column x) Y (by omega) le_rfl),
        mem_intervalLine (row Y) x le_rfl (by omega)⟩
  · exact col_connected hj X (by omega : Z.val+1 ≤ Y.val) Y.isLt
  · exact col_connected hj X (by omega : W.val+1 ≤ Z.val) Z.isLt
  · exact induce_union_connected (col_connected hj X (by omega : y.val ≤ W.val) W.isLt).preconnected
      (row_connected hj y (by omega : x.val+1 ≤ X.val) X.isLt).preconnected
      ⟨vertex (X,y),mem_intervalLine (column X) y le_rfl (by omega : y.val ≤ W.val),
        mem_intervalLine (row y) X (by omega) le_rfl⟩

private theorem intervalLine_row (y : Fin (j+2)) (l r : ℕ) :
    intervalLine (row y) l r =
      vertex '' {p : Grid j | p.2.val = y.val ∧ l ≤ p.1.val ∧ p.1.val ≤ r} := by
  ext v
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨(i,y),⟨rfl,h⟩,rfl⟩
  · rintro ⟨⟨i,z⟩,⟨he,h⟩,rfl⟩
    have hz : z = y := Fin.ext he
    subst z
    exact ⟨i,h,rfl⟩

private theorem intervalLine_col (x : Fin (j+2)) (l r : ℕ) :
    intervalLine (column x) l r =
      vertex '' {p : Grid j | p.1.val = x.val ∧ l ≤ p.2.val ∧ p.2.val ≤ r} := by
  ext v
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨(x,i),⟨rfl,h⟩,rfl⟩
  · rintro ⟨⟨w,i⟩,⟨he,h⟩,rfl⟩
    have hw : w = x := Fin.ext he
    subst w
    exact ⟨i,h,rfl⟩

private def Frame.owns (C : Frame j) (i : Fin 6) (p : Grid j) : Prop :=
  let x := C.left.val
  let X := C.right.val
  let y := C.low.val
  let z := C.middle.val
  let w := C.high.val
  let Y := (reflectIndex C.low).val
  let Z := (reflectIndex C.middle).val
  let W := (reflectIndex C.high).val
  let a := p.1.val
  let b := p.2.val
  let h (k l r : ℕ) := b = k ∧ l ≤ a ∧ a ≤ r
  let v (k l r : ℕ) := a = k ∧ l ≤ b ∧ b ≤ r
  let spoke (k K : ℕ) := h k 0 x ∨ h K (X+1) (j+1)
  ![
    v x y (z-1) ∨ spoke y Y,
    v x z (w-1) ∨ spoke z Z,
    (v x w Y ∨ spoke w W) ∨ h Y x (X-1),
    v X (Z+1) Y,
    v X (W+1) Z,
    v X y W ∨ h y (x+1) X
  ] i

private theorem Frame.bag_image (C : Frame j) (i : Fin 6) :
    C.bag i = vertex '' {p | C.owns i p} := by
  fin_cases i <;>
    simp only [Frame.bag, Frame.spoke, Frame.owns, Matrix.cons_val_zero', Matrix.cons_val_succ',
      intervalLine_row, intervalLine_col, ← image_union] <;> rfl

private theorem coord_onSide_index (i : Fin (j+2)) (h : OnSide (coord i)) :
    i.val = 0 ∨ i.val = j+1 := by
  have hden : (↑(j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rcases h with h | h
  · have he := congrArg Subtype.val h
    change (i.val : ℝ) / ↑(j+1 : ℕ) = 0 at he
    left
    exact_mod_cast ((div_eq_iff hden).mp he).trans (zero_mul _)
  · have he := congrArg Subtype.val h
    change (i.val : ℝ) / ↑(j+1 : ℕ) = 1 at he
    right
    exact_mod_cast ((div_eq_iff hden).mp he).trans (one_mul _)

private theorem boundary_coord_index (p : Grid j) (h : SquareBoundary (square p)) :
    p.1.val = 0 ∨ p.1.val = j+1 ∨ p.2.val = 0 ∨ p.2.val = j+1 := by
  rcases h with h | h
  · exact (coord_onSide_index _ h).imp_right Or.inl
  · exact Or.inr (Or.inr (coord_onSide_index _ h))

set_option maxHeartbeats 800000 in
private theorem Frame.bag_disjoint (C : Frame j) :
    Pairwise fun i k : Fin 6 => Disjoint (C.bag i) (C.bag k) := by
  intro i k hik
  refine Set.disjoint_left.2 ?_
  rw [C.bag_image i,C.bag_image k]
  rintro u ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  change C.owns i p at hp
  change C.owns k q at hq
  have hx := C.left_pos
  have hX := C.right_inside
  have hxX := C.col_order
  have hy := C.low_pos
  have hza := C.low_middle
  have hwb := C.middle_high
  have hw := C.high_below_midline
  rcases (vertex_eq_iff q p).mp he with rfl | ⟨hqr,rfl⟩
  · fin_cases i <;> fin_cases k <;> first | exact hik rfl |
      (simp [Frame.owns,reflectIndex] at hp hq; omega)
  · have hedge := boundary_coord_index q hqr
    have hx' := q.1.isLt
    have hy' := q.2.isLt
    fin_cases i <;> fin_cases k <;> first | exact hik rfl |
      (simp [Frame.owns,reflectIndex,opposite] at hp hq; omega)

private def evenIndex (i : Fin 3) : Fin 6 := ⟨2*i.val,by omega⟩
private def oddIndex (i : Fin 3) : Fin 6 := ⟨2*i.val+1,by omega⟩
private def cycleIndex : Fin 3 ⊕ Fin 3 → Fin 6 := Sum.elim evenIndex oddIndex

private theorem cycleIndex_injective : Function.Injective cycleIndex := by
  intro i k h
  have hv := congrArg Fin.val h
  rcases i with i | i <;> rcases k with k | k <;>
    simp [cycleIndex,evenIndex,oddIndex] at hv
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private def Frame.Contacts (C : Frame j) (i k : Fin 6) : Prop :=
  ∃ a ∈ C.bag i, ∃ b ∈ C.bag k, (graph j).Adj a b

private theorem Frame.contacts_symm (C : Frame j) {i k : Fin 6}
    (h : C.Contacts i k) : C.Contacts k i := by
  obtain ⟨a,ha,b,hb,h⟩ := h
  exact ⟨b,hb,a,ha,h.symm⟩

private def before (i : Fin (j+2)) : Fin (j+2) := ⟨i.val-1,by omega⟩
private def after (i : Fin (j+2)) (h : i.val < j+1) : Fin (j+2) := ⟨i.val+1,by omega⟩

private theorem Frame.contacts (C : Frame j) (hj : 1 ≤ j) (i k : Fin 3) :
    C.Contacts (evenIndex i) (oddIndex k) := by
  let x := C.left
  let X := C.right
  let y := C.low
  let z := C.middle
  let w := C.high
  let Y := reflectIndex y
  let Z := reflectIndex z
  let W := reflectIndex w
  have hx := C.left_pos
  have hX := C.right_inside
  have hxX := C.col_order
  have hy := C.low_pos
  have hyz := C.low_middle
  have hzw := C.middle_high
  have hw := C.high_below_midline
  have xBound : x.val < j+1 := by dsimp [x,X] at *; omega
  have zBound : Z.val < j+1 := by dsimp [Z,z,reflectIndex] at *; omega
  have wBound : W.val < j+1 := by dsimp [W,w,reflectIndex] at *; omega
  have hor {i k : Fin 6} (a b c : Fin (j+2)) (h : b.val = a.val+1)
      (ha : C.owns i (a,c)) (hb : C.owns k (b,c)) : C.Contacts i k :=
    ⟨vertex (a,c),C.bag_image i ▸ ⟨(a,c),ha,rfl⟩,
      vertex (b,c),C.bag_image k ▸ ⟨(b,c),hb,rfl⟩,graph_step hj (Or.inl ⟨h,rfl⟩)⟩
  have ver {i k : Fin 6} (a b c : Fin (j+2)) (h : c.val = b.val+1)
      (hb : C.owns i (a,b)) (hc : C.owns k (a,c)) : C.Contacts i k :=
    ⟨vertex (a,b),C.bag_image i ▸ ⟨(a,b),hb,rfl⟩,
      vertex (a,c),C.bag_image k ▸ ⟨(a,c),hc,rfl⟩,graph_step hj (Or.inr (Or.inl ⟨rfl,h⟩))⟩
  have c01 : C.Contacts 0 1 := by
    refine ver x (before z) z ?_ ?_ ?_ <;>
      simp [Frame.owns,x,z,before,reflectIndex] <;> omega
  have c12 : C.Contacts 1 2 := by
    refine ver x (before w) w ?_ ?_ ?_ <;>
      simp [Frame.owns,x,w,before,reflectIndex] <;> omega
  have c23 : C.Contacts 2 3 := by
    refine hor (before X) X Y ?_ ?_ ?_ <;>
      simp [Frame.owns,X,Y,y,before,reflectIndex] <;> omega
  have c43 : C.Contacts 4 3 := by
    refine ver X Z (after Z zBound) rfl ?_ ?_ <;>
      simp [Frame.owns,X,Z,z,after,reflectIndex] <;> omega
  have c54 : C.Contacts 5 4 := by
    refine ver X W (after W wBound) rfl ?_ ?_ <;>
      simp [Frame.owns,X,W,w,after,reflectIndex] <;> omega
  have c05 : C.Contacts 0 5 := by
    refine hor x (after x xBound) y rfl ?_ ?_
    · simp [Frame.owns,x,y]
    · simp [Frame.owns,x,y,after,reflectIndex]
      omega
  have c30 : C.Contacts 3 0 := by
    refine hor X (after X hX) Y rfl ?_ ?_ <;>
      simp [Frame.owns,X,Y,y,after,reflectIndex] <;> omega
  have c41 : C.Contacts 4 1 := by
    refine hor X (after X hX) Z rfl ?_ ?_ <;>
      simp [Frame.owns,X,Z,z,after,reflectIndex] <;> omega
  have c52 : C.Contacts 5 2 := by
    refine hor X (after X hX) W rfl ?_ ?_ <;>
      simp [Frame.owns,X,W,w,after,reflectIndex] <;> omega
  fin_cases i <;> fin_cases k
  · exact c01
  · exact C.contacts_symm c30
  · exact c05
  · exact C.contacts_symm c12
  · exact c23
  · exact C.contacts_symm c52
  · exact c41
  · exact c43
  · exact C.contacts_symm c54

private def Frame.bipartiteModel (C : Frame j) (hj : 1 ≤ j) :
    MinorModel (completeBipartiteGraph (Fin 3) (Fin 3)) (graph j) where
  bag i := C.bag (cycleIndex i)
  connected i := C.bag_connected hj _
  disjoint i k h := C.bag_disjoint (fun h' => h (cycleIndex_injective h'))
  contact := by
    rintro (i | i) (k | k) h
    · simp [completeBipartiteGraph] at h
    · exact C.contacts hj i k
    · exact C.contacts_symm (C.contacts hj k i)
    · simp [completeBipartiteGraph] at h

/-- The surviving cross contains a complete bipartite minor of order six.
Three horizontal spokes join opposite marks on a rectangular frame
using the antipodal seam. All six branch sets use only undeleted vertices. -/
theorem cleanCross_hasK33Minor (hj : 1 ≤ j) (Z : Set (Vertex j))
    (h : 6 * (4 * Z.ncard + 1) < j+1) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) ((graph j).induce (cleanCross Z)) := by
  obtain ⟨x,_,w,hx,hxw,hww,hw,hcols⟩ := three_antipodal_clean_indices Z Prod.fst h
  obtain ⟨y,z,u,hy,hyz,hzu,hu,hrows⟩ := three_antipodal_clean_indices Z Prod.snd h
  let X := reflectIndex x
  have hX : X.val = j+1-x.val := rfl
  change x.val < _ at hxw
  change _ < w.val at hww
  have hxX : x.val < X.val := by omega
  have hXi : X.val < j+1 := by omega
  let C : Frame j := ⟨x,X,y,z,u,hx,hxX,hXi,hy,hyz,hzu,hu⟩
  have left (l r : ℕ) : intervalLine (column x) l r ⊆ cleanCross Z :=
    cleanCol_contains x (hcols x (by simp)).1 l r
  have right (l r : ℕ) : intervalLine (column X) l r ⊆ cleanCross Z :=
    cleanCol_contains X (hcols x (by simp)).2 l r
  have low (l r : ℕ) : intervalLine (row y) l r ⊆ cleanCross Z :=
    cleanRow_contains y (hrows y (by simp)).1 l r
  have high (l r : ℕ) : intervalLine (row (reflectIndex y)) l r ⊆ cleanCross Z :=
    cleanRow_contains _ (hrows y (by simp)).2 l r
  have spoke (v : Fin (j+2)) (hv : v ∈ ({y,z,u} : Set (Fin (j+2)))) :
      C.spoke v ⊆ cleanCross Z :=
    union_subset (cleanRow_contains _ (hrows v hv).1 _ _) (cleanRow_contains _ (hrows v hv).2 _ _)
  have retain (i : Fin 6) : C.bag i ⊆ cleanCross Z := by
    fin_cases i
    · exact union_subset (left _ _) (spoke y (by simp))
    · exact union_subset (left _ _) (spoke z (by simp))
    · exact union_subset (union_subset (left _ _) (spoke u (by simp))) (high _ _)
    · exact right _ _
    · exact right _ _
    · exact union_subset (right _ _) (low _ _)
  exact ⟨restrictHostModel (C.bipartiteModel hj) (fun i _ hv => retain (cycleIndex i) hv)⟩

private def gridAxis (vertical : Bool) (p : Grid j) : Fin (j+2) :=
  if vertical then p.2 else p.1

private def squareAxis (vertical : Bool) (p : Square) : unitInterval :=
  if vertical then p.2 else p.1

private def middle (lo x : Fin (j+2)) : Prop :=
  lo.val < x.val ∧ x.val < (reflectIndex lo).val

private theorem middle_reflect (lo x : Fin (j+2)) :
    middle lo (reflectIndex x) ↔ middle lo x := by
  have hlo := lo.isLt
  have hx := x.isLt
  unfold middle reflectIndex
  change (lo.val < j+1-x.val ∧ j+1-x.val < j+1-lo.val) ↔
    (lo.val < x.val ∧ x.val < j+1-lo.val)
  omega

private def middleVertex (vertical : Bool) (lo : Fin (j+2)) (v : Vertex j) : Prop :=
  middle lo (gridAxis vertical (representative v))

private theorem middleVertex_vertex (vertical : Bool) (lo : Fin (j+2)) (p : Grid j) :
    middleVertex vertical lo (vertex p) ↔ middle lo (gridAxis vertical p) := by
  let q := representative (vertex p)
  change middle lo (gridAxis vertical q) ↔ _
  rcases (vertex_eq_iff q p).mp (vertex_representative (vertex p)) with h | ⟨_,h⟩
  · rw [h]
  · rw [h]
    cases vertical
    · exact (middle_reflect lo q.1).symm
    · exact (middle_reflect lo q.2).symm

private def adjacentIndices (a b : Fin (j+2)) : Prop :=
  a.val ≤ b.val+1 ∧ b.val ≤ a.val+1

private theorem step_adjacentIndices {a b : Grid j} (h : Step a b) (vertical : Bool) :
    adjacentIndices (gridAxis vertical a) (gridAxis vertical b) := by
  cases vertical <;>
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy,_⟩ | ⟨hx,hy,_⟩ <;>
    first
    | (change a.1.val ≤ b.1.val+1 ∧ b.1.val ≤ a.1.val+1; try rw [hx]; omega)
    | (change a.2.val ≤ b.2.val+1 ∧ b.2.val ≤ a.2.val+1; try rw [hy]; omega)

private def awayFromCuts (lo x : Fin (j+2)) : Prop :=
  x.val ≠ lo.val ∧ x.val ≠ (reflectIndex lo).val

private theorem clean_cut_avoided {Z S : Set (Vertex j)} (hS : Disjoint S (cleanCross Z))
    (vertical : Bool) (lo : Fin (j+2)) (hl : lo ∉ blocked Z (gridAxis vertical))
    (hr : reflectIndex lo ∉ blocked Z (gridAxis vertical))
    {p : Grid j} (hp : vertex p ∈ S) : awayFromCuts lo (gridAxis vertical p) := by
  have noCut (n : Fin (j+2)) (hn : n ∉ blocked Z (gridAxis vertical))
      (he : (gridAxis vertical p).val = n.val) : False := by
    have hclean : gridAxis vertical p ∉ blocked Z (gridAxis vertical) := Fin.ext he ▸ hn
    apply Set.disjoint_left.mp hS hp
    cases vertical
    · exact ⟨p,Or.inl hclean,rfl⟩
    · exact ⟨p,Or.inr hclean,rfl⟩
  exact ⟨noCut lo hl,noCut (reflectIndex lo) hr⟩

private theorem middle_step {lo x y : Fin (j+2)} (hx : awayFromCuts lo x)
    (hy : awayFromCuts lo y) (hxy : adjacentIndices x y) :
    middle lo x ↔ middle lo y := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨hxy,hyx⟩ := hxy
  unfold middle
  omega

private theorem middleVertex_constant {Z S : Set (Vertex j)}
    (hS : Disjoint S (cleanCross Z)) (hConnected : ((graph j).induce S).Connected)
    (vertical : Bool) (lo : Fin (j+2)) (hl : lo ∉ blocked Z (gridAxis vertical))
    (hr : reflectIndex lo ∉ blocked Z (gridAxis vertical)) (u v : S) :
    middleVertex vertical lo u.val ↔ middleVertex vertical lo v.val := by
  have same {a b : Grid j} (h : Step a b) (ha : vertex a ∈ S) (hb : vertex b ∈ S) :
      middleVertex vertical lo (vertex a) ↔ middleVertex vertical lo (vertex b) :=
    (middleVertex_vertex vertical lo a).trans
      ((middle_step (clean_cut_avoided hS vertical lo hl hr ha)
        (clean_cut_avoided hS vertical lo hl hr hb) (step_adjacentIndices h vertical)).trans
        (middleVertex_vertex vertical lo b).symm)
  have step {u v : S} (h : ((graph j).induce S).Adj u v) :
      middleVertex vertical lo u.val ↔ middleVertex vertical lo v.val := by
    obtain ⟨u,hu⟩ := u
    obtain ⟨v,hv⟩ := v
    change (graph j).Adj u v at h
    rcases h.2 with ⟨a,b,rfl,rfl,hstep⟩ | ⟨a,b,rfl,rfl,hstep⟩
    · exact same hstep hu hv
    · exact (same hstep hv hu).symm
  obtain ⟨p⟩ := hConnected.preconnected u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (step h).trans ih

private theorem clean_cut_pair (Z : Set (Vertex j)) (vertical : Bool)
    (h : 6 * (4 * Z.ncard + 1) < j+1) :
    ∃ lo : Fin (j+2), 0 < lo.val ∧ 2 * lo.val < j+1 ∧
      lo ∉ blocked Z (gridAxis vertical) ∧ reflectIndex lo ∉ blocked Z (gridAxis vertical) := by
  obtain ⟨lo,ha,hb,hc,hd⟩ := exists_cleanPair_in_band Z (gridAxis vertical) (l := 1)
    (n := 4*Z.ncard+1) (by omega) (by omega)
  exact ⟨lo,by omega,by omega,hc,hd⟩

private theorem affine_bounds (a b : ℕ) (t : unitInterval) :
    min (a : ℝ) b ≤ KleinSquareMesh.affine a b t ∧
      KleinSquareMesh.affine a b t ≤ max (a : ℝ) b := by
  have h₀ := t.property.1
  have h₁ := sub_nonneg.mpr t.property.2
  have hmin := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (a : ℝ) b) h₁)
    (mul_le_mul_of_nonneg_left (min_le_right (a : ℝ) b) h₀)
  have hmax := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (a : ℝ) b) h₁)
    (mul_le_mul_of_nonneg_left (le_max_right (a : ℝ) b) h₀)
  rw [← add_mul,sub_add_cancel,one_mul] at hmin
  rw [← add_mul,sub_add_cancel,one_mul] at hmax
  exact ⟨hmin,hmax⟩

private theorem rawArc_coordinate (vertical : Bool) (a b : Grid j) (t : unitInterval) :
    (squareAxis vertical (rawArc a b t)).val =
      KleinSquareMesh.affine (gridAxis vertical a).val (gridAxis vertical b).val t / ↑(j+1 : ℕ) := by
  cases vertical <;> rfl

private theorem rawArc_inside {lo : Fin (j+2)} (a b : Grid j) (t : unitInterval)
    (vertical : Bool) (ha : middle lo (gridAxis vertical a))
    (hb : middle lo (gridAxis vertical b)) :
    (squareAxis vertical (rawArc a b t)).val ∈ Ioo (0 : ℝ) 1 := by
  let x := gridAxis vertical a
  let y := gridAxis vertical b
  have hl : (reflectIndex lo).val ≤ j+1 := Nat.sub_le ..
  change lo.val < x.val ∧ x.val < (reflectIndex lo).val at ha
  change lo.val < y.val ∧ y.val < (reflectIndex lo).val at hb
  have h₀ : 0 < min (x.val : ℝ) y.val :=
    lt_min (by exact_mod_cast (show 0 < x.val by omega))
      (by exact_mod_cast (show 0 < y.val by omega))
  have h₁ : max (x.val : ℝ) y.val < ↑(j+1 : ℕ) :=
    max_lt (by exact_mod_cast (ha.2.trans_le hl)) (by exact_mod_cast (hb.2.trans_le hl))
  obtain ⟨haff,hAff⟩ := affine_bounds x.val y.val t
  rw [rawArc_coordinate]
  exact ⟨div_pos (h₀.trans_le haff) (by positivity),
    (div_lt_one (by positivity)).mpr (hAff.trans_lt h₁)⟩

private theorem rawArc_off_midline {lo : Fin (j+2)} (hlo : 2 * lo.val < j+1)
    (a b : Grid j) (t : unitInterval) (vertical : Bool)
    (ha : awayFromCuts lo (gridAxis vertical a)) (hb : awayFromCuts lo (gridAxis vertical b))
    (hxy : adjacentIndices (gridAxis vertical a) (gridAxis vertical b))
    (hm : ¬ middle lo (gridAxis vertical a)) :
    (squareAxis vertical (rawArc a b t)).val ≠ 1/2 := by
  let x := gridAxis vertical a
  let y := gridAxis vertical b
  have hl : (reflectIndex lo).val = j+1-lo.val := rfl
  have hs : x.val < lo.val ∧ y.val < lo.val ∨
      (reflectIndex lo).val < x.val ∧ (reflectIndex lo).val < y.val := by
    obtain ⟨ha,ha'⟩ : awayFromCuts lo x := ha
    obtain ⟨hb,hb'⟩ : awayFromCuts lo y := hb
    obtain ⟨hxy,hyx⟩ : adjacentIndices x y := hxy
    change ¬ (lo.val < x.val ∧ x.val < (reflectIndex lo).val) at hm
    omega
  rw [rawArc_coordinate]
  intro he
  change KleinSquareMesh.affine x.val y.val t / ↑(j+1 : ℕ) = _ at he
  have he' := (div_eq_iff (by positivity : (↑(j+1 : ℕ) : ℝ) ≠ 0)).mp he
  obtain ⟨hmin,hmax⟩ := affine_bounds x.val y.val t
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hle : max (x.val : ℝ) y.val < (lo.val : ℝ) :=
      max_lt (by exact_mod_cast hx) (by exact_mod_cast hy)
    have hLo : 2 * (lo.val : ℝ) < ↑(j+1 : ℕ) := by exact_mod_cast hlo
    linarith
  · have hge : (↑(reflectIndex lo).val : ℝ) < min (x.val : ℝ) y.val :=
      lt_min (by exact_mod_cast hx) (by exact_mod_cast hy)
    have hHi : ↑(j+1 : ℕ) < 2 * (↑(reflectIndex lo).val : ℝ) := by
      exact_mod_cast (show j+1 < 2 * (reflectIndex lo).val by omega)
    linarith

private theorem interior_of_axis_inside {p : Square}
    (hX : p.1.val ∈ Ioo (0 : ℝ) 1) (hY : p.2.val ∈ Ioo (0 : ℝ) 1) :
    ¬ SquareBoundary p := by
  rintro ((hx | hx) | (hy | hy))
  · exact hX.1.ne' (congrArg Subtype.val hx)
  · exact hX.2.ne (congrArg Subtype.val hx)
  · exact hY.1.ne' (congrArg Subtype.val hy)
  · exact hY.2.ne (congrArg Subtype.val hy)

private theorem component_layout_in_chart (hj : 1 ≤ j) {Z S : Set (Vertex j)}
    (hSize : 6 * (4 * Z.ncard + 1) < j+1)
    (hS : Disjoint S (cleanCross Z)) (hConnected : ((graph j).induce S).Connected) :
    ∃ k : Fin 3, ((layout hj).induce S).support ⊆ ProjectiveCharts.domain k := by
  obtain ⟨x,_,hxb,hx,hX⟩ := clean_cut_pair Z false hSize
  obtain ⟨y,_,hyb,hy,hY⟩ := clean_cut_pair Z true hSize
  obtain ⟨u⟩ := hConnected.nonempty
  let tagged (vertical : Bool) (lo : Fin (j+2)) := middleVertex vertical lo u.val
  have tag_eq (vertical : Bool) (lo : Fin (j+2)) (hl : lo ∉ blocked Z (gridAxis vertical))
      (hr : reflectIndex lo ∉ blocked Z (gridAxis vertical)) (p : Grid j) (hp : vertex p ∈ S) :
      middle lo (gridAxis vertical p) ↔ tagged vertical lo :=
    (middleVertex_vertex vertical lo p).symm.trans
      (middleVertex_constant hS hConnected vertical lo hl hr ⟨vertex p,hp⟩ u)
  let ArcIn (k : Fin 3) := ∀ (a b : Grid j), vertex a ∈ S → vertex b ∈ S →
    (∀ vertical, adjacentIndices (gridAxis vertical a) (gridAxis vertical b)) →
    ∀ t, arc a b t ∈ ProjectiveCharts.domain k
  have by_axis (vertical : Bool) (lo : Fin (j+2)) (hlo : 2 * lo.val < j+1)
      (hl : lo ∉ blocked Z (gridAxis vertical)) (hr : reflectIndex lo ∉ blocked Z (gridAxis vertical))
      (hOut : ¬ tagged vertical lo) : ArcIn (if vertical then 1 else 0) := by
    intro a b ha hb hclose t
    have hmid := rawArc_off_midline hlo a b t vertical
      (clean_cut_avoided hS vertical lo hl hr ha) (clean_cut_avoided hS vertical lo hl hr hb)
      (hclose vertical) (fun h => hOut ((tag_eq vertical lo hl hr a ha).mp h))
    cases vertical
    · exact ProjectiveCharts.x_domain _ hmid
    · exact ProjectiveCharts.y_domain _ hmid
  have by_both (hMx : tagged false x) (hMy : tagged true y) : ArcIn 2 := by
    intro a b ha hb _ t
    have mx (p) (hp : vertex p ∈ S) := (tag_eq false x hx hX p hp).mpr hMx
    have my (p) (hp : vertex p ∈ S) := (tag_eq true y hy hY p hp).mpr hMy
    exact ProjectiveCharts.interior_domain _
      (interior_of_axis_inside (rawArc_inside a b t false (mx a ha) (mx b hb))
        (rawArc_inside a b t true (my a ha) (my b hb)))
  have hex : ∃ k, ArcIn k := by
    by_cases hMx : tagged false x
    · by_cases hMy : tagged true y
      · exact ⟨2,by_both hMx hMy⟩
      · exact ⟨1,by_axis true y hyb hy hY hMy⟩
    · exact ⟨0,by_axis false x hxb hx hX hMx⟩
  obtain ⟨k,hk⟩ := hex
  refine ⟨k,(layout hj).induce_support_subset S ?_ ?_⟩
  · intro v hv
    let a := representative v
    have he : vertex a = v := vertex_representative v
    have ha : vertex a ∈ S := he.symm ▸ hv
    have hp := hk a a ha ha (fun _ => ⟨Nat.le_succ _,Nat.le_succ _⟩) 0
    simpa only [arc_at_first,show point a = (layout hj).point v from congrArg Subtype.val he] using hp
  · intro e
    let b := edgeLift (inducedEdge S e)
    have ha : vertex b.val.1 ∈ S := (((layout hj).induce S).first e).property
    have hb : vertex b.val.2 ∈ S := (((layout hj).induce S).last e).property
    rintro _ ⟨t,rfl⟩
    exact hk _ _ ha hb (step_adjacentIndices b.property.1) t

/-- A connected induced subgraph disjoint from all surviving complete rows
and columns lies in a single affine chart of the projective plane. -/
theorem planar_of_disjoint_cleanCross (hj : 1 ≤ j) {Z S : Set (Vertex j)}
    (hSize : 6 * (4 * Z.ncard + 1) < j+1)
    (hS : Disjoint S (cleanCross Z)) (hConnected : ((graph j).induce S).Connected) :
    IsPlanar ((graph j).induce S) := by
  obtain ⟨k,hk⟩ := component_layout_in_chart hj hSize hS hConnected
  exact ⟨((layout hj).induce S).toPlaneEmbedding (ProjectiveCharts.chart k)
    ((ProjectiveCharts.chart_continuousOn k).mono hk) ((ProjectiveCharts.chart_injOn k).mono hk)⟩

/-- Once the surviving cross is non-planar, every other component is
planar. The non-planar component is therefore uniquely determined. -/
theorem uniqueNonplanarAfter_of_cleanCross (hj : 1 ≤ j) {b : ℕ}
    (hSize : 6 * (4 * b + 1) < j+1)
    (hn : ∀ Z : Set (Vertex j), Z.ncard ≤ b → ¬ IsPlanar ((graph j).induce (cleanCross Z))) :
    UniqueNonplanarAfter (graph j) b := by
  intro Z hZ
  have hSmall : 6 * (4 * Z.ncard + 1) < j+1 := by omega
  obtain ⟨C,hC⟩ := subset_componentRegion (cleanCross_connected hj (by omega : 2*Z.ncard < j+2))
    (cleanCross_avoids Z)
  refine ⟨C,fun hp => hn Z hZ (hp.ofEmbedding ((graph j).induceHomOfLE hC)),?_⟩
  intro D hD
  by_contra hne
  have hDis : Disjoint (componentRegion Z D) (cleanCross Z) := by
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨x,hx,rfl⟩ hv
    obtain ⟨y,hy,he⟩ := hC hv
    have hyx : y = x := Subtype.ext he
    subst y
    rw [ConnectedComponent.mem_supp_iff] at hx hy
    exact hne (hx.symm.trans hy)
  exact hD (planar_of_disjoint_cleanCross hj hSmall hDis (componentRegion_connected D))

end

end Paper2.Surfaces.ProjectiveSquareMesh
