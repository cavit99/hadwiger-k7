module

public import Paper2.HighTangle.CleanDiscWall
import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

private theorem receiver_axis_path {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    ∃ P : (pathGraph n).Walk a b, P.IsPath ∧ walkVertices P = Icc a b := by
  suffices ∀ d : ℕ, ∀ a b : Fin n, a ≤ b → b.val - a.val = d →
      ∃ P : (pathGraph n).Walk a b, P.IsPath ∧ walkVertices P = Icc a b from
    this _ a b hab rfl
  intro d
  induction d with
  | zero =>
    intro a b hab hd
    have eq : a = b := Fin.ext (by have : a.val ≤ b.val := hab; omega)
    subst b
    exact ⟨.nil, Walk.IsPath.nil, by ext; simp [walkVertices]⟩
  | succ d ih =>
    intro a b hab hd
    have h := b.isLt
    let c : Fin n := ⟨a.val + 1, by omega⟩
    obtain ⟨P, hP, hv⟩ := ih c b (show c.val ≤ b.val by dsimp [c]; omega)
      (by dsimp [c]; omega)
    let edge : (pathGraph n).Adj a c := pathGraph_adj.2 (Or.inl rfl)
    have an : a ∉ P.support := by
      intro ha
      have hc : c.val ≤ a.val := (hv ▸ (show a ∈ walkVertices P from ha)).1
      dsimp [c] at hc
      omega
    refine ⟨.cons edge P, cons_isPath hP an, ?_⟩
    ext v
    change v ∈ a :: P.support ↔ v ∈ Icc a b
    rw [List.mem_cons]
    change v = a ∨ v ∈ walkVertices P ↔ _
    rw [hv]
    constructor
    · rintro (rfl | ⟨hl, hr⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨(show a ≤ c from Nat.le_succ _).trans hl, hr⟩
    · rintro ⟨hl, hr⟩
      by_cases eq : v = a
      · exact Or.inl eq
      · have h : v.val ≠ a.val := fun he => eq (Fin.ext he)
        exact Or.inr ⟨show c.val ≤ v.val by dsimp [c]; omega, hr⟩

/-- Horizontal and vertical grid paths run through exactly their coordinate
interval. The prescribed ends can be adjacent. -/
theorem receiver_grid_row {m n : ℕ} (a b : Fin m) (h : a ≤ b) (y : Fin n) :
    ∃ P : (pathGraph m □ pathGraph n).Walk (a, y) (b, y),
      P.IsPath ∧ walkVertices P = {v | v.2 = y ∧ a ≤ v.1 ∧ v.1 ≤ b} := by
  obtain ⟨W, path, within⟩ := receiver_axis_path a b h
  let f : pathGraph m →g (pathGraph m □ pathGraph n) :=
    ⟨fun x => (x, y), fun e => boxProd_adj_left.2 e⟩
  refine ⟨W.map f, path.map (fun _ _ eq => congrArg Prod.fst eq), ?_⟩
  ext z
  change z ∈ (W.map f).support ↔ _
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨rfl, (within ▸ (show v ∈ walkVertices W from hv)).1,
      (within ▸ (show v ∈ walkVertices W from hv)).2⟩
  · rintro ⟨hz, lo, hi⟩
    have hv : z.1 ∈ walkVertices W := within.symm ▸ (show z.1 ∈ Icc a b from ⟨lo, hi⟩)
    exact ⟨z.1, hv, Prod.ext rfl hz.symm⟩

theorem receiver_grid_column {m n : ℕ} (a b : Fin n) (h : a ≤ b) (x : Fin m) :
    ∃ P : (pathGraph m □ pathGraph n).Walk (x, a) (x, b),
      P.IsPath ∧ walkVertices P = {v | v.1 = x ∧ a ≤ v.2 ∧ v.2 ≤ b} := by
  obtain ⟨W, path, within⟩ := receiver_axis_path a b h
  let f : pathGraph n →g (pathGraph m □ pathGraph n) :=
    ⟨fun y => (x, y), fun e => boxProd_adj_right.2 e⟩
  refine ⟨W.map f, path.map (fun _ _ eq => congrArg Prod.snd eq), ?_⟩
  ext z
  change z ∈ (W.map f).support ↔ _
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨rfl, (within ▸ (show v ∈ walkVertices W from hv)).1,
      (within ▸ (show v ∈ walkVertices W from hv)).2⟩
  · rintro ⟨hz, lo, hi⟩
    have hv : z.2 ∈ walkVertices W := within.symm ▸ (show z.2 ∈ Icc a b from ⟨lo, hi⟩)
    exact ⟨z.2, hv, Prod.ext hz.symm rfl⟩

/-- The four sides of a nondegenerate grid rectangle form one simple
cycle, with all the vertices of its four coordinate intervals. -/
theorem receiver_grid_rectangle {m n : ℕ} (l r : Fin m) (b t : Fin n) (hl : l < r) (hb : b < t) :
    ∃ C : (pathGraph m □ pathGraph n).Walk (l, b) (l, b), C.IsCycle ∧
      walkVertices C = {v | ((v.2 = b ∨ v.2 = t) ∧ l ≤ v.1 ∧ v.1 ≤ r) ∨
        ((v.1 = l ∨ v.1 = r) ∧ b ≤ v.2 ∧ v.2 ≤ t)} := by
  obtain ⟨X, hx, hvx⟩ := receiver_grid_row l r hl.le b
  obtain ⟨Y, hy, hvy⟩ := receiver_grid_column b t hb.le r
  obtain ⟨U, hu, hvu⟩ := receiver_grid_column b t hb.le l
  obtain ⟨W, hw, hvw⟩ := receiver_grid_row l r hl.le t
  let P := X.append Y
  let Q := U.append W
  have hx' : ∀ z ∈ X.support, z.2 = b := fun z hz => (hvx ▸ (show z ∈ walkVertices X from hz)).1
  have hy' : ∀ z ∈ Y.support, z.1 = r := fun z hz => (hvy ▸ (show z ∈ walkVertices Y from hz)).1
  have hu' : ∀ z ∈ U.support, z.1 = l := fun z hz => (hvu ▸ (show z ∈ walkVertices U from hz)).1
  have hw' : ∀ z ∈ W.support, z.2 = t := fun z hz => (hvw ▸ (show z ∈ walkVertices W from hz)).1
  have hP : P.IsPath := append_isPath hx hy fun z ha hc => Prod.ext (hy' z hc) (hx' z ha)
  have hQ : Q.IsPath := append_isPath hu hw fun z ha hc => Prod.ext (hu' z ha) (hw' z hc)
  have inter : Disjoint (walkInterior P) (walkInterior Q.reverse) := by
    refine disjoint_left.2 ?_
    rintro z ⟨h₁, hne⟩ ⟨h₂, _⟩
    change z ∈ Q.reverse.support at h₂
    have hq : z ∈ Q.support := by simpa only [Walk.support_reverse, List.mem_reverse] using h₂
    rcases (Walk.mem_support_append_iff _ _).1 h₁ with ha | ha <;>
      rcases (Walk.mem_support_append_iff _ _).1 hq with hc | hc
    · exact hne (Or.inl (Prod.ext (hu' z hc) (hx' z ha)))
    · exact hb.ne ((hx' z ha).symm.trans (hw' z hc))
    · exact hl.ne ((hu' z hc).symm.trans (hy' z ha))
    · exact hne (Or.inr (Prod.ext (hy' z ha) (hw' z hc)))
  refine ⟨P.append Q.reverse, join_isCycle hP hQ.reverse inter (Or.inl ?_), ?_⟩
  · apply proper_length_of_three (x := (r, b))
    · exact (Walk.mem_support_append_iff _ _).2 (Or.inl X.end_mem_support)
    · exact fun he => hl.ne (congrArg Prod.fst he.symm)
    · exact fun he => hb.ne (congrArg Prod.snd he)
  · ext z
    change z ∈ (P.append Q.reverse).support ↔ _
    simp only [P, Q, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    change (z ∈ walkVertices X ∨ z ∈ walkVertices Y) ∨
      (z ∈ walkVertices U ∨ z ∈ walkVertices W) ↔ _
    rw [hvx, hvy, hvu, hvw]
    simp only [mem_ofPred_eq]
    tauto

/-- A finite lattice containing the cylinder. There is an unused margin
at both vertical sides and below its bottom ring. -/
abbrev ReceiverCylinderVertex (rings toes : ℕ) :=
  Fin (2 * rings + 2 * toes + 4) × Fin (2 * rings + 4)

def receiverCylinderGrid (rings toes : ℕ) : SimpleGraph (ReceiverCylinderVertex rings toes) :=
  pathGraph (2 * rings + 2 * toes + 4) □ pathGraph (2 * rings + 4)

def receiverCylinderColumn (r : ℕ) {q : ℕ} (i : Fin q) : Fin (2 * r + 2 * q + 4) :=
  ⟨r + 2 * i.val + 1, by have := i.isLt; omega⟩

def receiverCylinderToe (r : ℕ) {q : ℕ} (i : Fin q) : ReceiverCylinderVertex r q :=
  (receiverCylinderColumn r i, ⟨2 * r + 3, by omega⟩)

def receiverCylinderFinish (r : ℕ) {q : ℕ} (i : Fin q) : ReceiverCylinderVertex r q :=
  (receiverCylinderColumn r i, ⟨r + 2, by omega⟩)

def receiverCylinderLeft {r : ℕ} (q : ℕ) (j : Fin r) : Fin (2 * r + 2 * q + 4) :=
  ⟨r - j.val, by omega⟩

def receiverCylinderRight {r : ℕ} (q : ℕ) (j : Fin r) : Fin (2 * r + 2 * q + 4) :=
  ⟨r + 2 * q + j.val + 2, by have := j.isLt; omega⟩

def receiverCylinderBottom {r : ℕ} (j : Fin r) : Fin (2 * r + 4) :=
  ⟨r - j.val, by omega⟩

def receiverCylinderTop {r : ℕ} (j : Fin r) : Fin (2 * r + 4) :=
  ⟨r + j.val + 2, by have := j.isLt; omega⟩

def receiverCylinderRingVertices {r : ℕ} (q : ℕ) (j : Fin r) : Set (ReceiverCylinderVertex r q) :=
  {v | ((v.2 = receiverCylinderBottom j ∨ v.2 = receiverCylinderTop j) ∧
      receiverCylinderLeft q j ≤ v.1 ∧ v.1 ≤ receiverCylinderRight q j) ∨
    ((v.1 = receiverCylinderLeft q j ∨ v.1 = receiverCylinderRight q j) ∧
      receiverCylinderBottom j ≤ v.2 ∧ v.2 ≤ receiverCylinderTop j)}

/-- The successive rectangle boundaries are pairwise disjoint. Parallel
inward rails meet each ring at exactly its upper point in their assigned
column. The original toes lie two rows beyond the outermost ring. -/
theorem receiver_cylinder_grid_paths (r q : ℕ) :
    ∃ (C : ∀ j : Fin r, (receiverCylinderGrid r q).Walk
          (receiverCylinderLeft q j, receiverCylinderBottom j)
          (receiverCylinderLeft q j, receiverCylinderBottom j))
      (P : ∀ i : Fin q, (receiverCylinderGrid r q).Walk (receiverCylinderToe r i) (receiverCylinderFinish r i)),
      (∀ j, (C j).IsCycle ∧ walkVertices (C j) = receiverCylinderRingVertices q j) ∧
      (∀ i, (P i).IsPath ∧ walkVertices (P i) = {v | v.1 = receiverCylinderColumn r i ∧
        r + 2 ≤ v.2.val ∧ v.2.val ≤ 2 * r + 3}) ∧
      Pairwise (fun j k => Disjoint (walkVertices (C j)) (walkVertices (C k))) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      ∀ (i : Fin q) (j : Fin r), walkVertices (P i) ∩ walkVertices (C j) =
        {(receiverCylinderColumn r i, receiverCylinderTop j)} := by
  have width (j : Fin r) : receiverCylinderLeft q j < receiverCylinderRight q j := by
    change r - j.val < r + 2 * q + j.val + 2
    omega
  have height (j : Fin r) : receiverCylinderBottom j < receiverCylinderTop j := by
    change r - j.val < r + j.val + 2
    omega
  have rings (j : Fin r) : ∃ C : (receiverCylinderGrid r q).Walk
      (receiverCylinderLeft q j, receiverCylinderBottom j) (receiverCylinderLeft q j, receiverCylinderBottom j),
      C.IsCycle ∧ walkVertices C = receiverCylinderRingVertices q j :=
    receiver_grid_rectangle (receiverCylinderLeft q j) (receiverCylinderRight q j)
      (receiverCylinderBottom j) (receiverCylinderTop j) (width j) (height j)
  choose C hC using rings
  have rails (i : Fin q) : ∃ P : (receiverCylinderGrid r q).Walk (receiverCylinderToe r i)
      (receiverCylinderFinish r i), P.IsPath ∧ walkVertices P = {v | v.1 = receiverCylinderColumn r i ∧
        r + 2 ≤ v.2.val ∧ v.2.val ≤ 2 * r + 3} := by
    obtain ⟨P, hP, h⟩ := receiver_grid_column (⟨r + 2, by omega⟩ : Fin (2 * r + 4))
      ⟨2 * r + 3, by omega⟩ (show r + 2 ≤ 2 * r + 3 by omega) (receiverCylinderColumn r i)
    refine ⟨P.reverse, hP.reverse, ?_⟩
    ext z
    change z ∈ P.reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse]
    exact Set.ext_iff.1 h z
  choose P hP using rails
  have interior (j k : Fin r) (hjk : j < k) {v : ReceiverCylinderVertex r q}
      (hv : v ∈ receiverCylinderRingVertices q j) : v ∉ receiverCylinderRingVertices q k := by
    have h₁ : receiverCylinderLeft q k < receiverCylinderLeft q j ∧
        receiverCylinderRight q j < receiverCylinderRight q k ∧
        receiverCylinderBottom k < receiverCylinderBottom j ∧
        receiverCylinderTop j < receiverCylinderTop k := by
      have h : j.val < k.val := hjk
      have hk := k.isLt
      change r - k.val < r - j.val ∧ r + 2 * q + j.val + 2 < r + 2 * q + k.val + 2 ∧
        r - k.val < r - j.val ∧ r + j.val + 2 < r + k.val + 2
      omega
    have hBox : receiverCylinderLeft q j ≤ v.1 ∧ v.1 ≤ receiverCylinderRight q j ∧
        receiverCylinderBottom j ≤ v.2 ∧ v.2 ≤ receiverCylinderTop j := by
      rcases hv with ⟨h | h, hleft, hright⟩ | ⟨h | h, hbottom, htop⟩
      · exact ⟨hleft, hright, h.symm ▸ le_rfl, h.symm ▸ (height j).le⟩
      · exact ⟨hleft, hright, h.symm ▸ (height j).le, h.symm ▸ le_rfl⟩
      · exact ⟨h.symm ▸ le_rfl, h.symm ▸ (width j).le, hbottom, htop⟩
      · exact ⟨h.symm ▸ (width j).le, h.symm ▸ le_rfl, hbottom, htop⟩
    rintro (⟨he | he, _, _⟩ | ⟨he | he, _, _⟩)
    · exact (h₁.2.2.1.trans_le hBox.2.2.1).ne' he
    · exact (hBox.2.2.2.trans_lt h₁.2.2.2).ne he
    · exact (h₁.1.trans_le hBox.1).ne' he
    · exact (hBox.2.1.trans_lt h₁.2.1).ne he
  refine ⟨C, P, hC, hP, ?_, ?_, ?_⟩
  · intro i j hne
    rw [(hC i).2, (hC j).2]
    rcases lt_or_gt_of_ne hne with h | h
    · exact Set.disjoint_left.2 (fun _ hi hj => interior i j h hi hj)
    · exact (Set.disjoint_left.2 (fun _ hj hi => interior j i h hj hi)).symm
  · intro i j hne
    rw [(hP i).2, (hP j).2]
    refine Set.disjoint_left.2 (fun v hi hj => hne (Fin.ext ?_))
    have h := congrArg Fin.val (hi.1.symm.trans hj.1)
    change r + 2 * i.val + 1 = r + 2 * j.val + 1 at h
    omega
  · intro i j
    rw [(hP i).2, (hC j).2]
    have left : receiverCylinderLeft q j < receiverCylinderColumn r i := by
      change r - j.val < r + 2 * i.val + 1
      omega
    have right : receiverCylinderColumn r i < receiverCylinderRight q j := by
      have := i.isLt
      change r + 2 * i.val + 1 < r + 2 * q + j.val + 2
      omega
    apply subset_antisymm
    · rintro v ⟨⟨col, lo, _⟩, ⟨h | h, _, _⟩ | ⟨h | h, _, _⟩⟩
      · have : v.2.val = r - j.val := congrArg Fin.val h
        omega
      · exact mem_singleton_iff.2 (Prod.ext col h)
      · exact (left.ne' (col.symm.trans h)).elim
      · exact (right.ne (col.symm.trans h)).elim
    · rintro v rfl
      have lower : r + 2 ≤ (receiverCylinderTop j).val := by
        change r + 2 ≤ r + j.val + 2
        omega
      have upper : (receiverCylinderTop j).val ≤ 2 * r + 3 := by
        change r + j.val + 2 ≤ 2 * r + 3
        have := j.isLt
        omega
      exact ⟨⟨rfl, lower, upper⟩, Or.inl ⟨Or.inr rfl, left.le, right.le⟩⟩

end Paper2.HighTangle
