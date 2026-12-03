module

public import Paper2.CylinderExteriorReturn

/-! Compress the middle of a ring grid and move ordered cap contacts to fixed rails. -/

public section

namespace Paper2.ExtLinkages

open SimpleGraph Set SectionRailBoundary

private abbrev row {n t : ℕ} (v : CylinderCoordinate n t) := (ofLex v).1.val
private abbrev col {n t : ℕ} (v : CylinderCoordinate n t) := (ofLex v).2.val

private abbrev point {n t : ℕ} (a b : ℕ) (ha : a < n) (hb : b < t) :
    CylinderCoordinate n t := toLex (⟨a, ha⟩, ⟨b, hb⟩)

private theorem point_at {n t : ℕ} (v : CylinderCoordinate n t) :
    point (row v) (col v) (ofLex v).1.isLt (ofLex v).2.isLt = v := by
  apply ofLex.injective
  rfl

private def rectangle {n t : ℕ} (a b c d : ℕ) : Set (CylinderCoordinate n t) :=
  {v | a ≤ row v ∧ row v ≤ b ∧ c ≤ col v ∧ col v ≤ d}

private theorem adjacent_horizontal {n t a c d : ℕ} (ha : a < n) (hc : c < t) (hd : d < t)
    (next : c + 1 = d ∨ (c + 1 = t ∧ d = 0)) (hne : c ≠ d) :
    (ringGrid n t).Adj (point a c ha hc) (point a d ha hd) :=
  Or.inl ⟨rfl, fun he => hne (congrArg Fin.val he), Or.inl next⟩

private theorem adjacent_vertical {n t a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < t)
    (next : a + 1 = b) :
    (ringGrid n t).Adj (point a c ha hc) (point b c hb hc) :=
  Or.inr ⟨rfl, Or.inl next⟩

private theorem rectangle_connected {n t : ℕ} {H : SimpleGraph (CylinderCoordinate n t)}
    (hH : ringGrid n t ≤ H) {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (hb : b < n) (hd : d < t) : (H.induce (rectangle a b c d)).Connected := by
  let S : Set (CylinderCoordinate n t) := rectangle a b c d
  let p (i j : ℕ) (hi : a ≤ i) (hbi : i ≤ b) (hj : c ≤ j) (hdj : j ≤ d) : S :=
    ⟨point i j (by omega) (by omega), hi, hbi, hj, hdj⟩
  let start := p a c le_rfl hab le_rfl hcd
  have alongRows (i : ℕ) (hi : a ≤ i) (hbi : i ≤ b) :
      (H.induce S).Reachable start (p i c hi hbi le_rfl hcd) := by
    induction i, hi using Nat.le_induction with
    | base => exact Reachable.rfl
    | succ i hi ih =>
      exact (ih (by omega)).trans (Adj.reachable (G := H.induce S)
        (hH (adjacent_vertical (by omega) (by omega) (by omega) rfl)))
  have alongCols (i j : ℕ) (hi : a ≤ i) (hbi : i ≤ b) (hj : c ≤ j) (hdj : j ≤ d) :
      (H.induce S).Reachable start (p i j hi hbi hj hdj) := by
    induction j, hj using Nat.le_induction with
    | base => exact alongRows i hi hbi
    | succ j hj ih =>
      exact (ih (by omega)).trans (Adj.reachable (G := H.induce S)
        (hH (adjacent_horizontal (by omega) (by omega) (by omega) (Or.inl rfl) (by omega))))
  refine (connected_iff_exists_forall_reachable (G := H.induce S)).mpr ⟨start, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨ha, hb', hc, hd'⟩ := hv
  have he : p (row v) (col v) ha hb' hc hd' = (⟨v, ⟨ha, hb', hc, hd'⟩⟩ : S) := by
    apply Subtype.ext
    exact point_at v
  rw [← he]
  exact alongCols (row v) (col v) ha hb' hc hd'

private abbrev capDepth (r : ℕ) (s : Fin 2) (a : ℕ) := if s = 0 then a else r - a

/-- The arm moves from rail `e` to rail `i` at depth `i` from its end ring. -/
private def arm {r t : ℕ} (s : Fin 2) (m i e : ℕ) : Set (CylinderCoordinate (r + 1) t) :=
  {v | let d := capDepth r s (row v)
       (d ≤ i ∧ col v = e) ∨
       (d = i ∧ i ≤ col v ∧ col v ≤ e) ∨
       (i ≤ d ∧ d ≤ m ∧ col v = i)}

private theorem arm_connected {r t : ℕ} {H : SimpleGraph (CylinderCoordinate (r + 1) t)}
    (hH : ringGrid (r + 1) t ≤ H) (s : Fin 2) {m i e : ℕ}
    (him : i ≤ m) (hmr : m ≤ r) (hie : i ≤ e) (het : e < t) :
    (H.induce (arm s m i e)).Connected := by
  let a := capDepth r s 0
  let b := capDepth r s i
  let c := capDepth r s m
  have h0 (v : CylinderCoordinate (r + 1) t) :
      v ∈ arm s m i e ↔ v ∈
        (rectangle (min a b) (max a b) e e ∪ rectangle b b i e) ∪
          rectangle (min b c) (max b c) i i := by
    have hv : row v < r + 1 := (ofLex v).1.isLt
    by_cases hs : s = 0 <;>
      simp only [arm, rectangle, a, b, c, capDepth, hs, ite_true, ite_false, Nat.sub_zero,
        mem_union, mem_ofPred_eq] <;>
      omega
  have ha : a < r + 1 := by dsimp [a, capDepth]; split <;> omega
  have hb : b < r + 1 := by dsimp [b, capDepth]; split <;> omega
  have hc : c < r + 1 := by dsimp [c, capDepth]; split <;> omega
  have h₁ := rectangle_connected hH (a := min a b) (b := max a b) (c := e) (d := e)
    (by omega) le_rfl (by omega) het
  have h₂ := rectangle_connected hH (a := b) (b := b) (c := i) (d := e) le_rfl hie hb het
  have h₃ := rectangle_connected hH (a := min b c) (b := max b c) (c := i) (d := i)
    (by omega) le_rfl (by omega) (by omega)
  have h₁₂ := CylinderContact.connected_overlap h₁ h₂
    ⟨point b e hb het, ⟨min_le_right _ _, le_max_right _ _, le_rfl, le_rfl⟩,
      ⟨le_rfl, le_rfl, hie, le_rfl⟩⟩
  rw [show arm s m i e = _ from Set.ext h0]
  exact CylinderContact.connected_overlap h₁₂ h₃
    ⟨point b i hb (by omega), Or.inr ⟨le_rfl, le_rfl, le_rfl, hie⟩,
      ⟨min_le_left _ _, le_max_left _ _, le_rfl, le_rfl⟩⟩

private theorem rail_ge_index {m t : ℕ} {e : Fin m → Fin t}
    (he : StrictMono e) (i : Fin m) : i.val ≤ (e i).val := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := he (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    have h' := ih (by omega)
    change k ≤ (e ⟨k, _⟩).val at h'
    change (e ⟨k, _⟩).val < (e ⟨k + 1, hk⟩).val at h
    change k + 1 ≤ (e ⟨k + 1, hk⟩).val
    omega

private theorem arm_disjoint {r t m d : ℕ} {e : Fin m → Fin t}
    (he : StrictMono e) (s : Fin 2) {i j : Fin m} (hij : i < j) :
    Disjoint (arm (r := r) (t := t) s d i.val (e i).val) (arm s d j.val (e j).val) := by
  rw [Set.disjoint_left]
  intro v hi hj
  have h := he hij
  change (e i).val < (e j).val at h
  change i.val < j.val at hij
  have hi' := rail_ge_index he i
  have hj' := rail_ge_index he j
  simp only [arm, mem_ofPred_eq] at hi hj
  omega


private def lastRow (r m : ℕ) (i : ℕ) := if i = 5 then r - m else m + i
private def lastCol (t m : ℕ) (j : ℕ) := if j = m then t - 1 else j

private def core {r t m : ℕ} (z : CylinderCoordinate 6 (m + 1)) :
    Set (CylinderCoordinate (r + 1) t) :=
  rectangle (m + row z) (lastRow r m (row z)) (col z) (lastCol t m (col z))

private theorem core_bounds {r t m : ℕ} (hr : 2 * m + 5 ≤ r) (ht : m < t)
    (z : CylinderCoordinate 6 (m + 1)) :
    m + row z ≤ lastRow r m (row z) ∧ lastRow r m (row z) ≤ r - m ∧
      col z ≤ lastCol t m (col z) ∧ lastCol t m (col z) < t := by
  have hi : row z < 6 := (ofLex z).1.isLt
  have hj : col z < m + 1 := (ofLex z).2.isLt
  unfold lastRow lastCol
  split <;> split <;> omega

private theorem core_disjoint {r t m : ℕ} {z w : CylinderCoordinate 6 (m + 1)}
    (hne : z ≠ w) : Disjoint (core (r := r) (t := t) z) (core w) := by
  rw [Set.disjoint_left]
  intro v hz hw
  have hz₁ : row z < 6 := (ofLex z).1.isLt
  have hw₁ : row w < 6 := (ofLex w).1.isLt
  have hz₂ : col z < m + 1 := (ofLex z).2.isLt
  have hw₂ : col w < m + 1 := (ofLex w).2.isLt
  obtain ⟨hzlo, hzhi, hzc, hzC⟩ := hz
  obtain ⟨hwlo, hwhi, hwc, hwC⟩ := hw
  have hrw : row z = row w := by
    unfold lastRow at hzhi hwhi
    split_ifs at hzhi hwhi <;> omega
  have hcl : col z = col w := by
    unfold lastCol at hzC hwC
    split_ifs at hzC hwC <;> omega
  apply hne
  apply ofLex.injective
  exact Prod.ext (Fin.ext hrw) (Fin.ext hcl)

private theorem core_contact {r t m : ℕ} {H : SimpleGraph (CylinderCoordinate (r + 1) t)}
    (hH : ringGrid (r + 1) t ≤ H) (hr : 2 * m + 5 ≤ r) (ht : m < t)
    {z w : CylinderCoordinate 6 (m + 1)} (h : (ringGrid 6 (m + 1)).Adj z w) :
    ∃ x ∈ core z, ∃ y ∈ core w, H.Adj x y := by
  have hz := core_bounds hr ht z
  have hw := core_bounds hr ht w
  have rowz : m + row z < r + 1 := by omega
  have roww : m + row w < r + 1 := by omega
  have colz : col z < t := by omega
  have colw : col w < t := by omega
  have horizontal (u v : CylinderCoordinate 6 (m + 1))
      (hei : row u = row v) (hne : col u ≠ col v)
      (step : col u + 1 = col v ∨ (col u + 1 = m + 1 ∧ col v = 0)) :
      ∃ x ∈ core u, ∃ y ∈ core v, H.Adj x y := by
    have hu := core_bounds hr ht u
    have hv := core_bounds hr ht v
    have hi : col u < m + 1 := (ofLex u).2.isLt
    have hj : col v < m + 1 := (ofLex v).2.isLt
    have hd : lastCol t m (col u) + 1 = col v ∨
        (lastCol t m (col u) + 1 = t ∧ col v = 0) := by
      unfold lastCol
      split <;> omega
    have bound : m + row u < r + 1 := by omega
    have hcol : col v < t := by omega
    have hleft : m + row v ≤ m + row u := by omega
    have hright : m + row u ≤ lastRow r m (row v) := by omega
    refine ⟨point (m + row u) (lastCol t m (col u)) bound hu.2.2.2,
      ⟨le_rfl, hu.1, hu.2.2.1, le_rfl⟩,
      point (m + row u) (col v) bound hcol,
      ⟨hleft, hright, le_rfl, hv.2.2.1⟩, ?_⟩
    exact hH (adjacent_horizontal _ _ _ hd (by omega))
  rcases h with ⟨he, hne, he' | he'⟩ | ⟨he, he' | he'⟩
  · exact horizontal z w (congrArg Fin.val he) (fun h => hne (Fin.ext h)) he'
  · obtain ⟨x, hx, y, hy, hxy⟩ := horizontal w z (congrArg Fin.val he.symm)
      (fun h => hne (Fin.ext h.symm)) he'
    exact ⟨y, hy, x, hx, hxy.symm⟩
  · refine ⟨point (m + row z) (col z) rowz colz,
      ⟨le_rfl, hz.1, le_rfl, hz.2.2.1⟩,
      point (m + row w) (col z) roww colz, ⟨le_rfl, hw.1, ?_, ?_⟩, ?_⟩
    · exact le_of_eq (congrArg Fin.val he.symm)
    · exact (congrArg Fin.val he).trans_le hw.2.2.1
    · change row z + 1 = row w at he'
      exact hH (adjacent_vertical _ _ _ (by omega))
  · refine ⟨point (m + row z) (col w) rowz colw,
      ⟨le_rfl, hz.1, le_of_eq (congrArg Fin.val he), (congrArg Fin.val he.symm).trans_le hz.2.2.1⟩,
      point (m + row w) (col w) roww colw, ⟨le_rfl, hw.1, le_rfl, hw.2.2.1⟩, ?_⟩
    change row w + 1 = row z at he'
    exact (hH (adjacent_vertical _ _ _ (by omega))).symm

private def capArm {r t m : ℕ} (e : Fin 2 → Fin m → Fin t)
    (s : Fin 2) (z : CylinderCoordinate 6 (m + 1)) : Set (CylinderCoordinate (r + 1) t) :=
  if h : (ofLex z).1 = capRing 5 s ∧ col z < m then
    arm s (m - 1) (col z) (e s ⟨col z, h.2⟩).val
  else ∅

private theorem capArm_scope {r t m : ℕ} {e : Fin 2 → Fin m → Fin t}
    (s : Fin 2) {z : CylinderCoordinate 6 (m + 1)} {v : CylinderCoordinate (r + 1) t}
    (hv : v ∈ capArm e s z) : capDepth r s (row v) < m := by
  unfold capArm at hv
  split at hv
  · rename_i h
    have := h.2
    simp only [arm, mem_ofPred_eq] at hv
    omega
  · exact False.elim hv

private def compressedBag {r t m : ℕ} (e : Fin 2 → Fin m → Fin t)
    (z : CylinderCoordinate 6 (m + 1)) : Set (CylinderCoordinate (r + 1) t) :=
  (core z ∪ capArm e 0 z) ∪ capArm e 1 z

private theorem capArm_disjoint_core {r t m : ℕ} (hr : 2 * m + 5 ≤ r)
    {e : Fin 2 → Fin m → Fin t} (s : Fin 2) (z w : CylinderCoordinate 6 (m + 1)) :
    Disjoint (capArm e s z : Set (CylinderCoordinate (r + 1) t)) (core w) := by
  rw [Set.disjoint_left]
  intro v hv hw
  have hs := capArm_scope s hv
  have hw₁ : row w < 6 := (ofLex w).1.isLt
  simp only [core, rectangle, lastRow, mem_ofPred_eq] at hw
  by_cases hs' : s = 0 <;> simp only [capDepth, hs', ite_true, ite_false] at hs <;>
    split_ifs at hw <;> omega

private theorem capArm_disjoint_same {r t m : ℕ} {e : Fin 2 → Fin m → Fin t}
    (he : ∀ s, StrictMono (e s)) (s : Fin 2) {z w : CylinderCoordinate 6 (m + 1)}
    (hne : z ≠ w) :
    Disjoint (capArm e s z : Set (CylinderCoordinate (r + 1) t)) (capArm e s w) := by
  unfold capArm
  split
  · rename_i hz
    split
    · rename_i hw
      have hne' : col z ≠ col w := fun he' =>
        hne (ofLex.injective (Prod.ext (hz.1.trans hw.1.symm) (Fin.ext he')))
      rcases lt_or_gt_of_ne hne' with h | h
      · exact arm_disjoint (he s) s (show (⟨col z, hz.2⟩ : Fin m) < ⟨col w, hw.2⟩ from h)
      · exact (arm_disjoint (he s) s (show (⟨col w, hw.2⟩ : Fin m) < ⟨col z, hz.2⟩ from h)).symm
    · exact disjoint_empty _
  · exact empty_disjoint _

private theorem capArm_disjoint_ends {r t m : ℕ} (hr : 2 * m + 5 ≤ r)
    {e : Fin 2 → Fin m → Fin t} (z w : CylinderCoordinate 6 (m + 1)) :
    Disjoint (capArm e 0 z : Set (CylinderCoordinate (r + 1) t)) (capArm e 1 w) := by
  rw [Set.disjoint_left]
  intro v hz hw
  have h₀ := capArm_scope 0 hz
  have h₁ := capArm_scope 1 hw
  change row v < m at h₀
  change r - row v < m at h₁
  omega

private theorem compressedBag_disjoint {r t m : ℕ} (hr : 2 * m + 5 ≤ r)
    {e : Fin 2 → Fin m → Fin t} (he : ∀ s, StrictMono (e s))
    {z w : CylinderCoordinate 6 (m + 1)} (hne : z ≠ w) :
    Disjoint (compressedBag e z : Set (CylinderCoordinate (r + 1) t)) (compressedBag e w) := by
  simp only [compressedBag, disjoint_union_left, disjoint_union_right]
  exact ⟨⟨⟨⟨core_disjoint hne, capArm_disjoint_core hr 0 z w⟩,
      capArm_disjoint_core hr 1 z w⟩,
    ⟨⟨(capArm_disjoint_core hr 0 w z).symm, capArm_disjoint_same he 0 hne⟩,
      (capArm_disjoint_ends hr w z).symm⟩⟩,
    ⟨⟨(capArm_disjoint_core hr 1 w z).symm, capArm_disjoint_ends hr z w⟩,
      capArm_disjoint_same he 1 hne⟩⟩

private theorem compressedBag_connected {r t m : ℕ} (hr : 2 * m + 5 ≤ r) (ht : m < t)
    {H : SimpleGraph (CylinderCoordinate (r + 1) t)} (hH : ringGrid (r + 1) t ≤ H)
    {e : Fin 2 → Fin m → Fin t} (he : ∀ s, StrictMono (e s))
    (z : CylinderCoordinate 6 (m + 1)) : (H.induce (compressedBag e z)).Connected := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := core_bounds hr ht z
  have hcore : (H.induce (core z)).Connected :=
    rectangle_connected hH h₁ h₃ (by omega) h₄
  have attach (s : Fin 2) {S : Set (CylinderCoordinate (r + 1) t)}
      (hc : core z ⊆ S) (hS : (H.induce S).Connected) :
      (H.induce (S ∪ capArm e s z)).Connected := by
    by_cases h : (ofLex z).1 = capRing 5 s ∧ col z < m
    · rw [capArm, dite_eq_left h]
      let i : Fin m := ⟨col z, h.2⟩
      have hi : i.val < m := i.isLt
      have hir : i.val ≤ (e s i).val := rail_ge_index (he s) i
      have hat : (H.induce (arm s (m - 1) i.val (e s i).val)).Connected :=
        arm_connected hH s (by omega) (by omega) hir (e s i).isLt
      have hit : i.val < t := by omega
      have reach (a b : ℕ) (ha : a < r + 1) (hb : b < r + 1)
          (hc' : point a i.val ha hit ∈ core z)
          (hd : capDepth r s b = m - 1) (hab : a + 1 = b ∨ b + 1 = a) :
          (H.induce (S ∪ arm s (m - 1) i.val (e s i).val)).Connected := by
        have hd' : i.val ≤ capDepth r s b := by omega
        have hb' : point b i.val hb hit ∈ arm s (m - 1) i.val (e s i).val :=
          Or.inr (Or.inr ⟨hd', hd.le, rfl⟩)
        have ha' : point a i.val ha hit ∈ S := hc hc'
        exact H.connected_induce_union hS.preconnected hat.preconnected ha' hb'
          (hH (Or.inr ⟨rfl, hab⟩))
      by_cases hs : s = 0
      · have hz : row z = 0 := congrArg Fin.val (by simpa [capRing, hs] using h.1)
        have hlow : m + row z ≤ m := by omega
        have hhigh : m ≤ lastRow r m (row z) := by omega
        refine reach m (m - 1) (by omega) (by omega) ⟨hlow, hhigh, le_rfl, h₃⟩ ?_ (by omega)
        · simp [capDepth, hs]
      · have hz : row z = 5 := congrArg Fin.val (by simpa [capRing, hs] using h.1)
        have hlow : m + row z ≤ r - m := by omega
        have hhigh : r - m ≤ lastRow r m (row z) := by simp [lastRow, hz]
        refine reach (r - m) (r - (m - 1)) (by omega) (by omega)
          ⟨hlow, hhigh, le_rfl, h₃⟩ ?_ (by omega)
        simp only [capDepth, hs, ite_false]
        omega
    · rw [capArm, dite_eq_right h, union_empty]
      exact hS
  exact attach 1 subset_union_left (attach 0 (Subset.rfl) hcore)

/-- The six-ring model retains every edge of its underlying cylinder and
places each ordered exterior endpoint in the corresponding end bag. -/
theorem compress_cylinder {r t m : ℕ} (hr : 2 * m + 5 ≤ r) (ht : m < t)
    {H : SimpleGraph (CylinderCoordinate (r + 1) t)} (hH : ringGrid (r + 1) t ≤ H)
    {e : Fin 2 → Fin m → Fin t} (he : ∀ s, StrictMono (e s))
    {J : SimpleGraph (CylinderCoordinate 6 (m + 1))}
    (hJ : ∀ ⦃z w⦄, J.Adj z w → (ringGrid 6 (m + 1)).Adj z w ∨
      ∃ (s u : Fin 2) (i j : Fin m),
        z = toLex (capRing 5 s, i.castSucc) ∧ w = toLex (capRing 5 u, j.castSucc) ∧
        H.Adj (toLex (capRing r s, e s i)) (toLex (capRing r u, e u j))) :
    IsMinor J H := by
  have hend (s : Fin 2) (i : Fin m) :
      toLex (capRing r s, e s i) ∈
        compressedBag e (toLex (capRing 5 s, i.castSucc)) := by
    have h₁ : (toLex (capRing r s, e s i) : CylinderCoordinate (r + 1) t) ∈
        capArm e s (toLex (capRing 5 s, i.castSucc)) := by
      have hg : (ofLex (toLex (capRing 5 s, i.castSucc))).1 = capRing 5 s ∧
          col (toLex (capRing 5 s, i.castSucc)) < m := ⟨rfl, i.isLt⟩
      unfold capArm
      rw [dite_eq_left hg]
      apply Or.inl
      refine ⟨?_, rfl⟩
      change capDepth r s (capRing r s).val ≤ i.val
      by_cases hs : s = 0 <;> simp [capDepth, capRing, hs]
    fin_cases s
    · exact Or.inl (Or.inr h₁)
    · exact Or.inr h₁
  refine ⟨{
    bag := compressedBag e
    connected := compressedBag_connected hr ht hH he
    disjoint := fun _ _ => compressedBag_disjoint hr he
    contact := ?_ }⟩
  intro z w h
  rcases hJ h with hg | ⟨s, u, i, j, rfl, rfl, hadj⟩
  · obtain ⟨x, hx, y, hy, e⟩ := core_contact hH hr ht hg
    exact ⟨x, Or.inl (Or.inl hx), y, Or.inl (Or.inl hy), e⟩
  · exact ⟨_, hend s i, _, hend u j, hadj⟩

end Paper2.ExtLinkages
