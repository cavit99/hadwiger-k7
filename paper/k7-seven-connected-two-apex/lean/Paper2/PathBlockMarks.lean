module

public import Paper2.DiscBlocks
public import Paper2.Parameters

/-! Low-degree marks in augmented path blocks and the count of separated marks. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

namespace SectionRailBoundary

variable (R : SectionRailBoundary G t)

/-- The two extreme rails in the chosen path order. -/
def sideRail (ht : 2 ≤ t) (s : Fin 2) : Fin t :=
  ⟨if s.val = 0 then 0 else t - 1, by split <;> omega⟩

theorem sideRail_injective (ht : 2 ≤ t) : Function.Injective (sideRail ht) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  · have he := congrArg Fin.val h
    simp [sideRail] at he
    omega
  · have he := congrArg Fin.val h
    simp [sideRail] at he
    omega

/-- The actual augmented block graph, consisting of the induced section
and one additional vertex joined to each extreme rail. -/
def fanAugment (ht : 2 ≤ t) : SimpleGraph (R.vertices ⊕ Fin 2) where
  Adj
    | .inl x, .inl y => G.Adj x.val y.val
    | .inl x, .inr s => x.val ∈ R.rail (sideRail ht s)
    | .inr s, .inl x => x.val ∈ R.rail (sideRail ht s)
    | .inr _, .inr _ => False
  symm.symm u v h := by
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless.irrefl u := by
    cases u with
    | inl x => exact G.loopless.irrefl x.val
    | inr _ => exact id

/-- Obtain an actual common-neighbour mark from the augmented graph.
All adjacencies counted before augmentation are literal host edges. -/
theorem exists_low_degree_mark [Finite V] (ht : 2 ≤ t) (input : KNTWbdtw_7_3)
    (hconn : IsSevenConnected G) (S : Set V)
    (closed : ∀ ⦃x y⦄, x ∈ R.vertices → x ∉ R.portals → G.Adj x y →
      y ∈ R.vertices ∪ S)
    (E : HP25.PlaneEmbedding (R.fanAugment ht) univ)
    (hE : E.U ⊆ {z : ℂ | ‖z‖ ≤ 1})
    (portals : ∀ (x : R.vertices), x.val ∈ R.portals →
      Sum.inl x ∈ diskBoundaryVertices E)
    (fans : ∀ s : Fin 2, Sum.inr s ∈ diskBoundaryVertices E)
    (hboundary : 3 ≤ (diskBoundaryVertices E).ncard)
    (hlarge : (diskBoundaryVertices E).ncard ^ 2 + 3 * (diskBoundaryVertices E).ncard
      < 2 * order (R.vertices ⊕ Fin 2) + 2) :
    ∃ x ∈ R.vertices, x ∉ R.portals ∧
      (((∀ s, x ∉ R.rail (sideRail ht s)) ∧ 2 ≤ (G.neighborSet x ∩ S).ncard) ∨
        ∃ s, x ∈ R.rail (sideRail ht s) ∧ 3 ≤ (G.neighborSet x ∩ S).ncard) := by
  classical
  let := Fintype.ofFinite (R.vertices ⊕ Fin 2)
  obtain ⟨v, hv, hdeg⟩ := low_degree_in_large_disk input E hE hboundary hlarge
  cases v with
  | inr s => exact (hv (fans s)).elim
  | inl x =>
    have hx : x.val ∉ R.portals := fun h => hv (portals x h)
    let copy : ↥(G.neighborSet x.val \ S) ↪ (R.vertices ⊕ Fin 2) :=
      ⟨fun y => .inl ⟨y.val, (closed x.property hx y.property.1).resolve_right y.property.2⟩,
        fun y z h => by
          apply Subtype.ext
          have he := Sum.inl.inj h
          exact congrArg (fun v : R.vertices => v.val) he⟩
    have hcopy (y : ↥(G.neighborSet x.val \ S)) : (R.fanAugment ht).Adj (.inl x) (copy y) := y.property.1
    refine ⟨x.val, x.property, hx, ?_⟩
    by_cases side : ∃ s, x.val ∈ R.rail (sideRail ht s)
    · obtain ⟨s, hs⟩ := side
      let f : Fin 1 ↪ (R.vertices ⊕ Fin 2) := ⟨fun _ => .inr s, fun _ _ _ => Subsingleton.elim _ _⟩
      have hdisj : Disjoint (range copy) (range f) := by
        apply Set.disjoint_left.mpr
        rintro _ ⟨_, rfl⟩ ⟨_, h⟩
        change (Sum.inr s : R.vertices ⊕ Fin 2) = Sum.inl _ at h
        cases h
      exact Or.inr ⟨s, hs, stationary_neighbours_of_block_degree hconn hdeg copy f hcopy
        (fun _ => hs) hdisj⟩
    · let f : Fin 0 ↪ (R.vertices ⊕ Fin 2) := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      have hdisj : Disjoint (range copy) (range f) := by simp [f]
      exact Or.inl ⟨fun s hs => side ⟨s, hs⟩,
        stationary_neighbours_of_block_degree hconn hdeg copy f hcopy (fun i => Fin.elim0 i) hdisj⟩

end SectionRailBoundary

/-- An off-side mark records an internal rail or a bridge between
consecutive rails. An extreme-side mark records one of the two sides. -/
abbrev PathBlockMark (t q : ℕ) :=
  (Fin 2 × Fin t × Fin q × Fin q) ⊕ (Fin 2 × Fin q × Fin q × Fin q)

theorem PathBlockMark.card (t q : ℕ) :
    Fintype.card (PathBlockMark t q) = 2 * t * q ^ 2 + 2 * q ^ 3 := by
  simp [PathBlockMark, pow_succ, Nat.mul_assoc]

/-- More blocks than the proposed maximum frequency times the number
of marks yield one mark exceeding that frequency. -/
theorem exists_frequent_pathMark {b t q L : ℕ} (mark : Fin b → PathBlockMark t q)
    (h : L * (2 * t * q ^ 2 + 2 * q ^ 3) < b) :
    ∃ a, L < (Finset.univ.filter (fun i => mark i = a)).card := by
  classical
  by_contra! hnone
  have hc := Finset.card_le_mul_card_image_of_maps_to
    (s := (Finset.univ : Finset (Fin b))) (t := Finset.univ) (f := mark) (n := L)
    (fun _ _ => Finset.mem_univ _) (fun a _ => hnone a)
  apply not_le_of_gt h
  simpa only [Finset.card_univ, Fintype.card_fin, PathBlockMark.card] using hc


def pathBlockLength (t : ℕ) : ℕ := (2 * t + 2) ^ 2 + 3 * (2 * t + 2) + 5

def pathBlockFrequency (w : ℕ) : ℕ := 10 ^ 4 * (w + 2) ^ 2

def pathBlockCount (w : ℕ) : ℕ := pathBlockFrequency w * (4 * (w + 2) ^ 4) + 1

theorem PathBlockMark.card_le {q t w : ℕ} (hq : q ≤ w) (ht : t ≤ w) :
    2 * t * q ^ 2 + 2 * q ^ 3 ≤ 4 * (w + 2) ^ 4 := by
  have hq' : q ≤ w + 2 := by omega
  have ht' : t ≤ w + 2 := by omega
  have h : 2 * t * q ^ 2 + 2 * q ^ 3 ≤ 2 * (w + 2) * (w + 2) ^ 2 + 2 * (w + 2) ^ 3 :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht') (Nat.pow_le_pow_left hq' _))
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq' _))
  calc
    _ ≤ _ := h
    _ = 4 * (w + 2) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem pathBlockLength_le {t w : ℕ} (ht : t ≤ w) :
    pathBlockLength t ≤ 15 * (w + 2) ^ 2 := by
  let s := w + 2
  have hx : 2 * t + 2 ≤ 2 * s := by unfold s; omega
  have hs : s ≤ s ^ 2 := Nat.le_self_pow (by decide) _
  have hs' : 1 ≤ s ^ 2 := (show 1 ≤ s by unfold s; omega).trans hs
  unfold pathBlockLength
  calc
    _ ≤ (2 * s) ^ 2 + 3 * (2 * s) + 5 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hx _) (Nat.mul_le_mul_left 3 hx)) _
    _ = 4 * s ^ 2 + 6 * s + 5 * 1 := by ring
    _ ≤ 4 * s ^ 2 + 6 * s ^ 2 + 5 * s ^ 2 :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hs) _) (Nat.mul_le_mul_left 5 hs')
    _ = _ := by ring

/-- There is room for the unused end collars and one unused block
between successive candidates at the paper's exact clean length. -/
theorem pathBlockCount_fits {t w : ℕ} (ht : t ≤ w) :
    2 * sectionGroupSize w + (2 * pathBlockLength t) * pathBlockCount w ≤ cleanSectionCount w - 2 := by
  let s := w + 2
  have hpos : 0 < s := by unfold s; omega
  have hp₂₈ : s ^ 2 ≤ s ^ 8 := Nat.pow_le_pow_right hpos (by decide)
  have hp₆ : 1 ≤ s ^ 6 := Nat.one_le_pow _ _ hpos
  have hp₈ : 1 ≤ s ^ 8 := Nat.one_le_pow _ _ hpos
  have hb : pathBlockCount w ≤ (4 * 10 ^ 4 + 1) * s ^ 6 := by
    calc
      pathBlockCount w = (4 * 10 ^ 4) * s ^ 6 + 1 := by unfold pathBlockCount pathBlockFrequency s; ring
      _ ≤ (4 * 10 ^ 4) * s ^ 6 + s ^ 6 := Nat.add_le_add_left hp₆ _
      _ = _ := by ring
  have hL : 2 * sectionGroupSize w + (2 * pathBlockLength t) * pathBlockCount w + 2 ≤
      10 ^ 9 * s ^ 8 := by
    calc
      _ ≤ 200 * s ^ 8 + (30 * s ^ 2) * ((4 * 10 ^ 4 + 1) * s ^ 6) + 2 * s ^ 8 := by
        apply Nat.add_le_add _ (Nat.mul_le_mul_left 2 hp₈)
        apply Nat.add_le_add
        · simpa [sectionGroupSize, s, ← Nat.mul_assoc] using Nat.mul_le_mul_left 200 hp₂₈
        · apply Nat.mul_le_mul _ hb
          simpa [← Nat.mul_assoc, s] using Nat.mul_le_mul_left 2 (pathBlockLength_le ht)
      _ = 1200232 * s ^ 8 := by ring
      _ ≤ 10 ^ 9 * s ^ 8 := Nat.mul_le_mul_right _ (by decide)
  have hR : 10 ^ 9 * s ^ 8 ≤ cleanSectionCount w :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- Intervals of the exact block length, with a gap of one whole block
between adjacent candidates and the prescribed end collars. -/
theorem spaced_pathBlocks {t w n : ℕ} (ht : t ≤ w) (hn : cleanSectionCount w - 2 ≤ n) :
    ∃ a b : Fin (pathBlockCount w) → Fin (n + 1),
      (∀ i, sectionGroupSize w ≤ (a i).val ∧ (b i).val + sectionGroupSize w ≤ n) ∧
      (∀ i, (b i).val = (a i).val + pathBlockLength t) ∧
      (∀ ⦃i j⦄, i < j → (b i).val + pathBlockLength t ≤ (a j).val) := by
  let e := pathBlockLength t
  let g := sectionGroupSize w
  have fits := (pathBlockCount_fits ht).trans hn
  have space (i : Fin (pathBlockCount w)) :
      (2 * e) * (i.val + 1) ≤ (2 * e) * pathBlockCount w := Nat.mul_le_mul_left _ i.isLt
  let a (i : Fin (pathBlockCount w)) : Fin (n + 1) := ⟨g + (2 * e) * i.val, by
    have h := space i
    rw [Nat.mul_succ] at h
    change 2 * g + (2 * e) * pathBlockCount w ≤ n at fits
    omega⟩
  let b (i : Fin (pathBlockCount w)) : Fin (n + 1) := ⟨g + (2 * e) * i.val + e, by
    have h := space i
    rw [Nat.mul_succ] at h
    change 2 * g + (2 * e) * pathBlockCount w ≤ n at fits
    omega⟩
  refine ⟨a, b, ?_, fun _ => rfl, ?_⟩
  · intro i
    have h := space i
    rw [Nat.mul_succ] at h
    change 2 * g + (2 * e) * pathBlockCount w ≤ n at fits
    change g ≤ g + (2 * e) * i.val ∧ g + (2 * e) * i.val + e + g ≤ n
    omega
  · intro i j h
    have he := Nat.mul_le_mul_left (2 * e) (show i.val + 1 ≤ j.val from h)
    rw [Nat.mul_succ] at he
    change g + (2 * e) * i.val + e + e ≤ g + (2 * e) * j.val
    omega

theorem frequent_spaced_pathMark {t q w : ℕ} (ht : t ≤ w) (hq : q ≤ w)
    (mark : Fin (pathBlockCount w) → PathBlockMark t q) :
    ∃ a, pathBlockFrequency w < (Finset.univ.filter (fun i => mark i = a)).card := by
  apply exists_frequent_pathMark mark
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (PathBlockMark.card_le hq ht))

end Paper2
