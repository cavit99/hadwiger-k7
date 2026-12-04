module

public import Paper2.Basic

@[expose] public section

namespace Paper2.ExtBridges.MaderFinite

open SimpleGraph Set

/-- The bit in row `max i j` and column `min i j` represents a missing edge.
The catalogue uses rows of width nine. -/
def missing (a i j : ℕ) : Bool := i != j && a.testBit (9 * max i j + min i j)

theorem missing_comm (a i j : ℕ) : missing a i j = missing a j i := by
  unfold missing
  rw [max_comm i j, min_comm i j, bne_comm]

def graph (n a : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ missing a i.val j.val = false
  symm := ⟨fun i j h => ⟨h.1.symm, missing_comm a i.val j.val ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDecidableAdj (n a : ℕ) : DecidableRel (graph n a).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ missing a i.val j.val = false))

theorem missing_iff {n a : ℕ} (x y : Fin n) :
    missing a x.val y.val = true ↔ (graph n a)ᶜ.Adj x y := by
  change (x.val != y.val && a.testBit _) = true ↔
    x ≠ y ∧ ¬ (x ≠ y ∧ missing a x.val y.val = false)
  by_cases h : x = y
  · subst y
    simp
  · have hv : x.val ≠ y.val := fun he => h (Fin.ext he)
    simp [missing, h, hv]

/-- An extension supplies the missing edges from the new last vertex. -/
def extend (n a m : ℕ) : ℕ := a % 2 ^ (9 * n) ||| (m <<< (9 * n))

theorem missing_extend_old {n a m i j : ℕ} (hi : i < n) (hj : j < n) (hn : n ≤ 9) :
    missing (extend n a m) i j = missing a i j := by
  have hmax : max i j < n := max_lt hi hj
  have hmin : min i j < 9 := (lt_of_le_of_lt (min_le_left i j) hi).trans_le hn
  have h : 9 * max i j + min i j < 9 * n := by omega
  simp [missing, extend, Nat.testBit_or, Nat.testBit_shiftLeft, h, Nat.not_le_of_gt h]

theorem missing_extend_last {n a m i : ℕ} (hi : i < n) :
    missing (extend n a m) i n = m.testBit i := by
  have h : 9 * n ≤ 9 * n + i := by omega
  have he : 9 * n + i - 9 * n = i := by omega
  simp [missing, extend, max_eq_right hi.le, min_eq_left hi.le, hi.ne, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.not_lt_of_ge h, h, he]

/-- A subset of `Fin n` can be represented by its characteristic bits. -/
theorem exists_mask {n : ℕ} (p : Fin n → Prop) :
    ∃ m < 2 ^ n, ∀ i : Fin n, m.testBit i.val = true ↔ p i := by
  classical
  let l := List.ofFn (fun i => decide (p i))
  let b := BitVec.ofBoolListLE l
  refine ⟨b.toNat, ?_, fun i => ?_⟩
  · simpa [l] using b.isLt
  · rw [BitVec.testBit_toNat, show b = BitVec.ofBoolListLE l from rfl, BitVec.getLsbD_ofBoolListLE,
      ← List.getElem_eq_getD (h := (by simp [l])) false]
    simp [l]

/-- Count a decidable predicate on the vertices using a list, for kernel reduction. -/
def vertexCount (n : ℕ) (p : Fin n → Bool) : ℕ := (List.finRange n).countP p

theorem vertexCount_eq_ncard {n : ℕ} (p : Fin n → Bool) :
    vertexCount n p = ({i | p i = true} : Set (Fin n)).ncard := by
  classical
  have he := (List.nodup_finRange n).card_eq_countP (P := fun i => p i = true)
  have hs : (↑((List.finRange n).toFinset.filter (fun i => p i = true)) : Set (Fin n)) =
      {i | p i = true} := by ext; simp
  rw [← Set.ncard_coe_finset, hs] at he
  simpa [vertexCount] using he.symm

theorem vertexCount_succ (n : ℕ) (p : Fin (n + 1) → Bool) :
    vertexCount (n + 1) p =
      vertexCount n (fun i => p i.castSucc) + (p (Fin.last n)).toNat := by
  cases hb : p (Fin.last n) <;>
    simp [vertexCount, List.finRange_succ_last, List.countP_append, List.countP_map, Function.comp_def, hb]

/-- Complement-degree bound used to prune the extension enumeration. -/
def sparse (n a d : ℕ) : Prop :=
  ∀ i : Fin n, vertexCount n (fun j => missing a i.val j.val) ≤ d

theorem sparse_iff {n a d : ℕ} :
    sparse n a d ↔ ∀ i, (graph n a)ᶜ.degree i ≤ d := by
  classical
  simp only [sparse, vertexCount_eq_ncard, missing_iff, ← SimpleGraph.ncard_neighborSet, neighborSet]

/-- The extensions of a subcubic complement receive at most three new
neighbours, and every selected old vertex has spare degree. -/
def allowed (n a m : ℕ) : Bool :=
  decide (vertexCount n (fun i => m.testBit i.val) ≤ 3) &&
    (List.finRange n).all fun i =>
      !m.testBit i.val || decide (vertexCount n (fun j => missing a i.val j.val) < 3)

theorem allowed_of_sparse_extend {n a m : ℕ} (hn : n ≤ 9)
    (h : sparse (n + 1) (extend n a m) 3) : allowed n a m = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · have hc := h (Fin.last n)
    rw [vertexCount_succ] at hc
    simp only [Fin.val_last, Fin.val_castSucc] at hc
    have eq : (fun j : Fin n => missing (extend n a m) n j.val) = fun j => m.testBit j.val := by
      funext j
      rw [missing_comm, missing_extend_last j.isLt]
    rw [eq] at hc
    exact decide_eq_true (by omega)
  · apply List.all_eq_true.mpr
    intro i _
    cases hm : m.testBit i.val with
    | false => simp
    | true =>
      have hc := h i.castSucc
      rw [vertexCount_succ] at hc
      simp only [Fin.val_last, Fin.val_castSucc] at hc
      rw [missing_extend_last i.isLt, hm] at hc
      have eq : (fun j : Fin n => missing (extend n a m) i.val j.val) =
          fun j => missing a i.val j.val := by
        funext j
        exact missing_extend_old i.isLt j.isLt hn
      rw [eq] at hc
      have hd : vertexCount n (fun j => missing a i.val j.val) < 3 := by simp at hc; omega
      simp [hd]

/-- Extend an isomorphism of the old vertices using the bits at the last vertex. -/
theorem extend_iso {n a : ℕ} (hn : n ≤ 9) (G : SimpleGraph (Fin (n + 1)))
    (e : G.comap Fin.castSucc ≃g graph n a) :
    ∃ m < 2 ^ n, Nonempty (G ≃g graph (n + 1) (extend n a m)) := by
  obtain ⟨m, hm, hbits⟩ := exists_mask
    (fun i : Fin n => ¬ G.Adj (e.symm i).castSucc (Fin.last n))
  let bare : Fin (n + 1) ≃ Fin (n + 1) :=
    (finSuccEquiv' (Fin.last n)).trans
      ((Equiv.optionCongr e.toEquiv).trans (finSuccEquiv' (Fin.last n)).symm)
  have old (i : Fin n) : bare i.castSucc = (e i).castSucc := by
    have hi : i.castSucc < Fin.last n := i.isLt
    simp [bare, finSuccEquiv'_below hi, Fin.succAbove_last]
  have last : bare (Fin.last n) = Fin.last n := by simp [bare]
  refine ⟨m, hm, ⟨⟨bare, ?_⟩⟩⟩
  intro i j
  have cross (i : Fin n) :
      (graph (n + 1) (extend n a m)).Adj (bare i.castSucc) (bare (Fin.last n)) ↔
        G.Adj i.castSucc (Fin.last n) := by
    rw [old, last]
    change (e i).castSucc ≠ Fin.last n ∧
      missing (extend n a m) (e i).val n = false ↔ _
    rw [missing_extend_last (e i).isLt]
    have hb := hbits (e i)
    simp only [RelIso.symm_apply_apply] at hb
    have hi : (e i).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
    simpa [hi, ← Bool.not_eq_true] using not_congr hb
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [adj_comm (G := G)]
      exact ((graph (n + 1) (extend n a m)).adj_comm _ _).trans (cross j)
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact cross i
    | cast j =>
      rw [old, old]
      change (e i).castSucc ≠ (e j).castSucc ∧
        missing (extend n a m) (e i).val (e j).val = false ↔ _
      rw [missing_extend_old (e i).isLt (e j).isLt hn]
      refine (and_congr (not_congr ?_) Iff.rfl).trans e.map_rel_iff
      exact Fin.castSucc_inj

/-- The lists of set bits represent all candidate last rows. -/
def candidateMasks (n a : ℕ) : List ℕ := (List.range (2 ^ n)).filter (allowed n a)

/-- The successive base-sixteen digits specify the new label of each old vertex. -/
def label {n : ℕ} (w : ℕ) (i : Fin n) : Fin n :=
  ⟨((w >>> (4 * i.val)) % 16) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def checkRelabel (n a b w : ℕ) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      decide (i = j ↔ label w i = label w j) &&
        (missing a i.val j.val == missing b (label w i).val (label w j).val)

theorem iso_of_checkRelabel {n a b w : ℕ} (h : checkRelabel n a b w = true) :
    Nonempty (graph n a ≃g graph n b) := by
  have checks (i j : Fin n) :
      (i = j ↔ label w i = label w j) ∧
        missing a i.val j.val = missing b (label w i).val (label w j).val := by
    have hh := List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp)
    obtain ⟨hi, hm⟩ := Bool.and_eq_true_iff.mp hh
    exact ⟨of_decide_eq_true hi, by simpa using hm⟩
  have hinj : Function.Injective (label w : Fin n → Fin n) :=
    fun i j he => (checks i j).1.mpr he
  let e := Equiv.ofBijective (label w : Fin n → Fin n)
    ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨⟨e, ?_⟩⟩
  intro i j
  change label w i ≠ label w j ∧ missing b (label w i).val (label w j).val = false ↔
    i ≠ j ∧ missing a i.val j.val = false
  exact and_congr (checks i j).1.not.symm (congrArg (· = false) (checks i j).2).symm.to_iff

end Paper2.ExtBridges.MaderFinite
