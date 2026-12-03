module

public import Paper2.Basic
import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Paper2.HighTangle

open Set

variable {V : Type} [Finite V]

/-- Pairwise separation in the tangle metric, restricted to a vertex set. -/
def Separated (dist : V → V → ℕ) (s : ℕ) (S : Set V) : Prop :=
  S.Pairwise fun v w => s ≤ dist v w

/-- The greedy choice of roots used for planting the dispersed-apex gadgets.
Each earlier root removes at most one candidate from each remaining supply. -/
theorem choose_dispersed_roots (dist : V → V → ℕ) (d : ℕ)
    (hd : 1 ≤ d) (hself : ∀ x, dist x x = 0)
    (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {n : ℕ} (S : Fin n → Set V)
    (hs : ∀ i, n ≤ (S i).ncard) (hsep : ∀ i, Separated dist (2 * d + 1) (S i)) :
    ∃ roots : Fin n ↪ V, (∀ i, roots i ∈ S i) ∧ Pairwise (fun i j => d ≤ dist (roots i) (roots j)) := by
  classical
  induction n with
  | zero => exact ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have hne : (S 0).Nonempty := (ncard_pos (Set.toFinite _)).1 (by have := hs 0; omega)
    obtain ⟨x, hx⟩ := hne
    let ball : Set V := {v | dist x v < d}
    let T (i : Fin n) := S i.succ \ ball
    have hremove (i : Fin n) : (S i.succ ∩ ball).ncard ≤ 1 := by
      apply (ncard_le_one (Set.toFinite _)).2
      intro y hy z hz
      by_contra h
      have hsep' := hsep i.succ hy.1 hz.1 h
      have ht := htri y x z
      rw [hsymm y x] at ht
      have hxy : dist x y < d := hy.2
      have hxz : dist x z < d := hz.2
      omega
    have hT (i : Fin n) : n ≤ (T i).ncard := by
      have he : S i.succ \ (S i.succ ∩ ball) = T i := by
        ext v
        simp [T]
      have hcount := ncard_sdiff_add_ncard_of_subset
        (show S i.succ ∩ ball ⊆ S i.succ from inter_subset_left)
      rw [he] at hcount
      have hl := hs i.succ
      have hr := hremove i
      omega
    obtain ⟨r, hr, hrsep⟩ := ih T hT (fun i => (hsep i.succ).mono sdiff_subset)
    have hfar (i : Fin n) : d ≤ dist x (r i) := Nat.le_of_not_gt (hr i).2
    let roots : Fin (n + 1) → V := Fin.cases x r
    have hinj : Function.Injective roots := by
      intro i j he
      induction i using Fin.cases
      · induction j using Fin.cases
        · rfl
        · rename_i j
          have eq : x = r j := he
          have hf := hfar j
          rw [← eq, hself] at hf
          omega
      · rename_i i
        induction j using Fin.cases
        · have eq : r i = x := he
          have hf := hfar i
          rw [eq, hself] at hf
          omega
        · exact congrArg Fin.succ (r.injective he)
    refine ⟨⟨roots, hinj⟩, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hx
      | succ i => exact (hr i).1
    · intro i j h
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact (h rfl).elim
      · exact hfar _
      · rename_i i
        change d ≤ dist (r i) x
        rw [hsymm]
        exact hfar i
      · exact hrsep (fun he => h (congrArg Fin.succ he))

/-- A maximal separated packing gives the covering by balls used before
each clearing in Lemma 4.4. -/
theorem cover_of_no_dispersed_set (dist : V → V → ℕ) (s m : ℕ)
    (hsymm : ∀ x y, dist x y = dist y x) (hself : ∀ x, dist x x = 0) (hs : 0 < s)
    (S : Set V)
    (hsmall : ∀ R ⊆ S, Separated dist s R → R.ncard < m) :
    ∃ R ⊆ S, R.ncard < m ∧ ∀ x ∈ S, ∃ y ∈ R, dist y x < s := by
  classical
  let := Fintype.ofFinite V
  let candidates := (Finset.univ (α := Set V)).filter (fun R => R ⊆ S ∧ Separated dist s R)
  have he : (∅ : Set V) ∈ candidates := Finset.mem_filter.2
    ⟨Finset.mem_univ _, empty_subset _, fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image candidates ncard ⟨∅, he⟩
  obtain ⟨hRS, hsep⟩ := (Finset.mem_filter.1 hR).2
  refine ⟨R, hRS, hsmall R hRS hsep, ?_⟩
  intro x hx
  by_contra! hn
  have hxR : x ∉ R := by
    intro hm
    have hp := hn x hm
    rw [hself] at hp
    omega
  have hs' : Separated dist s (insert x R) := by
    intro a ha b hb hn'
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hn' rfl).elim
    · rw [hsymm]
      exact hn _ hb
    · exact hn _ ha
    · exact hsep ha hb hn'
  have hnew : insert x R ∈ candidates :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, insert_subset hx hRS, hs'⟩
  have hle := hmax _ hnew
  rw [ncard_insert_of_notMem hxR] at hle
  omega

end Paper2.HighTangle
