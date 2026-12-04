module

public import Paper2.Elementary

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Finset

/-- The numerical Euler identity used in Lemma 4.6, once the plane torso
and its facial cycles have been constructed. -/
theorem torso_euler_curvature {V F : Type} [Fintype V] [Fintype F]
    (B : SimpleGraph V) (length : F → ℕ) (hlen : ∀ f, 3 ≤ length f)
    (heuler : Fintype.card V + Fintype.card F = edgeCount B + 2)
    (hfaces : ∑ f, length f = 2 * edgeCount B) :
    ∑ v, (6 - degree B v) =
      12 + ∑ v, (degree B v - 6) + 2 * ∑ f, (length f - 3) := by
  have hv : ∑ v, ((6 - degree B v) + degree B v) =
      ∑ v, (6 + (degree B v - 6)) := by
    apply Finset.sum_congr rfl
    intro v _
    omega
  have hf : ∑ f, ((length f - 3) + 3) = ∑ f, length f := by
    apply Finset.sum_congr rfl
    intro f _
    have := hlen f
    omega
  have hvconst : ∑ _ : V, (6 : ℕ) = Fintype.card V * 6 := by simp
  have hfconst : ∑ _ : F, (3 : ℕ) = Fintype.card F * 3 := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_degree B, hvconst] at hv
  rw [Finset.sum_add_distrib, hfconst, hfaces] at hf
  omega

/-- Euler's inequality and the upper bound on edge–face incidences already
supply the lower bound on total degree deficit needed in the charging proof. -/
theorem torso_euler_curvature_lower {V F : Type} [Fintype V] [Fintype F]
    (B : SimpleGraph V) (length : F → ℕ) (hlen : ∀ f, 3 ≤ length f)
    (heuler : edgeCount B + 2 ≤ Fintype.card V + Fintype.card F)
    (hfaces : ∑ f, length f ≤ 2 * edgeCount B) :
    12 + ∑ v, (degree B v - 6) + 2 * ∑ f, (length f - 3) ≤
      ∑ v, (6 - degree B v) := by
  have hv : ∑ v, ((6 - degree B v) + degree B v) =
      ∑ v, (6 + (degree B v - 6)) := by
    apply Finset.sum_congr rfl
    intro v _
    omega
  have hf : ∑ f, ((length f - 3) + 3) = ∑ f, length f := by
    apply Finset.sum_congr rfl
    intro f _
    have := hlen f
    omega
  have hvconst : ∑ _ : V, (6 : ℕ) = Fintype.card V * 6 := by simp
  have hfconst : ∑ _ : F, (3 : ℕ) = Fintype.card F * 3 := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_degree B, hvconst] at hv
  rw [Finset.sum_add_distrib, hfconst] at hf
  omega

private theorem sum_indicator_const {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (k : ℕ) :
    (∑ v, if v ∈ S then k else 0) = k * S.card := by
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

/-- A vertex pays one unit of positive curvature when its degree is at
least seven. Grid anchors outside the marked set give distinct units. -/
theorem grid_credit_lower_bound {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    (E K : Finset V) (hK : ∀ v ∈ K \ E, 7 ≤ degree B v) :
    K.card - E.card ≤ ∑ v ∈ univ \ E, (degree B v - 6) := by
  have hsub : K \ (K ∩ E) = K \ E := by ext v; simp
  have hsplit := card_sdiff_add_card_eq_card (show K ∩ E ⊆ K from inter_subset_left)
  rw [hsub] at hsplit
  have hcard : K.card - E.card ≤ (K \ E).card := by
    have hle := card_le_card (show K ∩ E ⊆ E from inter_subset_right)
    omega
  calc
    _ ≤ (K \ E).card := hcard
    _ = ∑ _v ∈ K \ E, 1 := by simp
    _ ≤ ∑ v ∈ K \ E, (degree B v - 6) := Finset.sum_le_sum (fun v hv => by have := hK v hv; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro v hv
      exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hv).2⟩)

/-- The charging step of Lemma 4.6. The face hypothesis gives the marked
vertex and its two distinct cyclic neighbours on each face meeting E. -/
theorem exists_unpaid_degree_five_of_euler_bounds {V F : Type} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F]
    (B : SimpleGraph V) (face : F → Finset V) (E : Finset V) (P : Finset F)
    (hface : ∀ f, 3 ≤ (face f).card)
    (hmin : ∀ v, 3 ≤ degree B v) (hmin' : ∀ v ∉ E, 4 ≤ degree B v)
    (hdeficit : ∀ v ∉ E, (∀ f ∈ P, v ∉ face f) → degree B v < 6 → degree B v = 5)
    (hthree : ∀ f, ((face f) ∩ E).Nonempty →
      3 ≤ ((face f) ∩ (E ∪ E.biUnion (fun v => (Set.toFinite (B.neighborSet v)).toFinset))).card)
    (heuler : edgeCount B + 2 ≤ Fintype.card V + Fintype.card F)
    (hcount : ∑ f, (face f).card ≤ 2 * edgeCount B)
    (hlarge : 9 * E.card + 6 * P.card < ∑ v ∈ univ \ E, (degree B v - 6)) :
    ∃ v ∉ E, (∀ f ∈ P, v ∉ face f) ∧ degree B v = 5 ∧
      ∀ f, v ∈ face f → (face f).card ≤ 5 ∧ Disjoint (face f) E := by
  classical
  let neighbors (x : V) := (Set.toFinite (B.neighborSet x)).toFinset
  let N := E.biUnion neighbors
  let covered := E ∪ N
  let pay (f : F) := if f ∈ P ∨ 6 ≤ (face f).card then face f else
    if ((face f) ∩ E).Nonempty then face f \ covered else ∅
  let rate (f : F) : ℕ := if f ∈ P then 2 else 1
  let deficit (v : V) : ℕ := 6 - degree B v
  let credit (v : V) : ℕ := degree B v - 6
  have hcurv : 12 + ∑ v, credit v + 2 * ∑ f, ((face f).card - 3) ≤ ∑ v, deficit v :=
    torso_euler_curvature_lower B (fun f => (face f).card) hface heuler hcount
  by_contra! hn
  have hpay (v : V) : deficit v ≤
      (if v ∈ E then 3 else 0) + (if v ∈ N then 1 else 0) +
        ∑ f, (if v ∈ pay f then rate f else 0) := by
    by_cases hv : v ∈ E
    · have h := hmin v
      simp only [hv, ite_true, deficit]
      omega
    by_cases hsel : ∃ f ∈ P, v ∈ face f
    · obtain ⟨f, hf, hfv⟩ := hsel
      have hp : v ∈ pay f := by simp [pay, hf, hfv]
      have h2 := single_le_sum (f := fun j : F => if v ∈ pay j then rate j else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ f)
      have hm := hmin' v hv
      simp only [hp, ite_true, show rate f = 2 by simp [rate, hf]] at h2
      simp only [hv, ite_false, zero_add, deficit]
      omega
    have hsel' : ∀ f ∈ P, v ∉ face f := fun f hf h => hsel ⟨f, hf, h⟩
    by_cases hdeg : degree B v < 6
    swap
    · have h : deficit v = 0 := by dsimp [deficit]; omega
      rw [h]
      exact Nat.zero_le _
    have h5 := hdeficit v hv hsel' hdeg
    by_cases hN : v ∈ N
    · simp [deficit, h5, hv, hN]
    have hbad := hn v hv hsel' h5
    obtain ⟨f, hf, hfail⟩ := hbad
    have hPF : f ∉ P := fun h => hsel' f h hf
    have hp : v ∈ pay f := by
      by_cases hl : 6 ≤ (face f).card
      · simp [pay, hl, hf]
      · have hdisjoint := hfail (by omega)
        have hnon := Finset.not_disjoint_iff_nonempty_inter.1 hdisjoint
        simp [pay, hPF, hl, hnon, hf, covered, hv, hN]
    have h1 := single_le_sum (f := fun j : F => if v ∈ pay j then rate j else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ f)
    simp only [hp, ite_true, show rate f = 1 by simp [rate, hPF]] at h1
    simpa [deficit, h5, hv, hN] using h1
  have htotal := Finset.sum_le_sum (fun v (_ : v ∈ univ) => hpay v)
  simp only [Finset.sum_add_distrib, sum_indicator_const] at htotal
  rw [Finset.sum_comm] at htotal
  simp only [sum_indicator_const] at htotal
  have hcost (f : F) :
      rate f * (pay f).card ≤ 2 * ((face f).card - 3) + (if f ∈ P then 6 else 0) := by
    have hm := hface f
    by_cases hf : f ∈ P
    · simp [rate, pay, hf]
      omega
    by_cases hl : 6 ≤ (face f).card
    · simp [rate, pay, hf, hl]
      omega
    by_cases hd : ((face f) ∩ E).Nonempty
    · have hr := hthree f hd
      have he : face f \ (face f ∩ covered) = face f \ covered := by ext v; simp
      have hsplit := Finset.card_sdiff_add_card_eq_card
        (show face f ∩ covered ⊆ face f from inter_subset_left)
      rw [he] at hsplit
      simp [rate, pay, hf, hl, hd]
      change 3 ≤ (face f ∩ covered).card at hr
      omega
    · simp [rate, pay, hf, hl, hd]
  have hcost' := Finset.sum_le_sum (fun f (_ : f ∈ univ) => hcost f)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator_const] at hcost'
  have hN : N.card ≤ ∑ v ∈ E, degree B v := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v _
    exact (Set.ncard_eq_toFinset_card (B.neighborSet v)).ge
  have hE : ∑ v ∈ E, degree B v ≤ 6 * E.card + ∑ v ∈ E, credit v := by
    have h := Finset.sum_le_sum (s := E) (fun v _ =>
      show degree B v ≤ 6 + credit v by dsimp [credit]; omega)
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using h
  have hcredit := Finset.sum_sdiff (f := credit) (subset_univ E)
  change 9 * E.card + 6 * P.card < ∑ v ∈ univ \ E, credit v at hlarge
  omega

/-- The charging step with the usual Euler and edge-incidence identities. -/
theorem exists_unpaid_degree_five {V F : Type} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F]
    (B : SimpleGraph V) (face : F → Finset V) (E : Finset V) (P : Finset F)
    (hface : ∀ f, 3 ≤ (face f).card)
    (hmin : ∀ v, 3 ≤ degree B v) (hmin' : ∀ v ∉ E, 4 ≤ degree B v)
    (hdeficit : ∀ v ∉ E, (∀ f ∈ P, v ∉ face f) → degree B v < 6 → degree B v = 5)
    (hthree : ∀ f, ((face f) ∩ E).Nonempty →
      3 ≤ ((face f) ∩ (E ∪ E.biUnion (fun v => (Set.toFinite (B.neighborSet v)).toFinset))).card)
    (heuler : Fintype.card V + Fintype.card F = edgeCount B + 2)
    (hcount : ∑ f, (face f).card = 2 * edgeCount B)
    (hlarge : 9 * E.card + 6 * P.card < ∑ v ∈ univ \ E, (degree B v - 6)) :
    ∃ v ∉ E, (∀ f ∈ P, v ∉ face f) ∧ degree B v = 5 ∧
      ∀ f, v ∈ face f → (face f).card ≤ 5 ∧ Disjoint (face f) E :=
  exists_unpaid_degree_five_of_euler_bounds B face E P hface hmin hmin' hdeficit hthree
    heuler.ge hcount.le hlarge

end Paper2.HighTangle
