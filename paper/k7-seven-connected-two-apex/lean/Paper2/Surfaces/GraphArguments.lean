module

public import Paper2.Elementary

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- The Hegde–Thomas definition uses the edge counts of the induced sides. -/
def WeaklyFourConnected [Finite V] (G : SimpleGraph V) : Prop :=
  IsKConnected 3 G ∧ 5 ≤ order V ∧
  ∀ A B : Set V, A ∪ B = univ → (A ∩ B).ncard ≤ 3 →
    (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) →
    edgeCount (G.induce A) ≤ 4 ∨ edgeCount (G.induce B) ≤ 4

theorem weaklyFourConnected_of_four [Finite V] (h : IsKConnected 4 G) :
    WeaklyFourConnected G := by
  refine ⟨⟨by have := h.1; omega, ?_⟩, h.1, ?_⟩
  · intro A B hA hB hd hn
    exact le_trans (by decide : 3 ≤ 4) (h.2 A B hA hB hd hn)
  · intro A B hcover hcard hn
    have hsmall : ∀ S : Set V, S.ncard ≤ 3 → edgeCount (G.induce S) ≤ 4 := by
      intro S hS
      classical
      have hfin := Fintype.ofFinite S
      have hnS : Fintype.card S ≤ 3 := by simpa [Set.fintypeCard_eq_ncard] using hS
      have hdegree : ∀ v : S, degree (G.induce S) v ≤ 2 := by
        intro v
        have hv := degree_le (G.induce S) v
        rw [order, Nat.card_eq_fintype_card] at hv
        omega
      have hsum : (∑ v : S, degree (G.induce S) v) ≤ ∑ _ : S, 2 :=
        Finset.sum_le_sum (fun v _ => hdegree v)
      rw [sum_degree] at hsum
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      omega
    by_cases hA : (A \ B).Nonempty
    · by_cases hB : (B \ A).Nonempty
      · have hd : Disjoint (A \ B) (B \ A) :=
          Set.disjoint_left.2 (fun _ ha hb => ha.2 hb.1)
        have hsep : ((A \ B) ∪ (B \ A))ᶜ = A ∩ B := by
          ext x
          have hx : x ∈ A ∨ x ∈ B := by
            have hm : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
            exact hm
          simp only [mem_compl_iff, mem_union, mem_sdiff, mem_inter_iff]
          tauto
        have h4 := h.2 _ _ hA hB hd hn
        rw [hsep] at h4
        omega
      · right
        apply hsmall
        have hBA : B ⊆ A := fun _ hb => not_not.mp (fun ha => hB ⟨_, hb, ha⟩)
        simpa [inter_eq_right.mpr hBA] using hcard
    · left
      apply hsmall
      have hAB : A ⊆ B := fun _ ha => not_not.mp (fun hb => hA ⟨_, ha, hb⟩)
      simpa [inter_eq_left.mpr hAB] using hcard

theorem minDegree_of_connected [Finite V] {k : ℕ} (h : IsKConnected k G) :
    MinDegree G k := by
  intro v
  by_contra! hv
  let S : Set V := insert v (G.neighborSet v)
  have hS : S.ncard < order V := by
    have hle := Set.ncard_insert_le v (G.neighborSet v)
    unfold degree at hv
    dsimp [S]
    have horder := h.1
    omega
  have hnonempty : Sᶜ.Nonempty := by
    rw [← Set.ncard_pos, Set.ncard_compl]
    exact Nat.sub_pos_of_lt hS
  have hdisj : Disjoint ({v} : Set V) Sᶜ :=
    Set.disjoint_left.2 (fun _ hx hy => hy (Or.inl hx))
  have hnot : ∀ a ∈ ({v} : Set V), ∀ b ∈ Sᶜ, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain rfl : a = v := ha
    exact hb (Or.inr hab)
  have hsep := h.2 _ _ (singleton_nonempty v) hnonempty hdisj hnot
  have heq : (({v} : Set V) ∪ Sᶜ)ᶜ = G.neighborSet v := by
    ext x
    change (¬ (x = v ∨ ¬ (x = v ∨ G.Adj v x))) ↔ G.Adj v x
    constructor
    · intro hx
      by_contra hn
      exact hx (Or.inr (fun h' => h'.elim (fun he => hx (Or.inl he)) hn))
    · intro hx
      rintro (rfl | hn)
      · exact G.irrefl hx
      · exact hn (Or.inr hx)
  rw [heq] at hsep
  exact (not_le_of_gt hv) hsep

theorem weaklyFourConnected_of_seven [Finite V] (h : IsSevenConnected G) :
    WeaklyFourConnected G := by
  apply weaklyFourConnected_of_four
  exact ⟨(by decide : 4 < 7).trans h.1,
    fun A B hA hB hd hn => (by decide : 4 ≤ 7).trans (h.2 A B hA hB hd hn)⟩

theorem not_minDegree_seven_of_edgeBound [Finite V] (hV : 0 < order V)
    (hEuler : edgeCount G ≤ 3 * order V) : ¬ MinDegree G 7 := by
  intro hmin
  have hdeg := edges_ge_of_minDegree hmin
  omega

/-- Relative to an existing clique model, one new bag completes a bigger clique
as soon as it is connected, disjoint and touches all existing bags. -/
def extendClique {k : ℕ} (M : MinorModel (clique k) G) (S : Set V)
    (hS : (G.induce S).Connected) (hsep : ∀ i, Disjoint (M.bag i) S)
    (hcontacts : ∀ i, ∃ u ∈ M.bag i, ∃ v ∈ S, G.Adj u v) :
    MinorModel (clique (k + 1)) G where
  bag := Fin.lastCases S M.bag
  connected := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      change (G.induce (Fin.lastCases (motive := fun _ => Set V) S M.bag (Fin.last k))).Connected
      rw [Fin.lastCases_last]
      exact hS
    | cast i =>
      change (G.induce (Fin.lastCases (motive := fun _ => Set V) S M.bag i.castSucc)).Connected
      rw [Fin.lastCases_castSucc]
      exact M.connected i
  disjoint := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro h
      exact (h rfl).elim
    · intro _
      simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using (hsep j').symm
    · intro _
      simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hsep i'
    · intro h
      simpa only [Fin.lastCases_castSucc] using M.disjoint (fun he => h (congrArg Fin.castSucc he))
  contact := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro h
      exact (h rfl).elim
    · intro _
      obtain ⟨u, hu, v, hv, huv⟩ := hcontacts j'
      simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using (show ∃ v ∈ S, ∃ u ∈ M.bag j', G.Adj v u from ⟨v, hv, u, hu, huv.symm⟩)
    · intro _
      simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hcontacts i'
    · intro h
      simpa only [Fin.lastCases_castSucc] using M.contact (show (clique k).Adj i' j' from fun he => h (congrArg Fin.castSucc he))

private theorem single_connected (x : V) : (G.induce {x}).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨x, rfl⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain rfl : y = x := hy
  exact Reachable.rfl

/-- Adding a vertex adjacent to six roots gives the first projective-plane
clique completion used in Proposition 3.6. -/
theorem k7_of_rooted_six (M : MinorModel (clique 6) G) (root : Fin 6 → V) (a : V)
    (hin : ∀ i, root i ∈ M.bag i) (hout : ∀ i, a ∉ M.bag i)
    (hcontact : ∀ i, G.Adj (root i) a) : HasK7Minor G := by
  exact ⟨extendClique M {a} (single_connected a)
    (fun i => Set.disjoint_left.2 (fun v hv h => hout i (show a ∈ M.bag i from h ▸ hv)))
    (fun i => ⟨root i, hin i, a, rfl, hcontact i⟩)⟩

/-- Two apices adjacent to five roots and to a sixth vertex outside the model
yield a complete minor. The sixth vertex is assigned to the first apex. -/
theorem k7_of_rooted_five (M : MinorModel (clique 5) G) (root : Fin 5 → V)
    (a b reserve : V) (hin : ∀ i, root i ∈ M.bag i)
    (hout : ∀ i, a ∉ M.bag i ∧ b ∉ M.bag i ∧ reserve ∉ M.bag i)
    (hcontact : ∀ i, G.Adj (root i) a ∧ G.Adj (root i) b)
    (ha : G.Adj a reserve) (hb : G.Adj reserve b) (hab : a ≠ b) :
    HasK7Minor G := by
  have hpair : (G.induce ({a, reserve} : Set V)).Connected := by
    refine (connected_iff_exists_forall_reachable _).2 ⟨⟨a, Or.inl rfl⟩, ?_⟩
    rintro ⟨v, hv⟩
    rcases hv with rfl | hv
    · exact Reachable.rfl
    · obtain rfl : v = reserve := hv
      exact Adj.reachable ha
  have hdisj : ∀ i, Disjoint (M.bag i) {a, reserve} := by
    intro i
    refine Set.disjoint_left.2 (fun v hv hv' => ?_)
    rcases hv' with rfl | hv'
    · exact (hout i).1 hv
    · obtain rfl : v = reserve := hv'
      exact (hout i).2.2 hv
  let M' := extendClique M {a, reserve} hpair hdisj
    (fun i => ⟨root i, hin i, a, Or.inl rfl, (hcontact i).1⟩)
  have hbout : ∀ i, b ∉ M'.bag i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hn : b ∉ ({a, reserve} : Set V) := by
        rintro (he | he)
        · exact hab he.symm
        · exact hb.ne he.symm
      change b ∉ Fin.lastCases (motive := fun _ => Set V) {a, reserve} M.bag (Fin.last 5)
      rwa [Fin.lastCases_last]
    · simpa [M', extendClique, Fin.lastCases_last, Fin.lastCases_castSucc] using (hout j).2.1
  have hbcontact : ∀ i, ∃ u ∈ M'.bag i, ∃ v ∈ ({b} : Set V), G.Adj u v := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨reserve, ?_, b, rfl, hb⟩
      change reserve ∈ Fin.lastCases (motive := fun _ => Set V) {a, reserve} M.bag (Fin.last 5)
      rw [Fin.lastCases_last]
      exact Or.inr rfl
    · refine ⟨root j, ?_, b, rfl, (hcontact j).2⟩
      simpa [M', extendClique, Fin.lastCases_last, Fin.lastCases_castSucc] using hin j
  exact ⟨extendClique M' {b} (single_connected b)
    (fun i => Set.disjoint_left.2 (fun v hv h => hbout i (show b ∈ M'.bag i from h ▸ hv)))
    hbcontact⟩

end Paper2.Surfaces
