import SevenColour.EightTransfer

namespace SevenColour.Eight
open scoped Classical
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

variable {G : Graph} {A B D R : Finset (Fin G.n)}

def Expands (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  ∀ Z ⊆ A, Z.Nonempty → 8 ≤ (G.boundary Z).card

theorem dichotomy (conn : KConnected 7 G) (sep : G.Separated A B) (b : B.Nonempty) :
    Expands G A ∨ ∃ E, MaxSide G A E := by
  by_cases ex : ∃ E ⊆ A, SevenSide G E
  · exact Or.inr (maximal_side ex)
  left
  intro Z sub ne
  have s : G.Separated Z B := ⟨sep.1.mono_left sub,fun x m => sep.2 x (sub m)⟩
  have low := conn.2 Z B ne b s
  have diff : (G.boundary Z).card ≠ 7 := fun eq => ex ⟨Z,sub,ne,eq,B,b,s⟩
  omega

noncomputable def weight (G : Graph) (A : Finset (Fin G.n)) (x : Fin G.n) : ℤ :=
  (nbr G.graph A x).card

theorem weight_pos (s : Shore G D A) (ne : A.Nonempty) (exp : Expands G A)
    {x} (m : x ∈ D) : 1 ≤ weight G A x := by
  have eq := eq_of_subset_of_card_le s.boundary (s.eight.trans_le (exp A (Subset.refl _) ne))
  obtain ⟨_,u,a,e⟩ := (mem_vertexBoundary _ _ _).mp (show x ∈ G.boundary A from eq.symm ▸ m)
  have pos : 0 < (nbr G.graph A x).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨a,e.symm⟩⟩
  unfold weight
  omega

theorem density_lower (facts : InitialBounds G) (s : Shore G D A) (R : Finset (Fin G.n)) :
    (A.card : ℤ) - 1 + 2 * (∑ i ∈ R, weight G A i) - (∑ i ∈ D, weight G A i) ≤
      twiceDensity G.graph A R := by
  classical
  have eq (x) (m : x ∈ A) : G.deg x =
      (nbr G.graph A x).card + (nbr G.graph D x).card := by
    have e : G.neighbours x = nbr G.graph A x ∪ nbr G.graph D x := by
      ext y
      rw [mem_neighbours,mem_union,nbr,nbr,mem_filter,mem_filter]
      exact ⟨fun h => (mem_union.mp (s.closed m h)).imp (fun a => ⟨a,h⟩) (fun d => ⟨d,h⟩),
        fun h => h.elim And.right And.right⟩
    have dis : Disjoint (nbr G.graph A x) (nbr G.graph D x) :=
      s.apart.mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_neighbours,e,card_union_of_disjoint dis]
  have b := degree_sum_lower facts A
  rw [sum_congr rfl eq,sum_add_distrib,swap_count _ A D] at b
  unfold twiceDensity weight
  rw [← Nat.cast_sum,← Nat.cast_sum]
  omega

/-- A single slack of one on each shore is harmless, even when both
are being used simultaneously. -/
theorem supply_dense (dv : RootedTargets) (facts : InitialBounds G)
    (s : Shore G D A) (exp : Expands G A) (sub : R ⊆ D) {k : ℕ}
    (cap : k = 6 ∨ k = 8)
    (bound : (k : ℤ) + 1 ≤ (A.card : ℤ) - 1 + 2 * (∑ i ∈ R, weight G A i) -
      (∑ i ∈ D, weight G A i)) : Supplies G A R k := by
  intro r eq T small
  subst R
  have dis := s.apart.mono_right sub
  have less : (G.boundary A \ rootSet r).card ≤ 3 := by
    have a := card_le_card (sdiff_subset_sdiff s.boundary (Subset.refl (rootSet r)))
    rw [card_sdiff sub,s.eight,roots_card] at a
    exact a
  have b := bound.trans (density_lower facts s (rootSet r))
  rw [density_restrict G A _ dis] at b
  apply contacts_after_omission dv dis less exp T
  unfold Allowed
  omega

/-- Degree sum bound for any pair, using p ≥ 3. -/
theorem pair_degree (facts : CountFacts G) {x y : Fin G.n} (ne : x ≠ y) :
    G.deg x + G.deg y + 17 ≤ G.n := by
  let D : Finset (Fin G.n) := {x,y}
  have card : D.card = 2 := by simp [D,ne]
  have total := card_add_card_compl D
  rw [card,Fintype.card_fin] at total
  have hand : (∑ v : Fin G.n, G.deg v) = 2 * G.edges := G.graph.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl D] at hand
  have add : (∑ v ∈ D, G.deg v) = G.deg x + G.deg y := by simp [D,ne]
  rw [add] at hand
  have low := degree_sum_lower facts.initial Dᶜ
  have eq := slack_eq facts.toSevenCutFacts
  have big := facts.three
  omega

#print axioms supply_dense
#print axioms pair_degree

theorem weight_split (dis : Disjoint A B) (x : Fin G.n) :
    weight G A x + weight G B x ≤ G.deg x := by
  have sep : Disjoint (nbr G.graph A x) (nbr G.graph B x) :=
    dis.mono (filter_subset _ _) (filter_subset _ _)
  have sub : nbr G.graph A x ∪ nbr G.graph B x ⊆ G.neighbours x := by
    intro y m
    apply (mem_neighbours _ _ _).mpr
    exact (mem_union.mp m).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  have count := card_le_card sub
  rw [card_union_of_disjoint sep,card_neighbours] at count
  unfold weight
  omega

theorem four_signs (a b r s h k n : ℤ) (la : 11 ≤ a) (lb : 11 ≤ b)
    (total : n - 6 ≤ a + b)
    (r₁ : r + s ≤ n - 21) (r₂ : -r - s ≤ n - 21)
    (h₁ : h - k ≤ n - 21) (h₂ : k - h ≤ n - 21)
    :
    (7 ≤ a + r + h ∧ 9 ≤ b - s + k) ∨
    (7 ≤ a + r - h ∧ 9 ≤ b - s - k) ∨
    (7 ≤ a - r + h ∧ 9 ≤ b + s + k) ∨
    (7 ≤ a - r - h ∧ 9 ≤ b + s - k) := by
  omega

#print axioms four_signs
end SevenColour.Eight
