import SevenColour.EndCount

/-! The contraction in (7). Keep the ambient type for the root labels,
but isolate the absorbed vertex and remove it from the interior. -/

namespace SevenColour.EndCount

open Finset
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Merge z into v. The old name z is isolated. -/
def merge (v z : V) : SimpleGraph V where
  Adj x y := x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
    (G.Adj x y ∨ (x = v ∧ G.Adj z y) ∨ (y = v ∧ G.Adj z x))
  symm := by
    rintro x y ⟨a,b,n,h⟩
    refine ⟨b,a,n.symm,?_⟩
    rcases h with e | m | m
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr m)
    · exact Or.inr (Or.inl m)
  loopless := fun _ h => h.2.2.1 rfl

private theorem remove_first (A B : Finset V) (x : V) (hx : x ∈ A) :
    (∑ u ∈ A.erase x, (nbr G B u).card) + (nbr G B x).card =
      ∑ u ∈ A, (nbr G B u).card :=
  sum_erase_add _ _ hx

private theorem remove_second (A B : Finset V) (x : V) (hx : x ∈ B) :
    (∑ u ∈ A, (nbr G (B.erase x) u).card) + (nbr G A x).card =
      ∑ u ∈ A, (nbr G B u).card := by
  rw [swap_count G A (B.erase x), swap_count G A B]
  exact remove_first G B A x hx

private theorem delete_interior (E K : Finset V) (z : V) (hz : z ∈ E) :
    twiceDensity G (E.erase z) K = twiceDensity G E K + 8 -
      2 * ((nbr G E z).card : ℤ) - 2 * ((nbr G K z).card : ℤ) := by
  have a := remove_first G E E z hz
  have b := remove_second G (E.erase z) E z hz
  have eq : nbr G (E.erase z) z = nbr G E z := by
    ext x
    simp only [nbr, mem_filter, mem_erase]
    exact ⟨fun t => ⟨t.1.2,t.2⟩,fun t => ⟨⟨t.2.ne.symm,t.1⟩,t.2⟩⟩
  rw [eq] at b
  have c := remove_second G K E z hz
  have d := card_erase_add_one hz
  unfold twiceDensity
  omega

private theorem other_nbr (A : Finset V) (v z x : V) (va : v ∉ A) (za : z ∉ A)
    (xv : x ≠ v) (xz : x ≠ z) : nbr (merge G v z) A x = nbr G A x := by
  ext y
  simp only [nbr,mem_filter]
  refine and_congr_right fun hy => ?_
  have yv : y ≠ v := ne_of_mem_of_not_mem hy va
  have yz : y ≠ z := ne_of_mem_of_not_mem hy za
  constructor
  · rintro ⟨_,_,_,a | ⟨b,_⟩ | ⟨b,_⟩⟩
    · exact a
    · exact (xv b).elim
    · exact (yv b).elim
  · exact fun a => ⟨xz,yz,a.ne,Or.inl a⟩

private theorem merged_nbr (A : Finset V) (v z : V) (va : v ∉ A) (za : z ∉ A)
    (vz : v ≠ z) : nbr (merge G v z) A v = nbr G A v ∪ nbr G A z := by
  ext y
  by_cases hy : y ∈ A
  · have yv : y ≠ v := ne_of_mem_of_not_mem hy va
    have yz : y ≠ z := ne_of_mem_of_not_mem hy za
    simp [nbr, merge, hy, vz, yv, yz, yv.symm]
  · simp [nbr, hy]

/-- Exact density change for a merge, including duplicates. -/
theorem merge_density (E K : Finset V) (v z : V) (sep : Disjoint E K)
    (hv : v ∈ K) (hz : z ∈ E) (adj : G.Adj v z) :
    twiceDensity (merge G v z) (E.erase z) K =
      twiceDensity G E K + 2 * gain G E K v z := by
  let A := E.erase z
  have ve : v ∉ E := fun a => disjoint_left.mp sep a hv
  have va : v ∉ A := fun a => ve (mem_erase.mp a).2
  have za : z ∉ A := by simp [A]
  have zk : z ∉ K := fun a => disjoint_left.mp sep hz a
  have inside :
      (∑ u ∈ A, (nbr (merge G v z) A u).card) = ∑ u ∈ A, (nbr G A u).card := by
    refine sum_congr rfl fun u hu => ?_
    rw [other_nbr G A v z u va za (ne_of_mem_of_not_mem hu va) (ne_of_mem_of_not_mem hu za)]
  have outside :
      (∑ u ∈ K.erase v, (nbr (merge G v z) A u).card) =
      ∑ u ∈ K.erase v, (nbr G A u).card := by
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨uv,ku⟩ := mem_erase.mp hu
    rw [other_nbr G A v z u va za uv (ne_of_mem_of_not_mem ku zk)]
  have merged := remove_first (merge G v z) K A v hv
  rw [outside, merged_nbr G A v z va za adj.ne] at merged
  have orig := remove_first G K A v hv
  have un := card_union_add_card_inter (nbr G A v) (nbr G A z)
  have eq : nbr G A z = nbr G E z := by
    ext x
    simp only [A, nbr, mem_filter, mem_erase]
    exact ⟨fun t => ⟨t.1.2,t.2⟩,fun t => ⟨⟨t.2.ne.symm,t.1⟩,t.2⟩⟩
  have dup : nbr G A v ∩ nbr G A z = nbr G E v ∩ nbr G E z := by
    ext x
    simp only [A, nbr, mem_filter, mem_inter, mem_erase]
    exact ⟨fun t => ⟨⟨t.1.1.2,t.1.2⟩,t.2.1.2,t.2.2⟩,
      fun t => ⟨⟨⟨t.2.2.ne.symm,t.1.1⟩,t.1.2⟩,⟨t.2.2.ne.symm,t.2.1⟩,t.2.2⟩⟩
  rw [dup, eq] at un
  rw [eq] at merged
  have del := delete_interior G E K z hz
  change twiceDensity G A K = _ at del
  change twiceDensity (merge G v z) A K = _
  unfold twiceDensity at del ⊢
  unfold gain
  omega

/-- The doubled count is always even. No parity input is required. -/
theorem density_integral (E K : Finset V) : ∃ ρ : ℤ, twiceDensity G E K = 2 * ρ := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp [twiceDensity, nbr]
  | @insert z E hz ih =>
    obtain ⟨ρ,hρ⟩ := ih
    have eq := delete_interior G (insert z E) K z (mem_insert_self _ _)
    rw [erase_insert hz] at eq
    refine ⟨ρ - 4 + ((nbr G (insert z E) z).card : ℤ) + (nbr G K z).card, ?_⟩
    omega

/-- Under the local conditions of §2, either the threshold is met already
or an actual edge contraction reaches it. In doubled units it is ten. -/
theorem end_merge (E K : Finset V) (r t : V)
    (five : K.card = 5) (sep : Disjoint E K)
    (rt : r ≠ t) (re : r ∉ E) (te : t ∉ E) (rk : r ∉ K) (tk : t ∉ K)
    (connected : ∀ A ⊆ E, A.Nonempty → A ≠ E →
      ∃ c ∈ A, ∃ z ∈ E, z ∉ A ∧ G.Adj c z)
    (eight : ∀ x ∈ E, 8 ≤ (nbr G (E ∪ K ∪ {r,t}) x).card)
    (degrees : ∃ w : V, ∀ c ∈ E, c ≠ w → 9 ≤ (nbr G (E ∪ K ∪ {r,t}) c).card)
    (cap : ∀ c ∈ E, ∀ d ∈ E, G.Adj c d →
      ∀ A : Finset V, (∀ a ∈ A, G.Adj c a ∧ G.Adj d a) → A.card ≤ 4)
    (limit : TripleLimit G E r t)
    (expand : ∀ J ⊆ K, J.Nonempty → J.card + 1 ≤ (hit G E J).card) :
    10 ≤ twiceDensity G E K ∨
      ∃ v ∈ K, ∃ z ∈ E, G.Adj v z ∧ 10 ≤ twiceDensity (merge G v z) (E.erase z) K := by
  obtain ⟨ρ,density⟩ := density_integral G E K
  rcases end_choice G E K r t ρ five sep rt re te rk tk connected eight degrees cap limit
      expand density with done | ⟨v,hv,z,hz,adj,bound⟩
  · left
    omega
  · right
    refine ⟨v,hv,z,hz,adj,?_⟩
    rw [merge_density G E K v z sep hv hz adj]
    omega

#print axioms end_merge

end SevenColour.EndCount
