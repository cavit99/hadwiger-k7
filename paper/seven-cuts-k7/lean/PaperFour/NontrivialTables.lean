import PaperFour.DenseBranch
import PaperFour.ComplementTables

namespace PaperFour.NontrivialTables
open C21 C21.Graph Finset
open scoped Classical
private theorem nontrivial_tables_input (G : Graph) (T : Finset (Fin G.n))
    (hcrit : G.Critical) (hconn : KConnected 7 G) (hT : T.card = 7)
    (hcut : PaperFour.Cut G T) (hno : ∀ x, G.neighbours x ≠ T)
    (htwo : ∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T,
      Within G.graph (fun z => z ∉ T) a b ∨
        Within G.graph (fun z => z ∉ T) a c ∨
        Within G.graph (fun z => z ∉ T) b c)
    (htriple : ¬ (∃ I ⊆ T, I.card = 3 ∧
      G.graph.IsIndepSet (↑I : Set (Fin G.n)))) :
    ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧
      (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧
      (∀ i j k, G.graphᶜ.Adj (t i) (t j) →
        G.graphᶜ.Adj (t j) (t k) → ¬ G.graphᶜ.Adj (t k) (t i)) ∧
      (∀ I : Finset (Fin 7),
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.graphᶜ.Adj (t i) (t j)) →
          I.card ≤ 4) := by
  classical
  obtain ⟨htriangle, hindep⟩ :=
    PaperFour.DenseBranch.dense_branch G T hcrit hconn hT hcut hno htwo htriple
  have hcard : Fintype.card ↥T = 7 := by
    simpa only [Fintype.card_coe] using hT
  let e : Fin 7 ≃ ↥T := (Fintype.equivFinOfCardEq hcard).symm
  let t : Fin 7 → Fin G.n := fun i => (e i).val
  have htinj : Function.Injective t := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have htmem (x : Fin G.n) : x ∈ T ↔ ∃ i, t i = x := by
    constructor
    · intro hx
      let y : ↥T := ⟨x, hx⟩
      exact ⟨e.symm y, congrArg Subtype.val (e.apply_symm_apply y)⟩
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact (e i).property
  refine ⟨t, htinj, htmem, ?_, ?_⟩
  · intro i j k
    exact htriangle (t i) (e i).property (t j) (e j).property (t k) (e k).property
  · intro I hI
    let f : Fin 7 ↪ Fin G.n := ⟨t, htinj⟩
    have hsub : I.map f ⊆ T := by
      intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      exact (htmem x).2 ⟨i, hi⟩
    have hmap : G.graphᶜ.IsIndepSet (↑(I.map f) : Set (Fin G.n)) := by
      intro x hx y hy hxy
      change x ∈ I.map f at hx
      change y ∈ I.map f at hy
      obtain ⟨i, hi, hix⟩ := Finset.mem_map.mp hx
      obtain ⟨j, hj, hjy⟩ := Finset.mem_map.mp hy
      have hij : i ≠ j := by
        intro h
        exact hxy (hix.symm.trans ((congrArg (fun k => f k) h).trans hjy))
      rw [← hix, ← hjy]
      exact hI i hi j hj hij
    simpa only [Finset.card_map] using hindep (I.map f) hsub hmap
private theorem nontrivial_tables_relabel
    (G : Graph) (T : Finset (Fin G.n))
    (tables : List (List (Fin 7 × Fin 7)))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hmem : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (hclass : ∃ p : Fin 7 → Fin 7, Function.Injective p ∧
      ((∀ i j, G.graphᶜ.Adj (t (p i)) (t (p j)) ↔ i + 1 = j ∨ j + 1 = i) ∨
        ∃ E ∈ tables,
          let f := fun x y : Fin 7 => (E.contains (x, y) || E.contains (y, x)) = true
          ∀ i j : Fin 7, f i j ↔ G.graphᶜ.Adj (t (p i)) (t (p j)))) :
    ∃ u : Fin 7 → Fin G.n, Function.Injective u ∧
      (∀ x, x ∈ T ↔ ∃ i, u i = x) ∧
      ((∀ i j, G.graphᶜ.Adj (u i) (u j) ↔ i + 1 = j ∨ j + 1 = i) ∨
        ∃ E ∈ tables,
          let f := fun x y : Fin 7 => (E.contains (x, y) || E.contains (y, x)) = true
          ∀ i j : Fin 7, f i j ↔ G.graphᶜ.Adj (u i) (u j)) := by
  obtain ⟨p, hp, hcases⟩ := hclass
  have hs : Function.Surjective p := Finite.surjective_of_injective hp
  refine ⟨fun i => t (p i), ht.comp hp, ?_, hcases⟩
  intro x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := (hmem x).mp hx
    obtain ⟨i, hi⟩ := hs j
    exact ⟨i, (congrArg t hi).trans hj⟩
  · rintro ⟨i, hi⟩
    exact (hmem x).mpr ⟨p i, hi⟩
theorem nontrivial_tables : ∀ (G : Graph) (T : Finset (Fin G.n)), G.Critical → KConnected 7 G → T.card = 7 →
    PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) →
    (∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨
      Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c) →
    ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) →
∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ ((∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) ∨ ∃ E ∈ (([([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))]) ++ ([([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))])), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graphᶜ.Adj (t i) (t j)) := by
  intro G T hc hk hT hcut hn hw ht
  obtain ⟨tri, ind⟩ := PaperFour.DenseBranch.dense_branch G T hc hk hT hcut hn hw ht
  exact PaperFour.ComplementTables.complement_tables G T hT tri ind

end PaperFour.NontrivialTables

#print axioms PaperFour.NontrivialTables.nontrivial_tables
