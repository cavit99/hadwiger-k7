module

public import Paper2.PlanarK33Subdivision
import Mathlib.Data.Fin.VecNotation

/-! The six-cycle and its three opposite chords as a literal K₃,₃. -/

@[expose] public section

namespace Paper2

open SimpleGraph

namespace K33Subdivision

def hexStart : Fin 9 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 1, 2]

def hexFinish : Fin 9 → Fin 6 := ![1, 2, 3, 4, 5, 0, 3, 4, 5]

private def edge (i j : Fin 3) : Fin 9 :=
  ![![0, 6, 5], ![1, 2, 8], ![7, 3, 4]] i j

private def even (i : Fin 3) : Fin 6 := ![0, 2, 4] i

private def odd (i : Fin 3) : Fin 6 := ![1, 3, 5] i

private theorem edge_injective : Function.Injective (fun p : Fin 3 × Fin 3 => edge p.1 p.2) := by
  decide

private theorem even_odd_injective : Function.Injective (Sum.elim even odd) := by decide

private theorem edge_ends (i j : Fin 3) :
    (hexStart (edge i j) = even i ∧ hexFinish (edge i j) = odd j) ∨
      (hexStart (edge i j) = odd j ∧ hexFinish (edge i j) = even i) := by
  have all : ∀ i j : Fin 3, (hexStart (edge i j) = even i ∧ hexFinish (edge i j) = odd j) ∨
      (hexStart (edge i j) = odd j ∧ hexFinish (edge i j) = even i) := by decide
  exact all i j

/-- A six-cycle of internally disjoint arcs and its three opposite
chords, listed as edges zero through five and six through eight. -/
theorem exists_of_hexagon_in {V : Type} {G : SimpleGraph V} (v : Fin 6 ↪ V)
    (P : ∀ e : Fin 9, G.Walk (v (hexStart e)) (v (hexFinish e))) (path : ∀ e, (P e).IsPath)
    (shared : ∀ ⦃e f⦄, e ≠ f → ∀ x ∈ (P e).support, x ∈ (P f).support →
      ∃ a : Fin 6, x = v a ∧ (a = hexStart e ∨ a = hexFinish e) ∧ (a = hexStart f ∨ a = hexFinish f))
    (A : Set V) (inside : ∀ e, walkVertices (P e) ⊆ A) :
    ∃ S : K33Subdivision G, ∀ i j, walkVertices (S.walk i j) ⊆ A := by
  classical
  let feet : (Fin 3 ⊕ Fin 3) ↪ V := ⟨v ∘ Sum.elim even odd, v.injective.comp even_odd_injective⟩
  have walks (i j : Fin 3) : ∃ p : G.Walk (feet (.inl i)) (feet (.inr j)), p.IsPath ∧
      ∀ x, x ∈ p.support ↔ x ∈ (P (edge i j)).support := by
    rcases edge_ends i j with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact ⟨(P (edge i j)).copy (congrArg v h₀) (congrArg v h₁),
        by simpa using path (edge i j), by simp⟩
    · exact ⟨(P (edge i j)).reverse.copy (congrArg v h₁) (congrArg v h₀),
        by simpa using (path (edge i j)).reverse, by simp⟩
  choose p hp using walks
  refine ⟨⟨feet, p, fun i j => (hp i j).1, ?_⟩, ?_⟩
  swap
  · exact fun i j x hx => inside (edge i j) ((hp i j).2 x |>.mp hx)
  intro i j k l h x hx hy
  obtain ⟨a, ha, he, hf⟩ := shared (edge_injective.ne h) x ((hp i j).2 x |>.mp hx) ((hp k l).2 x |>.mp hy)
  have first : a = even i ∨ a = odd j := by
    rcases edge_ends i j with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · simpa only [h₀, h₁] using he
    · exact (by simpa only [h₀, h₁] using he : a = odd j ∨ a = even i).symm
  have second : a = even k ∨ a = odd l := by
    rcases edge_ends k l with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · simpa only [h₀, h₁] using hf
    · exact (by simpa only [h₀, h₁] using hf : a = odd l ∨ a = even k).symm
  rcases first with hi | hj <;> rcases second with hk | hl
  · have eq : (Sum.inl i : Fin 3 ⊕ Fin 3) = Sum.inl k := even_odd_injective (hi.symm.trans hk)
    exact Or.inl ⟨Sum.inl.inj eq, ha.trans (congrArg v hi)⟩
  · have eq : (Sum.inl i : Fin 3 ⊕ Fin 3) = Sum.inr l := even_odd_injective (hi.symm.trans hl)
    cases eq
  · have eq : (Sum.inr j : Fin 3 ⊕ Fin 3) = Sum.inl k := even_odd_injective (hj.symm.trans hk)
    cases eq
  · have eq : (Sum.inr j : Fin 3 ⊕ Fin 3) = Sum.inr l := even_odd_injective (hj.symm.trans hl)
    exact Or.inr ⟨Sum.inr.inj eq, ha.trans (congrArg v hj)⟩


theorem exists_of_hexagon {V : Type} {G : SimpleGraph V} (v : Fin 6 ↪ V)
    (P : ∀ e : Fin 9, G.Walk (v (hexStart e)) (v (hexFinish e))) (path : ∀ e, (P e).IsPath)
    (shared : ∀ ⦃e f⦄, e ≠ f → ∀ x ∈ (P e).support, x ∈ (P f).support →
      ∃ a : Fin 6, x = v a ∧ (a = hexStart e ∨ a = hexFinish e) ∧ (a = hexStart f ∨ a = hexFinish f)) :
    Nonempty (K33Subdivision G) := by
  obtain ⟨S, _⟩ := exists_of_hexagon_in v P path (fun {_ _} h => shared h) Set.univ (fun _ => Set.subset_univ _)
  exact ⟨S⟩

end K33Subdivision

end Paper2
