import Mathlib.Data.Set.Card
import Mathlib.Data.Finite.Card
import Mathlib.Logic.Relation

/-! Edge-labelled multigraphs with a common finite label type. -/

namespace BipartiteContractibility

universe u v

/-- Different labels may have the same endpoints. An absent label is a matroid loop. -/
structure LabelledGraph (E : Type u) (V : Type v) where
  ends : E → Option (V × V)

namespace LabelledGraph

variable {E : Type u} {V : Type v} (M : LabelledGraph E V)

/-- An unoriented step whose label belongs to the given set. -/
def step (X : Set E) (u v : V) : Prop :=
  ∃ e ∈ X, M.ends e = some (u, v) ∨ M.ends e = some (v, u)

/-- Connectivity of the spanning subgraph on the given labels. -/
def Reach (X : Set E) : V → V → Prop := Relation.EqvGen (M.step X)

def componentSetoid (X : Set E) : Setoid V where
  r := M.Reach X
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h k => Relation.EqvGen.trans _ _ _ h k⟩

theorem reach_mono {X Y : Set E} (h : X ⊆ Y) {u v : V}
    (huv : M.Reach X u v) : M.Reach Y u v := by
  induction huv with
  | rel a b hs =>
    obtain ⟨e, he, hab⟩ := hs
    exact .rel a b ⟨e, h he, hab⟩
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm a b ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans a b c ih₁ ih₂

/-- The number of vertices minus the number of components, counting isolated vertices. -/
noncomputable def rank (X : Set E) : ℕ :=
  Nat.card V - Nat.card (Quotient (M.componentSetoid X))

/-- The cardinality characterisation of a forest. -/
def Forest (X : Set E) : Prop := Nat.card X = M.rank X

/-- Each component on the second label set remains connected on the first label set. -/
def Spans (F X : Set E) : Prop :=
  ∀ ⦃u v : V⦄, M.Reach X u v → M.Reach F u v

end LabelledGraph

end BipartiteContractibility
