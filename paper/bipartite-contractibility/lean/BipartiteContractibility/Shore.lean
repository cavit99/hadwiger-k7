import BipartiteContractibility.Defs
import BipartiteContractibility.LabelledGraph

/-! The data shared by the one-shore projection and its contraction. -/

namespace BipartiteContractibility

open SimpleGraph

universe u v
variable {T : Type u} {V : Type v} {H : SimpleGraph T} {G : SimpleGraph V}
  {r : T ↪ V}

abbrev LeftShore (s : T → Bool) := {a : T // s a = false}
abbrev RightShore (s : T → Bool) := {b : T // s b = true}
abbrev ColourClass (c : EndpointColouring H G r) (a : T) := {x : V // c.colour x = a}
abbrev Labels (c : EndpointColouring H G r) (s : T → Bool) :=
  {x : V // s (c.colour x) = true ∧ x ∉ Set.range r}

def colourRoot (c : EndpointColouring H G r) (a : T) : ColourClass c a :=
  ⟨r a, c.root_colour a⟩

structure Projection (c : EndpointColouring H G r) (s : T → Bool) where
  graph : ∀ a : LeftShore s, LabelledGraph (Labels c s) (ColourClass c a.val)
  lift_edge : ∀ (a : LeftShore s) (x : Labels c s) (i j : ColourClass c a.val),
    (graph a).ends x = some (i, j) → G.Adj i.val x.val ∧ G.Adj x.val j.val
  path : ∀ (a : LeftShore s) (b : RightShore s), H.Adj a.val b.val →
    ∃ j : ColourClass c a.val,
      Relation.ReflTransGen
        (fun i j => ∃ x : Labels c s, (graph a).ends x = some (i, j) ∧ c.colour x.val = b.val)
        (colourRoot c a.val) j ∧ G.Adj j.val (r b.val)

end BipartiteContractibility
