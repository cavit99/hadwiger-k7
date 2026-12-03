module

public import Paper2.ExtNT2016.PatchCross
import GraphMinor.GM16.ConnectedBranchArms
import GraphMinor.GM02.BranchSpanningTree

/-! The three-arm tree inside a connected core of a local triad. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set Graph GraphMinor SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- At most three distinct boundary feet touching one connected core can
be joined to a common centre by otherwise disjoint paths through the core. -/
theorem exists_core_tripod (D : Set V) (hD : (G.induce D).Connected)
    {ι : Type} [Finite ι] (hCard : Nat.card ι ≤ 3) (foot : ι ↪ V)
    (hout : ∀ i, foot i ∉ D) (hfeet : ∀ i, ∃ x ∈ D, G.Adj x (foot i)) :
    ∃ z ∈ D, ∃ arm : ∀ i : ι, G.Walk z (foot i),
      (∀ i, (arm i).IsPath ∧ ∀ x ∈ (arm i).support, x ∈ D ∨ x = foot i) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (arm i).support, x ∈ (arm j).support → x = z := by
  classical
  choose a ha hadj using hfeet
  let H := G.induce D
  let attach (i : ι) : D := ⟨a i, ha i⟩
  obtain ⟨z, P, _, hP, hmeet⟩ := GM16.exists_connected_indexed_arms
    (GM02.graphConnected_ofSimpleGraph hD) hCard attach (fun _ => mem_univ _)
  have walks (i : ι) : ∃ p : H.Walk z (attach i), p.IsPath ∧ {x | x ∈ p.support} = V(P i) := by
    obtain ⟨hle, W, hp, hs, _⟩ := hP i
    obtain ⟨W', hs', _⟩ := GM09.exists_walk_up_of_le hle W
    have he : (simpleWalk W').support = W.support := (simpleWalk_support W').trans hs'
    refine ⟨simpleWalk W', ?_, ?_⟩
    · rw [Walk.isPath_def, he]
      exact hp
    · rw [hs, he]
  choose p hp hPverts using walks
  let f : H →g G := (Embedding.induce D).toHom
  let core (i : ι) := (p i).map f
  let edge (i : ι) : G.Adj (f (attach i)) (foot i) := hadj i
  let arm (i : ι) := (core i).concat (edge i)
  have hsupport (i : ι) : (arm i).support = (core i).support ++ [foot i] :=
    Walk.support_concat (core i) (edge i)
  have hinner {i : ι} {x : V} (hx : x ∈ (core i).support) : ∃ t ∈ V(P i), t.val = x := by
    change x ∈ ((p i).map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hx
    exact ⟨t, hPverts i ▸ ht, he⟩
  have hcoreD {i : ι} {x : V} (hx : x ∈ (core i).support) : x ∈ D := by
    obtain ⟨t, _, rfl⟩ := hinner hx
    exact t.property
  have hm {i : ι} {x : V} (hx : x ∈ (arm i).support) : x ∈ (core i).support ∨ x = foot i := by
    rw [hsupport, List.mem_append, List.mem_singleton] at hx
    exact hx
  refine ⟨z.val, z.property, arm, ?_, ?_⟩
  · intro i
    refine ⟨((hp i).map Subtype.val_injective).concat (fun h => hout i (hcoreD h)) _, ?_⟩
    exact fun _ hx => (hm hx).imp hcoreD id
  · intro i j hij x hxi hxj
    rcases hm hxi with hi | rfl
    · rcases hm hxj with hj | rfl
      · obtain ⟨t, ht, rfl⟩ := hinner hi
        obtain ⟨w, hw, he⟩ := hinner hj
        have htw : w = t := Subtype.ext he
        have hz : t ∈ ({z} : Set D) := hmeet i j hij ▸ ⟨ht, htw ▸ hw⟩
        exact congrArg Subtype.val (Set.mem_singleton_iff.mp hz)
      · exact (hout j (hcoreD hi)).elim
    · rcases hm hxj with hj | he
      · exact (hout i (hcoreD hj)).elim
      · exact (hij (foot.injective he)).elim

end Paper2.ExtNT2016
