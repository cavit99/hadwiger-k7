module

public import Paper2.ExtTW2022.GeometricArms
import Paper2.Surfaces.TWCropPreparation
import Mathlib.Data.List.Flatten

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

namespace FiniteCellExample

abbrev directed (x y : Fin 10) : Prop :=
  (x.val < 4 ∧ (x.val + 1) % 4 = y.val) ∨
    (x.val < 3 ∧ x.val + 4 = y.val) ∨
    (x = 3 ∧ y = 9) ∨ (x = 7 ∧ y = 8)

/-- The rim is 0–1–2–3–0, the real spokes are 0–4, 1–5, 2–6,
and the geometrically crossing edges are 3–9 and 7–8. -/
def graph : SimpleGraph (Fin 10) := fromRel directed

instance (x y : Fin 10) : Decidable (graph.Adj x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ (directed x y ∨ directed y x)))

def rim : Set (Fin 10) := {x | x.val < 4}
def ports : Set (Fin 10) := {x | 4 ≤ x.val ∧ x.val < 8}
def realPorts : Set (Fin 10) := {x | 4 ≤ x.val ∧ x.val < 7}

private theorem graph_adj_stays_outside_detached_edge :
    ∀ x y : Fin 10, graph.Adj x y → x ≠ 7 → x ≠ 8 → y ≠ 7 ∧ y ≠ 8 := by decide

private theorem walk_stays_outside_detached_edge {x y : Fin 10} (p : graph.Walk x y)
    (hx : x ≠ 7 ∧ x ≠ 8) : y ≠ 7 ∧ y ≠ 8 := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (graph_adj_stays_outside_detached_edge _ _ h hx.1 hx.2)

private theorem port_of_rim_walk {x y : Fin 10} (p : graph.Walk x y) (hx : x ∈ rim)
    (hy : y ∈ ports) : y ∈ realPorts := by
  have hx' : x.val < 4 := hx
  have hy' : 4 ≤ y.val ∧ y.val < 8 := hy
  have h := walk_stays_outside_detached_edge p ⟨fun he => by
    rw [he] at hx'; omega, fun he => by rw [he] at hx'; omega⟩
  have h7 : y.val ≠ 7 := fun he => h.1 (Fin.ext he)
  exact ⟨hy'.1, by omega⟩

private theorem ncard_realPorts : realPorts.ncard = 3 := by
  classical
  have h : realPorts = (({4, 5, 6} : Finset (Fin 10)) : Set (Fin 10)) := by
    ext x
    change (4 ≤ x.val ∧ x.val < 7) ↔ x ∈ ({4, 5, 6} : Finset (Fin 10))
    decide +revert
  rw [h, ncard_coe_finset]
  decide

/-- The detached edge prevents any fourth graph path to the ports. -/
theorem linkage_bound {k : ℕ} (L : TWLinkage graph rim ports k) : k < 4 := by
  have hInj : Function.Injective L.last := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (L.disjoint hn) (L.path i).end_mem_support
      (he.symm ▸ (L.path j).end_mem_support)
  have hSub : range L.last ⊆ realPorts := range_subset_iff.mpr fun i =>
    port_of_rim_walk (L.path i) (L.first_mem i) (L.last_mem i)
  have h := ncard_le_ncard hSub
  rw [ncard_range_of_injective hInj, Nat.card_fin, ncard_realPorts] at h
  omega

private def source (i : Fin 3) : Fin 10 := ⟨i.val, by omega⟩
private def target (i : Fin 3) : Fin 10 := ⟨i.val + 4, by omega⟩

private theorem edge_spoke (i : Fin 3) : graph.Adj (source i) (target i) := by decide +revert

/-- The three real spokes force every graph separator to have order
at least three. -/
theorem separator_bound (Z : Set (Fin 10))
    (h : ∀ ⦃x y⦄, x ∈ rim → y ∈ ports → ∀ p : graph.Walk x y, p.IsPath →
      (twWalkVertices p ∩ Z).Nonempty) : 2 < Z.ncard := by
  have hHit (i : Fin 3) : ∃ z ∈ Z, z = source i ∨ z = target i := by
    have hs : source i ∈ rim := by change i.val < 4; omega
    have ht : target i ∈ ports := by change 4 ≤ i.val + 4 ∧ i.val + 4 < 8; omega
    have hne : source i ≠ target i := (edge_spoke i).ne
    obtain ⟨z, hz, hzZ⟩ := h hs ht (Walk.cons (edge_spoke i) Walk.nil) (by simp [hne])
    exact ⟨z, hzZ, by simpa [twWalkVertices] using hz⟩
  choose f hfZ hfArms using hHit
  have hInj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have f_eq := congrArg Fin.val he
    rcases hfArms i with ha | ha <;> rcases hfArms j with hb | hb <;>
      rw [ha, hb] at f_eq <;> simp only [source, target] at f_eq <;> omega
  have hLe := ncard_le_ncard (range_subset_iff.mpr hfZ : range f ⊆ Z)
  rw [ncard_range_of_injective hInj, Nat.card_fin] at hLe
  omega

private theorem off_rim_has_at_most_one_neighbour :
    ∀ x y z : Fin 10, ¬ x ∈ rim → graph.Adj x y → graph.Adj x z → y = z := by
  change ∀ x y z : Fin 10, ¬ x.val < 4 → graph.Adj x y → graph.Adj x z → y = z
  decide

private theorem rim_has_at_most_two_rim_neighbours :
    ∀ x y z w : Fin 10, x ∈ rim → y ∈ rim → z ∈ rim → w ∈ rim → y ≠ z →
      graph.Adj x y → graph.Adj x z → graph.Adj x w → w = y ∨ w = z := by
  change ∀ x y z w : Fin 10, x.val < 4 → y.val < 4 → z.val < 4 → w.val < 4 → y ≠ z →
    graph.Adj x y → graph.Adj x z → graph.Adj x w → w = y ∨ w = z
  decide

private theorem rim_reachable_in_two :
    ∀ x y : Fin 10, x ∈ rim → y ∈ rim →
      y = x ∨ graph.Adj x y ∨ ∃ z ∈ rim, graph.Adj x z ∧ graph.Adj z y := by
  change ∀ x y : Fin 10, x.val < 4 → y.val < 4 →
    y = x ∨ graph.Adj x y ∨ ∃ z : Fin 10, z.val < 4 ∧ graph.Adj x z ∧ graph.Adj z y
  decide

private theorem cycle_has_two_neighbours {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) {x : V} (hx : x ∈ p.support) :
    ∃ y ∈ p.support, ∃ z ∈ p.support, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  let q := p.rotate x hx
  have hq : q.IsCycle := hp.rotate hx
  exact ⟨q.snd, (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support 1),
    q.penultimate, (p.mem_support_rotate_iff x hx).mp (q.getVert_mem_support (q.length - 1)),
    hq.snd_ne_penultimate, q.adj_snd hq.not_nil, (q.adj_penultimate hq.not_nil).symm⟩

/-- The labelled rim is the only cycle vertex set of the example. -/
theorem cycle_vertices_eq_rim {u : Fin 10} {p : graph.Walk u u} (hp : p.IsCycle) :
    twWalkVertices p = rim := by
  have hSub : twWalkVertices p ⊆ rim := by
    intro x hx
    by_contra hn
    obtain ⟨y, _, z, _, hne, hxy, hxz⟩ := cycle_has_two_neighbours hp hx
    exact hne (off_rim_has_at_most_one_neighbour _ _ _ hn hxy hxz)
  have hStep {x y : Fin 10} (hx : x ∈ p.support) (hy : y ∈ rim) (hxy : graph.Adj x y) :
      y ∈ p.support := by
    obtain ⟨a, ha, b, hb, hne, hxa, hxb⟩ := cycle_has_two_neighbours hp hx
    rcases rim_has_at_most_two_rim_neighbours x a b y (hSub hx) (hSub ha) (hSub hb)
      hy hne hxa hxb hxy with rfl | rfl
    · exact ha
    · exact hb
  refine Subset.antisymm hSub fun y hy => ?_
  rcases rim_reachable_in_two u y (hSub p.start_mem_support) hy with rfl | hadj | ⟨z, hz, h₁, h₂⟩
  · exact p.start_mem_support
  · exact hStep p.start_mem_support hy hadj
  · exact hStep (hStep p.start_mem_support hz h₁) hy h₂

end FiniteCellExample
end Paper2.ExtTW2022
