module

public import Paper2.Basic
import GraphMinor.GM10.DiracCyclePaths

public section

namespace Paper2.ExtBridges

open Set SimpleGraph

/-- Removing a splitting edge of a path partitions its support into the two
resulting pieces. -/
theorem path_take_drop_partition {V : Type} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hp : P.IsPath) {k : ℕ} (hk : k + 1 ≤ P.length) :
    Disjoint {z | z ∈ (P.take k).support} {z | z ∈ (P.drop (k + 1)).support} ∧
      {z | z ∈ (P.take k).support} ∪ {z | z ∈ (P.drop (k + 1)).support} =
        {z | z ∈ P.support} := by
  have hsplit : (P.take k).support ++ (P.drop (k + 1)).support = P.support := by
    rw [P.support_take, P.drop_support_eq_support_drop_min, min_eq_left hk,
      List.take_append_drop]
  have hnodup : ((P.take k).support ++ (P.drop (k + 1)).support).Nodup :=
    hsplit.symm ▸ hp.support_nodup
  refine ⟨Set.disjoint_left.mpr (List.nodup_append'.mp hnodup).2.2, ?_⟩
  ext z
  change (z ∈ (P.take k).support ∨ z ∈ (P.drop (k + 1)).support) ↔ z ∈ P.support
  rw [← List.mem_append, hsplit]

/-- If two disjoint connected pieces joined by an edge each touch both marks
on a disjoint path, splitting the path between those marks gives a rooted
four-clique model. This is the final bag construction in FMW Lemma 7. -/
theorem rootedK4_of_two_link_contacts {V : Type} {G : SimpleGraph V} (x : Fin 4 ↪ V)
    {A C : Set V} (hA : (G.induce A).Connected) (hC : (G.induce C).Connected)
    (ha : x 0 ∈ A) (hc : x 2 ∈ C) (hac : Disjoint A C)
    (he : ∃ a ∈ A, ∃ c ∈ C, G.Adj a c)
    (Q : G.Walk (x 1) (x 3)) (hq : Q.IsPath)
    (haq : Disjoint A {z | z ∈ Q.support}) (hcq : Disjoint C {z | z ∈ Q.support})
    {s t : V} (hst : s ≠ t) (hs : s ∈ Q.support) (ht : t ∈ Q.support)
    (hadj : ∀ z ∈ ({s, t} : Set V), (∃ a ∈ A, G.Adj a z) ∧ (∃ c ∈ C, G.Adj c z)) :
    ∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i := by
  obtain ⟨u, v, p, q, _, _, huv, hpq, hpQ, hqQ, hmarks⟩ :=
    GraphMinor.GM10.path_split_between_marked_vertices Q hq hs ht hst
  let B : Set V := {z | z ∈ p.support}
  let D : Set V := {z | z ∈ q.support}
  obtain ⟨b, hb, hbmark⟩ : ∃ z ∈ B, z ∈ ({s, t} : Set V) := hmarks.elim
    (fun h => ⟨s, h.1, by simp⟩) (fun h => ⟨t, h.1, by simp⟩)
  obtain ⟨d, hd, hdmark⟩ : ∃ z ∈ D, z ∈ ({s, t} : Set V) := hmarks.elim
    (fun h => ⟨t, h.2, by simp⟩) (fun h => ⟨s, h.2, by simp⟩)
  obtain ⟨⟨ab, hab, eab⟩, ⟨cb, hcb, ecb⟩⟩ := hadj b hbmark
  obtain ⟨⟨ad, had, ead⟩, ⟨cd, hcd, ecd⟩⟩ := hadj d hdmark
  let bags : Fin 4 → Set V := ![A, B, C, D]
  have ordered {i j : Fin 4} (hij : i < j) :
      Disjoint (bags i) (bags j) ∧ ∃ y ∈ bags i, ∃ z ∈ bags j, G.Adj y z := by
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨haq.mono_right (fun _ h => hpQ _ h), ab, hab, b, hb, eab⟩
    · exact ⟨hac, he⟩
    · exact ⟨haq.mono_right (fun _ h => hqQ _ h), ad, had, d, hd, ead⟩
    · exact ⟨(hcq.mono_right (fun _ h => hpQ _ h)).symm, b, hb, cb, hcb, ecb.symm⟩
    · exact ⟨hpq, u, p.end_mem_support, v, q.start_mem_support, huv⟩
    · exact ⟨hcq.mono_right (fun _ h => hqQ _ h), cd, hcd, d, hd, ecd⟩
  refine ⟨⟨bags, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact p.connected_induce_support
    · exact hC
    · exact q.connected_induce_support
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h => (ordered h).1) (fun h => (ordered h).1.symm)
  · intro i j e
    rcases lt_or_gt_of_ne ((top_adj i j).mp e) with h | h
    · exact (ordered h).2
    · obtain ⟨y, hy, z, hz, e⟩ := (ordered h).2
      exact ⟨z, hz, y, hy, e.symm⟩
  · intro i
    fin_cases i
    · exact ha
    · exact p.start_mem_support
    · exact hc
    · exact q.end_mem_support

end Paper2.ExtBridges
