module

public import Paper2.Elementary
public import GraphMinor.HP25.EdgeFaces

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- In a plane drawing an edge accounts for at most two distinct faces.
The sum of the numbers of edges assigned to the distinct faces is thus at
most twice the number of edges. -/
theorem face_edge_incidence_upper [Finite V] {I : Type} [Fintype I]
    (d : PlaneEmbedding G univ) (face : I ↪ Set ℂ) (hf : ∀ i, face i ∈ d.faces)
    (edges : I → Finset G.edgeSet)
    (hline : ∀ i u v (e : G.Adj u v), (⟨s(u, v), e⟩ : G.edgeSet) ∈ edges i →
      d.line u v ⊆ frontier (face i)) :
    ∑ i, (edges i).card ≤ 2 * edgeCount G := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let incident (e : G.edgeSet) := Finset.univ.filter (fun i => e ∈ edges i)
  have hsize (e : G.edgeSet) : (incident e).card ≤ 2 := by
    have ends (a : Sym2 V) : ∃ u v, s(u, v) = a := by
      induction a using Sym2.inductionOn with
      | hf u v => exact ⟨u, v, rfl⟩
    obtain ⟨u, v, huv⟩ := ends e.val
    have eAdj : G.Adj u v := G.mem_edgeSet.1 (show s(u, v) ∈ G.edgeSet from huv.symm ▸ e.2)
    have heq : (⟨s(u, v), eAdj⟩ : G.edgeSet) = e := Subtype.ext huv
    obtain ⟨r, _, q, _, _, _, hside, _⟩ := d.edge_faces (mem_univ _) (mem_univ _) eAdj
    obtain ⟨z, hz, hzu, hzv⟩ := exists_inner_point (d.isLine u (mem_univ _) v (mem_univ _) eAdj)
    have hsub : (incident e).image face ⊆ {r, q} := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have he := (Finset.mem_filter.1 hi).2
      have hzp : z ∈ closure (face i) := frontier_subset_closure (hline i u v eAdj (heq.symm ▸ he) hz)
      rcases hside (face i) (hf i) z hz hzu hzv hzp with h | h
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ face.injective] at hcard
    rcases Finset.card_pair_eq_one_or_two (a := r) (b := q) with h | h <;> omega
  let count (i : I) (e : G.edgeSet) : ℕ := if e ∈ edges i then 1 else 0
  have hcount (i : I) : ∑ e, count i e = (edges i).card := by
    simp [count]
  have hcount' (e : G.edgeSet) : ∑ i, count i e = (incident e).card := by
    simp [count, incident]
  calc
    _ = ∑ i, ∑ e, count i e := Finset.sum_congr rfl (fun i _ => (hcount i).symm)
    _ = ∑ e, ∑ i, count i e := Finset.sum_comm
    _ ≤ ∑ _e : G.edgeSet, 2 := Finset.sum_le_sum (fun e _ => (hcount' e).le.trans (hsize e))
    _ = 2 * edgeCount G := by simp [edgeCount, ← Nat.card_eq_fintype_card, Nat.mul_comm]

end Paper2.HighTangle
