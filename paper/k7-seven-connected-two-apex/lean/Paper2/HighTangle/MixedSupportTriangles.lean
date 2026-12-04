module

public import Paper2.HighTangle.FacialCycleLift
public import Paper2.HighTangle.Fans
import GraphMinor.HP25.Rib
import GraphMinor.HP25.SplitTools
import GraphMinor.Surface.Fan
import Paper2.HighTangle.DispersedApex

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A triangle through a vertex with no degree-three neighbour is facial
in an internally four-connected plane graph. -/
theorem triangle_facial_of_no_degree_three_neighbour [Finite V]
    (d : PlaneEmbedding G univ) (hc : IsKConnected 3 G) (hi : NoNontrivialThreeCut G)
    {u v w : V} (euv : G.Adj u v) (evw : G.Adj v w) (euw : G.Adj u w)
    (hdeg : ∀ x, G.Adj u x → degree G x ≠ 3) :
    ∃ q ∈ d.faces, frontier q = d.cycleImage [u, v, w] := by
  classical
  let L := [u, v, w]
  let S : Set V := {u, v, w}
  let Q := d.cycleImage L
  have hC : IsCycleList G L := (show IsTriangleOn G univ u v w from
    ⟨mem_univ _, mem_univ _, mem_univ _, euv, evw, euw⟩).isCycleList
  let J := isJordanParts (d.isOArc_cycleImage hC (fun _ _ => mem_univ _)).some
  let A := d.pt ⁻¹' GraphMinor.Surface.inner Q
  let B := d.pt ⁻¹' GraphMinor.Surface.outer Q
  have hS : ∀ t : V, d.pt t ∈ Q ↔ t ∈ S := by
    intro t
    constructor
    · intro ht
      rw [show Q = d.line u v ∪ d.line v w ∪ d.line w u from d.cycleImage_three u v w] at ht
      rcases ht with (h | h) | h
      · exact (d.avoid u (mem_univ _) v (mem_univ _) euv t (mem_univ _) h).imp id Or.inl
      · exact Or.inr (d.avoid v (mem_univ _) w (mem_univ _) evw t (mem_univ _) h)
      · exact (d.avoid w (mem_univ _) u (mem_univ _) euw.symm t (mem_univ _) h).elim
          (fun h => Or.inr (Or.inr h)) Or.inl
    · exact fun ht => d.pt_mem_cycleImage hC (fun _ _ => mem_univ _)
        (show t ∈ L from by simpa [S, L] using ht)
  have hcS : (A ∪ B)ᶜ = S := by
    ext t
    change d.pt t ∉ (GraphMinor.Surface.inner Q ∪ GraphMinor.Surface.outer Q) ↔ t ∈ S
    rw [J.union_eq, notMem_compl_iff, hS]
  have hS₃ : S.ncard ≤ 3 := (ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_pair evw.ne).le 1)
  have conn : G.Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨u⟩⟩
    intro a b
    by_contra hab
    let P : Set V := {x | G.Reachable a x}
    have h := hc.2 P Pᶜ ⟨a, Reachable.rfl⟩ ⟨b, hab⟩ disjoint_compl_right
      (fun x hx y hy e => hy (hx.trans e.reachable))
    rw [union_compl_self, compl_univ, ncard_empty] at h
    omega
  have onEdge (a b : V) (ha : a ∈ S) (hb : b ∈ S) (e : G.Adj a b) : d.line a b ⊆ Q := by
    rw [show Q = d.line u v ∪ d.line v w ∪ d.line w u from d.cycleImage_three u v w]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (e.ne rfl).elim
    · exact subset_union_left.trans subset_union_left
    · rw [d.line_comm]; exact subset_union_right
    · rw [d.line_comm]; exact subset_union_left.trans subset_union_left
    · exact (e.ne rfl).elim
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
    · rw [d.line_comm]; exact subset_union_right.trans subset_union_left
    · exact (e.ne rfl).elim
  have sides (a b : V) (e : G.Adj a b) (h : ¬ (a ∈ S ∧ b ∈ S)) :
      d.line a b ⊆ closure (GraphMinor.Surface.inner Q) ∨
        d.line a b ⊆ closure (GraphMinor.Surface.outer Q) := by
    let I := d.line a b \ ({d.pt a, d.pt b} : Set ℂ)
    have heL : IsLineWithEnds (d.line a b) (d.pt a) (d.pt b) := d.isLine a (mem_univ _) b (mem_univ _) e
    have hI : I ⊆ Qᶜ := by
      rintro p ⟨hpa, hn⟩ hp
      obtain ⟨⟨s, t⟩, he, hpt⟩ := mem_iUnion₂.1 hp
      have hs : s ∈ S := by simpa [S, L] using (List.of_mem_zip he).1
      have ht : t ∈ S := by simpa [S, L] using List.mem_rotate.1 (List.of_mem_zip he).2
      have hne : s(a, b) ≠ s(s, t) := by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h ⟨hs, ht⟩
        · exact h ⟨ht, hs⟩
      obtain ⟨x, ⟨hx, _⟩, hpx⟩ := d.inter _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
        _ (mem_univ _) e (hC.2.2 (s, t) he) hne ⟨hpa, hpt⟩
      exact hn (hx.elim (fun h => Or.inl (hpx.symm.trans (congrArg d.pt h)))
        (fun h => Or.inr (hpx.symm.trans (congrArg d.pt h))))
    rcases IsPreconnected.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint
      (J.union_eq.symm ▸ hI) heL.isPreconnected_diff with hi | ho
    · exact Or.inl (heL.subset_closure_diff.trans (closure_mono hi))
    · exact Or.inr (heL.subset_closure_diff.trans (closure_mono ho))
  have oneFace (P R : Set ℂ) (hP : IsOpen P) (hPc : IsConnected P) (hR : IsOpen R)
      (hPR : Disjoint P R) (hcover : P ∪ R = Qᶜ) (hfr : frontier P = Q)
      (hRP : closure R = R ∪ Q) (hempty : ¬ ∃ t, d.pt t ∈ P)
      (hside : ∀ a b, G.Adj a b → ¬ (a ∈ S ∧ b ∈ S) →
        d.line a b ⊆ closure P ∨ d.line a b ⊆ closure R)
      (hPC : closure P = P ∪ Q) : ∃ q ∈ d.faces, frontier q = Q := by
    refine ⟨P, face_of_cycle_side_without_incident_edge d conn hC hP hPc hR hPR hcover ?_, hfr⟩
    intro a ha b e
    have haS : a ∈ S := by simpa [S, L] using ha
    by_cases hb : b ∈ S
    · exact Set.disjoint_left.2 (fun p hp hpP => (show p ∈ Qᶜ from hcover ▸ Or.inl hpP) (onEdge a b haS hb e hp))
    · rcases hside a b e (fun h => hb h.2) with h | h
      · have hpt := h (d.isLine a (mem_univ _) b (mem_univ _) e).right_mem
        rw [hPC] at hpt
        exact (hempty ⟨b, hpt.resolve_right (fun h => hb ((hS b).1 h))⟩).elim
      · rw [hRP] at h
        exact Set.disjoint_left.2 fun p hp hpP => (h hp).elim
          (fun h => Set.disjoint_left.1 hPR hpP h) (fun h => (show p ∈ Qᶜ from hcover ▸ Or.inl hpP) h)
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · have sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
        intro a ha b hb e
        have na : a ∉ S := fun h => J.inner_subset_compl ha ((hS a).2 h)
        have nb : b ∉ S := fun h => J.outer_subset_compl hb ((hS b).2 h)
        rcases sides a b e (fun h => na h.1) with h | h
        · have hv := h (d.isLine a (mem_univ _) b (mem_univ _) e).right_mem
          rw [J.closure_inner] at hv
          exact (hv.resolve_right (fun h => nb ((hS b).1 h))) |> fun h => Set.disjoint_left.1 J.disjoint h hb
        · have hv := h (d.isLine a (mem_univ _) b (mem_univ _) e).left_mem
          rw [J.closure_outer] at hv
          exact Set.disjoint_left.1 J.disjoint ha (hv.resolve_right (fun h => na ((hS a).1 h)))
      have hAB : Disjoint A B := Disjoint.preimage d.pt J.disjoint
      have small : A.ncard ≤ 1 ∨ B.ncard ≤ 1 := hi A B hAB (hcS.symm ▸ hS₃) sep
      have impossible (M N : Set V) (hs : (M ∪ N)ᶜ = S) (hd : M.Nonempty) (hM : M.ncard ≤ 1)
          (no : ∀ a ∈ M, ∀ b ∈ N, ¬ G.Adj a b) : False := by
        have hm₁ : M.ncard = 1 := by have := (ncard_pos (toFinite M)).2 hd; omega
        obtain ⟨x, hx⟩ := ncard_eq_one.1 hm₁
        have hxM : x ∈ M := hx.symm ▸ mem_singleton x
        have hNbr : G.neighborSet x ⊆ S := by
          intro y hy
          rw [← hs]
          rintro (h | h)
          · exact hy.ne ((mem_singleton_iff.1 (hx ▸ h)).symm)
          · exact no x hxM y h hy
        have hd₃ := minDegree_of_connected hc x
        have hd₃' : 3 ≤ (G.neighborSet x).ncard := hd₃
        have hEq := eq_of_subset_of_ncard_le hNbr (hS₃.trans hd₃')
        have heu : u ∈ G.neighborSet x := hEq.symm ▸ (show u ∈ S from Or.inl rfl)
        exact hdeg x (show G.Adj x u from heu).symm
          (by have hh := ncard_le_ncard hNbr; change (G.neighborSet x).ncard = 3; omega)
      rcases small with h | h
      · exact (impossible A B hcS ha h sep).elim
      · exact (impossible B A (by rw [union_comm, hcS]) hb h
          (fun b hb a ha e => sep a ha b hb e.symm)).elim
    · exact oneFace _ _ J.isOpen_outer J.isConnected_outer J.isOpen_inner J.disjoint.symm
        ((union_comm _ _).trans J.union_eq) J.frontier_outer J.closure_inner hb
          (fun a b e h => (sides a b e h).symm) J.closure_outer
  · exact oneFace _ _ J.isOpen_inner J.isConnected_inner J.isOpen_outer J.disjoint J.union_eq
      J.frontier_inner J.closure_outer ha (fun a b e h => sides a b e h) J.closure_inner

end Paper2.HighTangle
