module

public import Paper2.ExtMader.Kempe

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- Two vertex sets have a contact if an edge has an endpoint in each. -/
def HasContact (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

theorem HasContact.symm {A B : Set V} (h : HasContact G A B) : HasContact G B A := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, hab.symm⟩

def vertices {a b : V} (p : G.Walk a b) : Set V := {x | x ∈ p.support}

private theorem before_endpoint {a b : V} {p : G.Walk a b} (hp : ¬ p.Nil) :
    vertices p.dropLast ⊆ vertices p := by
  intro x hx
  change x ∈ p.dropLast.support at hx
  change x ∈ p.support
  rw [← p.support_dropLast_concat hp]
  exact List.mem_append_left _ hx

private theorem endpoint_not_before {a b : V} {p : G.Walk a b} (hp : ¬ p.Nil)
    (hpath : p.IsPath) : b ∉ vertices p.dropLast := by
  change b ∉ p.dropLast.support
  have hn := hpath.support_nodup
  rw [← p.support_dropLast_concat hp, List.nodup_append'] at hn
  exact fun h => hn.2.2 h (by simp)

private theorem first_contact {a b : V} (p : G.Walk a b) (hp : p.IsPath) {S : Set V}
    (ha : a ∉ S) (hb : b ∈ S) :
    ∃ x ∈ S, x ∈ vertices p ∧ ∃ A : Set V, a ∈ A ∧ A ⊆ vertices p ∧
      Disjoint A S ∧ (G.induce A).Connected ∧ HasContact G A {x} := by
  classical
  let F := p.support.toFinset.filter (· ∈ S)
  have hF : {x ∈ F | x ∈ p.support}.Nonempty :=
    ⟨b, by simp [F, hb, p.end_mem_support]⟩
  obtain ⟨x, hx, hxp, hfirst⟩ := p.exists_mem_support_forall_mem_support_imp_eq F hF
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
  let q := p.takeUntil x hxp
  have hn : ¬ q.Nil := fun h => ha (h.eq.symm ▸ hxS)
  refine ⟨x, hxS, hxp, vertices q.dropLast, q.dropLast.start_mem_support, ?_, ?_,
    q.dropLast.connected_induce_support, ⟨q.penultimate, q.dropLast.end_mem_support, x, rfl,
      q.adj_penultimate hn⟩⟩
  · exact (before_endpoint hn).trans (fun _ h => p.support_takeUntil_subset_support hxp h)
  · apply Set.disjoint_left.mpr
    intro y hy hyS
    have hyq := before_endpoint hn hy
    have hyF : y ∈ F := by
      simp [F, hyS, p.support_takeUntil_subset_support hxp hyq]
    have he := hfirst y hyF hyq
    exact endpoint_not_before hn (hp.takeUntil hxp) (he ▸ hy)

/-- Splitting a path at a specified vertex places the predecessor and the
specified vertex in the two respective parts. -/
private theorem split_at [DecidableEq V] {a b x y : V} (p : G.Walk a b) (hp : p.IsPath)
    (hy : y ∈ p.support) (hxy : x ≠ y)
    (hbefore : x ∈ (p.takeUntil y hy).support) :
    ∃ A B : Set V, a ∈ A ∧ b ∈ B ∧ x ∈ A ∧ y ∈ B ∧
      A ⊆ vertices p ∧ B ⊆ vertices p ∧ Disjoint A B ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧ HasContact G A B := by
  classical
  let q := p.takeUntil y hy
  let r := p.dropUntil y hy
  have hne : a ≠ y := by
    intro he
    subst y
    exact hxy (by simpa [Walk.takeUntil_first] using hbefore)
  have hn : ¬ q.Nil := fun h => hne h.eq
  have hsupport : q.dropLast.support ++ r.support = p.support := by
    rw [Walk.support_dropLast hn, ← Walk.support_append_eq_support_dropLast_append]
    exact congrArg Walk.support (p.take_spec hy)
  have hNodup := hp.support_nodup
  rw [← hsupport, List.nodup_append'] at hNodup
  have hx' : x ∈ q.dropLast.support := by
    have h : x ∈ q.support := hbefore
    rw [← q.support_dropLast_concat hn, List.mem_append, List.mem_singleton] at h
    exact h.resolve_right hxy
  exact ⟨vertices q.dropLast, vertices r, q.dropLast.start_mem_support, r.end_mem_support,
    hx', r.start_mem_support, (before_endpoint hn).trans (fun _ h =>
      p.support_takeUntil_subset_support hy h), fun _ h => p.support_dropUntil_subset_support hy h,
    Set.disjoint_left.mpr fun _ h₁ h₂ => hNodup.2.2 h₁ h₂,
    q.dropLast.connected_induce_support, r.connected_induce_support,
    ⟨q.penultimate, q.dropLast.end_mem_support, y, r.start_mem_support, q.adj_penultimate hn⟩⟩

/-- A path between two roots and two arms from a third root give a rooted
triangle when the arms can only meet the path at different vertices. -/
theorem rooted_triangle_of_three_paths {a b c : V}
    (p : G.Walk a b) (q : G.Walk c a) (r : G.Walk c b)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hc : c ∉ vertices p) (hdis : ∀ x ∈ vertices p, x ∈ vertices q → x ∉ vertices r) :
    ∃ A B C : Set V, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧
      A ⊆ vertices p ∧ B ⊆ vertices p ∧ C ⊆ vertices q ∪ vertices r ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧ (G.induce C).Connected ∧
      HasContact G A B ∧ HasContact G A C ∧ HasContact G B C := by
  classical
  obtain ⟨x, hx, hxq, D, hcD, hDq, hDp, hD, hDx⟩ := first_contact q hq hc p.start_mem_support
  obtain ⟨y, hy, hyr, E, hcE, hEr, hEp, hE, hEy⟩ := first_contact r hr hc p.end_mem_support
  have hxy : x ≠ y := fun he => hdis x hx hxq (he ▸ hyr)
  let C := D ∪ E
  have hcC : c ∈ C := Or.inl hcD
  have hCp : Disjoint C (vertices p) := Set.disjoint_union_left.mpr ⟨hDp, hEp⟩
  have hC : (G.induce C).Connected := induce_union_connected hD.preconnected hE.preconnected
    ⟨c, hcD, hcE⟩
  have hsub : C ⊆ vertices q ∪ vertices r := union_subset_union hDq hEr
  have meetD {K : Set V} (hk : x ∈ K) : HasContact G K C := by
    obtain ⟨d, hd, x', hx', h⟩ := hDx
    exact ⟨x, hk, d, Or.inl hd, (Set.mem_singleton_iff.mp hx') ▸ h.symm⟩
  have meetE {K : Set V} (hk : y ∈ K) : HasContact G K C := by
    obtain ⟨e, he, y', hy', h⟩ := hEy
    exact ⟨y, hk, e, Or.inr he, (Set.mem_singleton_iff.mp hy') ▸ h.symm⟩
  by_cases horder : x ∈ (p.takeUntil y hy).support
  · obtain ⟨A, B, ha, hb, hxA, hyB, hA, hB, hAB, hconnA, hconnB, hcon⟩ :=
      split_at p hp hy hxy horder
    exact ⟨A, B, C, ha, hb, hcC, hA, hB, hsub, hAB, hCp.symm.mono_left hA,
      hCp.symm.mono_left hB, hconnA, hconnB, hC, hcon, meetD hxA, meetE hyB⟩
  · have horder' : y ∈ (p.takeUntil x hx).support := by
      rw [(p.support_takeUntil_prefix_support hx).mem_iff_idxOf_lt_length,
        Walk.length_support, p.length_takeUntil hx]
      rw [(p.support_takeUntil_prefix_support hy).mem_iff_idxOf_lt_length,
        Walk.length_support, p.length_takeUntil hy] at horder
      omega
    obtain ⟨A, B, ha, hb, hyA, hxB, hA, hB, hAB, hconnA, hconnB, hcon⟩ :=
      split_at p hp hx hxy.symm horder'
    exact ⟨A, B, C, ha, hb, hcC, hA, hB, hsub, hAB, hCp.symm.mono_left hA,
      hCp.symm.mono_left hB, hconnA, hconnB, hC, hcon, meetE hyA, meetD hxB⟩

end Paper2.ExtMader
