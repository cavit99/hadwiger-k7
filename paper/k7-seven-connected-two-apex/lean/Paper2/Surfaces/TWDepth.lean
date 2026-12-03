module

public import Paper2.Surfaces.TWRendition
public import GraphMinor.Hypergraph.Basic
import GraphMinor.GM09.Section2d
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Transfer the complementary-interval path bound of a Dvořák–Thomas
vortex to the transaction depth used by Thilikos–Wiederrecht. -/

public section

namespace Paper2.Surfaces

open GraphMinor GM09 Set SimpleGraph
open scoped Classical

/-- The Dvořák–Thomas depth bound applies to every transaction joining
two disjoint segments. All ends in the second segment belong to the
complement of the first segment in the society boundary. -/
theorem twDepthAtMost_of_complementary_intervals {V : Type} {G : SimpleGraph V}
    {Ω : CyclicPerm V} {depth : ℕ}
    (hDepth : ∀ A, twSegment Ω A → ¬ HasDisjointPaths G A (Ω.bar \ A) (depth + 1)) :
    twDepthAtMost G Ω depth := by
  intro A B hA hB hDis m L _
  by_contra! hm
  let f : Fin (depth + 1) → Fin m := Fin.castLE (by omega)
  have hf : Function.Injective f := Fin.castLE_injective _
  apply hDepth A hA
  refine ⟨fun i => {
    first := L.first (f i)
    last := L.last (f i)
    walk := L.path (f i)
    isPath := L.isPath (f i)
    first_mem := L.first_mem (f i)
    last_mem := ⟨hB.1 (L.last_mem (f i)),fun h =>
      disjoint_left.mp hDis h (L.last_mem (f i))⟩ },?_⟩
  intro i j hij
  exact L.disjoint (hf.ne hij)

private theorem twSegment_compl {V : Type} {Ω : CyclicPerm V} {A : Set V}
    (hA : twSegment Ω A) : twSegment Ω (Ω.bar \ A) := by
  refine ⟨sdiff_subset,?_⟩
  intro a b c d ha hc hb hd hClock
  have hb' : b ∈ Ω.bar := hClock.2.1 b (by simp)
  have hd' : d ∈ Ω.bar := hClock.2.1 d (by simp)
  have hbA : b ∈ A := by
    by_contra h
    exact hb ⟨hb',h⟩
  have hdA : d ∈ A := by
    by_contra h
    exact hd ⟨hd',h⟩
  have hRot : Ω.IsClockwise4 b c d a := Ω.isClockwise4_rotate hClock
  exact hA.2 hbA hdA hc.2 ha.2 hRot

private theorem Walk.exists_first_contact {V : Type} [Finite V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (B : Set V) (hB : ∃ x ∈ B, x ∈ p.support) :
    ∃ x ∈ B, ∃ hx : x ∈ p.support,
      ∀ y ∈ B, y ∈ (p.takeUntil x hx).support → y = x := by
  classical
  let s := (Set.toFinite B).toFinset
  obtain ⟨x,hx,hxp⟩ := hB
  have hMem : {x ∈ s | x ∈ p.support}.Nonempty :=
    ⟨x,Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hx,hxp⟩⟩
  obtain ⟨y,hy,hyp,hFirst⟩ := p.exists_mem_support_forall_mem_support_imp_eq s hMem
  exact ⟨y,(Set.Finite.mem_toFinset _).mp hy,hyp,fun z hz hzp =>
    hFirst z ((Set.Finite.mem_toFinset _).mpr hz) hzp⟩

/-- Trim each path at its first contact with the second interval and its
last contact with the first one before that. The retained paths form a
transaction of the same size. -/
theorem complementary_intervals_of_twDepthAtMost {V : Type} [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {depth : ℕ} (hDepth : twDepthAtMost G Ω depth)
    (A : Set V) (hA : twSegment Ω A) : ¬ HasDisjointPaths G A (Ω.bar \ A) (depth + 1) := by
  classical
  rintro ⟨P,hDis⟩
  let B := Ω.bar \ A
  have hTrim (i : Fin (depth+1)) :
      ∃ a ∈ A, ∃ b ∈ B, ∃ q : G.Walk a b, q.IsPath ∧
        (∀ x ∈ q.support, x ∈ (P i).walk.support) ∧
        twWalkVertices q ∩ Ω.bar ⊆ {a,b} := by
    let p := (P i).walk
    obtain ⟨b,hb,hbP,hB⟩ := Walk.exists_first_contact p B
      ⟨(P i).last,(P i).last_mem,p.end_mem_support⟩
    let r := p.takeUntil b hbP
    obtain ⟨a,ha,haR,hA'⟩ := Walk.exists_first_contact r.reverse A
      ⟨(P i).first,(P i).first_mem,r.reverse.end_mem_support⟩
    let q := (r.reverse.takeUntil a haR).reverse
    have hr : r.IsPath := Walk.isPath_of_isSubwalk (p.isSubwalk_takeUntil hbP) (P i).isPath
    have hq : q.IsPath := (Walk.isPath_of_isSubwalk (r.reverse.isSubwalk_takeUntil haR)
      hr.reverse).reverse
    have hs' (x : V) (hx : x ∈ q.support) : x ∈ (r.reverse.takeUntil a haR).support := by
      simpa [q] using hx
    have hs (x : V) (hx : x ∈ q.support) : x ∈ r.support := by
      simpa using r.reverse.support_takeUntil_subset_support haR (hs' x hx)
    refine ⟨a,ha,b,hb,q,hq,fun x hx => p.support_takeUntil_subset_support hbP (hs x hx),?_⟩
    rintro x ⟨hx,hxΩ⟩
    by_cases hxA : x ∈ A
    · exact Or.inl (hA' x hxA (hs' x hx))
    · exact Or.inr (hB x ⟨hxΩ,hxA⟩ (hs x hx))
  choose a ha b hb q hq hSub hAvoid using hTrim
  let L : TWLinkage G A B (depth+1) := {
    first := a
    last := b
    path := q
    isPath := hq
    first_mem := ha
    last_mem := hb
    disjoint := fun i j hij => disjoint_left.mpr fun x hi hj =>
      disjoint_left.mp (hDis hij) (hSub i x hi) (hSub j x hj) }
  exact (Nat.not_succ_le_self depth) (hDepth A B hA (twSegment_compl hA)
    disjoint_sdiff_right (depth+1) L hAvoid)

end Paper2.Surfaces
