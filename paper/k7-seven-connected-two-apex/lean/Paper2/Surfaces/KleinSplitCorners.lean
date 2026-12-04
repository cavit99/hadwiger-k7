module

public import Paper2.Surfaces.KleinConforming
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The two crossed facial disks are exactly the two changes of side
in the cyclic order at the split vertex. -/

public section

namespace Paper2.Surfaces.HegdeThomas

open Set SimpleGraph

private theorem circuit_neighbour_pair {V : Type} [Finite V] {G : SimpleGraph V}
    {C : G.Subgraph} (hC : IsCircuit C) {v a b : V}
    (ha : C.Adj v a) (hb : C.Adj v b) (hab : a ≠ b) :
    C.neighborSet v = {a,b} := by
  obtain ⟨x,p,hp,rfl⟩ := hC
  have hv : v ∈ p.support := (p.mem_verts_toSubgraph).mp (p.toSubgraph.edge_vert ha)
  have hCard := hp.ncard_neighborSet_toSubgraph_eq_two hv
  symm
  exact Set.eq_of_subset_of_ncard_le
    (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨ha,hb⟩)
    (by rw [hCard,ncard_pair hab])

private theorem not_two_cycle_of_reachable {H : Type} {next : H → H}
    (hCard : 3 ≤ Nat.card H) (hReach : ∀ a b, Relation.ReflTransGen (fun x y => y = next x) a b)
    {a : H} (ha : next a ≠ a) : next (next a) ≠ a := by
  classical
  intro h
  have hall : ∀ b, b ∈ ({a,next a} : Set H) := by
    intro b
    have hr := hReach a b
    induction hr with
    | refl => exact mem_insert _ _
    | tail _ hs ih =>
      subst_vars
      rcases mem_insert_iff.mp ih with rfl | hi
      · exact mem_insert_of_mem _ rfl
      · rw [mem_singleton_iff.mp hi, h]
        exact mem_insert _ _
  have hSmall : (univ : Set H) = {a,next a} := subset_antisymm (fun b _ => hall b) (subset_univ _)
  have hSize := congrArg ncard hSmall
  rw [ncard_univ,ncard_pair ha.symm] at hSize
  omega

/-- When the corners of a drawing are read in cyclic order, the two
incidences at a corner determine its facial circuit uniquely. The only
corners whose incidences are assigned different endpoints are the two
crossed faces. -/
theorem Split.two_change_corners {V H : Type} [Finite V] {G : SimpleGraph V}
    {v : V} {S : Split G v} {D : Disks G} (hS : S.Conforming D)
    (hCircuit : ∀ C ∈ D, IsCircuit C)
    (q : H ≃ G.neighborSet v) {next : H → H}
    (hNext : ∀ k, next k ≠ k)
    (hReach : ∀ a b, Relation.ReflTransGen (fun x y => y = next x) a b)
    (face : H → D)
    (hCorner : ∀ k, (face k).val.Adj v (q k).val ∧ (face k).val.Adj v (q (next k)).val)
    (hFaces : ∀ C : D, v ∈ C.val.verts → C ∈ range face) :
    Function.Injective face ∧
      ∃ a b : H, a ≠ b ∧
        ∀ k, (¬ ((q k).val ∈ S.first ↔ (q (next k)).val ∈ S.first)) ↔ k = a ∨ k = b := by
  classical
  have hV : 3 ≤ (G.neighborSet v).ncard := by
    have hAdd := ncard_sdiff S.subset
    have hLe := ncard_le_ncard S.subset
    have h₁ := S.first_size
    have h₂ := S.second_size
    omega
  have hCard : 3 ≤ Nat.card H := by
    rw [Nat.card_congr q]
    exact hV
  let x (k : H) : V := (q k).val
  have hx : Function.Injective x := Subtype.val_injective.comp q.injective
  have hPair (k : H) : (face k).val.neighborSet v = {x k,x (next k)} :=
    circuit_neighbour_pair (hCircuit _ (face k).property)
      (hCorner k).1 (hCorner k).2 (fun h => hNext k (hx h.symm))
  have hInj : Function.Injective face := by
    intro a b hab
    have ha : x a ∈ (face b).val.neighborSet v := hab ▸ (hCorner a).1
    rw [hPair b,mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with ha | ha
    · exact hx ha
    · have hab' : a = next b := hx ha
      have hn : x (next a) ∈ (face b).val.neighborSet v := hab ▸ (hCorner a).2
      rw [hPair b,mem_insert_iff,mem_singleton_iff] at hn
      rcases hn with hn | hn
      · exact (not_two_cycle_of_reachable hCard hReach (hNext b)
          ((congrArg next hab'.symm).trans (hx hn))).elim
      · exact (hNext a ((hx hn).trans hab'.symm)).elim
  have hCross (k : H) : S.Crosses (face k).val ↔ ¬ (x k ∈ S.first ↔ x (next k) ∈ S.first) := by
    constructor
    · rintro ⟨u,hu,w,hw,hvu,hvw⟩ he
      change u ∈ (face k).val.neighborSet v at hvu
      change w ∈ (face k).val.neighborSet v at hvw
      rw [hPair k,mem_insert_iff,mem_singleton_iff] at hvu hvw
      rcases hvu with rfl | rfl <;> rcases hvw with rfl | rfl
      · exact hw hu
      · exact hw (he.mp hu)
      · exact hw (he.mpr hu)
      · exact hw hu
    · intro h
      by_cases ha : x k ∈ S.first
      · exact ⟨x k,ha,x (next k),fun hb => h (iff_of_true ha hb),(hCorner k).1,(hCorner k).2⟩
      · have hb : x (next k) ∈ S.first := by
          by_contra hb
          exact h (iff_of_false ha hb)
        exact ⟨x (next k),hb,x k,ha,(hCorner k).2,(hCorner k).1⟩
  obtain ⟨C,hC,C',hC',hne,hCut,hCut',hOnly,_⟩ := hS
  have hv (C : G.Subgraph) (h : S.Crosses C) : v ∈ C.verts := by
    obtain ⟨_,_,_,_,ha,_⟩ := h
    exact C.edge_vert ha
  obtain ⟨a,ha⟩ := hFaces ⟨C,hC⟩ (hv C hCut)
  obtain ⟨b,hb⟩ := hFaces ⟨C',hC'⟩ (hv C' hCut')
  have ha' : (face a).val = C := congrArg Subtype.val ha
  have hb' : (face b).val = C' := congrArg Subtype.val hb
  refine ⟨hInj,a,b,fun e => hne (ha'.symm.trans ((congrArg (fun k => (face k).val) e).trans hb')),?_⟩
  intro k
  rw [← hCross k]
  constructor
  · intro h
    rcases hOnly _ (face k).property h with h | h
    · exact Or.inl (hInj (Subtype.ext (h.trans ha'.symm)))
    · exact Or.inr (hInj (Subtype.ext (h.trans hb'.symm)))
  · rintro (rfl | rfl)
    · exact ha'.symm ▸ hCut
    · exact hb'.symm ▸ hCut'

end Paper2.Surfaces.HegdeThomas
