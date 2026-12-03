module

public import Paper2.Surfaces.Planarity
import GraphMinor.Crossing.PlanarSubdiv
import GraphMinor.GM09.Basic
import GraphMinor.GM16.SubcubicEdgePaths
import GraphMinor.Minor.Basic

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM09 SimpleGraph Set

private abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

private theorem k33_degree (v : Fin 3 ⊕ Fin 3) : (K33.neighborSet v).ncard ≤ 3 := by
  cases v with
  | inl i =>
    have h : K33.neighborSet (.inl i) = range Sum.inr := by
      ext x
      cases x <;> simp [K33, completeBipartiteGraph_adj]
    rw [h, ncard_range_of_injective Sum.inr_injective]
    simp
  | inr j =>
    have h : K33.neighborSet (.inr j) = range Sum.inl := by
      ext x
      cases x <;> simp [K33, completeBipartiteGraph_adj]
    rw [h, ncard_range_of_injective Sum.inl_injective]
    simp

private theorem support_chain {V : Type} {G : SimpleGraph V} {P : Graph V (Sym2 V)}
    (hP : P ≤ Graph.ofSimpleGraph G) {a b : V} (W : GraphWalk P a b) :
    List.IsChain G.Adj W.support := by
  induction W with
  | nil _ => simp
  | cons h W ih =>
    rw [GraphWalk.support_cons, W.support_eq_cons]
    obtain ⟨heq, he⟩ := (Graph.ofSimpleGraph_isLink _ _ _ _).mp (hP.isLink_mono h)
    exact List.isChain_cons_cons.mpr ⟨(mem_edgeSet (G := G)).mp (heq ▸ he),
      W.support_eq_cons ▸ ih⟩

private theorem support_getLast {V : Type} {P : Graph V (Sym2 V)} {a b : V}
    (W : GraphWalk P a b) : W.support.getLast? = some b := by
  induction W with
  | nil _ => rfl
  | cons h W ih =>
    rw [GraphWalk.support_cons, List.getLast?_cons_of_ne_nil W.support_ne_nil, ih]

private theorem support_ends {V : Type} {P : Graph V (Sym2 V)} {a b : V}
    (W : GraphWalk P a b) (hab : a ≠ b) : ∃ L, W.support = a :: L ++ [b] := by
  cases W with
  | nil _ => exact (hab rfl).elim
  | cons h W =>
    exact ⟨W.support.dropLast, congrArg (List.cons a)
      (List.dropLast_append_getLast? _ (support_getLast W)).symm⟩

/-- A complete bipartite minor with both classes of size three rules out
a plane embedding. Its maximum degree is three, so the minor gives nine
internally disjoint replacing paths to which the subdivision obstruction
applies. -/
theorem not_planar_of_k33_minor {V : Type} [Finite V] {G : SimpleGraph V}
    (h : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) : ¬ IsPlanar G := by
  classical
  obtain ⟨M⟩ := h
  let v : V := (M.connected (.inl 0)).nonempty.some
  have : Nonempty (Sym2 V) := ⟨s(v, v)⟩
  obtain ⟨bags, edges, hmodel⟩ := exists_isMinorModel_of_isIsoMinor
    (toFinite _) (toFinite _) (MinorModel.isIsoMinor M)
  obtain ⟨c, P, hc, _, hpaths, hinter⟩ := GM16.exists_subcubic_edge_paths hmodel k33_degree
  let e (i j : Fin 3) : K33.edgeSet :=
    ⟨s(Sum.inl i, Sum.inr j), by simp [K33, completeBipartiteGraph_adj]⟩
  have he (i j i' j' : Fin 3) (hne : (i, j) ≠ (i', j')) : e i j ≠ e i' j' := by
    intro heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with h | h
    · exact hne (Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2))
    · exact Sum.inl_ne_inr h.1
  have horient (i j : Fin 3) :
      IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P (e i j)) (c (.inl i)) (c (.inr j)) ∧
      (P (e i j)).vertexSet ∩ range c = {c (.inl i), c (.inr j)} := by
    obtain ⟨a, b, hab, _, hp, _, hr⟩ := hpaths (e i j)
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp, hr⟩
    · exact ⟨IsGraphPathWithEnds.symm hp, hr.trans (pair_comm _ _)⟩
  have hlists (i j : Fin 3) : ∃ L : List V,
      HP25.IsPathList G univ L ∧ (∃ mid, L = c (.inl i) :: mid ++ [c (.inr j)]) ∧
      (P (e i j)).vertexSet = {v | v ∈ L} := by
    obtain ⟨hle, W, hW, hverts, _⟩ := (horient i j).1
    exact ⟨W.support, ⟨hW, support_chain hle W, fun _ _ => mem_univ _⟩,
      support_ends W (fun h => Sum.inl_ne_inr (hc h)), hverts⟩
  choose L hlist hends hverts using hlists
  apply Crossing.not_planar_of_K33_subdivision (a := fun i => c (.inl i))
    (b := fun j => c (.inr j)) (L := L)
    (hc.comp Sum.inl_injective) (hc.comp Sum.inr_injective)
    (fun _ _ h => Sum.inl_ne_inr (hc h)) hlist hends
  intro i j i' j' hne x hx hx'
  have hm : x ∈ (P (e i j)).vertexSet ∩ (P (e i' j')).vertexSet :=
    ⟨(hverts i j).symm ▸ hx, (hverts i' j').symm ▸ hx'⟩
  have hr := hinter _ _ (he _ _ _ _ hne) hm
  have hends₁ := (horient i j).2 ▸
    (show x ∈ (P (e i j)).vertexSet ∩ range c from ⟨hm.1, hr⟩)
  have hends₂ := (horient i' j').2 ▸
    (show x ∈ (P (e i' j')).vertexSet ∩ range c from ⟨hm.2, hr⟩)
  rcases mem_insert_iff.mp hends₁ with hx | hx <;>
    rcases mem_insert_iff.mp hends₂ with hx' | hx'
  · exact Or.inl ⟨Sum.inl.inj (hc (hx.symm.trans hx')), hx⟩
  · exact (Sum.inl_ne_inr (hc (hx.symm.trans hx'))).elim
  · exact (Sum.inl_ne_inr (hc (hx'.symm.trans hx))).elim
  · exact Or.inr ⟨Sum.inr.inj (hc (hx.symm.trans hx')), hx⟩

end Paper2.Surfaces
