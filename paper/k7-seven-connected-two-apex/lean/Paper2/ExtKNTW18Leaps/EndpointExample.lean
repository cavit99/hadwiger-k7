module

public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts
public import GraphMinor.GM09.Section2e
import Mathlib.Combinatorics.Graph.Simple

public section

namespace Paper2.ExtKNTW18Leaps.EndpointExample

open Set Graph GraphMinor.Surface GraphMinor.GM09

abbrev Vertex := Fin 6 ⊕ Fin 6

def source : Set Vertex := range Sum.inl
def target : Set Vertex := range Sum.inr

private def between (i j : Fin 6) : Prop :=
  (i = j ∧ i ≠ 5) ∨ (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0)

private def simple : SimpleGraph Vertex where
  Adj
    | .inl _, .inl _ => False
    | .inl i, .inr j => between i j
    | .inr j, .inl i => between i j
    | .inr i, .inr j => i ≠ j
  symm := ⟨by rintro (i | i) (j | j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (i | i) hi <;> contradiction⟩

private abbrev G := Graph.ofSimpleGraph simple

private def list : List Vertex := List.ofFn (fun i : Fin 6 => Sum.inl i)
private theorem list_nodup : list.Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => Sum.inl.inj h)
private theorem list_nonempty : list ≠ [] := by simp [list]

noncomputable def society : Society Vertex (Sym2 Vertex) :=
  ⟨G, CyclicPerm.ofNodupList list list_nodup list_nonempty, Set.toFinite _, Set.toFinite _,
    fun _ _ => mem_univ _⟩

private theorem bar_eq : society.Ω.bar = source := by
  change (CyclicPerm.ofNodupList list list_nodup list_nonempty).bar = source
  rw [CyclicPerm.ofNodupList_bar]
  ext v
  exact List.mem_ofFn

/-- Every separation keeping the source boundary on the right and
excluding a target vertex from that side has order at least six. -/
theorem six_connected : society.IsKConnected 6 := by
  classical
  intro k hk L M hsep
  have h := hsep.1.1
  have hs : source ⊆ V(M) := bar_eq ▸ hsep.1.2
  obtain ⟨z, hzG, hzM⟩ := not_subset.mp (fun hsub => hsep.2.2
    (h.2.1.vertexSet_mono.antisymm hsub))
  have left_of_adj {x y : Vertex} (hxm : x ∉ V(M)) (hxy : simple.Adj x y) :
      y ∈ V(L) := by
    obtain ⟨e, he⟩ := (Graph.ofSimpleGraph_adj_iff x y).mpr hxy
    rcases (show e ∈ E(L) ∪ E(M) from h.2.2.2.1.symm ▸ he.edge_mem) with heL | heM
    · exact ((h.1.isLink_iff heL).mpr he).right_mem
    · exact (hxm ((h.2.1.isLink_iff heM).mpr he).left_mem).elim
  have hB (i : Fin 6) : Sum.inr i ∈ V(L) := by
    cases z with
    | inl j => exact (hzM (hs (mem_range_self j))).elim
    | inr j =>
      by_cases he : j = i
      · subst i
        exact (show Sum.inr j ∈ V(L) ∪ V(M) from h.2.2.1.symm ▸ hzG).resolve_right hzM
      · exact left_of_adj hzM he
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 5
  have hm (i : Fin 6) : simple.Adj (Sum.inr i) (Sum.inl (σ i)) := by
    change between (σ i) i
    fin_cases i <;> simp [between, σ, Equiv.swap_apply_def]
  let f (i : Fin 6) : ↥(V(L) ∩ V(M)) :=
    if hi : Sum.inr i ∈ V(M) then ⟨Sum.inr i, hB i, hi⟩
    else ⟨Sum.inl (σ i), left_of_adj hi (hm i), hs (mem_range_self _)⟩
  have hf : Function.Injective f := by
    intro i j he
    have hh := congrArg Subtype.val he
    by_cases hi : Sum.inr i ∈ V(M) <;> by_cases hj : Sum.inr j ∈ V(M)
    · simpa [f, hi, hj] using hh
    · simp [f, hi, hj] at hh
    · simp [f, hi, hj] at hh
    · exact σ.injective (by simpa [f, hi, hj] using hh)
  have hfinite := society.finite_V.subset
    (inter_subset_left.trans h.1.vertexSet_mono : V(L) ∩ V(M) ⊆ V(society.G))
  have : Finite ↥(V(L) ∩ V(M)) := hfinite.to_subtype
  have hcard := Nat.card_le_card_of_injective f hf
  have hk' := hsep.2.1
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hcard
  omega

/-- The distinguished spokes are the first five matching edges. -/
noncomputable def spokes : OrderedLinkage society.G source target 5 where
  length _ := 1
  vertex i j := if j = 0 then Sum.inl i.castSucc else Sum.inr i.castSucc
  mem_graph _ _ := mem_univ _
  mem_source i j := by fin_cases j <;> simp [source]
  mem_target i j := by fin_cases j <;> simp [target]

private theorem source_end (i : Fin 5) : spokes.vertex i 0 = Sum.inl i.castSucc := by
  change (if (0 : Fin 2) = 0 then Sum.inl i.castSucc else Sum.inr i.castSucc) = _
  exact ite_eq_left rfl

private theorem target_end (i : Fin 5) : spokes.vertex i 1 = Sum.inr i.castSucc := by
  change (if (1 : Fin 2) = 0 then Sum.inl i.castSucc else Sum.inr i.castSucc) = _
  exact ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)

theorem spokes_disjoint : Pairwise (fun i j => Disjoint (range (spokes.vertex i))
    (range (spokes.vertex j))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro v ⟨p, rfl⟩ ⟨q, he⟩
  fin_cases p <;> fin_cases q
  · change spokes.vertex j 0 = spokes.vertex i 0 at he
    exact hij.symm (by simpa only [source_end, Sum.inl.injEq, Fin.castSucc_inj] using he)
  · change spokes.vertex j 1 = spokes.vertex i 0 at he
    rw [target_end, source_end] at he
    exact Sum.inr_ne_inl he
  · change spokes.vertex j 0 = spokes.vertex i 1 at he
    rw [source_end, target_end] at he
    exact Sum.inl_ne_inr he
  · change spokes.vertex j 1 = spokes.vertex i 1 at he
    exact hij.symm (by simpa only [target_end, Sum.inr.injEq, Fin.castSucc_inj] using he)

theorem spokes_are_paths (i : Fin 5) :
    ∃ P, IsFromToPathWithEnds society.G P source target (spokes.vertex i 0)
      (spokes.vertex i 1) ∧ range (spokes.vertex i) = V(P) := by
  have hin : (Graph.ofSimpleGraph simple).IsLink s(Sum.inl i.castSucc, Sum.inr i.castSucc)
      (Sum.inl i.castSucc) (Sum.inr i.castSucc) := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨rfl, show between i.castSucc i.castSucc from Or.inl ⟨rfl, Fin.castSucc_ne_last i⟩⟩
  let W : GraphWalk society.G (Sum.inl i.castSucc) (Sum.inr i.castSucc) :=
    .cons hin (.nil (mem_univ _))
  let P := walkSubgraph W
  have hwalk : W.IsSimple := by change [Sum.inl i.castSucc, Sum.inr i.castSucc].Nodup; simp
  have hV : V(P) = {Sum.inl i.castSucc, Sum.inr i.castSucc} := by
    rw [vertexSet_walkSubgraph]
    ext v
    change v ∈ [Sum.inl i.castSucc, Sum.inr i.castSucc] ↔ _
    simp
  refine ⟨P, ⟨isGraphPathWithEnds_walkSubgraph hwalk, ?_, ?_⟩, ?_⟩
  · rw [hV]
    ext v
    cases v with
    | inl j => simp [source, source_end]
    | inr j => simp [source, source_end]
  · rw [hV]
    ext v
    cases v with
    | inl j => simp [target, target_end]
    | inr j => simp [target, target_end]
  · rw [hV]
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [spokes]
    · rintro (rfl | rfl)
      · exact mem_range_self (f := spokes.vertex i) 0
      · exact mem_range_self (f := spokes.vertex i) 1

private theorem unused_source {x : Vertex} (hx : x ∈ source)
    (hfree : ∀ i j, spokes.vertex i j ≠ x) : x = Sum.inl 5 := by
  obtain ⟨i, rfl⟩ := hx
  congr
  by_contra hi
  have hlt : i.val < 5 := by omega
  exact hfree ⟨i.val, hlt⟩ 0 (by rw [source_end]; rfl)

private theorem unused_target {x : Vertex} (hx : x ∈ target)
    (hfree : ∀ i j, spokes.vertex i j ≠ x) : x = Sum.inr 5 := by
  obtain ⟨i, rfl⟩ := hx
  congr
  by_contra hi
  have hlt : i.val < 5 := by omega
  exact hfree ⟨i.val, hlt⟩ 1 (by rw [target_end]; rfl)

private theorem no_free_bridge : ¬ spokes.Bridge (Sum.inl 5) (Sum.inr 5) := by
  rintro ⟨P, ⟨hP, W, hsimple, hV, _⟩, havoid⟩
  have hcover : ∀ v ∈ W.support, v = (Sum.inl 5 : Vertex) ∨ v = Sum.inr 5 := by
    intro v hv
    by_contra! hn
    apply havoid v (hV.symm ▸ hv) hn.1 hn.2
    cases v with
    | inl i => exact Or.inl (Or.inl (mem_range_self i))
    | inr i => exact Or.inl (Or.inr (mem_range_self i))
  cases W with
  | cons hl rest =>
    rcases hcover _ (List.mem_cons_of_mem _ rest.start_mem_support) with he | he
    · exact (List.nodup_cons.mp hsimple).1 (he ▸ rest.start_mem_support)
    · have hadj := (Graph.ofSimpleGraph_adj_iff _ _).mp ⟨_, hl.mono hP⟩
      rw [he] at hadj
      exact (show ¬ between 5 5 by simp [between]) hadj

/-- Society connectivity alone cannot make the backward steps strictly
internal to prescribed spokes. The example has five disjoint spokes and
a six-connected source boundary. Its only free source and target are
nonadjacent, and every graph vertex lies in the frame. -/
theorem no_strictly_internal_augmentation :
    ¬ ∃ x ∈ source, ∃ y ∈ target,
      (∀ i j, spokes.vertex i j ≠ x) ∧ (∀ i j, spokes.vertex i j ≠ y) ∧
      ∃ l, spokes.BridgeChain x y l ∧
        l.IsChain (fun a b => ∃ (i : Fin 5) (p q : Fin (spokes.length i + 1)),
          0 < p ∧ p < q ∧ q < Fin.last (spokes.length i) ∧
          a.2 = spokes.vertex i q ∧ b.1 = spokes.vertex i p) := by
  rintro ⟨x, hx, y, hy, hfx, hfy, l, hc, hstrict⟩
  have hxx := unused_source hx hfx
  have hyy := unused_target hy hfy
  subst x
  subst y
  rcases l with _ | ⟨⟨a, b⟩, l⟩
  · have hn := hc.first
    simp at hn
  cases l with
  | nil =>
    have ha : a = Sum.inl 5 := by simpa using hc.first
    have hb : b = Sum.inr 5 := by simpa using hc.last
    exact no_free_bridge (ha ▸ hb ▸ hc.paths (a, b) List.mem_cons_self)
  | cons c l =>
    obtain ⟨i, p, q, hp, hpq, hq, _, _⟩ := (List.isChain_cons_cons.mp hstrict).1
    change p.val < q.val at hpq
    change q.val < (Fin.last (spokes.length i)).val at hq
    simp [spokes] at hq
    omega

end Paper2.ExtKNTW18Leaps.EndpointExample
