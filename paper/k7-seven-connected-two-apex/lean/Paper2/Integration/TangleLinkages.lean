module

public import Paper2.ExtLinkages
public import Paper2.HighTangle.External

@[expose] public section

namespace Paper2.Integration

open SimpleGraph Set HighTangle

variable {V : Type} {G : SimpleGraph V} {X Y : Set V}

/-- Reindex a source linkage by its finite set of sources, keeping its pairing. -/
theorem kw2010_unique_linkage : HighTangle.KW2010_unique_linkage := by
  intro k _
  obtain ⟨w, hw⟩ := ExtLinkages.kw2010_unique_linkage k
  refine ⟨w, ?_⟩
  intro V _ G X Y P _ hX _ hP hspan
  let := Fintype.ofFinite X
  let e : Fin k ≃ X := (Fintype.equivFinOfCardEq
    (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  let L : ExtLinkages.PairedLinkage G (fun i => (e i).val) (P.finish ∘ e) :=
    ⟨fun i => P.walk (e i), fun i => P.isPath (e i), fun _ _ hij => P.disjoint (e.injective.ne hij)⟩
  have hL : L.support = univ := by
    rw [← hP]
    ext v
    rw [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨x, hx⟩ => ⟨e.symm x, ?_⟩⟩
    change v ∈ (P.walk (e (e.symm x))).support
    rwa [e.apply_symm_apply]
  refine hw L hL fun Q => ?_
  let R : SourceLinkage G X Y :=
    { finish := P.finish
      finish_mem := P.finish_mem
      walk := fun x => (Q.walk (e.symm x)).copy
        (congrArg Subtype.val (e.apply_symm_apply x)) (congrArg P.finish (e.apply_symm_apply x))
      isPath := fun x => by simpa using Q.isPath (e.symm x)
      disjoint := fun x y hxy => by
        simpa using Q.disjoint (e.symm.injective.ne hxy) }
  have hR := hspan R rfl
  rw [hL, ← hR]
  ext v
  rw [mem_iUnion]
  simp only [R, ExtLinkages.PairedLinkage.support, mem_ofPred_eq, Walk.support_copy]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, by rwa [e.symm_apply_apply]⟩, fun ⟨x, hx⟩ => ⟨e.symm x, hx⟩⟩

private def toPackingFan {x : V} {d : ℕ} (hx : x ∈ X) (P : Fan G x Y d) :
    ExtLinkages.Fan G X Y d where
  centre := x
  tip := P.last
  arm i := .cons (P.edge i) (P.walk i)
  isPath i := by simpa [Walk.isPath_def] using ⟨P.center_avoided i, (P.isPath i).support_nodup⟩
  nontrivial _ := by simp
  centre_mem := hx
  tip_mem := P.last_mem
  disjoint := P.disjoint

private def fromPackingFan {d : ℕ} (F : ExtLinkages.Fan G X Y d) : Fan G F.centre Y d where
  first i := (F.arm i).snd
  last := F.tip
  edge i := Walk.adj_snd (F.nontrivial i)
  walk i := (F.arm i).tail
  isPath i := (F.isPath i).tail
  last_mem := F.tip_mem
  center_avoided i := by
    have h := (F.isPath i).support_nodup
    rw [← Walk.cons_support_tail (F.nontrivial i)] at h
    exact (List.nodup_cons.mp h).1
  disjoint i j hij := by
    simpa only [(F.arm i).support_tail_of_not_nil (F.nontrivial i),
      (F.arm j).support_tail_of_not_nil (F.nontrivial j)] using F.disjoint hij

private theorem toPackingFan_vertices {x : V} {d : ℕ} (hx : x ∈ X) (P : Fan G x Y d) :
    (toPackingFan hx P).vertices = P.vertices := by
  ext v
  simp only [ExtLinkages.Fan.vertices, Fan.vertices, toPackingFan, mem_union, mem_singleton_iff,
    mem_ofPred_eq, Walk.support_cons, List.mem_cons, mem_insert_iff, mem_iUnion]
  aesop

private theorem fromPackingFan_vertices {d : ℕ} (F : ExtLinkages.Fan G X Y d) :
    (fromPackingFan F).vertices = F.vertices := by
  ext v
  simp only [ExtLinkages.Fan.vertices, Fan.vertices, fromPackingFan, mem_union, mem_singleton_iff,
    mem_ofPred_eq, mem_insert_iff, mem_iUnion]
  constructor
  · rintro (rfl | ⟨i, hi⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨i, ?_⟩
      rw [← Walk.cons_support_tail (F.nontrivial i)]
      exact List.mem_cons_of_mem _ hi
  · rintro (rfl | ⟨i, hi⟩)
    · exact Or.inl rfl
    · rw [← Walk.cons_support_tail (F.nontrivial i), List.mem_cons] at hi
      exact hi.imp_right fun h => ⟨i, h⟩

theorem lt2019_3_5 : HighTangle.LT2019_3_5 := by
  intro m
  refine ⟨(m * 4) ^ 5, ?_⟩
  intro V _ G X Y hXY
  rcases ExtLinkages.lt2019_3_5 (G := G) hXY m 3 with ⟨F, hd⟩ | ⟨Z, hZ, hits⟩
  · refine Or.inl ⟨fun i => (F i).centre, fun i => fromPackingFan (F i),
      fun i => (F i).centre_mem, ?_⟩
    intro i j hij
    simpa only [fromPackingFan_vertices] using hd hij
  · refine Or.inr ⟨Z, hZ, fun x hx P hd => ?_⟩
    obtain ⟨v, hv, hvZ⟩ := hits (toPackingFan hx P)
    exact disjoint_left.mp hd (toPackingFan_vertices hx P ▸ hv) hvZ

private theorem path_support_prefix {u v w : V} (P : G.Walk u v) (Q : G.Walk u w)
    (hP : P.IsPath) (hQ : Q.IsPath) (h : P.edges ⊆ Q.edges) : P.support <+: Q.support := by
  induction P with
  | nil => rw [Walk.support_nil, ← Q.cons_tail_support, List.singleton_prefix_cons_iff]
  | @cons u x v e P ih =>
    have he : s(u, x) ∈ Q.edges := h List.mem_cons_self
    obtain ⟨hx, hnil⟩ := hQ.mk_start_mem_edges_iff.mp he
    subst x
    obtain ⟨hp, hu⟩ := (Walk.cons_isPath_iff _ _).mp hP
    have hsub : P.edges ⊆ Q.tail.edges := by
      intro f hf
      have hmem := h (List.mem_cons_of_mem _ hf)
      rw [← Q.cons_tail_eq hnil, Walk.edges_cons, List.mem_cons] at hmem
      exact hmem.resolve_left fun hEq => hu (P.fst_mem_support_of_mem_edges (hEq ▸ hf))
    rw [Walk.support_cons, ← Walk.cons_support_tail hnil]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih Q.tail hp hQ.tail hsub⟩

/-- Every edge of a walk starting on a linkage path belongs to that same path
if all its edges belong to the linkage. -/
private theorem edges_subset_of_start_mem {P : SourceLinkage G X Y} (i : X)
    {u v : V} (W : G.Walk u v) (hu : u ∈ (P.walk i).support) (hW : W.edgeSet ⊆ P.edges) :
    W.edges ⊆ (P.walk i).edges := by
  induction W with
  | nil => simp
  | @cons u x v e W ih =>
    have he := hW (Walk.mem_edgeSet.mpr List.mem_cons_self)
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    have hji : j = i := by
      by_contra hne
      exact disjoint_left.mp (P.disjoint hne) ((P.walk j).fst_mem_support_of_mem_edges hj) hu
    subst j
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hj
    · exact ih ((P.walk i).snd_mem_support_of_mem_edges hj)
        (fun _ hmem => hW (Walk.mem_edgeSet.mpr (List.mem_cons_of_mem _ (Walk.mem_edgeSet.mp hmem)))) hf

private theorem source_support_eq_of_edges_eq (P Q : SourceLinkage G X Y) (h : Q.edges = P.edges)
    (i : X) : (Q.walk i).support = (P.walk i).support := by
  have sub (L R : SourceLinkage G X Y) (hLR : L.edges ⊆ R.edges) :
      (L.walk i).edges ⊆ (R.walk i).edges :=
    edges_subset_of_start_mem i (L.walk i) (R.walk i).start_mem_support
      (fun e he => hLR (mem_iUnion.mpr ⟨i, Walk.mem_edgeSet.mp he⟩))
  have hQP := path_support_prefix _ _ (Q.isPath i) (P.isPath i) (sub Q P h.subset)
  have hPQ := path_support_prefix _ _ (P.isPath i) (Q.isPath i) (sub P Q h.symm.subset)
  exact hQP.sublist.eq_of_length_le hPQ.sublist.length_le

theorem dkw2012_5_1 : HighTangle.DKW2012_5_1 := @fun V _ G X Y P hfinish hspan hunique => by
  let := Fintype.ofFinite X
  let e : Fin X.ncard ≃ X := (Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  let L : ExtLinkages.PathFamily G X.ncard := {
    vertices i := (P.walk (e i)).support
    chain i := (P.walk (e i)).isChain_adj_support
    nodup i := (P.isPath (e i)).support_nodup
    disjoint := by
      intro i j hij v hu hv
      exact Set.disjoint_left.mp (P.disjoint (e.injective.ne hij)) hu hv }
  have hL : L.support = univ := by
    rw [← hspan]
    ext v
    rw [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨x, hx⟩ => ⟨e.symm x, ?_⟩⟩
    change v ∈ (P.walk (e (e.symm x))).support
    rwa [e.apply_symm_apply]
  have hsingular : L.Singular := by
    intro Q _ hhead hback
    have hstart (i) : (Q.vertices i).head? = some (e i).val := by
      rw [hhead]
      change (P.walk (e i)).support.head? = _
      rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
    have hne (i) : Q.vertices i ≠ [] := by
      intro h
      simpa [h] using hstart i
    let finish (i) := (Q.vertices i).getLast (hne i)
    have hlast (i) : (Q.vertices i).getLast? = some (finish i) :=
      List.getLast?_eq_some_getLast (hne i)
    have last_mem (i) : finish i ∈ Y := by
      have h : finish i ∈ Q.back := ⟨i, hlast i⟩
      rw [hback] at h
      obtain ⟨j, hj⟩ := h
      change (P.walk (e j)).support.getLast? = _ at hj
      rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support] at hj
      have he := Option.some.inj hj
      exact he ▸ P.finish_mem (e j)
    let walk (i) : G.Walk (e i).val (finish i) :=
      (Walk.ofSupport _ (hne i) (Q.chain i)).copy (by
        exact Option.some.inj ((List.head?_eq_some_head (hne i)).symm.trans (hstart i))) rfl
    have hwalk (i) : (walk i).support = Q.vertices i := by
      simp [walk, Walk.support_ofSupport]
    let R : SourceLinkage G X Y := {
      finish x := finish (e.symm x)
      finish_mem x := last_mem (e.symm x)
      walk x := (walk (e.symm x)).copy (congrArg Subtype.val (e.apply_symm_apply x)) rfl
      isPath x := by rw [Walk.isPath_def, Walk.support_copy, hwalk]; exact Q.nodup _
      disjoint x y hxy := by
        apply Set.disjoint_left.mpr
        simp only [mem_ofPred_eq, Walk.support_copy, hwalk]
        exact fun _ hv hw => Q.disjoint (e.symm.injective.ne hxy) hv hw }
    have hR : Function.Bijective (fun x : X => (⟨R.finish x, R.finish_mem x⟩ : Y)) := by
      constructor
      · intro x y hxy
        by_contra h
        have hv : finish (e.symm x) ∈ Q.vertices (e.symm x) := List.getLast_mem (hne _)
        have hw : finish (e.symm y) ∈ Q.vertices (e.symm y) := List.getLast_mem (hne _)
        have he : finish (e.symm x) = finish (e.symm y) := congrArg Subtype.val hxy
        exact Q.disjoint (e.symm.injective.ne h) hv (he.symm ▸ hw)
      · intro y
        obtain ⟨x, hx⟩ := hfinish.surjective y
        have h : y.val ∈ L.back := by
          refine ⟨e.symm x, ?_⟩
          change (P.walk (e (e.symm x))).support.getLast? = _
          rw [e.apply_symm_apply, List.getLast?_eq_some_getLast (Walk.support_ne_nil _),
            Walk.getLast_support]
          exact congrArg (fun v : Y => some v.val) hx
        rw [← hback] at h
        obtain ⟨i, hi⟩ := h
        refine ⟨e i, Subtype.ext ?_⟩
        change finish (e.symm (e i)) = _
        rw [e.symm_apply_apply]
        exact Option.some.inj ((hlast i).symm.trans hi)
    funext i
    have he := source_support_eq_of_edges_eq P R (hunique R hR) (e i)
    simpa [R, L, hwalk] using he
  obtain ⟨m, D, hD, _⟩ := ExtLinkages.dkw2012_5_1 L hsingular hL
  exact ⟨m, D, hD⟩

end Paper2.Integration
