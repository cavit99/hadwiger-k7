module

public import Paper2.ExtBridges.DiscSocieties
public import Paper2.ExtBridges.Wagner
public import GraphMinor.GM09.Defs
import GraphMinor.HP25.Society
import GraphMinor.Crossing.PlanarEuler
import GraphMinor.Compute.Bridge13

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem adj_in_separation {A B : Graph V (Sym2 V)}
    (h : GM06.IsGraphSeparation (Graph.ofSimpleGraph G) A B) {u v : V} (e : G.Adj u v) :
    (u ∈ A.vertexSet ∧ v ∈ A.vertexSet) ∨ (u ∈ B.vertexSet ∧ v ∈ B.vertexSet) := by
  have el : (Graph.ofSimpleGraph G).IsLink s(u, v) u v := ⟨rfl, e⟩
  have hm : s(u, v) ∈ A.edgeSet ∪ B.edgeSet := h.2.2.2.1 ▸ el.edge_mem
  rcases hm with ha | hb
  · have ea := (h.1.isLink_iff ha).mpr el
    exact Or.inl ⟨ea.left_mem, ea.right_mem⟩
  · have eb := (h.2.1.isLink_iff hb).mpr el
    exact Or.inr ⟨eb.left_mem, eb.right_mem⟩

private theorem walk_stays_on_side {A B : Set V}
    (side : ∀ ⦃x y⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    {u v : V} (p : G.Walk u v) (hu : u ∈ A)
    (havoid : Disjoint {x | x ∈ p.support} (A ∩ B)) : {x | x ∈ p.support} ⊆ A := by
  induction p with
  | nil => simpa using hu
  | @cons u w v e p ih =>
    have hw : w ∈ A := by
      rcases side e with h | h
      · exact h.2
      · exact (Set.disjoint_left.mp havoid (Walk.start_mem_support _) ⟨hu, h.1⟩).elim
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hu
    · exact ih hw (havoid.mono_left (fun _ hx => List.mem_cons_of_mem _ hx)) h

private theorem exists_walk_of_graph_path {P : Graph V (Sym2 V)} {u v : V}
    (h : IsGraphPathWithEnds (Graph.ofSimpleGraph G) P u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ {x | x ∈ p.support} = P.vertexSet := by
  obtain ⟨hle, W, hW, hV, _⟩ := h
  obtain ⟨W', hs, _⟩ := GM09.exists_walk_up_of_le hle W
  have hsimple : W'.IsSimple := by
    unfold GraphWalk.IsSimple
    rwa [hs]
  exact ⟨W'.toSimpleGraphWalk, GraphWalk.isPath_toSimpleGraphWalk hsimple, by
    rw [GraphWalk.support_toSimpleGraphWalk, hs, hV]⟩

private theorem support_dropLast_eq {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hn : ¬ p.Nil) :
    {x | x ∈ p.dropLast.support} = {x | x ∈ p.support} \ {v} := by
  have hs := p.support_dropLast_concat hn
  have hnd : (p.dropLast.support ++ [v]).Nodup := hs ▸ hp.support_nodup
  have hv : v ∉ p.dropLast.support := fun h =>
    (List.nodup_append'.mp hnd).2.2 h (by simp)
  ext x
  change x ∈ p.dropLast.support ↔ x ∈ p.support ∧ x ≠ v
  rw [← hs, List.mem_append, List.mem_singleton]
  exact ⟨fun h => ⟨Or.inl h, fun e => hv (e ▸ h)⟩,
    fun h => h.1.resolve_right h.2⟩

private theorem connected_patch_union {ι : Type} (A : ι → Set V)
    {x : V} (hx : ∀ i, x ∈ A i) [Nonempty ι] (hc : ∀ i, (G.induce (A i)).Connected) :
    (G.induce (⋃ i, A i)).Connected := by
  apply SimpleGraph.induce_connected_of_patches x (mem_iUnion.mpr ⟨Classical.arbitrary ι, hx _⟩)
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact ⟨A i, subset_iUnion A i, hx i, hi, (hc i).preconnected _ _⟩

private theorem component_touches_separator [Finite V] (conn : IsKConnected 3 G)
    {T : Set V} (hT : T.ncard ≤ 3) (C : (G.induce Tᶜ).ConnectedComponent) {t : V}
    (ht : t ∈ T) : ∃ v ∈ Subtype.val '' C.supp, G.Adj v t := by
  classical
  by_contra! h
  let A : Set V := Subtype.val '' C.supp
  let B : Set V := (A ∪ (T \ {t}))ᶜ
  have nonemptyA : A.Nonempty := C.nonempty_supp.image _
  have htB : t ∈ B := fun hmem => hmem.elim
    (fun ⟨v, _, hv⟩ => v.property (hv.symm ▸ ht)) (fun hh => hh.2 rfl)
  have disj : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => hb (Or.inl ha))
  have noedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    rintro _ ⟨a, ha, rfl⟩ b hb hab
    by_cases hbt : b ∈ T
    · have eq : b = t := by
        by_contra hn
        exact hb (Or.inr ⟨hbt, hn⟩)
      exact h a.val ⟨a, ha, rfl⟩ (eq ▸ hab)
    · let b₀ : ↥(Tᶜ) := ⟨b, hbt⟩
      exact hb (Or.inl ⟨b₀, C.mem_supp_of_adj_mem_supp ha (show (G.induce Tᶜ).Adj a b₀ from hab), rfl⟩)
  have hsub : (A ∪ B)ᶜ ⊆ T \ {t} := by
    intro z hz
    by_contra hn
    exact hz (Or.inr (fun hmem => hmem.elim (fun ha => hz (Or.inl ha)) hn))
  have hl := conn.2 A B nonemptyA ⟨t, htB⟩ disj noedge
  have hc := (ncard_le_ncard hsub).trans_lt (ncard_sdiff_singleton_lt_of_mem ht)
  omega

private theorem component_image_connected {T : Set V}
    (C : (G.induce Tᶜ).ConnectedComponent) : (G.induce (Subtype.val '' C.supp)).Connected := by
  let e : C.supp ≃ ↥(Subtype.val '' C.supp) :=
    Equiv.ofBijective (fun u => ⟨u.val.val, u.val, u.property, rfl⟩)
      ⟨by
        intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(Subtype.val '' C.supp) => z.val) h)),
        fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩
  let iso : (G.induce Tᶜ).induce C.supp ≃g G.induce (Subtype.val '' C.supp) :=
    ⟨e, fun {_ _} => Iff.rfl⟩
  exact Connected.map iso.toHom iso.surjective C.connected_toSimpleGraph

private theorem tripod_minor [Finite V] (conn : IsKConnected 3 G)
    {A B X : Set V} (hXA : X ⊆ A) (hT : (A ∩ B).ncard ≤ 3)
    (side : ∀ ⦃x y⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (outside : (B \ A).Nonempty) {u v : V} (P : Fin 3 → G.Walk u v)
    (hP : ∀ i, (P i).IsPath)
    (hPX : ∀ i, {x | x ∈ (P i).support} ⊆ X)
    (hinter : ∀ i j, i ≠ j → ∀ x ∈ (P i).support, x ∈ (P j).support → x = u ∨ x = v)
    (s y : Fin 3 → V) (hs : ∀ i, s i ∈ (P i).support ∧ s i ≠ u ∧ s i ≠ v)
    (hy : ∀ i, y i ∈ B) (Q : ∀ i, G.Walk (s i) (y i)) (hQ : ∀ i, (Q i).IsPath)
    (hQX : ∀ i, {x | x ∈ (Q i).support} ∩ X = {s i})
    (hdis : Pairwise (fun i j => Disjoint {x | x ∈ (Q i).support} {x | x ∈ (Q j).support})) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  classical
  let T := A ∩ B
  have hit (i : Fin 3) : ∃ t ∈ (Q i).support, t ∈ T := by
    by_contra! h
    have havoid : Disjoint {x | x ∈ (Q i).support} T := Set.disjoint_left.mpr (fun _ => h _)
    have hY := walk_stays_on_side side (Q i) (hXA (hPX i (hs i).1)) havoid
      (Q i).end_mem_support
    exact h (y i) (Q i).end_mem_support ⟨hY, hy i⟩
  choose t hts ht using hit
  have hti : Function.Injective t := fun i j e => by
    by_contra hij
    exact Set.disjoint_left.mp (hdis hij) (hts i) (e.symm ▸ hts j)
  have htr : range t = T := by
    apply eq_of_subset_of_ncard_le (range_subset_iff.mpr ht)
    rwa [ncard_range_of_injective hti, Nat.card_fin]
  have htUnique (i : Fin 3) {x : V} (hx : x ∈ (Q i).support) (hxT : x ∈ T) : x = t i := by
    obtain ⟨j, rfl⟩ := htr.symm ▸ hxT
    by_contra he
    exact Set.disjoint_left.mp (hdis (fun eq => he (congrArg t eq))) (hts j) hx
  let R (i : Fin 3) := (Q i).takeUntil (t i) (hts i)
  let Rset (i : Fin 3) := {x | x ∈ (R i).support}
  have hRQ (i : Fin 3) : Rset i ⊆ {x | x ∈ (Q i).support} :=
    (Q i).support_takeUntil_subset_support (hts i)
  have hRA (i : Fin 3) : Rset i ⊆ A := by
    intro x hx
    by_cases he : x = t i
    · exact he.symm ▸ (ht i).1
    have hn : ¬ (R i).Nil := by
      intro hn
      have hx' : x ∈ [s i] := (Walk.nil_iff_support_eq.mp hn) ▸ hx
      exact he ((List.mem_singleton.mp hx').trans hn.eq)
    have hdrop := support_dropLast_eq ((hQ i).takeUntil (hts i)) hn
    have hav : Disjoint {z | z ∈ (R i).dropLast.support} T := by
      rw [hdrop]
      exact Set.disjoint_left.mpr (fun z hz hzT => hz.2 (htUnique i (hRQ i hz.1) hzT))
    exact walk_stays_on_side side (R i).dropLast (hXA (hPX i (hs i).1)) hav
      (hdrop.symm ▸ ⟨hx, he⟩)
  obtain ⟨r, hrB, hrA⟩ := outside
  let r₀ : ↥(Tᶜ) := ⟨r, fun h => hrA h.1⟩
  let C := (G.induce Tᶜ).connectedComponentMk r₀
  let D : Set V := Subtype.val '' C.supp
  have hDA : Disjoint D A := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ha
    have hre : r₀ ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    obtain ⟨p⟩ := C.reachable_of_mem_supp hre hx
    let p' := p.map (SimpleGraph.Embedding.induce Tᶜ).toHom
    have hav : Disjoint {z | z ∈ p'.support} T := by
      refine Set.disjoint_left.mpr ?_
      intro z hz ht
      change z ∈ (p.map (SimpleGraph.Embedding.induce Tᶜ).toHom).support at hz
      rw [Walk.support_map] at hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact w.property ht
    have hB := walk_stays_on_side (A := B) (B := A) (fun {_ _} e => (side e).elim Or.inr Or.inl)
      p' hrB (inter_comm A B ▸ hav) p'.end_mem_support
    exact x.property ⟨ha, hB⟩
  let L (i : Fin 3) := (P i).takeUntil (s i) (hs i).1
  let M (i : Fin 3) := ((P i).dropUntil (s i) (hs i).1).reverse
  let Lset (i : Fin 3) := {x | x ∈ (L i).dropLast.support}
  let Mset (i : Fin 3) := {x | x ∈ (M i).dropLast.support}
  have hnL (i : Fin 3) : ¬ (L i).Nil := fun h => (hs i).2.1 h.eq.symm
  have hnM (i : Fin 3) : ¬ (M i).Nil := fun h => (hs i).2.2 h.eq.symm
  have hLpart (i : Fin 3) :
      Lset i = {x | x ∈ (L i).support} \ {s i} :=
    support_dropLast_eq ((hP i).takeUntil (hs i).1) (hnL i)
  have hMpart (i : Fin 3) :
      Mset i = {x | x ∈ ((P i).dropUntil (s i) (hs i).1).support} \ {s i} := by
    rw [show Mset i = {x | x ∈ (M i).support} \ {s i} from
      support_dropLast_eq ((hP i).dropUntil (hs i).1).reverse (hnM i)]
    simp [M, Walk.support_reverse]
  have hLP (i : Fin 3) : Lset i ⊆ {x | x ∈ (P i).support} := by
    rw [hLpart]
    exact sdiff_subset.trans ((P i).support_takeUntil_subset_support (hs i).1)
  have hMP (i : Fin 3) : Mset i ⊆ {x | x ∈ (P i).support} := by
    rw [hMpart]
    exact sdiff_subset.trans ((P i).support_dropUntil_subset_support (hs i).1)
  have hpSplit (i : Fin 3) :
      ((L i).append ((P i).dropUntil (s i) (hs i).1)).IsPath := by
    dsimp [L]
    simpa only [Walk.take_spec] using hP i
  have hLM (i j : Fin 3) : Disjoint (Lset i) (Mset j) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxm
    have hxl : x ∈ {z | z ∈ (L i).support} \ {s i} := hLpart i ▸ hx
    have hxM : x ∈ {z | z ∈ ((P j).dropUntil (s j) (hs j).1).support} \ {s j} := hMpart j ▸ hxm
    by_cases he : i = j
    · subst j
      exact (hpSplit i).ne_of_mem_support_of_append hxM.2 hxl.1 hxM.1 rfl
    · rcases hinter i j he x (hLP i hx) (hMP j hxm) with rfl | rfl
      · exact (hpSplit j).ne_of_mem_support_of_append (hs j).2.1.symm (L j).start_mem_support hxM.1 rfl
      · exact (hpSplit i).ne_of_mem_support_of_append (hs i).2.2.symm hxl.1 (Walk.end_mem_support _) rfl
  have hRailR (i j : Fin 3) {x : V} (hx : x ∈ (P i).support) (hxr : x ∈ Rset j) :
      i = j ∧ x = s i := by
    have he : x = s j := by
      have he' : x ∈ ({s j} : Set V) := hQX j ▸ ⟨hRQ j hxr, hPX i hx⟩
      exact Set.mem_singleton_iff.mp he'
    have hij : i = j := by
      by_contra hn
      exact (hinter i j hn x hx (he.symm ▸ (hs j).1)).elim
        (fun h => (hs j).2.1 (he.symm.trans h)) (fun h => (hs j).2.2 (he.symm.trans h))
    exact ⟨hij, he.trans (congrArg s hij).symm⟩
  let B₀ (i : Fin 3) : Set V := ![⋃ j, Lset j, ⋃ j, Mset j, D] i
  let bags : Fin 3 ⊕ Fin 3 → Set V := Sum.elim B₀ Rset
  have hB₀ (i : Fin 3) : (G.induce (B₀ i)).Connected := by
    fin_cases i
    · apply connected_patch_union Lset (x := u) (fun j => (L j).dropLast.start_mem_support)
      exact fun j => (L j).dropLast.connected_induce_support
    · apply connected_patch_union Mset (x := v) (fun j => (M j).dropLast.start_mem_support)
      exact fun j => (M j).dropLast.connected_induce_support
    · exact component_image_connected C
  have hLA : (⋃ j, Lset j) ⊆ A :=
    iUnion_subset (fun i => (hLP i).trans ((hPX i).trans hXA))
  have hMA : (⋃ j, Mset j) ⊆ A :=
    iUnion_subset (fun i => (hMP i).trans ((hPX i).trans hXA))
  have hLMD : Disjoint (⋃ j, Lset j) (⋃ j, Mset j) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hLM i j) hi hj
  have hblock : Pairwise (fun i j => Disjoint (B₀ i) (B₀ j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hLMD
    · exact hDA.symm.mono_left hLA
    · exact hLMD.symm
    · exact (hij rfl).elim
    · exact hDA.symm.mono_left hMA
    · exact hDA.mono_right hLA
    · exact hDA.mono_right hMA
    · exact (hij rfl).elim
  have hblockR (i j : Fin 3) : Disjoint (B₀ i) (Rset j) := by
    fin_cases i
    · refine Set.disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (show x ≠ s i from (hLpart i ▸ hi).2) (hRailR i j (hLP i hi) hy).2
    · refine Set.disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (show x ≠ s i from (hMpart i ▸ hi).2) (hRailR i j (hMP i hi) hy).2
    · exact hDA.mono_right (hRA j)
  have hcontact (i j : Fin 3) : ∃ x ∈ B₀ i, ∃ z ∈ Rset j, G.Adj x z := by
    fin_cases i
    · exact ⟨(L j).penultimate, mem_iUnion.mpr ⟨j, (L j).dropLast.end_mem_support⟩,
        s j, (R j).start_mem_support, (L j).adj_penultimate (hnL j)⟩
    · exact ⟨(M j).penultimate, mem_iUnion.mpr ⟨j, (M j).dropLast.end_mem_support⟩,
        s j, (R j).start_mem_support, (M j).adj_penultimate (hnM j)⟩
    · obtain ⟨x, hx, hadj⟩ := component_touches_separator conn hT C (ht j)
      exact ⟨x, hx, t j, (R j).end_mem_support, hadj⟩
  refine ⟨⟨bags, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact hB₀ i
    · exact (R j).connected_induce_support
  · rintro (i | i) (j | j) h
    · exact hblock (fun he => h (congrArg Sum.inl he))
    · exact hblockR i j
    · exact (hblockR j i).symm
    · exact (hdis (fun he => h (congrArg Sum.inr he))).mono (hRQ i) (hRQ j)
  · rintro (i | i) (j | j) h
    · simp [completeBipartiteGraph] at h
    · exact hcontact i j
    · obtain ⟨x, hx, z, hz, hadj⟩ := hcontact j i
      exact ⟨z, hz, x, hx, hadj.symm⟩
    · simp [completeBipartiteGraph] at h

private theorem society_three_connected [Finite V] (conn : IsKConnected 3 G)
    (S : Society V (Sym2 V)) (hG : S.G = Graph.ofSimpleGraph G)
    (hbar : 4 ≤ S.Ω.bar.ncard) : S.IsKConnected 3 := by
  intro n hn F₁ F₂ hsep
  obtain ⟨⟨hsep, hroots⟩, horder, hproper⟩ := hsep
  rw [hG] at hsep hproper
  let A := F₁.vertexSet
  let B := F₂.vertexSet
  have huniv : A ∪ B = univ := hsep.2.2.1
  have ha : (A \ B).Nonempty := by
    obtain ⟨a, ha⟩ := Set.nonempty_compl.mpr hproper
    exact ⟨a, ((huniv.symm ▸ mem_univ a : a ∈ A ∪ B).resolve_right ha), ha⟩
  have hb : (B \ A).Nonempty := by
    by_contra ht
    have hsub : S.Ω.bar ⊆ A ∩ B := by
      intro x hx
      exact ⟨Classical.byContradiction (fun hx' => ht ⟨x, hroots hx, hx'⟩), hroots hx⟩
    have hlo := ncard_le_ncard hsub
    change (A ∩ B).ncard ≤ n at horder
    omega
  have hcut : ((A \ B) ∪ (B \ A))ᶜ ⊆ A ∩ B := by
    intro x hx
    rcases (huniv.symm ▸ mem_univ x : x ∈ A ∪ B) with ha | hb
    · exact ⟨ha, Classical.byContradiction (fun h => hx (Or.inl ⟨ha, h⟩))⟩
    · exact ⟨Classical.byContradiction (fun h => hx (Or.inr ⟨hb, h⟩)), hb⟩
  have hlo := conn.2 (A \ B) (B \ A) ha hb
    (Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb.1))
    (fun _ ha _ hb e => (adj_in_separation hsep e).elim (fun h => hb.2 h.2) (fun h => ha.2 h.1))
  have hup := (ncard_le_ncard hcut).trans horder
  omega

/-- A tripod in a cross-free planar society with at least four boundary vertices
would yield a complete bipartite minor of order six. -/
theorem no_tripod_of_planar_three_connected [Finite V] (conn : IsKConnected 3 G)
    (planar : IsPlanar G) (S : Society V (Sym2 V)) (hG : S.G = Graph.ofSimpleGraph G)
    (hbar : 4 ≤ S.Ω.bar.ncard) (hnocross : ¬ ∃ P Q, S.IsCross P Q) :
    ¬ ∃ P Q R, S.IsTripod P Q R := by
  classical
  rintro ⟨P₁, P₂, P₃, htripod⟩
  obtain ⟨F₁, F₂, hsep, hcarry⟩ := (GM09.theorem_2_3_proof S htripod).resolve_left hnocross
  obtain ⟨⟨⟨hsep, hroots⟩, hT, _⟩, _⟩ := hsep
  obtain ⟨u, v, _, hp₁, hp₂, hp₃, he₁₂, he₁₃, he₂₃,
    s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁, _, t₂, _, t₃, _, hredirect⟩ := htripod
  let A := F₁.vertexSet
  let B := F₂.vertexSet
  let P : Fin 3 → Graph V (Sym2 V) := ![P₁, P₂, P₃]
  let s : Fin 3 → V := ![s₁, s₂, s₃]
  let X := P₁.vertexSet ∪ P₂.vertexSet ∪ P₃.vertexSet
  have hin (i : Fin 3) : (P i).vertexSet ⊆ X := by
    fin_cases i
    · exact fun _ h => Or.inl (Or.inl h)
    · exact fun _ h => Or.inl (Or.inr h)
    · exact fun _ h => Or.inr h
  have hP (i : Fin 3) : IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P i) u v := by
    rw [← hG]
    fin_cases i
    · exact hp₁
    · exact hp₂
    · exact hp₃
  have hs (i : Fin 3) : s i ∈ (P i).vertexSet \ ({u, v} : Set V) := by
    fin_cases i
    · exact hs₁
    · exact hs₂
    · exact hs₃
  have hinter (i j : Fin 3) (hne : i ≠ j) :
      (P i).vertexSet ∩ (P j).vertexSet = {u, v} := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact he₁₂
    · exact he₁₃
    · exact (inter_comm _ _).trans he₁₂
    · exact (hne rfl).elim
    · exact he₂₃
    · exact (inter_comm _ _).trans he₁₃
    · exact (inter_comm _ _).trans he₂₃
    · exact (hne rfl).elim
  have hsi : Function.Injective s := by
    intro i j he
    by_contra hne
    exact (hs i).2 (hinter i j hne ▸ ⟨(hs i).1, he.symm ▸ (hs j).1⟩)
  have hsrange : range s = ({s₁, s₂, s₃} : Set V) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [s]
    · rintro (rfl | rfl | rfl)
      · exact mem_range_self (0 : Fin 3)
      · exact mem_range_self (1 : Fin 3)
      · exact mem_range_self (2 : Fin 3)
  have hcard : ({s₁, s₂, s₃} : Set V).ncard = 3 := by
    rw [← hsrange, ncard_range_of_injective hsi, Nat.card_fin]
  obtain ⟨Q₀, start, finish, hd₀, hq₀, hstart, _⟩ := GM09.exists_indexed_of_redirectsTo
    (Set.toFinite _) (Set.toFinite _) hredirect hcard
  have hmatch (i : Fin 3) : ∃ j, start j = s i := by
    have hm : s i ∈ range start := by rw [hstart, ← hsrange]; exact mem_range_self i
    exact hm
  choose f hf using hmatch
  have hfi : Function.Injective f :=
    fun i j eq => hsi ((hf i).symm.trans ((congrArg start eq).trans (hf j)))
  let y (i : Fin 3) := finish (f i)
  have hQ (i : Fin 3) : IsFromToPathWithEnds S.G (Q₀ (f i)) X S.Ω.bar (s i) (y i) :=
    hf i ▸ hq₀ (f i)
  have hQ' (i : Fin 3) : IsGraphPathWithEnds (Graph.ofSimpleGraph G) (Q₀ (f i)) (s i) (y i) :=
    hG ▸ (hQ i).1
  choose p hp hpV using fun i => exists_walk_of_graph_path (hP i)
  choose q hq hqV using fun i => exists_walk_of_graph_path (hQ' i)
  have hXA : X ⊆ A := by
    simpa only [vertexSet_subgraphUnion] using hcarry.vertexSet_mono
  have houtside : (B \ A).Nonempty := by
    by_contra ht
    have hsub : S.Ω.bar ⊆ A ∩ B :=
      fun x hx => ⟨Classical.byContradiction (fun hx' => ht ⟨x, hroots hx, hx'⟩), hroots hx⟩
    have hlow := ncard_le_ncard hsub
    change (A ∩ B).ncard ≤ 3 at hT
    omega
  rw [hG] at hsep
  refine Crossing.not_planar_completeBipartiteGraph_three (planar_of_minor planar ?_)
  refine tripod_minor conn hXA hT (fun {_ _} e => adj_in_separation hsep e) houtside p hp
    (fun i => hpV i ▸ hin i) ?_ s y ?_ (fun i => hroots (hQ i).right_mem_Y) q hq
    (fun i => by rw [hqV i]; exact (hQ i).2.1) ?_
  · intro i j hij x hxi hxj
    have hm : x ∈ ({u, v} : Set V) := by
      rw [← hinter i j hij]
      exact ⟨hpV i ▸ hxi, hpV j ▸ hxj⟩
    simpa only [mem_insert_iff, mem_singleton_iff] using hm
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · change s i ∈ {z | z ∈ (p i).support}
      rw [hpV i]
      exact (hs i).1
    · intro h
      exact (hs i).2 (Or.inl h)
    · intro h
      exact (hs i).2 (Or.inr h)
  · intro i j hij
    change Disjoint {z | z ∈ (q i).support} {z | z ∈ (q j).support}
    rw [hqV i, hqV j]
    exact hd₀ (fun he => hij (hfi he))

/-- A missing opposite pairing in a planar three-connected graph puts the
four roots on the boundary of a disc drawing in the specified order. -/
theorem rural_of_no_opposite_pair [Finite V] (conn : IsKConnected 3 G) (planar : IsPlanar G)
    (x : Fin 4 ↪ V)
    (noPair : ¬ ∃ (p : G.Walk (x 0) (x 2)) (q : G.Walk (x 1) (x 3)),
      p.IsPath ∧ q.IsPath ∧ Disjoint {z | z ∈ p.support} {z | z ∈ q.support}) :
    (DiscSociety.mk x : DiscSociety G 4).Rural := by
  classical
  let S : DiscSociety G 4 := ⟨x⟩
  let L := List.ofFn x
  have hnd : L.Nodup := List.nodup_ofFn_ofInjective x.injective
  have hne : L ≠ [] := by simp [L]
  let T := cycleSociety G L hnd hne
  have hbar : T.Ω.bar = range x := by
    rw [cycleSociety_bar]
    ext z
    exact List.mem_ofFn
  have hfour : 4 ≤ T.Ω.bar.ncard := by
    rw [hbar, ncard_range_of_injective x.injective, Nat.card_fin]
  have hnocross : ¬ ∃ P Q, T.IsCross P Q := by
    intro hcr
    obtain ⟨a, b, c, d, P, Q, ⟨i, r, j, s, hir, hrj, hjs, hi, hr, hj, hs⟩, hp, hq, hd⟩ :=
      isCrossed_of_hasCross hnd hne hcr
    have hbound := (List.getElem?_eq_some_iff.mp hs).1
    simp only [L, List.length_ofFn] at hbound
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    obtain rfl : j = 2 := by omega
    obtain rfl : s = 3 := by omega
    have ha : x 0 = a := by simpa [L] using hi
    have hb : x 2 = b := by simpa [L] using hj
    have hc : x 1 = c := by simpa [L] using hr
    have he : x 3 = d := by simpa [L] using hs
    subst a b c d
    exact noPair ⟨P, Q, hp.1, hq.1, Set.disjoint_left.mpr (fun _ hv hw => hd hv hw)⟩
  have hconn := society_three_connected conn T rfl hfour
  have hnotripod := no_tripod_of_planar_three_connected conn planar T rfl hfour hnocross
  obtain ⟨T₀, hred⟩ := exists_isSimpleReduction T hconn hnocross hnotripod
  have hL : T.Ω.IsOrbitList L := CyclicPerm.isOrbitList_ofNodupList L hnd hne
  let θ (i : Fin 4) : ℝ := i.val
  have hmono : StrictMono θ := by
    intro i j h
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from h)
  have hturn (i j : Fin 4) : θ i < θ j + 2 * Real.pi := by
    have h_i : θ i < 4 := by
      change (i.val : ℝ) < 4
      exact_mod_cast i.isLt
    have h_j : 0 ≤ θ j := Nat.cast_nonneg _
    linarith [Real.pi_gt_three]
  let β := θ ∘ Function.invFun x
  have hβ (i : Fin 4) : β (x i) = θ i :=
    congrArg θ (Function.leftInverse_invFun x.injective i)
  have hvalid : IsValidAngle L β := by
    constructor
    · intro i j hi hj hij
      simpa only [L, List.getElem_ofFn, hβ] using
        hmono (show (⟨i, by simpa [L] using hi⟩ : Fin 4) < ⟨j, by simpa [L] using hj⟩ from hij)
    · intro i hi
      simpa only [L, List.getElem_ofFn, hβ] using hturn ⟨i, by simpa [L] using hi⟩ ⟨0, by decide⟩
  obtain ⟨ν, Γ, _, hpts, hU, _, hν⟩ :=
    exists_disc_drawing_of_isSimpleReduction _ T₀ T hred rfl L hL β hvalid
  obtain ⟨E, hE, hEp⟩ := embedding_of_complex_drawing S hU hν θ (fun i => by
    simpa only [S, hβ] using hpts _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  exact ⟨E, hE, θ, hmono, hturn, fun i => by simp [S, hEp i]⟩

end Paper2.ExtBridges
