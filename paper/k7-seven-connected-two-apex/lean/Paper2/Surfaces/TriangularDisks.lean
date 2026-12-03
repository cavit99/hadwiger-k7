module

public import Paper2.Surfaces.HegdeThomas
public import Paper2.Surfaces.TriangularLinks

/-! The disk system of a graph whose vertex links are chordless six-cycles. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

def TriangularDisks (G : SimpleGraph V) : Disks G :=
  {C | C = (⊤ : G.Subgraph).induce C.verts ∧ C.verts.ncard = 3 ∧
    ∀ ⦃x y⦄, x ∈ C.verts → y ∈ C.verts → x ≠ y → G.Adj x y}

abbrev inducedSubgraph (G : SimpleGraph V) (A : Set V) : G.Subgraph :=
  (⊤ : G.Subgraph).induce A

private abbrev on := @inducedSubgraph

theorem triangle_on [Finite V] {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    inducedSubgraph G {a,b,c} ∈ TriangularDisks G := by
  refine ⟨rfl, ?_, ?_⟩
  · change ({a,b,c} : Set V).ncard = 3
    simp [hab.ne, hbc.ne, hca.ne', Set.ncard_insert_of_notMem]
  · rintro x y (rfl | rfl | hx) (rfl | rfl | hy) hxy
    all_goals try simp only [mem_singleton_iff] at *
    all_goals first
      | exact (hxy rfl).elim
      | exact hab
      | exact hab.symm
      | exact (hxy (hx.trans hy.symm)).elim
      | exact hy.symm ▸ hbc
      | exact hx.symm ▸ hbc.symm
      | exact hy.symm ▸ hca.symm
      | exact hx.symm ▸ hca

theorem induced_triangle_edgeSet {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (inducedSubgraph G {a,b,c}).edgeSet = {s(a,b),s(b,c),s(a,c)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Subgraph.mem_edgeSet, Subgraph.induce_adj, Subgraph.top_adj, mem_insert_iff,
      mem_singleton_iff, Sym2.eq_iff]
    grind [Adj.symm]

theorem triangular_disk_edges [Finite V] {C : G.Subgraph} (hC : C ∈ TriangularDisks G) :
    C.edgeSet.ncard = 3 := by
  obtain ⟨a,b,c,hab,hac,hbc,hverts⟩ := ncard_eq_three.mp hC.2.1
  have hEq : C = inducedSubgraph G {a,b,c} := hC.1.trans (congrArg (on G) hverts)
  have hc : ∀ ⦃x y⦄, x ∈ ({a,b,c} : Set V) → y ∈ ({a,b,c} : Set V) → x ≠ y → G.Adj x y :=
    hverts ▸ hC.2.2
  rw [hEq, induced_triangle_edgeSet
    (hc (Or.inl rfl) (Or.inr (Or.inl rfl)) hab)
    (hc (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc)
    (hc (Or.inr (Or.inr rfl)) (Or.inl rfl) hac.symm)]
  simp [ncard_insert_of_notMem, hab, hab.symm, hac, hac.symm, hbc]

private theorem triangle_contains [Finite V] {C : G.Subgraph} (hC : C ∈ TriangularDisks G)
    {a b : V} (ha : a ∈ C.verts) (hb : b ∈ C.verts) (hab : a ≠ b) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ C = on G {a,b,c} := by
  have hn : ¬ C.verts ⊆ ({a,b} : Set V) := by
    intro h
    have hn := ncard_le_ncard h
    rw [hC.2.1, ncard_pair hab] at hn
    omega
  obtain ⟨c, hc, hcp⟩ := not_subset.mp hn
  have hac : a ≠ c := fun h => hcp (Or.inl h.symm)
  have hbc : b ≠ c := fun h => hcp (Or.inr h.symm)
  have hv : ({a,b,c} : Set V) = C.verts := by
    apply eq_of_subset_of_ncard_le (ht := C.verts.toFinite)
    · exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
    · rw [hC.2.1, ncard_insert_of_notMem (by simp [hab, hac]), ncard_pair hbc]
  exact ⟨c, hac, hbc, hC.1.trans (congrArg (on G) hv.symm)⟩

theorem triangle_disk_with_edge [Finite V] {C : G.Subgraph} (hC : C ∈ TriangularDisks G)
    {a b : V} (h : C.Adj a b) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ C = inducedSubgraph G {a,b,c} :=
  triangle_contains hC (C.edge_vert h) (C.edge_vert (C.symm.symm _ _ h)) (C.adj_sub h).ne

private theorem triangle_consecutive [Finite V] {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ∃! C, C ∈ TriangularDisks G ∧ C.Adj a b ∧ C.Adj a c := by
  refine ⟨on G {a,b,c}, ⟨triangle_on hab hbc hac.symm,
    ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩,
    Or.inl rfl, Or.inr (Or.inr rfl), hac⟩, ?_⟩
  rintro C ⟨hC, h₁, h₂⟩
  have hsub : ({a,b,c} : Set V) ⊆ C.verts :=
    insert_subset (C.edge_vert h₁) (insert_subset (C.edge_vert (C.symm.symm _ _ h₁))
      (singleton_subset_iff.mpr (C.edge_vert (C.symm.symm _ _ h₂))))
  have hverts := eq_of_subset_of_ncard_le hsub (by
    rw [hC.2.1, ncard_insert_of_notMem (by simp [hab.ne, hac.ne]), ncard_pair hbc.ne])
  exact hC.1.trans (congrArg (on G) hverts.symm)

private theorem triangle_is_circuit [Finite V] {C : G.Subgraph} (hC : C ∈ TriangularDisks G) :
    IsCircuit C := by
  obtain ⟨a,b,c,hab,hac,hbc,hverts⟩ := Set.ncard_eq_three.mp hC.2.1
  have ha : a ∈ C.verts := hverts.symm ▸ (show a ∈ ({a,b,c} : Set V) from Or.inl rfl)
  have hb : b ∈ C.verts := hverts.symm ▸ (show b ∈ ({a,b,c} : Set V) from Or.inr (Or.inl rfl))
  have hc : c ∈ C.verts := hverts.symm ▸ (show c ∈ ({a,b,c} : Set V) from Or.inr (Or.inr rfl))
  have eab := hC.2.2 ha hb hab
  have ebc := hC.2.2 hb hc hbc
  have eca := hC.2.2 hc ha hac.symm
  let p : G.Walk a a := .cons eab (.cons ebc (.cons eca .nil))
  refine ⟨a, p, ?_, ?_⟩
  · rw [show p = .cons eab (.cons ebc (.cons eca .nil)) from rfl, Walk.cons_isCycle_iff]
    simp [Walk.isPath_def, hab, hac, hbc, hac.symm, hab.symm]
  · apply Subgraph.ext
    · rw [Walk.verts_toSubgraph, hverts]
      ext x
      simp [p]
      tauto
    · rw [hC.1, hverts]
      funext x y
      apply propext
      simp only [p, Walk.toSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj,
        singletonSubgraph_adj, Pi.bot_apply, Prop.bot_eq_false, or_false, Subgraph.induce_adj,
        Subgraph.top_adj, mem_insert_iff, mem_singleton_iff, Sym2.eq_iff]
      grind [Adj.symm]

private theorem single_edge_segment (hdegree : MinDegree G 3) {a b : V} (hab : G.Adj a b) :
    IsSegment (G.subgraphOfAdj hab) := by
  refine ⟨⟨a, b, hab.toWalk, ?_, hab.ne, hab.toSubgraph_toWalk, ?_⟩, ?_⟩
  · simp [Adj.toWalk, Walk.isPath_def, hab.ne]
  · intro w hw ha hb
    change w = a ∨ w = b at hw
    exact (hw.elim ha hb).elim
  · rintro P hsub ⟨u,v,p,hp,huv,rfl,hinner⟩
    have hlen : p.length ≤ 1 := by
      by_contra! hlong
      have h₁ : p.getVert 1 ≠ u := by
        intro h
        have he := hp.getVert_injOn (show 1 ≤ p.length by omega) (show 0 ≤ p.length by omega)
          (h.trans p.getVert_zero.symm)
        omega
      have h₂ : p.getVert 1 ≠ v := by
        intro h
        have he := hp.getVert_injOn (show 1 ≤ p.length by omega)
          (show p.length ≤ p.length from le_rfl)
          (h.trans p.getVert_length.symm)
        omega
      have hd := hinner (p.getVert 1) ((Walk.mem_verts_toSubgraph _).mpr
        (p.getVert_mem_support 1)) h₁ h₂
      have hm := hdegree (p.getVert 1)
      omega
    cases p with
    | nil => exact (huv rfl).elim
    | cons huv' tail =>
      cases tail with
      | nil =>
        rw [Walk.toSubgraph_cons_nil_eq_subgraphOfAdj] at hsub ⊢
        have he := hsub.right (show (G.subgraphOfAdj hab).Adj a b from rfl)
        change s(_,_) = s(a,b) at he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rfl
        · exact subgraphOfAdj_symm _
      | cons _ _ => simp at hlen

private theorem triangles_intersect [Finite V] (hdegree : MinDegree G 3) :
    (TriangularDisks G).Pairwise
      (fun C C' => ((C ⊓ C').verts).Subsingleton ∨ IsSegment (C ⊓ C')) := by
  intro C hC C' hC' hne
  let X := C.verts ∩ C'.verts
  have hl : X.ncard < 3 := by
    by_contra! h
    have eq₁ : X = C.verts := eq_of_subset_of_ncard_le inter_subset_left (hC.2.1 ▸ h)
    have eq₂ : X = C'.verts := eq_of_subset_of_ncard_le inter_subset_right (hC'.2.1 ▸ h)
    exact hne (hC.1.trans ((congrArg (on G) (eq₁.symm.trans eq₂)).trans hC'.1.symm))
  by_cases hs : X.Subsingleton
  · exact Or.inl hs
  have h₂ : X.ncard = 2 := by
    have hlt : ¬ X.ncard ≤ 1 := fun h => hs (ncard_le_one_iff_subsingleton.mp h)
    omega
  obtain ⟨a,b,hab,he⟩ := ncard_eq_two.mp h₂
  have ha : a ∈ X := he.symm ▸ (show a ∈ ({a,b} : Set V) from Or.inl rfl)
  have hb : b ∈ X := he.symm ▸ (show b ∈ ({a,b} : Set V) from Or.inr rfl)
  have edge := hC.2.2 ha.1 hb.1 hab
  have hI : C ⊓ C' = G.subgraphOfAdj edge := by
    apply Subgraph.ext
    · exact he
    · have hc : ∀ x y, C.Adj x y ↔ x ∈ C.verts ∧ y ∈ C.verts ∧ G.Adj x y := by
        intro x y
        exact ⟨fun h => ⟨C.edge_vert h, C.edge_vert (C.symm.symm _ _ h), C.adj_sub h⟩,
          fun h => hC.1.symm ▸ (show (on G C.verts).Adj x y from h)⟩
      have hc' : ∀ x y, C'.Adj x y ↔ x ∈ C'.verts ∧ y ∈ C'.verts ∧ G.Adj x y := by
        intro x y
        exact ⟨fun h => ⟨C'.edge_vert h, C'.edge_vert (C'.symm.symm _ _ h), C'.adj_sub h⟩,
          fun h => hC'.1.symm ▸ (show (on G C'.verts).Adj x y from h)⟩
      funext x y
      apply propext
      rw [Subgraph.inf_adj, hc, hc', subgraphOfAdj_adj, Sym2.eq_iff]
      have hxy : (x ∈ C.verts ∧ x ∈ C'.verts) ↔ x = a ∨ x = b := by
        change x ∈ X ↔ _
        rw [he]
        rfl
      have hyy : (y ∈ C.verts ∧ y ∈ C'.verts) ↔ y = a ∨ y = b := by
        change y ∈ X ↔ _
        rw [he]
        rfl
      grind [Adj.symm]
  exact Or.inr (hI.symm ▸ single_edge_segment hdegree edge)

private theorem two_triangles_on_edge [Finite V] {u v : V} (h : G.Adj u v)
    (q : Fin 6 ≃ G.neighborSet u)
    (hq : ∀ i j, G.Adj (q i).val (q j).val ↔ LinkAdj i j) :
    {C ∈ TriangularDisks G | s(u,v) ∈ C.edgeSet}.ncard = 2 := by
  let i := q.symm ⟨v,h⟩
  have hi : (q i).val = v := congrArg Subtype.val (q.apply_symm_apply _)
  let x := (q (i + 1)).val
  let y := (q (i - 1)).val
  have hx : G.Adj v x := hi ▸ (hq i (i + 1)).mpr (Or.inl rfl)
  have hy : G.Adj v y := hi ▸ (hq i (i - 1)).mpr (Or.inr (sub_add_cancel _ _))
  have hxy : x ≠ y := by
    intro he
    exact (show i + 1 ≠ i - 1 from (by decide : ∀ j : Fin 6, j + 1 ≠ j - 1) i)
      (q.injective (Subtype.ext he))
  have hd₁ : on G {u,v,x} ∈ TriangularDisks G :=
    triangle_on h hx (q (i + 1)).property.symm
  have hd₂ : on G {u,v,y} ∈ TriangularDisks G :=
    triangle_on h hy (q (i - 1)).property.symm
  have htri : {C ∈ TriangularDisks G | s(u,v) ∈ C.edgeSet} =
      {on G {u,v,x}, on G {u,v,y}} := by
    ext C
    constructor
    · rintro ⟨hC, he⟩
      have hadj : C.Adj u v := C.mem_edgeSet.mp he
      obtain ⟨z, huz, hvz, rfl⟩ := triangle_contains hC (C.edge_vert hadj)
        (C.edge_vert (C.symm.symm _ _ hadj)) h.ne
      have hz : G.Adj u z := hC.2.2 (Or.inl rfl) (Or.inr (Or.inr rfl)) huz
      let k := q.symm ⟨z,hz⟩
      have hk : (q k).val = z := congrArg Subtype.val (q.apply_symm_apply _)
      have hvz' : G.Adj v z := hC.2.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvz
      have hlink := (hq i k).mp (by rw [hi, hk]; exact hvz')
      rcases hlink with hk' | hk'
      · exact Or.inl (congrArg (fun w => on G {u,v,w}) (hk.symm.trans
          (congrArg (fun l => (q l).val) hk'.symm)))
      · have he : k = i - 1 := eq_sub_of_add_eq hk'
        exact Or.inr (congrArg (fun w => on G {u,v,w}) (hk.symm.trans
          (congrArg (fun l => (q l).val) he)))
    · rintro (rfl | rfl)
      · exact ⟨hd₁, Subgraph.mem_edgeSet.mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl), h⟩⟩
      · exact ⟨hd₂, Subgraph.mem_edgeSet.mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl), h⟩⟩
  rw [htri]
  apply ncard_pair
  intro he
  have hv : ({u,v,x} : Set V) = {u,v,y} := congrArg Subgraph.verts he
  have hx' : x ∈ ({u,v,y} : Set V) := by rw [← hv]; simp
  exact hx'.elim (q (i + 1)).property.ne.symm (fun h => h.elim hx.ne.symm hxy)

/-- The triangles of a graph with chordless six-cycle links form a disk
system. The two triangles incident with an edge are determined by the two
neighbours of the edge's direction in either endpoint's link. -/
theorem triangularDisks_isDiskSystem [Finite V]
    (links : ∀ u, ∃ q : Fin 6 ≃ G.neighborSet u,
      ∀ i j, G.Adj (q i).val (q j).val ↔ LinkAdj i j) :
    IsDiskSystem (TriangularDisks G) := by
  refine ⟨fun _ => triangle_is_circuit, ?_, ?_, triangles_intersect ?_⟩
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro h
      obtain ⟨q, hq⟩ := links u
      exact two_triangles_on_edge (G.mem_edgeSet.mp h) q hq
  · intro u
    obtain ⟨q, hq⟩ := links u
    refine ⟨6, q, fun i => ?_⟩
    have he : (⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i + 1 :=
      Fin.ext (by simp [Fin.val_add])
    rw [he]
    exact triangle_consecutive (q i).property (q (i + 1)).property
      ((hq i (i + 1)).mpr (Or.inl rfl))
  · intro u
    obtain ⟨q, _⟩ := links u
    have hq := Nat.card_congr q
    change 3 ≤ Nat.card (G.neighborSet u)
    rw [← hq, Nat.card_fin]
    decide

/-- Count disks by counting their incidences with edges in both orders. -/
theorem triangularDisks_card [Finite V] (h : IsDiskSystem (TriangularDisks G)) :
    3 * (TriangularDisks G).ncard = 2 * edgeCount G := by
  classical
  let A := Σ C : TriangularDisks G, C.val.edgeSet
  let B := Σ e : G.edgeSet, {C ∈ TriangularDisks G | e.val ∈ C.edgeSet}
  let e : A ≃ B :=
    { toFun := fun ⟨C, e⟩ => ⟨⟨e, C.val.edgeSet_subset e.property⟩, ⟨C, C.property, e.property⟩⟩
      invFun := fun ⟨e, C⟩ => ⟨⟨C, C.property.1⟩, ⟨e, C.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eA : Nat.card A = (TriangularDisks G).ncard * 3 := by
    let := Fintype.ofFinite (TriangularDisks G)
    dsimp [A]
    rw [Nat.card_sigma]
    simp only [Nat.card_coe_set_eq, triangular_disk_edges (Subtype.property _),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Set.fintypeCard_eq_ncard]
  have eB : Nat.card B = G.edgeSet.ncard * 2 := by
    let := Fintype.ofFinite G.edgeSet
    dsimp [B]
    rw [Nat.card_sigma]
    simp only [Nat.card_coe_set_eq, h.2.1 _ (Subtype.property _),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Set.fintypeCard_eq_ncard]
  have eq := Nat.card_congr e
  rw [eA, eB] at eq
  simpa [edgeCount, Nat.mul_comm] using eq

private def linkDisk {v : V} (q : Fin 6 ≃ G.neighborSet v) (i : Fin 6) : G.Subgraph :=
  on G {v, (q i).val, (q (i + 1)).val}

private theorem linkDisk_mem [Finite V] {v : V} (q : Fin 6 ≃ G.neighborSet v)
    (hq : ∀ i j, G.Adj (q i).val (q j).val ↔ LinkAdj i j) (i : Fin 6) :
    linkDisk q i ∈ TriangularDisks G :=
  triangle_on (q i).property ((hq i (i+1)).mpr (Or.inl rfl)) (q (i+1)).property.symm

private theorem linkDisks_intersect {v : V} (q : Fin 6 ≃ G.neighborSet v) {i j : Fin 6}
    (hij : i ≠ j) (h₁ : i+1 ≠ j) (h₂ : j+1 ≠ i) :
    (linkDisk q i).verts ∩ (linkDisk q j).verts = {v} := by
  have inject : Function.Injective (fun i => (q i).val) :=
    fun _ _ h => q.injective (Subtype.ext h)
  have h₃ : i+1 ≠ j+1 := fun h => hij (add_right_cancel h)
  ext x
  change x ∈ ({v, (q i).val, (q (i + 1)).val} : Set V) ∩
    {v, (q j).val, (q (j + 1)).val} ↔ x ∈ ({v} : Set V)
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hy⟩
    rcases hx with h | h | h
    · exact h
    · rcases hy with h' | h' | h'
      · exact h'
      · exact (hij (inject (h.symm.trans h'))).elim
      · exact (h₂ (inject (h'.symm.trans h))).elim
    · rcases hy with h' | h' | h'
      · exact h'
      · exact (h₁ (inject (h.symm.trans h'))).elim
      · exact (h₃ (inject (h.symm.trans h'))).elim
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

private theorem linkDisk_crosses {v : V} (S : Split G v)
    (q : Fin 6 ≃ G.neighborSet v) (i : Fin 6) :
    S.Crosses (linkDisk q i) ↔ Subtype.val (q i) ∈ S.first ∧
      Subtype.val (q (i+1)) ∉ S.first ∨
      Subtype.val (q (i+1)) ∈ S.first ∧ Subtype.val (q i) ∉ S.first := by
  constructor
  · rintro ⟨a, ha, b, hb, hva, hvb⟩
    have decomp {w : V} (h : (linkDisk q i).Adj v w) : w = (q i).val ∨ w = (q (i+1)).val := by
      have hw := (linkDisk q i).edge_vert ((linkDisk q i).symm.symm _ _ h)
      exact hw.resolve_left (linkDisk q i |>.adj_sub h).ne.symm
    rcases decomp hva with rfl | rfl <;> rcases decomp hvb with rfl | rfl
    · exact (hb ha).elim
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact (hb ha).elim
  · have hleft : (linkDisk q i).Adj v (q i).val := ⟨Or.inl rfl, Or.inr (Or.inl rfl), (q i).property⟩
    have hright : (linkDisk q i).Adj v (q (i+1)).val :=
      ⟨Or.inl rfl, Or.inr (Or.inr rfl), (q (i+1)).property⟩
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨_, ha, _, hb, hleft, hright⟩
    · exact ⟨_, ha, _, hb, hright, hleft⟩

private theorem exists_linkDisk_of_crosses [Finite V] {v : V} (S : Split G v)
    (q : Fin 6 ≃ G.neighborSet v) (hq : ∀ i j, G.Adj (q i).val (q j).val ↔ LinkAdj i j)
    {C : G.Subgraph} (hC : C ∈ TriangularDisks G) (h : S.Crosses C) :
    ∃ i, C = linkDisk q i := by
  obtain ⟨a, ha, b, hb, hva, hvb⟩ := h
  have hab : G.Adj a b := hC.2.2 (C.edge_vert (C.symm.symm _ _ hva))
    (C.edge_vert (C.symm.symm _ _ hvb)) (fun h => hb (h ▸ ha))
  let i := q.symm ⟨a, C.adj_sub hva⟩
  let j := q.symm ⟨b, C.adj_sub hvb⟩
  have hi : (q i).val = a := congrArg Subtype.val (q.apply_symm_apply _)
  have hj : (q j).val = b := congrArg Subtype.val (q.apply_symm_apply _)
  have hadj := (hq i j).mp (by rwa [hi,hj])
  have link_uniq (k : Fin 6) (h₀ : C.Adj v (q k).val) (h₁ : C.Adj v (q (k+1)).val) :
      C = linkDisk q k := by
    obtain ⟨P, hP, hu⟩ := triangle_consecutive (q k).property (q (k+1)).property
      ((hq k (k+1)).mpr (Or.inl rfl))
    have h0 : (linkDisk q k).Adj v (q k).val := ⟨Or.inl rfl, Or.inr (Or.inl rfl), (q k).property⟩
    have h1 : (linkDisk q k).Adj v (q (k+1)).val :=
      ⟨Or.inl rfl, Or.inr (Or.inr rfl), (q (k+1)).property⟩
    exact (hu C ⟨hC, h₀, h₁⟩).trans (hu _ ⟨linkDisk_mem q hq k, h0, h1⟩).symm
  rcases hadj with hnext | hnext
  · exact ⟨i, link_uniq i (hi.symm ▸ hva) (hnext.symm ▸ hj.symm ▸ hvb)⟩
  · exact ⟨j, link_uniq j (hj.symm ▸ hvb) (hnext.symm ▸ hi.symm ▸ hva)⟩

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 8192 in
private theorem six_cycle_split (colour : Fin 6 → Bool)
    (h₁ : ∃ i j, i ≠ j ∧ colour i = true ∧ colour j = true)
    (h₂ : ∃ i j, i ≠ j ∧ colour i = false ∧ colour j = false) :
    (∃ i j : Fin 6, i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i ∧
      ∀ k, (colour k ≠ colour (k+1)) ↔ k = i ∨ k = j) ∨
    ∃ i j k l : Fin 6, i < j ∧ j < k ∧ k < l ∧
      colour i = colour k ∧ colour j = colour l ∧ colour i ≠ colour j := by
  have check : ∀ b : Fin 6 → Bool,
      ¬ (∃ i j, i ≠ j ∧ b i = true ∧ b j = true) ∨
      ¬ (∃ i j, i ≠ j ∧ b i = false ∧ b j = false) ∨
      (∃ i j : Fin 6, i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i ∧
        ∀ k, (b k ≠ b (k+1)) ↔ k = i ∨ k = j) ∨
      ∃ i j k l : Fin 6, i < j ∧ j < k ∧ k < l ∧
        b i = b k ∧ b j = b l ∧ b i ≠ b j := by decide
  exact ((check colour).resolve_left (not_not_intro h₁)).resolve_left (not_not_intro h₂)

/-- A nonconforming split on a six-cycle link has four alternating arms.
The split sends the first and third to one new vertex and the second and
fourth to the other. -/
theorem nonconforming_split_has_alternating_arms [Finite V] {v : V} (S : Split G v)
    (q : Fin 6 ≃ G.neighborSet v) (hq : ∀ i j, G.Adj (q i).val (q j).val ↔ LinkAdj i j)
    (hn : ¬ S.Conforming (TriangularDisks G)) :
    ∃ i j k l : Fin 6, i < j ∧ j < k ∧ k < l ∧
      ∃ a b : Option V, a ≠ b ∧ a ∈ ({some v, none} : Set (Option V)) ∧
        b ∈ ({some v, none} : Set (Option V)) ∧
        S.graph.Adj a (some (q i).val) ∧ S.graph.Adj b (some (q j).val) ∧
        S.graph.Adj a (some (q k).val) ∧ S.graph.Adj b (some (q l).val) := by
  classical
  let colour (i : Fin 6) := decide ((q i).val ∈ S.first)
  have h₁ : ∃ i j, i ≠ j ∧ colour i = true ∧ colour j = true := by
    have hn : ¬ S.first.Subsingleton := by
      intro h
      have := ncard_le_one_iff_subsingleton.mpr h
      have := S.first_size
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := not_subsingleton_iff.mp hn
    let i := q.symm ⟨a, S.subset ha⟩
    let j := q.symm ⟨b, S.subset hb⟩
    have hi : (q i).val = a := congrArg Subtype.val (q.apply_symm_apply _)
    have hj : (q j).val = b := congrArg Subtype.val (q.apply_symm_apply _)
    exact ⟨i,j,fun h => hab (hi.symm.trans (h ▸ hj)), by simp [colour, hi, ha],
      by simp [colour, hj, hb]⟩
  have h₂ : ∃ i j, i ≠ j ∧ colour i = false ∧ colour j = false := by
    have hn : ¬ (G.neighborSet v \ S.first).Subsingleton := by
      intro h
      have := ncard_le_one_iff_subsingleton.mpr h
      have := S.second_size
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := not_subsingleton_iff.mp hn
    let i := q.symm ⟨a, ha.1⟩
    let j := q.symm ⟨b, hb.1⟩
    have hi : (q i).val = a := congrArg Subtype.val (q.apply_symm_apply _)
    have hj : (q j).val = b := congrArg Subtype.val (q.apply_symm_apply _)
    exact ⟨i,j,fun h => hab (hi.symm.trans (h ▸ hj)), by simp [colour, hi, ha.2],
      by simp [colour, hj, hb.2]⟩
  have eq_cross i : S.Crosses (linkDisk q i) ↔ colour i ≠ colour (i+1) := by
    rw [linkDisk_crosses]
    by_cases h₁ : (q i).val ∈ S.first <;> by_cases h₂ : (q (i+1)).val ∈ S.first <;>
      simp [colour,h₁,h₂]
  rcases six_cycle_split colour h₁ h₂ with ⟨i,j,hij,hj,hi,hall⟩ | ⟨i,j,k,l,hij,hjk,hkl,hik,hjl,hd⟩
  · refine (hn ⟨linkDisk q i, linkDisk_mem q hq i, linkDisk q j, linkDisk_mem q hq j, ?_,
        (eq_cross i).mpr ((hall i).mpr (Or.inl rfl)),
        (eq_cross j).mpr ((hall j).mpr (Or.inr rfl)), ?_,
        linkDisks_intersect q hij hj hi⟩).elim
    · intro he
      have hv := linkDisks_intersect q hij hj hi
      rw [← he, inter_self] at hv
      exact (q i).property.ne.symm (show (q i).val ∈ ({v} : Set V) from hv ▸
        (show (q i).val ∈ (linkDisk q i).verts from Or.inr (Or.inl rfl)))
    · intro C hC hcross
      obtain ⟨k,rfl⟩ := exists_linkDisk_of_crosses S q hq hC hcross
      exact ((hall k).mp ((eq_cross k).mp hcross)).imp (congrArg (linkDisk q)) (congrArg (linkDisk q))
  · let vertex (b : Bool) : Option V := if b then some v else none
    have inject : Function.Injective vertex := by
      intro a b h
      cases a <;> cases b <;> simp_all [vertex]
    have arm (k : Fin 6) : S.graph.Adj (vertex (colour k)) (some (q k).val) := by
      by_cases h : (q k).val ∈ S.first
      · simpa [colour, vertex, h] using S.first_edge h
      · simpa [colour, vertex, h] using S.second_edge (q k).property h
    have mem (b : Bool) : vertex b ∈ ({some v, none} : Set (Option V)) := by
      cases b <;> simp [vertex]
    exact ⟨i,j,k,l,hij,hjk,hkl,vertex (colour i),vertex (colour j),
      fun h => hd (inject h),mem _,mem _,arm i,arm j,hik.symm ▸ arm k,hjl.symm ▸ arm l⟩

/-- The central two paths of the type 3 enlargement join alternating
neighbours and are disjoint even at the two new vertices. -/
theorem nonconforming_split_has_crossing [Finite V] {v : V} (S : Split G v)
    (q : Fin 6 ≃ G.neighborSet v) (hq : ∀ i j, G.Adj (q i).val (q j).val ↔ LinkAdj i j)
    (hn : ¬ S.Conforming (TriangularDisks G)) :
    ∃ i j k l : Fin 6, i < j ∧ j < k ∧ k < l ∧
      ∃ (p : S.graph.Walk (some (q i).val) (some (q k).val))
        (p' : S.graph.Walk (some (q j).val) (some (q l).val)),
        p.length = 2 ∧ p'.length = 2 ∧ p.IsPath ∧ p'.IsPath ∧
        Disjoint {x | x ∈ p.support} {x | x ∈ p'.support} := by
  obtain ⟨i,j,k,l,hij,hjk,hkl,a,b,hab,ha,hb,hai,hbj,hak,hbl⟩ :=
    nonconforming_split_has_alternating_arms S q hq hn
  let rim (i : Fin 6) := some (q i).val
  have hRim : Function.Injective rim := fun _ _ h => q.injective
    (Subtype.ext (Option.some.inj h))
  have hAway (i : Fin 6) (z : Option V) (hz : z ∈ ({some v, none} : Set (Option V))) :
      rim i ≠ z := by
    rintro h
    rcases hz with rfl | rfl
    · exact (q i).property.ne.symm (Option.some.inj h)
    · exact Option.some_ne_none _ h
  let p : S.graph.Walk (rim i) (rim k) := .cons hai.symm (.cons hak .nil)
  let t : S.graph.Walk (rim j) (rim l) := .cons hbj.symm (.cons hbl .nil)
  refine ⟨i,j,k,l,hij,hjk,hkl,p,t,rfl,rfl,?_,?_,?_⟩
  · rw [Walk.isPath_def]
    change [rim i, a, rim k].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true]
    exact ⟨⟨hAway i a ha, hRim.ne (hij.trans hjk).ne⟩, (hAway k a ha).symm⟩
  · rw [Walk.isPath_def]
    change [rim j, b, rim l].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true]
    exact ⟨⟨hAway j b hb, hRim.ne (hjk.trans hkl).ne⟩, (hAway l b hb).symm⟩
  · refine Set.disjoint_left.2 ?_
    intro x hx hy
    change x ∈ [rim i, a, rim k] at hx
    change x ∈ [rim j, b, rim l] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with h | h | h <;> rcases hy with h' | h' | h'
    · exact hij.ne (hRim (h.symm.trans h'))
    · exact hAway i b hb (h.symm.trans h')
    · exact (hij.trans (hjk.trans hkl)).ne (hRim (h.symm.trans h'))
    · exact hAway j a ha (h'.symm.trans h)
    · exact hab (h.symm.trans h')
    · exact hAway l a ha (h'.symm.trans h)
    · exact hjk.ne (hRim (h'.symm.trans h))
    · exact hAway k b hb (h.symm.trans h')
    · exact hkl.ne (hRim (h.symm.trans h'))

end Paper2.Surfaces.HegdeThomas
