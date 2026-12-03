module

public import Paper2.HighTangle.MarkedConnectivity
public import Paper2.HighTangle.ContactContraction

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- The root-deleted graph contains the cycle, while the original graph
supplies all four root adjacencies to its marks and to the unused marks. -/
theorem k7_minor_of_inseparable_marks (root : Fin 4 ↪ V)
    (M : Set ↥(range root)ᶜ) (hM : ThreeInseparable (delete G (range root)) M)
    (hcard : 98 ≤ M.ncard) (hcontact : ∀ a ∈ M, ∀ i, G.Adj (root i) a.val) : HasK7Minor G := by
  classical
  let J := delete G (range root)
  let e : J ↪g G := Embedding.induce _
  obtain ⟨u, C, hc, hins, hout⟩ := exists_marked_cycle_omitting_three M hM hcard
    (exists_cycle_of_three_inseparable hM (by omega))
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := (two_lt_ncard (Set.toFinite _)).1 hins
  obtain ⟨d, hd, f, hf, g, hg, hdf, hdg, hfg⟩ := (two_lt_ncard (Set.toFinite _)).1 hout
  let D := C.rotate a ha.2
  have hD : D.IsCycle := hc.rotate _
  have hverts : walkVertices D = walkVertices C :=
    Set.ext fun x => Walk.mem_support_rotate_iff C a ha.2
  have pos {p : ↥(range root)ᶜ} (hp : p ∈ walkVertices C) (hne : p ≠ a) :
      ∃ j, 0 < j ∧ j < D.length ∧ D.getVert j = p := by
    have hm : p ∈ D.getVert '' Iio D.length :=
      (Set.ext_iff.1 ((cycle_support D hD).symm.trans hverts) p).2 hp
    obtain ⟨j, hj, he⟩ := hm
    exact ⟨j, Nat.pos_of_ne_zero (fun h => hne (by simpa [h] using he.symm)), hj, he⟩
  obtain ⟨j, hj, hj', hjb⟩ := pos hb.2 hab.symm
  obtain ⟨k, hk, hk', hkc⟩ := pos hc'.2 hac.symm
  have hne : j ≠ k := fun h => hbc (hjb.symm.trans (h ▸ hkc))
  let outside : Fin 3 → ↥(range root)ᶜ := ![d, f, g]
  have houts (i : Fin 3) : outside i ∈ M \ walkVertices C := by
    fin_cases i
    · exact hd
    · exact hf
    · exact hg
  have hoinj : Function.Injective outside := by
    intro i l he
    fin_cases i <;> fin_cases l
    all_goals first | rfl | (exfalso; simp [outside, hdf, hdg, hfg, hdf.symm, hdg.symm, hfg.symm] at he)
  let B (i : Fin 3) : Set V := {(outside i).val}
  have hbag (i : Fin 3) : (G.induce (B i)).Connected := by
    rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨(outside i).val, rfl⟩⟩⟩
  have hdis : Pairwise fun i l => Disjoint (B i) (B l) := by
    intro i l hil
    exact disjoint_singleton.2 (fun h => hil (hoinj (Subtype.ext h)))
  have hbroot (i : Fin 4) (l : Fin 3) : root i ∉ B l := by
    intro hr
    exact (outside l).2 ⟨i, hr⟩
  have hbcnt (i : Fin 4) (l : Fin 3) : ∃ v ∈ B l, G.Adj (root i) v :=
    ⟨_, rfl, hcontact _ (houts l).1 i⟩
  let P := D.map e.toHom
  have hp : P.IsCycle := hD.map e.injective
  have hs {p : V} (hx : p ∈ P.support) : ∃ v ∈ D.support, v.val = p := by
    change p ∈ (D.map e.toHom).support at hx
    rw [Walk.support_map] at hx
    exact List.mem_map.1 hx
  have hproot (i : Fin 4) : root i ∉ P.support := by
    intro hr
    obtain ⟨v, _, hve⟩ := hs hr
    exact v.2 ⟨i, hve.symm⟩
  have hpb (l : Fin 3) : Disjoint (B l) {v | v ∈ P.support} := by
    refine Set.disjoint_left.2 ?_
    rintro v (h : v = (outside l).val) hsup
    obtain ⟨p, hps, hpe⟩ := hs hsup
    have he : p = outside l := Subtype.ext (hpe.trans h)
    have hpC := (Set.ext_iff.1 hverts p).1 hps
    exact (houts l).2 (he ▸ hpC)
  have hpcard {s : ℕ} (h : s < D.length) : s < P.length := by simpa [P] using h
  have hmark {s : ℕ} (hs' : D.getVert s ∈ M) (i : Fin 4) : G.Adj (root i) (P.getVert s) := by
    rw [show P.getVert s = (D.getVert s).val from Walk.getVert_map e.toHom D s]
    exact hcontact _ hs' i
  have hbase (i : Fin 4) : G.Adj (root i) a.val := hcontact a ha.1 i
  have hjM : D.getVert j ∈ M := hjb.symm ▸ hb.1
  have hkM : D.getVert k ∈ M := hkc.symm ▸ hc'.1
  rcases hne.lt_or_gt with hlt | hlt
  · exact k7_minor_of_marked_cycle root B hbag hdis hbroot hbcnt P hp hproot hpb
      hj hlt (hpcard hk') (fun i => ⟨hbase i, hmark hjM i, hmark hkM i⟩)
  · exact k7_minor_of_marked_cycle root B hbag hdis hbroot hbcnt P hp hproot hpb
      hk hlt (hpcard hj') (fun i => ⟨hbase i, hmark hkM i, hmark hjM i⟩)

private theorem path_or_shores {W : Type} {H : SimpleGraph W} (Z : Set W) {x y : W}
    (hx : x ∉ Z) (hy : y ∉ Z) :
    (∃ P : H.Walk x y, P.IsPath ∧ Disjoint (walkVertices P) Z) ∨
      ∃ L R : Set W, x ∈ L ∧ y ∈ R ∧ Disjoint L R ∧ L ∪ R = Zᶜ ∧
        ∀ l ∈ L, ∀ r ∈ R, ¬ H.Adj l r := by
  classical
  by_cases h : ∃ P : H.Walk x y, P.IsPath ∧ Disjoint (walkVertices P) Z
  · exact Or.inl h
  right
  let L : Set W := {w | ∃ P : H.Walk x w, Disjoint (walkVertices P) Z}
  let R : Set W := Zᶜ \ L
  have hL : L ⊆ Zᶜ := by
    rintro w ⟨P, hP⟩
    exact fun hw => Set.disjoint_left.1 hP P.end_mem_support hw
  refine ⟨L, R, ⟨.nil, Set.disjoint_left.2 (by simpa [walkVertices] using hx)⟩,
    ⟨hy, ?_⟩, Set.disjoint_left.2 (fun _ hl hr => hr.2 hl), ?_, ?_⟩
  · rintro ⟨P, hP⟩
    exact h ⟨P.toPath.val, P.toPath.property,
      hP.mono_left (fun _ hw => P.support_toPath_subset_support hw)⟩
  · exact union_sdiff_cancel hL
  · rintro l ⟨P, hP⟩ r hr e
    exact hr.2 ⟨P.concat e, Set.disjoint_left.2 (by
      intro w hw hwZ
      change w ∈ (P.concat e).support at hw
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      exact hw.elim (fun h => Set.disjoint_left.1 hP h hwZ) (fun he => hr.1 (he ▸ hwZ)))⟩

/-- Deleting four roots from a seven-connected graph leaves any remaining
set of marks relatively three-inseparable. -/
theorem threeInseparable_delete_four (hG : IsSevenConnected G) (root : Fin 4 ↪ V)
    (M : Set ↥(range root)ᶜ) : ThreeInseparable (delete G (range root)) M := by
  classical
  intro Z hZ x hx y hy
  rcases path_or_shores Z hx.2 hy.2 with h | ⟨L, R, hxL, hyR, hd, hcov, hno⟩
  · exact h
  exfalso
  let A := Subtype.val '' L
  let B := Subtype.val '' R
  have hab : Disjoint A B := disjoint_image_of_injective Subtype.val_injective hd
  have he : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    rintro a ⟨u, hu, rfl⟩ b ⟨v, hv, rfl⟩ e
    exact hno u hu v hv e
  have hs : (A ∪ B)ᶜ ⊆ range root ∪ Subtype.val '' Z := by
    intro v hv
    by_cases hr : v ∈ range root
    · exact Or.inl hr
    let w : ↥(range root)ᶜ := ⟨v, hr⟩
    by_cases hz : w ∈ Z
    · exact Or.inr ⟨w, hz, rfl⟩
    have hw : w ∈ L ∪ R := hcov.symm ▸ hz
    exact (hv (hw.elim (fun h => Or.inl ⟨w, h, rfl⟩) (fun h => Or.inr ⟨w, h, rfl⟩))).elim
  have hcR : (range root).ncard = 4 := by rw [ncard_range_of_injective root.injective]; simp
  have hcZ : (Subtype.val '' Z).ncard ≤ 2 := by rwa [ncard_image_of_injective _ Subtype.val_injective]
  have hbound := (ncard_le_ncard hs).trans (ncard_union_le (range root) (Subtype.val '' Z))
  have hsep := hG.2 A B ⟨x.val, x, hxL, rfl⟩ ⟨y.val, y, hyR, rfl⟩ hab he
  omega

/-- Lemma 2.1(1). Four distinct vertices of a seven-connected graph without a
`K₇` minor have at most 97 common neighbours. -/
theorem four_common_neighbours_le (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (root : Fin 4 ↪ V) : {v | ∀ i, G.Adj (root i) v}.ncard ≤ 97 := by
  classical
  let M : Set ↥(range root)ᶜ := {v | ∀ i, G.Adj (root i) v.val}
  have he : Subtype.val '' M = {v | ∀ i, G.Adj (root i) v} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      have hx' : x ∉ range root := by
        rintro ⟨i, rfl⟩
        exact (hx i).ne rfl
      exact ⟨⟨x, hx'⟩, hx, rfl⟩
  rw [← he, ncard_image_of_injective _ Subtype.val_injective]
  by_contra! hn
  exact hfree (k7_minor_of_inseparable_marks root M (threeInseparable_delete_four hG root M)
    (by omega) (fun a ha => ha))


private theorem marked_contraction_bound {W : Type} [Finite W] {H : SimpleGraph W}
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (Q : MinorModel H G) (root : Fin 4 ↪ W) (M : Set W)
    (hcover : ⋃ j, Q.bag j = univ)
    (hreflect : ∀ j k, j ≠ k → ∀ x ∈ Q.bag j, ∀ y ∈ Q.bag k, G.Adj x y → H.Adj j k)
    (hrootM : Disjoint (range root) M)
    (hroot : ∀ j ∈ M, ∀ i, H.Adj (root i) j)
    (hsingle : ∀ j ∉ M, (Q.bag j).ncard ≤ 1)
    (hcontact : ∀ j ∈ M, (boundary G (Q.bag j) \ ⋃ i, Q.bag (root i)).ncard ≤ 3)
    (hindependent : ∀ j ∈ M, ∀ k ∈ M, ¬ H.Adj j k) : M.ncard ≤ 97 := by
  classical
  let T : Set ↥(range root)ᶜ := Subtype.val ⁻¹' M
  have he : Subtype.val '' T = M := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, fun hr => Set.disjoint_left.1 hrootM hr hx⟩, hx, rfl⟩
  have ht : T.ncard = M.ncard := by rw [← he, ncard_image_of_injective _ Subtype.val_injective]
  suffices hT : ThreeInseparable (delete H (range root)) T by
    by_contra! hn
    exact hfree ((k7_minor_of_inseparable_marks root T hT (by omega) (fun j hj => hroot j.val hj)).trans ⟨Q⟩)
  intro Z hZ x hx y hy
  rcases path_or_shores Z hx.2 hy.2 with h | ⟨L, R, hxL, hyR, hLR, hLRcov, hLRno⟩
  · exact h
  exfalso
  let A : Set V := ⋃ j : L, Q.bag j.val.val
  let B : Set V := ⋃ j : R, Q.bag j.val.val
  let _ : Fintype Z := Fintype.ofFinite Z
  let I := Fin 4 ⊕ Z
  let f : I → W := Sum.elim root (fun j => j.val.val)
  have hfin : Fintype.card I < 7 := by
    have hcZ : Fintype.card Z = Z.ncard := Set.fintypeCard_eq_ncard Z
    change Fintype.card (Fin 4 ⊕ Z) < 7
    rw [Fintype.card_sum, Fintype.card_fin, hcZ]
    omega
  have hfinj : Function.Injective f := by
    intro i j heq
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (root.injective heq)
    · exact (j.val.2 ⟨i, heq⟩).elim
    · exact (i.val.2 ⟨j, heq.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext heq))
  have sep_ne {L' : Set ↥(range root)ᶜ} (hsub : L' ⊆ Zᶜ)
      (j : L') (i : I) : j.val.val ≠ f i := by
    intro heq
    cases i with
    | inl i => exact j.val.2 ⟨i, heq.symm⟩
    | inr i => exact (hsub j.2) (show j.val ∈ Z from (Subtype.ext heq).symm ▸ i.2)
  have hLsub : L ⊆ Zᶜ := hLRcov ▸ subset_union_left
  have hRsub : R ⊆ Zᶜ := hLRcov ▸ subset_union_right
  have hD : Pairwise fun i j => Disjoint (Q.bag (f i)) (Q.bag (f j)) :=
    fun i j h => Q.disjoint (fun heq => h (hfinj heq))
  have hA (i : I) : Disjoint A (Q.bag (f i)) := by
    refine Set.disjoint_left.2 ?_
    intro v hv hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 hv
    exact Set.disjoint_left.1 (Q.disjoint (sep_ne hLsub j i)) hj hi
  have hB (i : I) : Disjoint B (Q.bag (f i)) := by
    refine Set.disjoint_left.2 ?_
    intro v hv hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 hv
    exact Set.disjoint_left.1 (Q.disjoint (sep_ne hRsub j i)) hj hi
  have hneq (j : L) (k : R) : j.val.val ≠ k.val.val := by
    intro heq
    exact Set.disjoint_left.1 hLR j.2 (show j.val ∈ R from (Subtype.ext heq).symm ▸ k.2)
  have hab : Disjoint A B := by
    refine Set.disjoint_left.2 ?_
    intro v hv hw
    obtain ⟨j, hj⟩ := mem_iUnion.1 hv
    obtain ⟨k, hk⟩ := mem_iUnion.1 hw
    exact Set.disjoint_left.1 (Q.disjoint (hneq j k)) hj hk
  have hno : ∀ l ∈ A, ∀ r ∈ B, ¬ G.Adj l r := by
    intro l hl r hr e
    obtain ⟨j, hj⟩ := mem_iUnion.1 hl
    obtain ⟨k, hk⟩ := mem_iUnion.1 hr
    exact hLRno j.val j.2 k.val k.2 (hreflect _ _ (hneq j k) _ hj _ hk e)
  have hcov : A ∪ B ∪ ⋃ i, Q.bag (f i) = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨w, hw⟩ := mem_iUnion.1 (show v ∈ ⋃ j, Q.bag j from hcover.symm ▸ mem_univ v)
    by_cases hg : w ∈ range root
    · obtain ⟨i, rfl⟩ := hg
      exact Or.inr (mem_iUnion.2 ⟨Sum.inl i, hw⟩)
    let w' : ↥(range root)ᶜ := ⟨w, hg⟩
    by_cases hw' : w' ∈ Z
    · exact Or.inr (mem_iUnion.2 ⟨Sum.inr (⟨w', hw'⟩ : Z), hw⟩)
    have hwLR : w' ∈ L ∪ R := hLRcov.symm ▸ hw'
    rcases hwLR with hl | hr
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨⟨w', hl⟩, hw⟩))
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨w', hr⟩, hw⟩))
  have rel_contact (i : I) (hi : f i ∈ M) :
      (boundary G (Q.bag (f i)) ∩ (A ∪ B)).ncard ≤ 3 := by
    apply (ncard_le_ncard ?_).trans (hcontact _ hi)
    intro v hv
    refine ⟨hv.1, ?_⟩
    intro hu
    obtain ⟨j, hj⟩ := mem_iUnion.1 hu
    exact hv.2.elim (fun ha => Set.disjoint_left.1 (hA (Sum.inl j)) ha hj)
      (fun hb => Set.disjoint_left.1 (hB (Sum.inl j)) hb hj)
  have mark_no {j k : W} (hj : j ∈ M) (hk : k ∈ M) (hne : j ≠ k)
      (u : V) (hu : u ∈ Q.bag j) (v : V) (hv : v ∈ Q.bag k) : ¬ G.Adj u v :=
    fun h => hindependent j hj k hk (hreflect j k hne u hu v hv h)
  obtain ⟨l⟩ := (Q.connected x.val).nonempty
  obtain ⟨r⟩ := (Q.connected y.val).nonempty
  have hl : l.val ∈ A := mem_iUnion.2 ⟨⟨x, hxL⟩, l.2⟩
  have hr : r.val ∈ B := mem_iUnion.2 ⟨⟨y, hyR⟩, r.2⟩
  refine small_contact_blocks_do_not_separate_relative hG hfin A B (fun i => Q.bag (f i))
    (fun i => f i ∈ M) hcov hab hA hB hD hno (fun i => hsingle (f i)) rel_contact
    (fun i j hi hj hij => mark_no hi hj (fun heq => hij (hfinj heq))) l.val r.val hl hr ?_
  intro i hi
  constructor
  · rintro ⟨_, v, hv, hadj⟩
    exact mark_no hx.1 hi (sep_ne hLsub ⟨x, hxL⟩ i) l.val l.2 v hv hadj
  · rintro ⟨_, v, hv, hadj⟩
    exact mark_no hy.1 hi (sep_ne hRsub ⟨y, hyR⟩ i) r.val r.2 v hv hadj


/-- A family of disjoint non-adjacent connected sets with four fixed
attachments and at most three other contacts has size at most ninety-seven. -/
theorem four_attachment_class_le {I : Type} [Finite I]
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (U : Set V) (hU : U.ncard = 4)
    (D : I → Set V) (hD : ∀ i, (G.induce (D i)).Connected)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hadj : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ¬ G.Adj x y)
    (hUadj : ∀ i, U ⊆ boundary G (D i))
    (hc : ∀ i, (boundary G (D i) \ U).ncard ≤ 3) : Nat.card I ≤ 97 := by
  classical
  let S : Set V := (⋃ i, D i)ᶜ
  let W := I ⊕ S
  let bag : W → Set V := Sum.elim D (fun x => {x.val})
  let H : SimpleGraph W :=
    { Adj := fun i j => i ≠ j ∧ ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y
      symm := ⟨fun i j ⟨hne, x, hx, y, hy, h⟩ => ⟨hne.symm, y, hy, x, hx, h.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let Q : MinorModel H G :=
    { bag := bag
      connected := by
        rintro (i | x)
        · exact hD i
        · exact (connected_iff (G.induce {x.val})).2 ⟨Preconnected.of_subsingleton, ⟨⟨x.val, rfl⟩⟩⟩
      disjoint := by
        rintro (i | x) (j | y) hne
        · exact hdis (fun he => hne (congrArg Sum.inl he))
        · exact disjoint_singleton_right.2 (fun h => y.2 (mem_iUnion.2 ⟨i, h⟩))
        · exact disjoint_singleton_left.2 (fun h => x.2 (mem_iUnion.2 ⟨j, h⟩))
        · exact disjoint_singleton.2 (fun h => hne (congrArg Sum.inr (Subtype.ext h)))
      contact := by
        intro i j h
        exact h.2 }
  have hcov : ⋃ j, Q.bag j = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hi : x ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · exact mem_iUnion.2 ⟨Sum.inr (⟨x, hi⟩ : S), rfl⟩
  let _ : Fintype U := Fintype.ofFinite U
  let e : Fin 4 ≃ U := (Fintype.equivFinOfCardEq (by rwa [Set.fintypeCard_eq_ncard])).symm
  have huS : U ⊆ S := by
    intro x hx h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hUadj i hx).1 hi
  let root : Fin 4 ↪ W := ⟨fun i => Sum.inr ⟨(e i).val, huS (e i).2⟩,
    by
      intro i j he
      have hinj : (⟨(e i).val, huS (e i).2⟩ : S) = ⟨(e j).val, huS (e j).2⟩ :=
        Sum.inr.inj he
      exact e.injective (Subtype.ext (congrArg (fun v : S => v.val) hinj))⟩
  let M : Set W := range (Sum.inl : I → W)
  have hrootM : Disjoint (range root) M := by
    refine Set.disjoint_left.2 ?_
    rintro w ⟨j, rfl⟩ ⟨i, he⟩
    exact Sum.inl_ne_inr he
  have hroot : ∀ j ∈ M, ∀ i, H.Adj (root i) j := by
    rintro _ ⟨j, rfl⟩ i
    obtain ⟨v, hv, hadj⟩ := (hUadj j (e i).2).2
    exact ⟨Sum.inr_ne_inl, (e i).val, rfl, v, hv, hadj⟩
  have hsingle : ∀ j ∉ M, (Q.bag j).ncard ≤ 1 := by
    rintro (j | v) hj
    · exact (hj ⟨j, rfl⟩).elim
    · exact (ncard_singleton v.val).le
  have hUeq : (⋃ i, Q.bag (root i)) = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      exact (show v = (e i).val from hi).symm ▸ (e i).2
    · intro hv
      obtain ⟨i, he⟩ := e.surjective ⟨v, hv⟩
      exact mem_iUnion.2 ⟨i, (congrArg Subtype.val he).symm⟩
  have hcontact : ∀ j ∈ M, (boundary G (Q.bag j) \ ⋃ i, Q.bag (root i)).ncard ≤ 3 := by
    rintro _ ⟨i, rfl⟩
    rw [hUeq]
    exact hc i
  have hindep : ∀ j ∈ M, ∀ k ∈ M, ¬ H.Adj j k := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ ⟨hne, x, hx, y, hy, hxy⟩
    exact hadj j k (fun h => hne (congrArg Sum.inl h)) x hx y hy hxy
  have h := marked_contraction_bound hG hfree Q root M hcov
    (fun _ _ hne x hx y hy hadj => ⟨hne, x, hx, y, hy, hadj⟩)
    hrootM hroot hsingle hcontact hindep
  rwa [show M.ncard = Nat.card I from ncard_range_of_injective Sum.inl_injective] at h


/-- Lemma 2.1(2). Components off the exceptional set and the core, with at
most three contacts each in the core, have bounded number and total contacts. -/
theorem low_contact_components (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (A W : Set V) (hW : 4 ≤ W.ncard)
    (hcontact : ∀ D : (delete G (A ∪ W)).ConnectedComponent,
      (boundary G (componentVertices D) ∩ W).ncard ≤ 3) :
    Nat.card (delete G (A ∪ W)).ConnectedComponent ≤ 97 * 2 ^ A.ncard ∧
      (⋃ D : (delete G (A ∪ W)).ConnectedComponent, boundary G (componentVertices D) ∩ W).ncard ≤
        291 * 2 ^ A.ncard := by
  classical
  let J := delete G (A ∪ W)
  let _ := Finite.of_surjective J.connectedComponentMk (fun D => D.exists_rep)
  apply low_contact_of_four_attachment_bound hG hfree A W hW hcontact
  intro U _ hU4
  let I := {D : J.ConnectedComponent | boundary G (componentVertices D) ∩ A = U}
  have edges (D E : J.ConnectedComponent) (hne : D ≠ E) :
      ∀ x ∈ componentVertices D, ∀ y ∈ componentVertices E, ¬ G.Adj x y := by
    rintro x ⟨v, hv, rfl⟩ y ⟨w, hw, rfl⟩ h
    have hu := D.mem_supp_of_adj_mem_supp hv (show J.Adj v w from h)
    exact hne (hu.symm.trans hw)
  have hsub (i : I) : U ⊆ boundary G (componentVertices i.val) := by
    rw [← i.2]
    exact inter_subset_left
  have hcontacts (i : I) : (boundary G (componentVertices i.val) \ U).ncard ≤ 3 := by
    apply (ncard_le_ncard ?_).trans (hcontact i.val)
    intro x hx
    refine ⟨hx.1, (componentVertices_boundary_subset i.val hx.1).resolve_left ?_⟩
    exact fun h => hx.2 (i.2 ▸ ⟨hx.1, h⟩)
  have h := four_attachment_class_le hG hfree U hU4 (fun i : I => componentVertices i.val)
    (fun i => componentVertices_connected i.val)
    (fun _ _ h => componentVertices_disjoint (fun he => h (Subtype.ext he)))
    (fun i j h => edges i.val j.val (fun he => h (Subtype.ext he))) hsub hcontacts
  rwa [Nat.card_coe_set_eq] at h


end Paper2.HighTangle
