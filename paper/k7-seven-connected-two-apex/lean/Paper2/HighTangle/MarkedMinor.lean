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


end Paper2.HighTangle
