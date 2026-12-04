module

public import Paper2.HighTangle.TorsoBoundaries
public import Paper2.HighTangle.TorsoGuards

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- Guard cycles give inseparability of literal marks in any induced graph
containing their protected region. -/
theorem marks_inseparable_of_guarded_region [Finite V] (hc : IsSevenConnected G)
    (C I : Fin 4 → Set V) (region marks : Set V) {W : Set V} (hW : region ⊆ W)
    (hC : ∀ i, (G.induce (C i)).Connected) (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hcut : ∀ i, boundary G (I i) ⊆ C i) (hmarks : ∀ i, marks ⊆ I i)
    (hprotect : ∀ i, I i ∪ C i ⊆ region) :
    MarksInseparable (G.induce W) (Subtype.val ⁻¹' marks) 4 := by
  intro A B hAB hsize hsep
  by_contra! h
  obtain ⟨a, ha, haM⟩ := Set.not_disjoint_iff_nonempty_inter.1 h.1
  obtain ⟨b, hb, hbM⟩ := Set.not_disjoint_iff_nonempty_inter.1 h.2
  let Z := Subtype.val '' (A ∪ B)ᶜ
  have hZ : Z.ncard ≤ 3 := by
    rw [show Z = Subtype.val '' (A ∪ B)ᶜ from rfl, ncard_image_of_injective _ Subtype.val_injective]
    omega
  have avoid (v : W) (hv : v ∈ A ∪ B) : v.val ∉ Z := by
    rintro ⟨w, hw, he⟩
    exact hw ((Subtype.ext he : w = v).symm ▸ hv)
  have hp := guarded_marks_avoid_three_vertices hc C I region marks hC hCd hcut hmarks
    hprotect Z hZ ⟨haM, avoid a (Or.inl ha)⟩ ⟨hbM, avoid b (Or.inr hb)⟩
  let K := (G.induce W).induce (A ∪ B)
  let f : G.induce (region \ Z) →g K :=
    ⟨fun v => ⟨⟨v.val, hW v.2.1⟩, by
      by_contra hv
      exact v.2.2 ⟨⟨v.val, hW v.2.1⟩, hv, rfl⟩⟩, fun h => h⟩
  obtain ⟨p⟩ : K.Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩ := hp.map f
  have stay {u v : ↥(A ∪ B)} (path : K.Walk u v) (hu : u.val ∈ A) : v.val ∈ A := by
    induction path with
    | nil => exact hu
    | @cons u w v e _ ih =>
      apply ih
      obtain hw | hw := w.2
      · exact hw
      · exact (hsep u.val hu w.val hw e).elim
  exact Set.disjoint_left.1 hAB (stay p ha) hb

/-- An internally four-connected torso retaining its literal anchors.
The minor model carries the witness for each shortcut simultaneously. -/
structure AnchoredTorso (G : SimpleGraph V) (marks : Set V) where
  Vertex : Type
  finite : Finite Vertex
  graph : SimpleGraph Vertex
  anchor : Vertex ↪ V
  model : MinorModel graph G
  threeConnected : @IsKConnected Vertex finite 3 graph
  internallyConnected : @NoNontrivialThreeCut Vertex finite graph
  retainsMarks : marks ⊆ range anchor
  anchored : ∀ v, anchor v ∈ model.bag v
  retainsEdges : ∀ u v, G.Adj (anchor u) (anchor v) → graph.Adj u v
  smallContacts : ∀ C : (delete G (range anchor)).ConnectedComponent,
    (boundary G (componentVertices C)).ncard ≤ 3

private theorem small_separation_of_not_connected [Finite V] {k : ℕ} (hn : k < order V)
    (h : ¬ IsKConnected k G) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧ (A ∪ B)ᶜ.ncard < k := by
  by_contra hn'
  exact h ⟨hn, fun A B hA hB hAB hs => le_of_not_gt (fun hb => hn' ⟨A, B, hA, hB, hAB, hs, hb⟩)⟩

private theorem nontrivial_separation_of_not_internal [Finite V] (h : ¬ NoNontrivialThreeCut G) :
    ∃ A B : Set V, 2 ≤ A.ncard ∧ 2 ≤ B.ncard ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧ (A ∪ B)ᶜ.ncard ≤ 3 := by
  by_contra hn
  apply h
  intro A B hab hsize hsep
  by_contra! hlarge
  exact hn ⟨A, B, by omega, by omega, hab, hsep, hsize⟩

/-- A mark property that can be kept on one clique-completed side of each
cut certifies how many literal marks the anchored torso retains. -/
theorem exists_anchored_torso_of_shore_selection [Finite V] (marks : Set V)
    (k : ℕ) (hk : 4 ≤ k) (good : ∀ {X : Type}, SimpleGraph X → Set X → Prop)
    (hcard : ∀ {X : Type} [Finite X] (H : SimpleGraph X) (K : Set X), good H K → k ≤ K.ncard)
    (hselect : ∀ {X : Type} [Finite X] (H : SimpleGraph X) (K A B : Set X), good H K →
      Disjoint A B → (A ∪ B)ᶜ.ncard < 4 → (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) →
      good (completeAdhesion H Aᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K) ∨
        good (completeAdhesion H Bᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K))
    (hm : good G marks) :
    ∃ L ⊆ marks, k ≤ L.ncard ∧ Nonempty (AnchoredTorso G L) := by
  classical
  have main : ∀ n : ℕ, ∀ (X : Type) [Finite X], order X = n →
      ∀ (H : SimpleGraph X) (K : Set X), good H K →
        ∃ L ⊆ K, k ≤ L.ncard ∧ Nonempty (AnchoredTorso H L) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X _ hn H K hK
      have hKcard := hcard H K hK
      have hone : 3 < order X := by
        have h := ncard_le_ncard (subset_univ K)
        rw [ncard_univ] at h
        change 3 < Nat.card X
        omega
      have step (A B : Set X) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
          (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) (hsize : (A ∪ B)ᶜ.ncard < 4)
          (hcase : (A ∪ B)ᶜ.ncard ≤ 1 ∨
            (IsKConnected 2 H ∧ (A ∪ B)ᶜ.ncard = 2) ∨
            (IsKConnected 3 H ∧ (A ∪ B)ᶜ.ncard = 3 ∧ 2 ≤ A.ncard ∧ 2 ≤ B.ncard)) :
          ∃ L ⊆ K, k ≤ L.ncard ∧ Nonempty (AnchoredTorso H L) := by
        let S := (A ∪ B)ᶜ
        have hD : ∃ D : Set X, D.Nonempty ∧ good (completeAdhesion H Dᶜ S) (Subtype.val ⁻¹' K) ∧ Disjoint D S ∧
            boundary H D ⊆ S ∧ (2 ≤ A.ncard → 2 ≤ B.ncard → 2 ≤ D.ncard) := by
          rcases hselect H K A B hK hAB hsize hsep with hd | hd
          · refine ⟨A, hA, hd, Set.disjoint_left.2 (fun _ ha hs => hs (Or.inl ha)), ?_, fun ha _ => ha⟩
            rintro x ⟨hx, y, hy, e⟩ (ha | hb)
            · exact hx ha
            · exact hsep y hy x hb e.symm
          · refine ⟨B, hB, hd, Set.disjoint_left.2 (fun _ hb hs => hs (Or.inr hb)), ?_, fun _ hb => hb⟩
            rintro x ⟨hx, y, hy, e⟩ (ha | hb)
            · exact hsep x ha y hy e
            · exact hx hb
        obtain ⟨D, hD, hgD, hDS, hbD, hnon⟩ := hD
        let W := Dᶜ
        let Q := completeAdhesion H W S
        have lift : ∃ M : MinorModel Q H, ∀ u, u.val ∈ M.bag u := by
          rcases hcase with h | ⟨hc, hs⟩ | ⟨hc, hs, ha, hb⟩
          · obtain ⟨M, hM⟩ := anchored_small_cut_completion (G := H) (W := W) (S := S) h
            exact ⟨M, fun u => (hM u).symm ▸ mem_singleton _⟩
          · obtain ⟨M, hM, _⟩ := anchored_two_cut_completion hc hDS hs hbD hD
            exact ⟨M, fun u => (show u.val ∈ M.bag u ∩ Dᶜ from (hM u).symm ▸ mem_singleton _).1⟩
          · obtain ⟨M, hM, _⟩ := anchored_three_cut_completion hc hDS hs hbD (hnon ha hb)
            exact ⟨M, fun u => (show u.val ∈ M.bag u ∩ Dᶜ from (hM u).symm ▸ mem_singleton _).1⟩
        obtain ⟨M, hM⟩ := lift
        let J : Set W := Subtype.val ⁻¹' K
        have hlt : order W < n := by
          obtain ⟨v, hv⟩ := hD
          have hw : W ⊂ (univ : Set X) := ssubset_iff_subset_ne.2
            ⟨subset_univ _, fun h => (show v ∉ W from fun hn => hn hv) (h.symm ▸ mem_univ v)⟩
          have h := ncard_lt_ncard hw
          rw [ncard_univ] at h
          change Nat.card X = n at hn
          rw [hn] at h
          exact h
        obtain ⟨L, hL, hLcard, ⟨T⟩⟩ := ih _ hlt W rfl Q J hgD
        let a : T.Vertex ↪ X := T.anchor.trans (Function.Embedding.subtype _)
        have ha : Subtype.val '' range T.anchor = range a := by
          rw [← range_comp]
          rfl
        refine ⟨Subtype.val '' L, ?_, ?_, ⟨{
          Vertex := T.Vertex
          finite := T.finite
          graph := T.graph
          anchor := a
          model := T.model.comp M
          threeConnected := T.threeConnected
          internallyConnected := T.internallyConnected
          retainsMarks := ?_
          anchored := fun v => ⟨T.anchor v, T.anchored v, hM (T.anchor v)⟩
          retainsEdges := ?_
          smallContacts := ?_ }⟩⟩
        · rintro _ ⟨v, hv, rfl⟩
          exact hL hv
        · rwa [ncard_image_of_injective _ Subtype.val_injective]
        · rintro _ ⟨v, hv, rfl⟩
          obtain ⟨u, hu⟩ := T.retainsMarks hv
          exact ⟨u, congrArg Subtype.val hu⟩
        · intro u v he
          exact T.retainsEdges u v ⟨fun e => he.ne (congrArg Subtype.val e), Or.inl he⟩
        · rw [← ha]
          exact small_boundary_of_successive_completions hbD
            (show S.ncard ≤ 3 from Nat.le_of_lt_succ hsize) _ T.smallContacts
      by_cases h3 : IsKConnected 3 H
      · by_cases hI : NoNontrivialThreeCut H
        · let ident : H →g H := ⟨id, fun h => h⟩
          exact ⟨K, subset_rfl, hKcard, ⟨{
            Vertex := X
            finite := inferInstance
            graph := H
            anchor := Function.Embedding.refl X
            model := MinorModel.ofHom ident Function.injective_id
            threeConnected := h3
            internallyConnected := hI
            retainsMarks := fun x _ => ⟨x, rfl⟩
            anchored := fun _ => rfl
            retainsEdges := fun _ _ h => h
            smallContacts := by
              intro C
              obtain ⟨v, _⟩ := C.exists_rep
              exact (v.2 ⟨v.val, rfl⟩).elim }⟩⟩
        obtain ⟨A, B, hA, hB, hAB, hs, hsize⟩ := nontrivial_separation_of_not_internal hI
        have ha := (ncard_pos (Set.toFinite A)).1 (show 0 < A.ncard by omega)
        have hb := (ncard_pos (Set.toFinite B)).1 (show 0 < B.ncard by omega)
        exact step A B ha hb hAB hs (by omega)
          (Or.inr (Or.inr ⟨h3, le_antisymm hsize (h3.2 A B ha hb hAB hs), hA, hB⟩))
      · by_cases h2 : IsKConnected 2 H
        · obtain ⟨A, B, ha, hb, hab, hs, hsize⟩ := small_separation_of_not_connected hone h3
          exact step A B ha hb hab hs (by omega)
            (Or.inr (Or.inl ⟨h2, by have := h2.2 A B ha hb hab hs; omega⟩))
        · obtain ⟨A, B, ha, hb, hab, hs, hsize⟩ := small_separation_of_not_connected (by omega) h2
          exact step A B ha hb hab hs (by omega) (Or.inl (by omega))
  exact main (order V) V rfl G marks hm

/-- Four-inseparable marks let the torso reduction retain every mark. -/
theorem exists_anchored_torso_of_inseparable_marks [Finite V] (marks : Set V)
    (hlarge : 4 ≤ marks.ncard) (hinsep : MarksInseparable G marks 4) :
    Nonempty (AnchoredTorso G marks) := by
  let k := marks.ncard
  let good {X : Type} (H : SimpleGraph X) (K : Set X) :=
    ∃ fin : Finite X, k ≤ K.ncard ∧ @MarksInseparable X fin H K 4
  have chooseShore : ∀ {X : Type} [Finite X] (H : SimpleGraph X) (K A B : Set X), good H K →
      Disjoint A B → (A ∪ B)ᶜ.ncard < 4 → (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) →
      good (completeAdhesion H Aᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K) ∨
        good (completeAdhesion H Bᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K) := by
    intro X _ H K A B hg hd hs he
    obtain ⟨_, hc, hm⟩ := hg
    have keep {D : Set X} (hD : Disjoint D K) (hb : boundary H D ⊆ (A ∪ B)ᶜ) :
        good (completeAdhesion H Dᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K) := by
      refine ⟨inferInstance, ?_, marks_inseparable_in_clique_completion (by simpa using hb) hm⟩
      have hsub : K ⊆ range (Subtype.val : ↥Dᶜ → X) := fun x hK =>
        ⟨⟨x, fun hD' => Set.disjoint_left.1 hD hD' hK⟩, rfl⟩
      rwa [ncard_preimage_of_injective_subset_range Subtype.val_injective hsub]
    rcases hm A B hd hs he with hA | hB
    · exact Or.inl (keep hA (by
        rintro x ⟨hx, y, hy, e⟩ (ha | hb)
        · exact hx ha
        · exact he y hy x hb e.symm))
    · exact Or.inr (keep hB (by
        rintro x ⟨hx, y, hy, e⟩ (ha | hb)
        · exact he x ha y hy e
        · exact hx hb))
  obtain ⟨L, hL, hkL, T⟩ := exists_anchored_torso_of_shore_selection marks k hlarge good
    (fun _ _ ⟨_, h, _⟩ => h) chooseShore ⟨inferInstance, le_rfl, hinsep⟩
  exact (eq_of_subset_of_ncard_le hL hkL) ▸ T

end Paper2.HighTangle
