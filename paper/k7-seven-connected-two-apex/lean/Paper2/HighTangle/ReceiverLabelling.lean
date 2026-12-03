module

public import Paper2.HighTangle.ReceiverPortMove
public import Paper2.HighTangle.Society
public import Paper2.HandoffLifting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM09

variable {V : Type} {G : SimpleGraph V}

private theorem connected_bag_in_component {S B : Set V} (hB : (G.induce B).Connected)
    (hs : B ⊆ Sᶜ) : ∃ D : (delete G S).ConnectedComponent, B ⊆ componentVertices D := by
  obtain ⟨x⟩ := hB.nonempty
  let f : G.induce B →g delete G S := ⟨fun v => ⟨v.val, hs v.2⟩, fun e => e⟩
  let D := (delete G S).connectedComponentMk (f x)
  refine ⟨D, fun y hy => ⟨f ⟨y, hy⟩, ?_, rfl⟩⟩
  exact ConnectedComponent.sound ((hB.preconnected ⟨y, hy⟩ x).map f)

private theorem eight_ports_of_two_bags [Finite V] (M : MinorModel (clique 6) G)
    {W : Set V} (hW : (G.induce (W ∪ boundary G W)).IsAcyclic)
    {i j : Fin 6} (hne : i ≠ j) (hi : M.bag i ⊆ W) (hj : M.bag j ⊆ W) :
    8 ≤ (boundary G W).ncard := by
  classical
  let pair : Fin 2 ↪ Fin 6 := ⟨![i, j], by
    intro x y e
    fin_cases x <;> fin_cases y
    all_goals first | rfl | exact (hne e).elim | exact (hne e.symm).elim⟩
  let O := (range pair)ᶜ
  have hcard : Nat.card O = 4 := by
    rw [Nat.card_coe_set_eq, show O = (range pair)ᶜ from rfl, ncard_compl,
      ncard_range_of_injective pair.injective]
    simp
  let other := (Finite.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  apply receiver_at_least_eight_ports M W hW pair other
  · refine disjoint_left.2 ?_
    rintro _ hin ⟨k, rfl⟩
    exact ((Finite.equivFinOfCardEq hcard).symm k).2 hin
  · intro k
    fin_cases k
    · exact hi
    · exact hj

/-- A connected bag meeting the external boundary in only one vertex stays
connected after removing the forest side. Walks through the forest can
be mapped to the single retained boundary vertex. -/
private theorem receiver_retract_bag {W B : Set V} (hB : (G.induce B).Connected)
    {p : V} (hp : p ∈ B \ W) (unique : ∀ z ∈ B ∩ boundary G W, z = p) :
    (G.induce (B \ W)).Connected := by
  classical
  let f (x : B) : ↥(B \ W) := if hx : x.val ∈ W then ⟨p, hp⟩ else ⟨x.val, x.2, hx⟩
  have step {u v : B} (e : (G.induce B).Adj u v) :
      (G.induce (B \ W)).Reachable (f u) (f v) := by
    change G.Adj u.val v.val at e
    by_cases hu : u.val ∈ W
    · by_cases hv : v.val ∈ W
      · have he : f u = f v := by simp [f, hu, hv]
        rw [he]
      · have hvp := unique v.val ⟨v.2, hv, u.val, hu, e.symm⟩
        have he : f u = f v := Subtype.ext (by simp [f, hu, hvp, hp.2])
        rw [he]
    · by_cases hv : v.val ∈ W
      · have hup := unique u.val ⟨u.2, hu, v.val, hv, e⟩
        have he : f u = f v := Subtype.ext (by simp [f, hv, hup, hp.2])
        rw [he]
      · apply Adj.reachable
        change G.Adj (f u).val (f v).val
        simpa only [f, dite_eq_right hu, dite_eq_right hv] using e
  have route {u v : B} (P : (G.induce B).Walk u v) :
      (G.induce (B \ W)).Reachable (f u) (f v) := by
    induction P with
    | nil => exact Reachable.refl _
    | cons e _ ih => exact (step e).trans ih
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨p, hp⟩, ?_⟩
  intro v
  obtain ⟨P⟩ := hB.preconnected ⟨p, hp.1⟩ ⟨v.val, v.2.1⟩
  have hp' : f ⟨p, hp.1⟩ = ⟨p, hp⟩ := dite_eq_right hp.2
  have hv' : f ⟨v.val, v.2.1⟩ = v := dite_eq_right v.2.2
  exact hp' ▸ hv' ▸ route P

private theorem missing_bag_expands_to_component [Finite V] (M : MinorModel (clique 6) G)
    (i : Fin 6) (W : Set V) (hW : (G.induce W).Connected)
    (hF : (G.induce (W ∪ boundary G W)).IsAcyclic) (hP : (boundary G W).ncard ≤ 5)
    (hi : M.bag i ⊆ W) (hout : ∀ j ≠ i, ¬ M.bag j ⊆ W) :
    ∃ N : MinorModel (clique 6) G, N.bag i = W ∧
      (∀ j ≠ i, N.bag j = M.bag j \ W) ∧
      ∀ j ≠ i, (N.bag j ∩ boundary G W).Nonempty := by
  classical
  let O : Set (Fin 6) := {i}ᶜ
  have hO : Nat.card O = 5 := by
    rw [Nat.card_coe_set_eq, show O = {i}ᶜ from rfl, ncard_compl, ncard_singleton]
    simp
  let F := W ∪ boundary G W
  have exits (j : O) : ∃ p ∈ boundary G W, ∃ T ⊆ M.bag j.val ∩ F,
      (G.induce T).Connected ∧ p ∈ T ∧
      ∃ x ∈ M.bag i, ∃ y ∈ T, G.Adj x y := by
    have hji : j.val ≠ i := j.2
    obtain ⟨x, hx, y, hy, e⟩ := M.contact (i := i) (j := j.val) (by simpa using hji.symm)
    have hy' : y ∈ F := (em (y ∈ W)).imp_right fun h => ⟨h, x, hi hx, e.symm⟩
    obtain ⟨p, hp, T, hT, hc, hyT, hpT⟩ :=
      receiver_bag_reaches_port W (M.bag j.val) (M.connected j.val) (hout j.val hji) hy hy'
    exact ⟨p, hp, T, hT, hc, hpT, x, hx, y, hyT, e⟩
  choose port hport T hT hconn hpT hcontact using exits
  let f (j : O) : ↥(boundary G W) := ⟨port j, hport j⟩
  have hfp (j : O) : port j ∈ M.bag j.val := (hT j (hpT j)).1
  have hf : Function.Injective f := by
    intro j k e
    by_contra h
    have hjk : j.val ≠ k.val := fun e' => h (Subtype.ext e')
    have he : port j = port k := congrArg Subtype.val e
    exact disjoint_left.1 (M.disjoint hjk) (hfp j) (he.symm ▸ hfp k)
  have hsurj : Function.Surjective f :=
    (hf.bijective_of_nat_card_le (by rw [hO, Nat.card_coe_set_eq]; exact hP)).2
  have unique (j : O) (z : V) (hz : z ∈ M.bag j.val ∩ boundary G W) : z = port j := by
    obtain ⟨k, hk⟩ := hsurj ⟨z, hz.2⟩
    have hz' : port k = z := congrArg Subtype.val hk
    by_cases hjk : j.val = k.val
    · have h : j = k := Subtype.ext hjk
      exact hz'.symm.trans (congrArg port h.symm)
    · exact (disjoint_left.1 (M.disjoint hjk) hz.1 (hz' ▸ hfp k)).elim
  have reaches (j : O) {v : V} (hv : v ∈ M.bag j.val) (hvF : v ∈ F) :
      ∃ R ⊆ M.bag j.val ∩ F, (G.induce R).Connected ∧ T j ⊆ R ∧ v ∈ R := by
    obtain ⟨p, hp, R, hR, hRc, hvR, hpR⟩ :=
      receiver_bag_reaches_port W (M.bag j.val) (M.connected j.val) (hout j.val j.2) hv hvF
    have he := unique j p ⟨(hR hpR).1, hp⟩
    refine ⟨T j ∪ R, union_subset (hT j) hR, ?_, subset_union_left, Or.inr hvR⟩
    exact induce_union_connected (hconn j).preconnected hRc.preconnected
      ⟨p, he.symm ▸ hpT j, hpR⟩
  have retains {j k : O} (hjk : j.val ≠ k.val) {v w : V} (hv : v ∈ M.bag j.val)
      (hw : w ∈ M.bag k.val) (e : G.Adj v w) : v ∉ W ∧ w ∉ W := by
    by_contra h
    have hcross : v ∈ W ∨ w ∈ W := by
      by_cases hvW : v ∈ W
      · exact Or.inl hvW
      · exact Or.inr (Classical.not_not.1 fun hwW => h ⟨hvW, hwW⟩)
    have hvF : v ∈ F := (em (v ∈ W)).imp_right fun hn =>
      ⟨hn, w, hcross.resolve_left hn, e⟩
    have hwF : w ∈ F := (em (w ∈ W)).imp_right fun hn =>
      ⟨hn, v, hcross.resolve_right hn, e.symm⟩
    obtain ⟨R, hR, hcR, hTR, hvR⟩ := reaches j hv hvF
    obtain ⟨R', hR', hcR', hTR', hwR'⟩ := reaches k hw hwF
    obtain ⟨a, ha, b, hb, e₀⟩ := hcontact j
    obtain ⟨c, hc, d, hd, e₁⟩ := hcontact k
    exact receiver_forest_excludes_three_bags _ _ _ _ hF (hi.trans subset_union_left)
      (hR.trans inter_subset_right) (hR'.trans inter_subset_right) (M.connected i) hcR hcR'
      ((M.disjoint (show i ≠ j.val from (show j.val ≠ i from j.2).symm)).mono_right
        (hR.trans inter_subset_left))
      ((M.disjoint (show i ≠ k.val from (show k.val ≠ i from k.2).symm)).mono_right
        (hR'.trans inter_subset_left))
      ((M.disjoint hjk).mono (hR.trans inter_subset_left) (hR'.trans inter_subset_left))
      ⟨a, ha, b, hTR hb, e₀⟩ ⟨c, hc, d, hTR' hd, e₁⟩ ⟨v, hvR, w, hwR', e⟩
  let B (j : Fin 6) := if j = i then W else M.bag j \ W
  have he : B i = W := ite_eq_left rfl
  have he' {j : Fin 6} (hj : j ≠ i) : B j = M.bag j \ W := ite_eq_right hj
  have hbp (j : O) : port j ∈ B j.val := (he' j.2).symm ▸ ⟨hfp j, (hport j).1⟩
  have contactW (j : Fin 6) (hj : j ≠ i) :
      ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := by
    let k : O := ⟨j, hj⟩
    obtain ⟨x, hx, e⟩ := (hport k).2
    exact ⟨x, he.symm ▸ hx, port k, hbp k, e.symm⟩
  refine ⟨⟨B, ?_, ?_, ?_⟩, he, fun _ hj => he' hj, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      exact he.symm ▸ hW
    · let k : O := ⟨j, hj⟩
      rw [he' hj]
      exact receiver_retract_bag (M.connected j) ⟨hfp k, (hport k).1⟩ (unique k)
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      rw [he, he' hjk.symm]
      exact disjoint_left.2 (fun _ hx hz => hz.2 hx)
    · by_cases hk : k = i
      · subst k
        rw [he, he' hj]
        exact disjoint_left.2 (fun _ hz hx => hz.2 hx)
      · rw [he' hj, he' hk]
        exact (M.disjoint hjk).mono sdiff_subset sdiff_subset
  · intro j k e
    have hjk : j ≠ k := e.ne
    by_cases hj : j = i
    · subst j
      exact contactW k hjk.symm
    · by_cases hk : k = i
      · subst k
        obtain ⟨x, hx, y, hy, ex⟩ := contactW j hj
        exact ⟨y, hy, x, hx, ex.symm⟩
      · obtain ⟨x, hx, y, hy, ex⟩ := M.contact e
        obtain ⟨hxW, hyW⟩ := retains (j := ⟨j, hj⟩) (k := ⟨k, hk⟩) hjk hx hy ex
        exact ⟨x, (he' hj).symm ▸ ⟨hx, hxW⟩, y, (he' hk).symm ▸ ⟨hy, hyW⟩, ex⟩
  · intro j hj
    exact ⟨port ⟨j, hj⟩, hbp ⟨j, hj⟩, hport ⟨j, hj⟩⟩

private theorem pendant_partner_in_bag (M : MinorModel (clique 6) G) {i j : Fin 6}
    (hij : i ≠ j) {p x y : V} (hp : p ∈ M.bag j) (hx : x ∈ M.bag i)
    (port : ∀ w, G.Adj p w → w = x ∨ w = y) : y ∈ M.bag j := by
  classical
  by_contra hy
  have no (v : V) (hv : v ∈ M.bag j) : ¬ G.Adj p v := fun e =>
    (port v e).elim (fun h => disjoint_left.1 (M.disjoint hij) hx (h ▸ hv))
      (fun h => hy (h ▸ hv))
  have only {v : V} (hv : v ∈ M.bag j) : v = p := by
    obtain ⟨P⟩ := (M.connected j).preconnected ⟨p, hp⟩ ⟨v, hv⟩
    cases P with
    | nil => rfl
    | @cons u w v e _ => exact (no w.val w.2 e).elim
  have hcard : 2 < (({i, j} : Set (Fin 6))ᶜ).ncard := by
    rw [ncard_compl, ncard_pair hij]
    simp
  obtain ⟨k, hk, l, hl, _, _, hkl, _, _⟩ := (two_lt_ncard (Set.toFinite _)).1 hcard
  have hits (k : Fin 6) (hk : k ∉ ({i, j} : Set (Fin 6))) : y ∈ M.bag k := by
    have hik : i ≠ k := fun h => hk (Or.inl h.symm)
    have hjk : j ≠ k := fun h => hk (Or.inr h.symm)
    obtain ⟨a, ha, b, hb, e⟩ := M.contact (i := j) (j := k) (by simpa using hjk)
    exact ((port b (only ha ▸ e)).resolve_left
      (fun h => disjoint_left.1 (M.disjoint hik) hx (h ▸ hb))) ▸ hb
  exact disjoint_left.1 (M.disjoint hkl) (hits k hk) (hits l hl)

/-- A clique model in an assembled receiver can be chosen so that every
bag hits a marked vertex. The unmarked components are trees with at
most five ports; each port has a marked successor in the receiver. -/
theorem receiver_hits_every_bag [Finite V] (M : MinorModel (clique 6) G) (S : Set V)
    (forest : ∀ D : (delete G S).ConnectedComponent, let W := componentVertices D
      (G.induce (W ∪ boundary G W)).IsAcyclic ∧ (boundary G W).ncard ≤ 5 ∧
      ∀ p ∈ boundary G W, ∃ x ∈ W, ∃ y ∈ S, G.Adj p x ∧ G.Adj p y ∧
        ∀ w, G.Adj p w → w = x ∨ w = y) :
    ∃ N : MinorModel (clique 6) G, ∀ j, (N.bag j ∩ S).Nonempty := by
  classical
  by_cases missing : ∃ i, M.bag i ⊆ Sᶜ
  · obtain ⟨i, hi⟩ := missing
    have others (j : Fin 6) (hj : j ≠ i) : (M.bag j ∩ S).Nonempty := by
      by_contra h
      have hjS : M.bag j ⊆ Sᶜ := fun w hw hs => h ⟨w, hw, hs⟩
      obtain ⟨x, hx, y, hy, e⟩ := M.contact (i := i) (j := j) (by simpa using hj.symm)
      have hconn : (G.induce (M.bag i ∪ M.bag j)).Connected :=
        G.connected_induce_union (M.connected i).preconnected (M.connected j).preconnected hx hy e
      obtain ⟨D, hD⟩ := connected_bag_in_component hconn (union_subset hi hjS)
      obtain ⟨hF, hP, _⟩ := forest D
      have h₈ := eight_ports_of_two_bags M hF hj.symm
        (subset_union_left.trans hD) (subset_union_right.trans hD)
      omega
    obtain ⟨D, hD⟩ := connected_bag_in_component (M.connected i) hi
    let W := componentVertices D
    have hWS : W ⊆ Sᶜ := by rintro _ ⟨v, _, rfl⟩; exact v.2
    obtain ⟨hF, hP, hport⟩ := forest D
    obtain ⟨N, hNi, hN, hmarks⟩ := missing_bag_expands_to_component M i W
      (componentVertices_connected D) hF hP hD (fun j hj h =>
        (others j hj).elim fun w hw => hWS (h hw.1) hw.2)
    have hex : ∃ j : Fin 6, j ≠ i := by
      by_cases hi0 : (0 : Fin 6) = i
      · exact ⟨1, hi0 ▸ (by decide : (1 : Fin 6) ≠ 0)⟩
      · exact ⟨0, hi0⟩
    obtain ⟨j, hj⟩ := hex
    obtain ⟨p, hp, hpW⟩ := hmarks j hj
    obtain ⟨x, hx, y, hy, ex, ey, hpy⟩ := hport p hpW
    have hx' : x ∈ N.bag i := hNi.symm ▸ hx
    have hy' : y ∈ N.bag j := pendant_partner_in_bag N hj.symm hp hx' hpy
    obtain ⟨L, hLi, hLj, hL⟩ := move_receiver_port N hj.symm hx' hp hy' ex ey hpy
    refine ⟨L, fun k => ?_⟩
    by_cases hk : k = i
    · subst k
      exact ⟨p, hLi.symm ▸ mem_insert _ _, componentVertices_boundary_subset D hpW⟩
    · by_cases hkj : k = j
      · subst k
        exact ⟨y, hLj.symm ▸ ⟨hy', ey.ne.symm⟩, hy⟩
      · obtain ⟨p', hpk, hp'S⟩ := hmarks k hk
        exact ⟨p', (hL k hk hkj).symm ▸ hpk, componentVertices_boundary_subset D hp'S⟩
  · exact ⟨M, fun j => not_disjoint_iff_nonempty_inter.1
      (fun h => missing ⟨j, fun _ hx hy => disjoint_left.1 h hx hy⟩)⟩

/-- Lift the fully marked receiver's clique model through its planted
model into the apex-deleted graph, then add the apex. -/
theorem k7_minor_of_assembled_receiver {U : Type} [Finite U] {K : SimpleGraph U}
    (M : MinorModel (clique 6) K) (a : V) (R : MinorModel K (delete G {a})) (S : Set U)
    (forest : ∀ D : (delete K S).ConnectedComponent, let W := componentVertices D
      (K.induce (W ∪ boundary K W)).IsAcyclic ∧ (boundary K W).ncard ≤ 5 ∧
      ∀ p ∈ boundary K W, ∃ x ∈ W, ∃ y ∈ S, K.Adj p x ∧ K.Adj p y ∧
        ∀ w, K.Adj p w → w = x ∨ w = y)
    (labels : ∀ x ∈ S, ∃ v ∈ R.bag x, G.Adj a v.val) : HasK7Minor G := by
  obtain ⟨N, hN⟩ := receiver_hits_every_bag M S forest
  apply k7_minor_of_labelled_receiver a (N.comp R)
  intro j
  obtain ⟨x, hx, hxS⟩ := hN j
  obtain ⟨v, hv, e⟩ := labels x hxS
  exact ⟨v, ⟨x, hx, hv⟩, e⟩

/-- The nested obstruction supplies the six branch sets in the
reconstructed society. The port count and the two marked vertices
on each port arm allow all six sets to be joined to the apex. -/
theorem k7_minor_of_nested_receiver (kntw : KNTWlarge_11_1_11_2) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {U E : Type} (S : Society U E), IsNestedSociety S L →
      HasSocietyObstruction S → ∀ (a : V) (R : MinorModel S.G.toSimpleGraph (delete G {a}))
        (marks : Set S.G.vertexSet),
        (∀ D : (delete S.G.toSimpleGraph marks).ConnectedComponent, let W := componentVertices D
          (S.G.toSimpleGraph.induce (W ∪ boundary S.G.toSimpleGraph W)).IsAcyclic ∧
          (boundary S.G.toSimpleGraph W).ncard ≤ 5 ∧
          ∀ p ∈ boundary S.G.toSimpleGraph W, ∃ x ∈ W, ∃ y ∈ marks,
            S.G.toSimpleGraph.Adj p x ∧ S.G.toSimpleGraph.Adj p y ∧
            ∀ w, S.G.toSimpleGraph.Adj p w → w = x ∨ w = y) →
        (∀ x ∈ marks, ∃ v ∈ R.bag x, G.Adj a v.val) → HasK7Minor G := by
  obtain ⟨L, hL, model⟩ := kntw
  refine ⟨L, hL, ?_⟩
  intro U E S nested obstruction a R marks forest labels
  let _ : Finite S.G.vertexSet := S.finite_V.to_subtype
  obtain ⟨M⟩ := model S nested obstruction
  exact k7_minor_of_assembled_receiver M a R marks forest labels

end Paper2.HighTangle
