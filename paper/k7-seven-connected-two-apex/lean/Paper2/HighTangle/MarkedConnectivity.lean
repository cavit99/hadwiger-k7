module

public import Paper2.HighTangle.MarkedCycle

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor

variable {V : Type} [Finite V] {G : SimpleGraph V}

private theorem cycle_through_nonadjacent_marks {M : Set V} (hM : ThreeInseparable G M)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    ∃ C : G.Walk x x, C.IsCycle ∧ y ∈ walkVertices C := by
  classical
  let S : Set V := {x, y}ᶜ
  let H := G.induce S
  let A : Set S := {u | G.Adj x u.val}
  let B : Set S := {u | G.Adj u.val y}
  let e : H ↪g G := Embedding.induce S
  have hlink : HasDisjointPaths H A B 2 := by
    apply Menger.exists_disjointPaths H A B inferInstance 2
    intro Z hZ
    by_contra! hsmall
    let Z' := Subtype.val '' Z
    have hZ' : Z'.ncard ≤ 2 := by
      rw [ncard_image_of_injective _ Subtype.val_injective]
      omega
    have hxZ : x ∉ Z' := by rintro ⟨u, _, hu⟩; exact u.2 (Or.inl hu)
    have hyZ : y ∉ Z' := by rintro ⟨u, _, hu⟩; exact u.2 (Or.inr hu)
    obtain ⟨P, hP, havoid⟩ := hM Z' hZ' x ⟨hx, hxZ⟩ y ⟨hy, hyZ⟩
    cases P with
    | nil => exact hne rfl
    | @cons _ u _ hxu p =>
      have hn : ¬p.Nil := fun h => hnadj (h.eq ▸ hxu)
      obtain ⟨hp, hxoff⟩ := (Walk.cons_isPath_iff hxu p).1 hP
      have hqsub : ∀ v ∈ p.dropLast.support, v ∈ p.support := by
        intro v hv
        rw [← Walk.support_dropLast_concat hn]
        exact List.mem_append_left _ hv
      have hyoff : y ∉ p.dropLast.support := by
        have hw := hp.support_nodup
        rw [← Walk.support_dropLast_concat hn, ← List.concat_eq_append, List.nodup_concat] at hw
        exact hw.1
      have inside : ∀ v ∈ p.dropLast.support, v ∈ S := by
        rintro v hv (rfl | rfl)
        · exact hxoff (hqsub _ hv)
        · exact hyoff hv
      let q := p.dropLast.induce S inside
      have hq : q.IsPath := by
        apply Walk.IsPath.of_map (f := e.toHom)
        exact (Walk.map_induce p.dropLast inside).symm ▸ hp.dropLast
      obtain ⟨w, hw, hwZ⟩ := hZ ⟨_, _, q, hq, hxu, p.adj_penultimate hn⟩
      have hw' : w.val ∈ (q.map e.toHom).support := by
        rw [Walk.support_map]
        exact List.mem_map.2 ⟨w, hw, rfl⟩
      rw [show q.map e.toHom = p.dropLast from Walk.map_induce p.dropLast inside] at hw'
      exact Set.disjoint_left.1 havoid (List.mem_cons_of_mem _ (hqsub _ hw')) ⟨w, hwZ, rfl⟩
  obtain ⟨F, hF⟩ := hlink
  let R (i : Fin 2) := (F i).walk.map e.toHom
  have ha (i : Fin 2) : G.Adj x (e.toHom (F i).first) := (F i).first_mem
  have hb (i : Fin 2) : G.Adj (e.toHom (F i).last) y := (F i).last_mem
  let P (i : Fin 2) : G.Walk x y := ((R i).cons (ha i)).concat (hb i)
  have hRs (i : Fin 2) {z : V} (hz : z ∈ (R i).support) : ∃ w ∈ (F i).walk.support, w.val = z := by
    change z ∈ ((F i).walk.map e.toHom).support at hz
    rw [Walk.support_map] at hz
    exact List.mem_map.1 hz
  have xoff (i : Fin 2) : x ∉ (R i).support := by
    intro hxR
    obtain ⟨u, _, hu⟩ := hRs i hxR
    exact u.2 (Or.inl hu)
  have yoff (i : Fin 2) : y ∉ (R i).support := by
    intro hyR
    obtain ⟨u, _, hu⟩ := hRs i hyR
    exact u.2 (Or.inr hu)
  have hp (i : Fin 2) : (P i).IsPath :=
    (((F i).isPath.map e.injective).cons (xoff i)).concat
      (by
        rw [Walk.support_cons, List.mem_cons]
        exact fun h => h.elim hne.symm (yoff i)) _
  have hint (i : Fin 2) : walkInterior (P i) ⊆ walkVertices (R i) := by
    intro z hz
    have hsz := hz.1
    change z ∈ (P i).support at hsz
    dsimp only [P] at hsz
    rw [Walk.support_concat, List.mem_append, Walk.support_cons, List.mem_cons,
      List.mem_singleton] at hsz
    exact (hsz.resolve_right (fun h => hz.2 (Or.inr h))).resolve_left (fun h => hz.2 (Or.inl h))
  have hdis : Disjoint (walkInterior (P 0)) (walkInterior (P 1).reverse) := by
    refine Set.disjoint_left.2 fun z hz₀ hz₁ => ?_
    have hz₁' : z ∈ walkInterior (P 1) := by
      simpa only [walkInterior, walkVertices, mem_sdiff, mem_ofPred_eq, Walk.support_reverse,
        List.mem_reverse, mem_insert_iff, mem_singleton_iff, or_comm] using hz₁
    obtain ⟨u, hu, rfl⟩ := hRs 0 (hint 0 hz₀)
    obtain ⟨w, hw, he⟩ := hRs 1 (hint 1 hz₁')
    exact Set.disjoint_left.1 (hF (show (0 : Fin 2) ≠ 1 by decide)) hu
      (Subtype.ext he ▸ hw)
  have hlen : 1 < (P 0).length := by simp [P, Walk.length_concat, Walk.length_cons]
  exact ⟨_, join_isCycle (hp 0) (hp 1).reverse hdis (Or.inl hlen),
    Walk.mem_support_append_iff _ _ |>.2 (Or.inl (P 0).end_mem_support)⟩

private structure MarkFan (z : V) (T : Set V) (n : ℕ) where
  foot : Fin n → V
  path : (i : Fin n) → G.Walk z (foot i)
  simple : ∀ i, (path i).IsPath
  feet : ∀ i, foot i ∈ T
  contact : ∀ i, walkVertices (path i) ∩ T ⊆ {foot i}
  apart : Pairwise fun i j => Disjoint (walkVertices (path i) \ {z}) (walkVertices (path j) \ {z})

private theorem fan_or_hitting_set (z : V) (T : Set V) (hz : z ∉ T) (n : ℕ) :
    Nonempty (MarkFan (G := G) z T n) ∨
      ∃ Z : Set V, z ∉ Z ∧ Z.ncard < n ∧
        ∀ t ∈ T, ∀ P : G.Walk z t, P.IsPath → ¬ Disjoint (walkVertices P) Z := by
  classical
  let S : Set V := {z}ᶜ
  let H := G.induce S
  let A : Set S := {u | G.Adj z u.val}
  let B : Set S := {u | u.val ∈ T}
  let e : H ↪g G := Embedding.induce S
  by_cases existsFan : HasDisjointPaths H A B n
  · left
    obtain ⟨F, hF⟩ := existsFan
    have ha (i : Fin n) : G.Adj z (e.toHom (F i).first) := (F i).first_mem
    let P (i : Fin n) := ((F i).walk.map e.toHom).cons (ha i)
    let Tf := (Set.toFinite T).toFinset
    have hit (i : Fin n) : (Tf.filter (· ∈ (P i).support)).Nonempty :=
      ⟨(F i).last.val, Finset.mem_filter.2
        ⟨(Set.toFinite T).mem_toFinset.2 (F i).last_mem, (P i).end_mem_support⟩⟩
    choose t ht hs hf using fun i => (P i).exists_mem_support_forall_mem_support_imp_eq Tf (hit i)
    have from_rest (i : Fin n) {w : V} (h : w ∈ (P i).support) (hne : w ≠ z) :
        ∃ u ∈ (F i).walk.support, u.val = w := by
      change w ∈ (((F i).walk.map e.toHom).cons (ha i)).support at h
      rw [Walk.support_cons, List.mem_cons, Walk.support_map] at h
      exact List.mem_map.1 (h.resolve_left hne)
    have hp (i : Fin n) : (P i).IsPath := by
      refine ((F i).isPath.map (f := e.toHom) e.injective).cons ?_
      intro h
      rw [Walk.support_map] at h
      obtain ⟨u, _, hu⟩ := List.mem_map.1 h
      exact u.2 hu
    refine ⟨⟨t, fun i => (P i).takeUntil (t i) (hs i), fun i => (hp i).takeUntil _,
      fun i => (Set.toFinite T).mem_toFinset.1 (ht i), ?_, ?_⟩⟩
    · intro i w hw
      exact hf i w ((Set.toFinite T).mem_toFinset.2 hw.2) hw.1
    · intro i j hij
      refine Set.disjoint_left.2 fun w hi hj => ?_
      obtain ⟨u, hu, rfl⟩ := from_rest i ((P i).support_takeUntil_subset_support (hs i) hi.1) hi.2
      obtain ⟨v, hv, he⟩ := from_rest j ((P j).support_takeUntil_subset_support (hs j) hj.1) hj.2
      exact Set.disjoint_left.1 (hF hij) hu (Subtype.ext he ▸ hv)
  · right
    have hhit : ∃ Z : Set S, Z.ncard < n ∧
        ∀ q : PathFromTo H A B, ∃ u ∈ q.walk.support, u ∈ Z := by
      by_contra! hn
      exact existsFan (Menger.exists_disjointPaths H A B inferInstance n (fun Z h =>
        le_of_not_gt (fun hlt => by
          obtain ⟨q, hq⟩ := hn Z hlt
          obtain ⟨u, hu, huZ⟩ := h q
          exact hq u hu huZ)))
    obtain ⟨Z, hZ, hh⟩ := hhit
    refine ⟨Subtype.val '' Z, ?_, (ncard_image_of_injective _ Subtype.val_injective).symm ▸ hZ, ?_⟩
    · rintro ⟨u, _, hu⟩
      exact u.2 hu
    · intro t ht P hP hnone
      cases P with
      | nil => exact hz ht
      | @cons _ u _ hzu p =>
        obtain ⟨hp, hzp⟩ := (Walk.cons_isPath_iff hzu p).1 hP
        have inside : ∀ v ∈ p.support, v ∈ S := fun v hv h => hzp (h ▸ hv)
        let q := p.induce S inside
        have hq : q.IsPath := Walk.IsPath.of_map (f := e.toHom)
          ((Walk.map_induce p inside).symm ▸ hp)
        obtain ⟨w, hw, hwZ⟩ := hh ⟨_, _, q, hq, hzu, ht⟩
        have hw' : w.val ∈ (q.map e.toHom).support := by
          rw [Walk.support_map]
          exact List.mem_map.2 ⟨w, hw, rfl⟩
        rw [show q.map e.toHom = p from Walk.map_induce p inside] at hw'
        exact Set.disjoint_left.1 hnone (List.mem_cons_of_mem _ hw') ⟨w, hwZ, rfl⟩

omit [Finite V] in
private theorem MarkFan.foot_injective {z : V} {T : Set V} {n : ℕ}
    (F : MarkFan (G := G) z T n) (hz : z ∉ T) : Function.Injective F.foot := by
  intro i j he
  by_contra hne
  have hi : F.foot i ∈ walkVertices (F.path i) \ {z} :=
    ⟨(F.path i).end_mem_support, fun h => hz (h ▸ F.feet i)⟩
  have hj : F.foot j ∈ walkVertices (F.path j) \ {z} :=
    ⟨(F.path j).end_mem_support, fun h => hz (h ▸ F.feet j)⟩
  exact Set.disjoint_left.1 (F.apart hne) hi (show F.foot i ∈ _ by rw [he]; exact hj)

omit [Finite V] in
private theorem MarkFan.detour {z : V} {T : Set V} {n : ℕ}
    (F : MarkFan (G := G) z T n) (hz : z ∉ T) {i j : Fin n} (hne : i ≠ j) :
    ∃ P : G.Walk (F.foot i) (F.foot j), P.IsPath ∧ Disjoint (walkInterior P) T ∧
      z ∈ walkVertices P ∧ 1 < P.length := by
  let P := (F.path i).reverse.append (F.path j)
  have hp : P.IsPath := by
    apply append_isPath (F.simple i).reverse (F.simple j)
    intro x hi hj
    rw [Walk.support_reverse, List.mem_reverse] at hi
    by_contra hn
    exact Set.disjoint_left.1 (F.apart hne) ⟨hi, hn⟩ ⟨hj, hn⟩
  have hsupport (v : V) : v ∈ walkVertices P ↔
      v ∈ walkVertices (F.path i) ∨ v ∈ walkVertices (F.path j) := by
    change v ∈ P.support ↔ _
    simp only [P, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    rfl
  have hmem : z ∈ walkVertices P := (hsupport z).2 (Or.inl (F.path i).start_mem_support)
  refine ⟨P, hp, Set.disjoint_left.2 ?_, hmem,
    proper_length_of_three hmem (fun h => hz (h.symm ▸ F.feet i)) (fun h => hz (h.symm ▸ F.feet j))⟩
  intro v hv ht
  rcases (hsupport v).1 hv.1 with hi | hj
  · exact hv.2 (Or.inl (F.contact i ⟨hi, ht⟩))
  · exact hv.2 (Or.inr (F.contact j ⟨hj, ht⟩))


omit [Finite V] in
private theorem splice_fan_through_two {u z : V} {C : G.Walk u u} (hC : C.IsCycle)
    (hz : z ∉ walkVertices C) {n : ℕ} (F : MarkFan (G := G) z (walkVertices C) n)
    {i j : Fin n} {lo hi a b : ℕ} (hlo : C.getVert lo = F.foot i) (hhi : C.getVert hi = F.foot j)
    (hlt : lo < hi) (hbound : hi < C.length) (ha : a < C.length) (hb : b < C.length)
    (hs : (lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi) ∨
      ((a ≤ lo ∨ hi ≤ a) ∧ (b ≤ lo ∨ hi ≤ b))) :
    ∃ w, ∃ D : G.Walk w w, D.IsCycle ∧
      C.getVert a ∈ walkVertices D ∧ C.getVert b ∈ walkVertices D ∧ z ∈ walkVertices D := by
  have hij : i ≠ j := by
    intro h
    apply hlt.ne
    exact cycle_vertex_inj hC (hlt.trans hbound) hbound (hlo.trans (h ▸ hhi.symm))
  obtain ⟨R, hR, hint, hzR, hlen⟩ := F.detour hz hij
  let P := R.copy hlo.symm hhi.symm
  have hp : P.IsPath := by simpa [P] using hR
  have hpz : z ∈ walkVertices P := by simpa [P, walkVertices] using hzR
  have hpl : 1 < P.length := by simpa [P] using hlen
  have hpi : Disjoint (walkInterior P) (walkVertices C) := by
    simpa only [P, walkInterior, walkVertices, Walk.support_copy, ← hlo, ← hhi] using hint
  obtain ⟨hinside, houtside⟩ := cycles_from_detour C hC hlt hbound P hp hpi
    (Or.inr hpl) (Or.inr hpl)
  rcases hs with ⟨ha₁, ha₂, hb₁, hb₂⟩ | ⟨ha', hb'⟩
  · obtain ⟨D, hD, he⟩ := hinside
    exact ⟨_, D, hD, he.symm ▸ Or.inl ⟨a, ⟨ha₁, ha₂⟩, rfl⟩,
      he.symm ▸ Or.inl ⟨b, ⟨hb₁, hb₂⟩, rfl⟩, he.symm ▸ Or.inr hpz⟩
  · obtain ⟨D, hD, he⟩ := houtside
    exact ⟨_, D, hD, he.symm ▸ Or.inr ⟨a, ⟨ha, ha'⟩, rfl⟩,
      he.symm ▸ Or.inr ⟨b, ⟨hb, hb'⟩, rfl⟩, he.symm ▸ Or.inl hpz⟩

private theorem cycle_add_mark {M : Set V} (hM : ThreeInseparable G M)
    {u z : V} {C : G.Walk u u} (hC : C.IsCycle) (hz : z ∈ M) (hzout : z ∉ walkVertices C)
    {a b : ℕ} (ha : a < C.length) (hb : b < C.length) (hab : a < b)
    (haM : C.getVert a ∈ M) (hbM : C.getVert b ∈ M) :
    ∃ w, ∃ D : G.Walk w w, D.IsCycle ∧
      C.getVert a ∈ walkVertices D ∧ C.getVert b ∈ walkVertices D ∧ z ∈ walkVertices D := by
  classical
  have force_hits {n : ℕ} {Z : Set V} (hn : n ≤ 3) (hzZ : z ∉ Z) (hcard : Z.ncard < n)
      (hZ : ∀ t ∈ walkVertices C, ∀ P : G.Walk z t, P.IsPath → ¬ Disjoint (walkVertices P) Z)
      {x : V} (hxM : x ∈ M) (hxC : x ∈ walkVertices C) : x ∈ Z := by
    by_contra hxZ
    obtain ⟨P, hP, havoid⟩ := hM Z (by omega) z ⟨hz, hzZ⟩ x ⟨hxM, hxZ⟩
    exact hZ x hxC P hP havoid
  have hne : C.getVert a ≠ C.getVert b := fun h => hab.ne (cycle_vertex_inj hC ha hb h)
  have haC : C.getVert a ∈ walkVertices C := C.getVert_mem_support _
  have hbC : C.getVert b ∈ walkVertices C := C.getVert_mem_support _
  rcases fan_or_hitting_set (G := G) z (walkVertices C) hzout 3 with ⟨⟨F⟩⟩ | ⟨Z, hzZ, hcard, hZ⟩
  · have pos_exists (i : Fin 3) : ∃ k, k < C.length ∧ C.getVert k = F.foot i := by
      have hf := (Set.ext_iff.1 (cycle_support C hC) (F.foot i)).1 (F.feet i)
      obtain ⟨k, hk, he⟩ := hf
      exact ⟨k, hk, he⟩
    choose pos hp he using pos_exists
    let colour (i : Fin 3) : Bool := decide (a ≤ pos i ∧ pos i ≤ b)
    have hn : ¬ Function.Injective colour := by
      intro hi
      have h := Nat.card_le_card_of_injective colour hi
      simp at h
    have hpair : ∃ i j, pos i < pos j ∧ colour i = colour j := by
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hn
      have hpne : pos i ≠ pos j := fun h => hne
        (F.foot_injective hzout ((he i).symm.trans (h ▸ he j)))
      exact hpne.lt_or_gt.elim (fun h => ⟨i, j, h, hij⟩) (fun h => ⟨j, i, h, hij.symm⟩)
    obtain ⟨i, j, hij, hc⟩ := hpair
    apply splice_fan_through_two hC hzout F (he i) (he j) hij (hp j) ha hb
    change decide (a ≤ pos i ∧ pos i ≤ b) = decide (a ≤ pos j ∧ pos j ≤ b) at hc
    have hc' := decide_eq_decide.mp hc
    by_cases hin : a ≤ pos i ∧ pos i ≤ b
    · have hj := hc'.1 hin
      exact Or.inr ⟨Or.inl hin.1, Or.inr hj.2⟩
    · have hj := mt hc'.2 hin
      by_cases hleft : pos j < a
      · exact Or.inr ⟨Or.inr hleft.le, Or.inr (hleft.trans hab).le⟩
      by_cases hright : b < pos i
      · exact Or.inr ⟨Or.inl (hab.trans hright).le, Or.inl hright.le⟩
      exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · have haZ := force_hits (by omega) hzZ hcard hZ haM haC
    have hbZ := force_hits (by omega) hzZ hcard hZ hbM hbC
    have hsub : ({C.getVert a, C.getVert b} : Set V) ⊆ Z := by
      rintro _ (rfl | rfl) <;> assumption
    have hncard : ({C.getVert a, C.getVert b} : Set V).ncard = 2 := ncard_pair hne
    have hZeq : Z = {C.getVert a, C.getVert b} :=
      (eq_of_subset_of_ncard_le hsub (by omega)).symm
    rcases fan_or_hitting_set (G := G) z (walkVertices C) hzout 2 with ⟨⟨F⟩⟩ | ⟨Z', hzZ', hc', hZ'⟩
    · have hit (i : Fin 2) : F.foot i = C.getVert a ∨ F.foot i = C.getVert b := by
        have h := hZ _ (F.feet i) (F.path i) (F.simple i)
        rw [Set.disjoint_left] at h
        push Not at h
        obtain ⟨v, hv, hvZ⟩ := h
        have hvC : v ∈ walkVertices C := by
          rw [hZeq] at hvZ
          exact hvZ.elim (fun he => he.symm ▸ haC) (fun he => he.symm ▸ hbC)
        have he : v = F.foot i := F.contact i ⟨hv, hvC⟩
        rwa [he, hZeq] at hvZ
      have pick : ∃ i j : Fin 2, C.getVert a = F.foot i ∧ C.getVert b = F.foot j := by
        have hu : F.foot 0 ≠ F.foot 1 := fun h => (show (0 : Fin 2) ≠ 1 by decide) (F.foot_injective hzout h)
        rcases hit 0 with h | h
        · exact ⟨0, 1, h.symm, ((hit 1).resolve_left (fun he => hu (h.trans he.symm))).symm⟩
        · exact ⟨1, 0, ((hit 1).resolve_right (fun he => hu (h.trans he.symm))).symm, h.symm⟩
      obtain ⟨i, j, hi, hj⟩ := pick
      exact splice_fan_through_two hC hzout F hi hj hab hb ha hb
        (Or.inl ⟨le_rfl, hab.le, hab.le, le_rfl⟩)
    · have haZ' := force_hits (by omega) hzZ' hc' hZ' haM haC
      have hbZ' := force_hits (by omega) hzZ' hc' hZ' hbM hbC
      have hsub' : ({C.getVert a, C.getVert b} : Set V) ⊆ Z' := by
        rintro _ (rfl | rfl) <;> assumption
      have hn := ncard_le_ncard hsub'
      omega

/-- At least three relatively three-inseparable marks lie on one cycle. -/
theorem exists_cycle_of_three_inseparable {M : Set V} (hM : ThreeInseparable G M)
    (hcard : 3 ≤ M.ncard) : ∃ u, ∃ C : G.Walk u u, C.IsCycle ∧ 3 ≤ (M ∩ walkVertices C).ncard := by
  classical
  by_cases hclique : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj x y
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (two_lt_ncard (Set.toFinite _)).1 (by omega : 2 < M.ncard)
    let D : G.Walk a a := .cons (hclique a ha b hb hab)
      (.cons (hclique b hb c hc hbc) (hclique c hc a ha hac.symm).toWalk)
    have hD : D.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      simp [D, Adj.toWalk, hab.symm, hac.symm, hbc]
    exact ⟨a, D, hD, (two_lt_ncard (Set.toFinite _)).2 ⟨a, ⟨ha, D.start_mem_support⟩,
      b, ⟨hb, by simp [D, walkVertices]⟩, c, ⟨hc, by simp [D, walkVertices]⟩, hab, hac, hbc⟩⟩
  · push Not at hclique
    obtain ⟨x, hx, y, hy, hxy, hno⟩ := hclique
    obtain ⟨C, hC, hyC⟩ := cycle_through_nonadjacent_marks hM hx hy hxy hno
    by_cases hc : 3 ≤ (M ∩ walkVertices C).ncard
    · exact ⟨x, C, hC, hc⟩
    have hg : (M \ {x, y}).Nonempty := by
      by_contra hn
      have hs : M ⊆ {x, y} := fun a ha => of_not_not (fun hc => hn ⟨a, ha, hc⟩)
      have hh := ncard_le_ncard hs
      rw [ncard_pair hxy] at hh
      omega
    obtain ⟨z, hz, hzxy⟩ := hg
    have hxC : x ∈ walkVertices C := C.start_mem_support
    have hd (hzC : z ∈ walkVertices C) : 3 ≤ (M ∩ walkVertices C).ncard :=
      (two_lt_ncard (Set.toFinite _)).2 ⟨x, ⟨hx, hxC⟩, y, ⟨hy, hyC⟩, z, ⟨hz, hzC⟩, hxy,
        fun h => hzxy (Or.inl h.symm), fun h => hzxy (Or.inr h.symm)⟩
    rw [cycle_support C hC] at hyC
    obtain ⟨b, hb, rfl⟩ := hyC
    have hb' : 0 < b := Nat.pos_of_ne_zero (fun he => hxy (by simp [he]))
    obtain ⟨w, D, hD, hxD, hyD, hzD⟩ := cycle_add_mark hM hC hz (fun h => hc (hd h))
      (hb'.trans hb) hb hb' (by simpa using hx) hy
    exact ⟨w, D, hD, (two_lt_ncard (Set.toFinite _)).2 ⟨x, ⟨hx, by simpa using hxD⟩, _, ⟨hy, hyD⟩, z, ⟨hz, hzD⟩,
      hxy, fun h => hzxy (Or.inl h.symm), fun h => hzxy (Or.inr h.symm)⟩⟩


end Paper2.HighTangle
