module

public import Paper2.HighTangle.AnnulusExcursion

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V W : Type} {G : SimpleGraph V}

/-- The simple graph obtained by identifying the fibres of a map and
suppressing loops and parallel edges. -/
def quotientGraph (G : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj i j := i ≠ j ∧ ∃ u v, f u = i ∧ f v = j ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, huv⟩ => ⟨hne.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem lift_quotient_walk (f : V → W)
    (hconn : ∀ w, (G.induce (f ⁻¹' {w})).Connected)
    {i j : W} (p : (quotientGraph G f).Walk i j) {a b : V} (ha : f a = i) (hb : f b = j) :
    ∃ q : G.Walk a b, ∀ v ∈ q.support, f v ∈ p.support := by
  have within (x y : V) (hxy : f x = f y) :
      ∃ q : G.Walk x y, ∀ v ∈ q.support, f v = f x := by
    obtain ⟨q⟩ := (hconn (f x)).preconnected ⟨x, rfl⟩ ⟨y, hxy.symm⟩
    let inc : G.induce (f ⁻¹' {f x}) →g G := ⟨Subtype.val, fun h => h⟩
    refine ⟨q.map inc, ?_⟩
    intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hv
    exact w.property
  induction p generalizing a with
  | nil =>
    obtain ⟨q, hq⟩ := within a b (ha.trans hb.symm)
    exact ⟨q, fun v hv => by simpa using (hq v hv).trans ha⟩
  | @cons i k j' e t ih =>
    obtain ⟨_, x, y, hx, hy, hxy⟩ := e
    obtain ⟨q₁, hq₁⟩ := within a x (ha.trans hx.symm)
    obtain ⟨q₂, hq₂⟩ := ih hy hb
    refine ⟨q₁.append (.cons hxy q₂), ?_⟩
    intro v hv
    rw [Walk.support_append, List.mem_append] at hv
    rcases hv with hv | hv
    · exact List.mem_cons.2 (Or.inl ((hq₁ v hv).trans ha))
    · exact List.mem_cons.2 (Or.inr (hq₂ v hv))

/-- A linkage in a quotient by connected vertex sets lifts to a linkage
with the original terminal sets and the same terminal matching. -/
theorem lift_quotient_linkage (f : V → W)
    (hconn : ∀ w, (G.induce (f ⁻¹' {w})).Connected)
    {X Y : Set V} {X' Y' : Set W} (ex : X ≃ X') (ey : Y ≃ Y')
    (hx : ∀ x, f x.val = (ex x).val) (hy : ∀ y, f y.val = (ey y).val)
    (Q : SourceLinkage (quotientGraph G f) X' Y') :
    ∃ P : SourceLinkage G X Y, ∀ x,
      ey ⟨P.finish x, P.finish_mem x⟩ = ⟨Q.finish (ex x), Q.finish_mem (ex x)⟩ := by
  classical
  let end' (x : X) : Y' := ⟨Q.finish (ex x), Q.finish_mem (ex x)⟩
  let endV (x : X) : Y := ey.symm (end' x)
  have hEnd (x : X) : f (endV x).val = (end' x).val := by
    rw [hy]
    exact congrArg Subtype.val (ey.apply_symm_apply (end' x))
  choose p hp using fun x => lift_quotient_walk f hconn (Q.walk (ex x)) (hx x) (hEnd x)
  exact ⟨{
    finish := fun x => (endV x).val
    finish_mem := fun x => (endV x).property
    walk := fun x => (p x).toPath.val
    isPath := fun x => (p x).toPath.property
    disjoint := fun x y hne => Set.disjoint_left.2 fun v hv hw =>
      Set.disjoint_left.1 (Q.disjoint (ex.injective.ne hne))
        (hp x v ((p x).support_toPath_subset_support hv))
        (hp y v ((p y).support_toPath_subset_support hw))
  }, fun x => ey.apply_symm_apply (end' x)⟩

/-- The quotient of an edge-minimal linkage is singular when it spans
and each quotient linkage edge comes from an original non-ring edge.
The lift uses connected fibres and avoids a deleted non-ring edge whose
ends lie in different fibres. -/
theorem singular_of_minimum_quotient_linkage [Finite V] [Finite W]
    (f : V → W) (hconn : ∀ w, (G.induce (f ⁻¹' {w})).Connected)
    {X Y : Set V} {X' Y' : Set W} (ex : X ≃ X') (ey : Y ≃ Y')
    (hx : ∀ x, f x.val = (ex x).val) (hy : ∀ y, f y.val = (ey y).val)
    (P : SourceLinkage G X Y) (P' : SourceLinkage (quotientGraph G f) X' Y')
    (E : Set (Sym2 V))
    (hhost : ∀ e ∈ G.edgeSet, e ∈ P.edges ∨ e ∈ E)
    (hmin : ∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) →
      (P.edges ∪ E).ncard ≤ (Q.edges ∪ E).ncard)
    (hspan : (⋃ x : X', {v | v ∈ (P'.walk x).support}) = univ)
    (hwitness : ∀ e ∈ P'.edges, ∃ u v, f u ≠ f v ∧ e = s(f u, f v) ∧ s(u, v) ∈ P.edges \ E) :
    ∀ Q : SourceLinkage (quotientGraph G f) X' Y',
      Function.Bijective (fun x : X' => (⟨Q.finish x, Q.finish_mem x⟩ : Y')) → Q.edges = P'.edges := by
  classical
  intro Q hQ
  have hsub : P'.edges ⊆ Q.edges := by
    intro e he
    by_contra hne
    obtain ⟨u, v, hdiff, rfl, hEdge, hE⟩ := hwitness e he
    let J := G.deleteEdges {s(u, v)}
    have hJG : J ≤ G := G.deleteEdges_le _
    have hconnJ (w : W) : (J.induce (f ⁻¹' {w})).Connected := by
      apply (hconn w).mono
      intro a b hab
      refine deleteEdges_adj.2 ⟨hab, ?_⟩
      intro hab'
      have h : s(f a.val, f b.val) = s(f u, f v) := congrArg (Sym2.map f) hab'
      have hfibre : f a.val = f b.val := (show f a.val = w from a.property).trans
        (show f b.val = w from b.property).symm
      have hd := Sym2.eq_iff.1 h
      rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hdiff (h₁.symm.trans (hfibre.trans h₂))
      · exact hdiff (h₂.symm.trans (hfibre.symm.trans h₁))
    have keep : ∀ x : X', ∀ g ∈ (Q.walk x).edges, g ∈ (quotientGraph J f).edgeSet := by
      intro x g hg
      induction g using Sym2.inductionOn with
      | hf a b =>
        obtain ⟨hab, a', b', ha', hb', hEdge'⟩ := (Q.walk x).edges_subset_edgeSet hg
        refine ⟨hab, a', b', ha', hb', deleteEdges_adj.2 ⟨hEdge', ?_⟩⟩
        intro hab'
        have hm : s(f a', f b') = s(f u, f v) := congrArg (Sym2.map f) hab'
        exact hne (hm ▸ ha'.symm ▸ hb'.symm ▸ mem_iUnion.2 ⟨x, hg⟩)
    let R : SourceLinkage (quotientGraph J f) X' Y' := {
      finish := Q.finish
      finish_mem := Q.finish_mem
      walk := fun x => (Q.walk x).transfer _ (keep x)
      isPath := fun x => by simpa [Walk.isPath_def] using Q.isPath x
      disjoint := fun x y hxy => by simpa using Q.disjoint hxy }
    obtain ⟨L, hL⟩ := lift_quotient_linkage f hconnJ ex ey hx hy R
    let L' : SourceLinkage G X Y := {
      finish := L.finish
      finish_mem := L.finish_mem
      walk := fun x => (L.walk x).mapLe hJG
      isPath := fun x => by simpa [Walk.isPath_def] using L.isPath x
      disjoint := fun x y hxy => by simpa using L.disjoint hxy }
    have hbij : Function.Bijective (fun x : X => (⟨L'.finish x, L'.finish_mem x⟩ : Y)) := by
      have heq (x : X) : (⟨L'.finish x, L'.finish_mem x⟩ : Y) =
          ey.symm ⟨Q.finish (ex x), Q.finish_mem (ex x)⟩ :=
        ey.injective ((hL x).trans (ey.apply_symm_apply _).symm)
      rw [show (fun x : X => (⟨L'.finish x, L'.finish_mem x⟩ : Y)) =
        ey.symm ∘ (fun x : X' => (⟨Q.finish x, Q.finish_mem x⟩ : Y')) ∘ ex from funext heq]
      exact ey.symm.bijective.comp (hQ.comp ex.bijective)
    have hLsub : L'.edges ∪ E ⊆ P.edges ∪ E := by
      intro g hg
      rcases hg with hg | hg
      · obtain ⟨x, hxg⟩ := mem_iUnion.1 hg
        exact hhost g ((L'.walk x).edges_subset_edgeSet hxg)
      · exact Or.inr hg
    have heq := eq_of_subset_of_ncard_le hLsub (hmin L' hbij)
    have he' : s(u, v) ∈ L'.edges := (show s(u, v) ∈ L'.edges ∪ E from heq ▸ Or.inl hEdge).resolve_right hE
    obtain ⟨x, hx'⟩ := mem_iUnion.1 he'
    have hx'' : s(u, v) ∈ (L.walk x).edges := by
      simpa [L'] using hx'
    exact (deleteEdges_adj.1 ((L.walk x).edges_subset_edgeSet hx'')).2 (mem_singleton _)
  have hp := P'.ncard_edges_add
  have hq := Q.ncard_edges_add
  have hvs := ncard_le_ncard (subset_univ (⋃ x : X', {v | v ∈ (Q.walk x).support}))
  rw [hspan] at hp
  exact (eq_of_subset_of_ncard_le hsub (by omega)).symm


/-- Project a walk by dropping each step contained in a fibre. The
projection preserves the order of any two positions in distinct fibres.
It is simple if each fibre occurs in a single interval. -/
theorem project_quotient_walk (f : V → W) {a b : V} (p : G.Walk a b) :
    ∃ q : (quotientGraph G f).Walk (f a) (f b),
      {w | w ∈ q.support} = f '' {v | v ∈ p.support} ∧
      (∀ e ∈ q.edges, ∃ e' ∈ p.edges, Sym2.map f e' = e) ∧
      ((∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ p.length →
        f (p.getVert i) = f (p.getVert k) → f (p.getVert j) = f (p.getVert i)) → q.IsPath) ∧
      ∀ i j : ℕ, i < j → j ≤ p.length → f (p.getVert i) ≠ f (p.getVert j) →
        ∃ k l : ℕ, k < l ∧ l ≤ q.length ∧
          q.getVert k = f (p.getVert i) ∧ q.getVert l = f (p.getVert j) := by
  induction p with
  | nil =>
    refine ⟨.nil, ?_, ?_, fun _ => Walk.IsPath.nil, ?_⟩
    · ext w
      simp
    · simp
    · intro i j hij hj
      simp at hj
      omega
  | @cons a x b h p ih =>
    obtain ⟨q, hq, hqE, hqPath, hqOrder⟩ := ih
    have hlt (h : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ (Walk.cons h p).length →
        f ((Walk.cons h p).getVert i) = f ((Walk.cons h p).getVert k) →
        f ((Walk.cons h p).getVert j) = f ((Walk.cons h p).getVert i)) : q.IsPath := by
      apply hqPath
      intro i j k hij hjk hk he
      simpa only [Walk.getVert_cons_succ] using h (i + 1) (j + 1) (k + 1)
        (by omega) (by omega) (by simpa using Nat.add_le_add_right hk 1) (by simpa only [Walk.getVert_cons_succ])
    by_cases he : f a = f x
    · refine ⟨q.copy he.symm rfl, ?_, ?_, fun h => (q.isPath_copy _ _).2 (hlt h), ?_⟩
      · rw [show (q.copy he.symm rfl).support = q.support by simp, hq]
        ext t
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v, List.mem_cons_of_mem _ hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact ⟨x, p.start_mem_support, he.symm⟩
          · exact ⟨v, hv, rfl⟩
      · intro e hE
        obtain ⟨e', hE', hmap⟩ := hqE e (by simpa using hE)
        exact ⟨e', List.mem_cons_of_mem _ hE', hmap⟩
      · intro i j hij hj hd
        have hj' : j - 1 ≤ p.length := by simp only [Walk.length_cons] at hj; omega
        have hg (n : ℕ) : f ((Walk.cons h p).getVert n) = f (p.getVert (n - 1)) := by
          cases n with
          | zero => simpa using he
          | succ n => simp
        have hd' := hd
        rw [hg i, hg j] at hd'
        have hij' : i - 1 < j - 1 := by
          by_contra hne
          exact hd' (congrArg (fun n => f (p.getVert n)) (by omega))
        obtain ⟨k, l, hkl, hl, hk, hl'⟩ := hqOrder _ _ hij' hj' hd'
        exact ⟨k, l, hkl, by simpa using hl, by simpa [hg i] using hk, by simpa [hg j] using hl'⟩
    · have hAdj : (quotientGraph G f).Adj (f a) (f x) := ⟨he, a, x, rfl, rfl, h⟩
      refine ⟨.cons hAdj q, ?_, ?_, ?_, ?_⟩
      · ext t
        change t ∈ f a :: q.support ↔ t ∈ f '' {v | v ∈ a :: p.support}
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | ht)
          · exact ⟨a, by simp, rfl⟩
          · obtain ⟨v, hv, rfl⟩ : t ∈ f '' {v | v ∈ p.support} := hq ▸ (show t ∈ {w | w ∈ q.support} from ht)
            exact ⟨v, Or.inr hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          change v = a ∨ v ∈ p.support at hv
          rcases hv with rfl | hv
          · exact Or.inl rfl
          · exact Or.inr (show f v ∈ {w | w ∈ q.support} from hq.symm ▸ ⟨v, hv, rfl⟩)
      · intro e hE
        rcases List.mem_cons.1 hE with rfl | hE
        · exact ⟨s(a, x), by simp, rfl⟩
        · obtain ⟨e', he', hmap⟩ := hqE e hE
          exact ⟨e', List.mem_cons_of_mem _ he', hmap⟩
      · intro hf
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨fun ha => he ?_, (hlt hf).support_nodup⟩
        obtain ⟨v, hv, hv'⟩ : f a ∈ f '' {v | v ∈ p.support} := hq ▸ ha
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 hv
        simpa only [Walk.getVert_cons_succ, Walk.getVert_zero] using
          (hf 0 1 (j + 1) (by omega) (by omega) (by simpa using Nat.add_le_add_right hj 1)
            (by simpa only [Walk.getVert_cons_succ, Walk.getVert_zero] using hv'.symm)).symm
      · intro i j hij hj hd
        have hjpos : 0 < j := by omega
        have hj' : j - 1 ≤ p.length := by simp only [Walk.length_cons] at hj; omega
        have hgj : (Walk.cons h p).getVert j = p.getVert (j - 1) := p.getVert_cons h hjpos.ne'
        by_cases hi : i = 0
        · subst i
          have hm : f (p.getVert (j - 1)) ∈ f '' {v | v ∈ p.support} :=
            ⟨_, p.getVert_mem_support _, rfl⟩
          have hm' : f (p.getVert (j - 1)) ∈ {w | w ∈ q.support} := hq.symm ▸ hm
          obtain ⟨l, he, hl⟩ := Walk.mem_support_iff_exists_getVert.1 hm'
          exact ⟨0, l + 1, by omega, by simpa using Nat.add_le_add_right hl 1,
            rfl, by simpa only [Walk.getVert_cons_succ, hgj] using he⟩
        · have hgi : (Walk.cons h p).getVert i = p.getVert (i - 1) := p.getVert_cons h hi
          rw [hgi, hgj] at hd
          obtain ⟨k, l, hkl, hl, hk, hl'⟩ := hqOrder _ _ (by omega) hj' hd
          exact ⟨k + 1, l + 1, by omega, by simpa using Nat.add_le_add_right hl 1,
            by simpa only [Walk.getVert_cons_succ, hgi] using hk,
            by simpa only [Walk.getVert_cons_succ, hgj] using hl'⟩

/-- A connected vertex set stays connected after identifying fibres. -/
theorem quotient_image_connected (f : V → W) {U : Set V} (hU : (G.induce U).Connected) :
    ((quotientGraph G f).induce (f '' U)).Connected := by
  let _ : Nonempty ↥(f '' U) := by
    let ⟨u⟩ := hU.nonempty
    exact ⟨⟨f u.val, ⟨u.val, u.property, rfl⟩⟩⟩
  constructor
  intro a b
  obtain ⟨x, hx, hx'⟩ := a.property
  obtain ⟨y, hy, hy'⟩ := b.property
  obtain ⟨p⟩ := hU.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let inc : G.induce U →g G := ⟨Subtype.val, fun h => h⟩
  obtain ⟨q, hq, _, _⟩ := project_quotient_walk f (p.map inc)
  have hqU : ∀ w ∈ q.support, w ∈ f '' U := by
    intro w hw
    have hw' : w ∈ f '' {v | v ∈ (p.map inc).support} := hq ▸ hw
    obtain ⟨v, hv, rfl⟩ := hw'
    rw [Walk.support_map] at hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hv
    exact ⟨z.val, z.property, rfl⟩
  exact ⟨(q.induce _ hqU).copy (Subtype.ext hx') (Subtype.ext hy')⟩


private theorem disjoint_image_of_fibre {f : V → W} {A B : Set V} (h : Disjoint A B)
    (hA : ∀ u v, f u = f v → u ∈ A → v ∈ A) :
    Disjoint (f '' A) (f '' B) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  exact Set.disjoint_left.1 h (hA u v he.symm hu) hv

/-- Apply the singular-linkage obstruction before changing the drawing.
The fibres absorb the ring edges used by a minimum linkage, preserve its
path order, and stay within each ring or one of its two shores. -/
theorem quotient_linkage_no_return [Finite V] [Finite W] (dkw : DKW2012_5_1)
    {X Y : Set V} (P : SourceLinkage G X Y)
    (hbij : Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)))
    (E : Set (Sym2 V)) (hhost : ∀ e ∈ G.edgeSet, e ∈ P.edges ∨ e ∈ E)
    (hmin : ∀ Q : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y)) →
      (P.edges ∪ E).ncard ≤ (Q.edges ∪ E).ncard)
    (f : V → W) (hf : ∀ w, (G.induce (f ⁻¹' {w})).Connected)
    (hx : Set.InjOn f X) (hy : Set.InjOn f Y)
    (hspan : (⋃ x : X, f '' walkVertices (P.walk x)) = univ)
    (hdis : Pairwise fun x y : X => Disjoint (f '' walkVertices (P.walk x)) (f '' walkVertices (P.walk y)))
    (hInt : ∀ (x : X) (i j k : ℕ), i ≤ j → j ≤ k → k ≤ (P.walk x).length →
      f ((P.walk x).getVert i) = f ((P.walk x).getVert k) →
      f ((P.walk x).getVert j) = f ((P.walk x).getVert i))
    (hEdge : ∀ u v, s(u, v) ∈ P.edges → s(u, v) ∈ E → f u = f v)
    (C I : Fin (X.ncard + 2) → Set V)
    (hC : ∀ i, (G.induce (C i)).Connected) (hCC : Pairwise fun i j => Disjoint (C i) (C j))
    (hIC : ∀ i, Disjoint (I i) (C i)) (hsep : ∀ i, boundary G (I i) ⊆ C i)
    (hX : ∀ i, X ⊆ I i) (hY : ∀ i, Disjoint Y (I i ∪ C i))
    (hFibre : ∀ i u v, f u = f v → (u ∈ C i ↔ v ∈ C i) ∧ (u ∈ I i ↔ v ∈ I i))
    (x : X) {k l : ℕ} (hkl : k < l) (hl : l ≤ (P.walk x).length)
    (hout : ∀ i, (P.walk x).getVert k ∉ I i ∪ C i) (hin : ∀ i, (P.walk x).getVert l ∈ I i) :
    False := by
  classical
  let ex : X ≃ f '' X := Equiv.Set.imageOfInjOn f X hx
  let ey : Y ≃ f '' Y := Equiv.Set.imageOfInjOn f Y hy
  let pairing (x : X) : Y := ⟨P.finish x, P.finish_mem x⟩
  let finish' : (f '' X) → (f '' Y) := ey ∘ pairing ∘ ex.symm
  choose p hV hE hPath hOrder using fun x => project_quotient_walk f (P.walk x)
  have hstart (x' : f '' X) : f (ex.symm x').val = x'.val :=
    congrArg Subtype.val (ex.apply_symm_apply x')
  let Q : SourceLinkage (quotientGraph G f) (f '' X) (f '' Y) := {
    finish := fun x' => (finish' x').val
    finish_mem := fun x' => (finish' x').property
    walk := fun x' => (p (ex.symm x')).copy (hstart x') rfl
    isPath := fun x' => ((p (ex.symm x')).isPath_copy (hstart x') rfl).2
      (hPath (ex.symm x') (hInt (ex.symm x')))
    disjoint := fun u v huv => by
      change Disjoint {w | w ∈ ((p (ex.symm u)).copy (hstart u) rfl).support}
        {w | w ∈ ((p (ex.symm v)).copy (hstart v) rfl).support}
      rw [Walk.support_copy, Walk.support_copy, hV, hV]
      exact hdis (ex.symm.injective.ne huv) }
  have hQspan : (⋃ x' : (f '' X), walkVertices (Q.walk x')) = univ := by
    rw [← hspan, ← ex.symm.surjective.iUnion_comp (fun x => f '' walkVertices (P.walk x))]
    exact iUnion_congr fun x' => by
      change {v | v ∈ ((p (ex.symm x')).copy (hstart x') rfl).support} = _
      rw [Walk.support_copy, hV]
      rfl
  have hQessential : ∀ e ∈ Q.edges, ∃ u v, f u ≠ f v ∧ e = s(f u, f v) ∧ s(u, v) ∈ P.edges \ E := by
    intro e he
    obtain ⟨x', hx'⟩ := mem_iUnion.1 he
    have hense : e ∈ (p (ex.symm x')).edges := by
      change e ∈ ((p (ex.symm x')).copy (hstart x') rfl).edges at hx'
      rw [Walk.edges_copy] at hx'
      exact hx'
    obtain ⟨g, hg, rfl⟩ := hE (ex.symm x') e hense
    induction g using Sym2.inductionOn with
    | hf u v =>
      have heP : s(u, v) ∈ P.edges := mem_iUnion.2 ⟨ex.symm x', hg⟩
      have hd : f u ≠ f v := (p (ex.symm x')).edges_subset_edgeSet hense |>.1
      exact ⟨u, v, hd, rfl, heP, fun h => hd (hEdge u v heP h)⟩
  have hQbij : Function.Bijective (fun x' : (f '' X) => (⟨Q.finish x', Q.finish_mem x'⟩ : f '' Y)) :=
    ey.bijective.comp (hbij.comp ex.symm.bijective)
  have hQsing := singular_of_minimum_quotient_linkage f hf ex ey (fun _ => rfl) (fun _ => rfl)
    P Q E hhost hmin hQspan hQessential
  have hncard : (f '' X).ncard = X.ncard := by
    simp only [← Nat.card_coe_set_eq]
    exact Nat.card_congr ex.symm
  let index (i : Fin ((f '' X).ncard + 2)) : Fin (X.ncard + 2) := i.cast (by rw [hncard])
  have hInject : Function.Injective index := Fin.cast_injective _
  let C' := fun i => f '' C (index i)
  let I' := fun i => f '' I (index i)
  have hCdis : Pairwise fun i j => Disjoint (C' i) (C' j) :=
    fun i j hne => disjoint_image_of_fibre (hCC (hInject.ne hne))
      (fun u v h huv => (hFibre (index i) u v h).1.1 huv)
  have hIsep (i) : boundary (quotientGraph G f) (I' i) ⊆ C' i := by
    rintro b ⟨hb, a, ⟨a₀, ha₀, rfl⟩, _, v, u, hv, hu, hvu⟩
    have huI : u ∈ I (index i) := (hFibre (index i) u a₀ hu).2.2 ha₀
    have hvI : v ∉ I (index i) := fun h => hb ⟨v, h, hv⟩
    exact ⟨v, hsep (index i) ⟨hvI, u, huI, hvu⟩, hv⟩
  have hFI (i) u v (h : f u = f v) (hu : u ∈ I (index i)) : v ∈ I (index i) :=
    (hFibre (index i) u v h).2.1 hu
  have hYsep (i) : Disjoint (f '' Y) (I' i ∪ C' i) := by
    rw [← image_union]
    apply (disjoint_image_of_fibre (hY (index i)).symm ?_).symm
    intro u v h hu
    exact hu.elim (fun hu => Or.inl (hFI i u v h hu))
      (fun hu => Or.inr ((hFibre (index i) u v h).1.1 hu))
  have hne : f ((P.walk x).getVert k) ≠ f ((P.walk x).getVert l) :=
    fun h => hout 0 (Or.inl ((hFibre 0 _ _ h).2.2 (hin 0)))
  obtain ⟨k', l', hk'l', hl', hkF, hlF⟩ := hOrder x k l hkl hl hne
  have hWalkLen : (Q.walk (ex x)).length = (p x).length := by
    change ((p (ex.symm (ex x))).copy (hstart (ex x)) rfl).length = _
    rw [Walk.length_copy]
    exact congrArg (fun z => (p z).length) (ex.symm_apply_apply x)
  have hWalkVert (j : ℕ) : (Q.walk (ex x)).getVert j = (p x).getVert j := by
    change ((p (ex.symm (ex x))).copy (hstart (ex x)) rfl).getVert j = _
    rw [Walk.getVert_copy]
    exact congrArg (fun z => (p z).getVert j) (ex.symm_apply_apply x)
  apply singular_linkage_no_return dkw Q hQbij hQspan hQsing C' I'
    (fun i => quotient_image_connected f (hC (index i))) hCdis
    (fun i => disjoint_image_of_fibre (hIC (index i)) (hFI i))
    hIsep (fun i => image_mono (hX (index i))) hYsep (ex x) hk'l' (hWalkLen.symm ▸ hl')
  · intro i h
    rw [hWalkVert, hkF] at h
    rcases h with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · exact hout (index i) (Or.inl (hFI i _ _ he hu))
    · exact hout (index i) (Or.inr ((hFibre (index i) _ _ he).1.1 hu))
  · intro i
    rw [hWalkVert, hlF]
    exact mem_image_of_mem _ (hin (index i))

end Paper2.HighTangle
