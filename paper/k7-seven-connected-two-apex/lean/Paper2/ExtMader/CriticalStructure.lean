module

public import Paper2.ExtMader.CriticalColouring

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- A shortest separator is unnecessary when the entire boundary is a clique. -/
theorem critical_no_clique_separator [Finite V] (critical : MinorMinimalNonSixColourable G)
    {X Y : Set V} (hX : X ≠ univ) (hY : Y ≠ univ) (hcover : X ∪ Y = univ)
    (hsep : ∀ a ∉ Y, ∀ b ∉ X, ¬ G.Adj a b) : ¬ G.IsClique (X ∩ Y) := by
  intro hclique
  obtain ⟨cx⟩ := sixColourable_induce critical hX
  obtain ⟨cy⟩ := sixColourable_induce critical hY
  apply critical.1 (colour_of_matching_partitions hcover hsep cx cy ?_)
  intro a b
  by_cases h : a = b
  · simp [h]
  · have hadj := hclique a.2 b.2 (fun he => h (Subtype.ext he))
    exact iff_of_false (cx.valid hadj) (cy.valid hadj)

/-- A one-block contraction is indexed by its chosen representative and all vertices outside it. -/
noncomputable def collapse (D : Set V) (r : V) : V → ↥(D \ {r})ᶜ := by
  classical
  exact fun v => if hv : v ∈ D then ⟨r, fun h => h.2 rfl⟩ else ⟨v, fun h => hv h.1⟩

private theorem collapse_val (D : Set V) (r v : V) [Decidable (v ∈ D)] :
    (collapse D r v).1 = if v ∈ D then r else v := by
  by_cases h : v ∈ D <;> simp [collapse, h]

private theorem collapse_fibre_eq {D : Set V} {r : V} (hr : r ∈ D) (i : ↥(D \ {r})ᶜ)
    (hi : i.1 = r) : collapse D r ⁻¹' {i} = D := by
  classical
  ext x
  change collapse D r x = i ↔ _
  rw [← Subtype.val_inj, collapse_val, hi]
  by_cases hx : x ∈ D
  · simp [hx]
  · simpa [hx] using (fun h : x = r => hx (h.symm ▸ hr))

private theorem collapse_fibre_ne {D : Set V} {r : V} (i : ↥(D \ {r})ᶜ)
    (hi : i.1 ≠ r) : collapse D r ⁻¹' {i} = {i.1} := by
  classical
  have hiD : i.1 ∉ D := fun h => i.2 ⟨h, hi⟩
  ext x
  change collapse D r x = i ↔ _
  rw [← Subtype.val_inj, collapse_val]
  by_cases hx : x ∈ D
  · simpa [hx, Ne.symm hi] using (fun he : x = i.1 => hiD (he ▸ hx))
  · simp [hx]

/-- Contract a connected set of at least two vertices and keep any independent traces of it. -/
theorem sixColourable_after_collapse [Finite V] (critical : MinorMinimalNonSixColourable G)
    {D U : Set V} {r w : V} (hr : r ∈ D) (hw : w ∈ D) (hw' : w ≠ r)
    (hD : (G.induce D).Connected) (htrace : G.IsIndepSet (U ∩ D)) :
    ∃ c : (G.induce U).Coloring (Fin 6), ∀ a b : U, a.1 ∈ D → b.1 ∈ D → c a = c b := by
  classical
  have hc (i : ↥(D \ {r})ᶜ) : (G.induce (collapse D r ⁻¹' {i})).Connected := by
    by_cases hi : i.1 = r
    · rw [collapse_fibre_eq hr i hi]
      exact hD
    · rw [collapse_fibre_ne i hi]
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨i.1, rfl⟩, ?_⟩
      rintro ⟨x, hx⟩
      have h : x = i.1 := hx
      subst x
      exact Reachable.rfl
  have hcard : order ↥(D \ {r})ᶜ < order V :=
    Set.ncard_lt_card (fun h => (show w ∈ (D \ {r})ᶜ by rw [h]; trivial) ⟨hw, hw'⟩)
  obtain ⟨c, he⟩ := sixColourable_after_contraction critical hc hcard (U := U) (by
    intro a b ha hb hab hab'
    have eq := congrArg Subtype.val hab'
    rw [collapse_val, collapse_val] at eq
    by_cases haD : a ∈ D <;> by_cases hbD : b ∈ D <;> simp [haD, hbD] at eq
    · exact htrace ⟨ha, haD⟩ ⟨hb, hbD⟩ hab.ne hab
    · exact hbD (eq ▸ hr)
    · exact haD (eq.symm ▸ hr)
    · exact hab.ne eq)
  exact ⟨c, fun a b ha hb => he a b (Subtype.ext (by rw [collapse_val, collapse_val]; simp [ha, hb]))⟩

theorem critical_no_clique_of_size_seven [Finite V] (critical : MinorMinimalNonSixColourable G)
    (horder : 7 < order V) : ¬ IsMinor (clique 7) G := by
  intro hminor
  have hc := sixColourable_of_smaller_minor critical (by simpa using horder) hminor
  have hm := hc.card_le_of_pairwise_adj id (by simp [Pairwise])
  norm_num at hm

private theorem colour_extend_vertex {v : V}
    (c : (delete G {v}).Coloring (Fin 6))
    (f : V → Fin 6) (hf : ∀ (x : ↥({v} : Set V)ᶜ), f x = c x)
    (hcard : (f '' G.neighborSet v).ncard < 6) : G.Colorable 6 := by
  classical
  have hn : f '' G.neighborSet v ≠ univ := by
    intro h
    simp [h] at hcard
  obtain ⟨j, -, hj⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hn)
  let c' (x : V) := if x = v then j else f x
  have hcross {u : V} (hu : G.Adj v u) : c' v ≠ c' u := by
    simpa [c', hu.ne.symm] using (fun he => hj ⟨u, hu, he.symm⟩ : j ≠ f u)
  refine ⟨⟨c', ?_⟩⟩
  intro x y hxy
  change c' x ≠ c' y
  by_cases hx : x = v
  · subst x
    exact hcross hxy
  by_cases hy : y = v
  · subst y
    exact (hcross hxy.symm).symm
  have hh : (delete G {v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  simpa only [c', hx, hy, ite_false, hf ⟨x, hx⟩, hf ⟨y, hy⟩] using c.valid hh

private theorem base_colour_function {v : V} (c : (delete G {v}).Coloring (Fin 6)) :
    ∃ f : V → Fin 6, ∀ (x : ↥({v} : Set V)ᶜ), f x = c x := by
  classical
  exact ⟨fun x => if h : x ≠ v then c ⟨x, h⟩ else 0, fun x => by simp [show x.1 ≠ v from x.2]⟩

private theorem critical_min_degree_six [Finite V] (critical : MinorMinimalNonSixColourable G) :
    MinDegree G 6 := by
  intro v
  by_contra! hd
  obtain ⟨c⟩ := sixColourable_induce critical (U := ({v} : Set V)ᶜ) (by simp)
  obtain ⟨f, hf⟩ := base_colour_function c
  have hcard : (f '' G.neighborSet v).ncard ≤ degree G v := Set.ncard_image_le
  exact critical.1 (colour_extend_vertex c f hf (hcard.trans_lt hd))

private theorem star_connected (v : V) (S : Set V) (hS : S ⊆ G.neighborSet v) :
    (G.induce (insert v S)).Connected := by
  let r : ↥(insert v S) := ⟨v, Or.inl rfl⟩
  have toRoot (x : ↥(insert v S)) : (G.induce (insert v S)).Reachable x r := by
    rcases x with ⟨x, hx⟩
    rcases hx with h | hx
    · subst x
      exact Reachable.rfl
    · exact (show (G.induce (insert v S)).Adj ⟨x, Or.inr hx⟩ r from
        (show G.Adj v x from hS hx).symm).reachable
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨r, fun x => (toRoot x).symm⟩

/-- A degree-six vertex in a minor-minimal non-six-colourable graph has a clique neighbourhood. -/
theorem critical_degree_six_clique [Finite V] (critical : MinorMinimalNonSixColourable G)
    {v : V} (hd : degree G v = 6) : G.IsClique (G.neighborSet v) := by
  classical
  intro a ha b hb hab
  by_contra! hno
  have hva : G.Adj v a := ha
  have hvb : G.Adj v b := hb
  let D : Set V := {v, a, b}
  let U : Set V := ({v} : Set V)ᶜ
  have hD : (G.induce D).Connected := star_connected v {a, b} (by
    intro x hx
    rcases hx with rfl | rfl <;> assumption)
  have htrace : G.IsIndepSet (U ∩ D) := by
    have eq : U ∩ D = {a, b} := by
      ext x
      constructor
      · rintro ⟨hx, rfl | hx'⟩
        · exact (hx rfl).elim
        · exact hx'
      · rintro (rfl | rfl)
        · exact ⟨hva.ne.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hvb.ne.symm, Or.inr (Or.inr rfl)⟩
    rw [eq]
    intro x hx y hy hxy hadj
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hno hadj
    · exact hno hadj.symm
    · exact hxy rfl
  obtain ⟨c, he⟩ := sixColourable_after_collapse critical (D := D) (U := U)
    (r := v) (w := a) (by simp [D]) (by simp [D]) hva.ne.symm hD htrace
  obtain ⟨f, hf⟩ := base_colour_function c
  have heq : f a = f b := (hf ⟨a, hva.ne.symm⟩).trans
    ((he ⟨a, hva.ne.symm⟩ ⟨b, hvb.ne.symm⟩ (by simp [D]) (by simp [D])).trans
      (hf ⟨b, hvb.ne.symm⟩).symm)
  have hsub : f '' G.neighborSet v ⊆ f '' (G.neighborSet v \ {b}) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x = b
    · exact ⟨a, ⟨ha, hab⟩, heq.trans (congrArg f h.symm)⟩
    · exact ⟨x, ⟨hx, h⟩, rfl⟩
  have hc := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
  rw [Set.ncard_sdiff_singleton_of_mem hb] at hc
  change (f '' G.neighborSet v).ncard ≤ degree G v - 1 at hc
  exact critical.1 (colour_extend_vertex c f hf (by omega))

theorem critical_min_degree_seven [Finite V] (critical : MinorMinimalNonSixColourable G)
    (horder : 7 < order V) : MinDegree G 7 := by
  intro v
  by_contra! hd
  have h6 := critical_min_degree_six critical v
  have he : degree G v = 6 := by omega
  have hc := critical_degree_six_clique critical he
  let S := insert v (G.neighborSet v)
  have hS : G.IsClique S := by
    intro a ha b hb hab
    rcases ha with ha | ha
    · subst a
      rcases hb with hb | hb
      · exact (hab hb.symm).elim
      · exact hb
    · rcases hb with hb | hb
      · subst b
        exact (show G.Adj v a from ha).symm
      · exact hc ha hb hab
  have hScard : S.ncard = 7 := by
    rw [Set.ncard_insert_of_notMem (show v ∉ G.neighborSet v from G.irrefl), ← degree, he]
  let e : Fin 7 ≃ S := (Finite.equivFinOfCardEq (by simpa using hScard)).symm
  let hom : clique 7 →g G := ⟨fun i => (e i).1,
    fun {i j} hij => hS (e i).2 (e j).2 (Subtype.val_injective.comp e.injective |>.ne hij)⟩
  exact critical_no_clique_of_size_seven critical horder
    ⟨MinorModel.ofHom hom (Subtype.val_injective.comp e.injective)⟩

end Paper2.ExtMader
