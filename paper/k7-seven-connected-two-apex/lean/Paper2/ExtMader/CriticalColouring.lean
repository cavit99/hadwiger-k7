module

public import Paper2.Elementary
public import Paper2.TreeContraction

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set TreeContraction

variable {V W : Type} {G : SimpleGraph V}

/-- Apply proper-minor minimality to a smaller graph on any finite vertex type. -/
theorem sixColourable_of_smaller_minor [Finite V] [Finite W]
    (critical : MinorMinimalNonSixColourable G) {H : SimpleGraph W}
    (hcard : order W < order V) (hminor : IsMinor H G) : H.Colorable 6 := by
  let := Fintype.ofFinite W
  let e := (Fintype.equivFin W).symm
  let J := H.comap e
  obtain ⟨M⟩ := hminor
  have hJ : IsMinor J G := ⟨{
    bag := M.bag ∘ e
    connected := fun i => M.connected (e i)
    disjoint := fun _ _ hij => M.disjoint (e.injective.ne hij)
    contact := fun {_ _} hij => M.contact hij }⟩
  have hproper : IsEmpty (J ≃g G) := ⟨fun iso => by
    exact hcard.ne (Nat.card_congr (e.symm.trans iso.toEquiv))⟩
  exact (critical.2 J hJ hproper).of_hom (Iso.comap e H).symm.toHom

/-- Any proper induced subgraph of a minor-minimal non-six-colourable graph is six-colourable. -/
theorem sixColourable_induce [Finite V] (critical : MinorMinimalNonSixColourable G)
    {U : Set V} (hU : U ≠ univ) : (G.induce U).Colorable 6 :=
  sixColourable_of_smaller_minor critical (Set.ncard_lt_card hU)
    ⟨MinorModel.ofHom ⟨Subtype.val, fun h => h⟩ Subtype.val_injective⟩

/-- Contraction of connected fibres gives a minor model. -/
def quotientMinorModel (G : SimpleGraph V) (f : V → W)
    (hf : ∀ i, (G.induce (f ⁻¹' {i})).Connected) : MinorModel (quotientGraph G f) G where
  bag i := f ⁻¹' {i}
  connected := hf
  disjoint _ _ hne := Set.disjoint_left.2 fun _ hi hj => hne (hi.symm.trans hj)
  contact := fun {_ _} ⟨_, a, b, ha, hb, hab⟩ => ⟨a, ha, b, hb, hab⟩

/-- Contract connected fibres, then lift the colouring to a set meeting each fibre independently. -/
theorem sixColourable_after_contraction [Finite V] [Finite W]
    (critical : MinorMinimalNonSixColourable G) {f : V → W}
    (hf : ∀ i, (G.induce (f ⁻¹' {i})).Connected) (hcard : order W < order V)
    {U : Set V} (hU : ∀ ⦃a b⦄, a ∈ U → b ∈ U → G.Adj a b → f a ≠ f b) :
    ∃ c : (G.induce U).Coloring (Fin 6), ∀ a b : U, f a = f b → c a = c b := by
  obtain ⟨c⟩ := sixColourable_of_smaller_minor critical hcard ⟨quotientMinorModel G f hf⟩
  exact ⟨⟨c ∘ (f ∘ Subtype.val), fun {a b} hab => c.valid (quotientGraph_adj
    (show G.Adj a.1 b.1 from hab) (hU a.2 b.2 hab))⟩, fun _ _ he => congrArg c he⟩

/-- Colour the union of two induced subgraphs after identifying their boundary colour classes. -/
theorem colour_of_matching_partitions {k : ℕ} {X Y : Set V}
    (hcover : X ∪ Y = univ) (hsep : ∀ a ∉ Y, ∀ b ∉ X, ¬ G.Adj a b)
    (cX : (G.induce X).Coloring (Fin k)) (cY : (G.induce Y).Coloring (Fin k))
    (hmatch : ∀ a b : ↥(X ∩ Y), cX ⟨a, a.2.1⟩ = cX ⟨b, b.2.1⟩ ↔
      cY ⟨a, a.2.2⟩ = cY ⟨b, b.2.2⟩) : G.Colorable k := by
  classical
  let S := X ∩ Y
  let f (s : S) := cX ⟨s, s.2.1⟩
  let g (s : S) := cY ⟨s, s.2.2⟩
  let pick (color : range g) : S := color.2.choose
  have hp (color : range g) : g (pick color) = color := color.2.choose_spec
  let σmap (color : range g) := f (pick color)
  have hσmap : Function.Injective σmap := by
    intro a b h
    apply Subtype.ext
    rw [← hp a, ← hp b]
    exact (hmatch _ _).1 h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : range g → Fin k) σmap
    Subtype.val_injective hσmap
  let cY' := G.induce Y |>.recolorOfEquiv σ cY
  have hagree (s : S) : cY' ⟨s, s.2.2⟩ = cX ⟨s, s.2.1⟩ := by
    change σ (g s) = f s
    let color : range g := ⟨g s, mem_range_self s⟩
    exact (hσ color).trans ((hmatch (pick color) s).2 (hp color))
  have hy (v : V) (hn : v ∉ X) : v ∈ Y := by
    have hv : v ∈ X ∪ Y := hcover.symm ▸ mem_univ v
    exact hv.resolve_left hn
  let c (v : V) := if hv : v ∈ X then cX ⟨v, hv⟩ else cY' ⟨v, hy v hv⟩
  have hcY (v : V) (hv : v ∈ Y) : c v = cY' ⟨v, hv⟩ := by
    by_cases hx : v ∈ X
    · simpa only [c, hx, dite_true] using (hagree ⟨v, hx, hv⟩).symm
    · simp [c, hx]
  refine ⟨⟨c, ?_⟩⟩
  intro u v huv
  change c u ≠ c v
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · simpa only [c, hu, hv, dite_true] using cX.valid (show (G.induce X).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
  · have hu' : u ∈ Y := by by_contra! h; exact hsep u h v hv huv
    rw [hcY u hu', hcY v (hy v hv)]
    exact cY'.valid huv
  · have hv' : v ∈ Y := by by_contra! h; exact hsep v h u hu huv.symm
    rw [hcY u (hy u hu), hcY v hv']
    exact cY'.valid huv
  · rw [hcY u (hy u hu), hcY v (hy v hv)]
    exact cY'.valid huv

/-- A noncomplete seven-chromatic graph has at least eight vertices. -/
theorem critical_order_gt_seven {n : ℕ} {G : SimpleGraph (Fin n)}
    (h7 : G.Colorable 7) (h : ¬ G.Colorable 6) (hclique : IsEmpty (G ≃g clique 7)) :
    7 < n := by
  have hn : 7 ≤ n := by
    by_contra! hn
    have hc : G.Colorable n := by simpa using G.colorable_of_fintype
    exact h (hc.mono (by omega))
  rcases hn.eq_or_lt with heq | hlt
  · subst n
    have hchi : G.chromaticNumber = Fintype.card (Fin 7) := by
      rw [Fintype.card_fin]
      apply le_antisymm h7.chromaticNumber_le
      exact le_of_not_gt fun hlt => h (chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one hlt))
    have htop := eq_top_of_chromaticNumber_eq_card hchi
    apply (hclique.false ?_).elim
    rw [htop]
  · exact hlt

end Paper2.ExtMader
