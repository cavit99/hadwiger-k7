module

public import Paper2.ExtDT2014.RadialCuffWalk
public import Paper2.ExtDT2014.CellDiscSlope
public import GraphMinor.GM14.Defs
import GraphMinor.GM11.Section4
import GraphMinor.GM11.Section85
import GraphMinor.GM11.RadialRegions
import GraphMinor.GM12.Section73MetricVisits
import GraphMinor.GM12.Section77
import GraphMinor.GM19.Section15c

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM17 GraphMinor.Surface

private theorem walk_between_support_vertices {A B : Type} {G : Graph A B}
    {x y p : A} (W : GraphWalk G p p) (hx : x ∈ W.support) (hy : y ∈ W.support) :
    ∃ P : GraphWalk G x y, P.length ≤ W.length := by
  obtain ⟨L, R, rfl⟩ := W.exists_append_of_mem hx
  rcases (GraphWalk.mem_support_append _ _).mp hy with hy | hy
  · obtain ⟨Q, P, rfl⟩ := L.exists_append_of_mem hy
    exact ⟨P.reverse, by simp only [GraphWalk.length_append, GraphWalk.length_reverse]; omega⟩
  · obtain ⟨P, Q, rfl⟩ := R.exists_append_of_mem hy
    exact ⟨P, by simp only [GraphWalk.length_append]; omega⟩

/-- A short radial circuit visits at most one cuff-face hub. -/
theorem radial_circuit_visits_at_most_one_cuff
    {V E : Type} {G : Hypergraph V E}
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hreg : ∀ q ∈ π.Γ.regions, IsOpenDisc q ∧ IsOArc (closure q \ q))
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (cap : GM19.IsCappedSurface π.S Z) {D K : Drawing Z}
    (hDV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hacc : ∀ R ∈ D.R, CappedFaceAccess π.Γ cap R)
    (hgaps : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
      ∃ L, π.Γ.IsGap c L x y)
    (hcaps : ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S → Θ ≠ Ψ →
      ∀ R ∈ D.R, ¬ (cap.cuffDisc Θ ⊆ R ∧ cap.cuffDisc Ψ ⊆ R))
    {Θ Ψ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hne : Θ ≠ Ψ)
    {R₀ R₁ : Set Z} (hR₀ : R₀ ∈ D.R) (hR₁ : R₁ ∈ D.R)
    (hcap₀ : cap.cuffDisc Θ ⊆ R₀) (hcap₁ : cap.cuffDisc Ψ ⊆ R₁) :
    ∀ {C : Drawing Z}, C.IsCircuit → C.IsSubdrawing K → 3 * C.length ≤ 2 * r →
      ∀ {x y : Z}, x ∈ C.V ∩ R₀ → y ∈ C.V ∩ R₁ → False := by
  classical
  intro C hc hsub hlen x y hx hy
  obtain ⟨_, W, ⟨_, hnd⟩, _, hV, hE⟩ := hc
  obtain ⟨W', hs, he⟩ := hsub.exists_walk_up W
  have hwn : W'.length = C.length := by
    change W'.edges.length = C.E.ncard
    rw [he, hE, show {e | e ∈ W.edges} = (W.edges.toFinset : Set (Set Z)) from by ext e; simp,
      ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  obtain ⟨P, hP⟩ := walk_between_support_vertices W' (hs.symm ▸ hV ▸ hx.1) (hs.symm ▸ hV ▸ hy.1)
  have himpossible := no_short_radial_walk_between_cuffs hT π htrue hw hred hreg cap hDV hK
    hacc hgaps hcaps hΘ hΨ hne hR₀ hR₁ hcap₀ hcap₁ hx.2 hy.2 P
  omega

/-- If a slope's short discs contain a cuff hub only when their boundary
visits it, distinct cuff faces have maximum tangle distance. The proof
uses a short metric witness to extract a radial walk between their hubs. -/
theorem tangleMetric_cuffs_of_inside_visits
    {V E : Type} {G : Hypergraph V E}
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hreg : ∀ q ∈ π.Γ.regions, IsOpenDisc q ∧ IsOArc (closure q \ q))
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (cap : GM19.IsCappedSurface π.S Z) {D K : Drawing Z}
    (hDV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hacc : ∀ R ∈ D.R, CappedFaceAccess π.Γ cap R)
    (hgaps : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
      ∃ L, π.Γ.IsGap c L x y)
    (hcaps : ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S → Θ ≠ Ψ →
      ∀ R ∈ D.R, ¬ (cap.cuffDisc Θ ⊆ R ∧ cap.cuffDisc Ψ ⊆ R))
    {ins : Drawing Z → Set Z} (hslope : IsSlope K (2 * m) ins)
    (hinside : ∀ Θ ∈ cuffs π.S, ∀ R ∈ D.R, cap.cuffDisc Θ ⊆ R →
      ∀ x ∈ K.V ∩ R, ∀ C : Drawing Z, C.IsCircuit → C.IsSubdrawing K → C.length < 2 * m →
        x ∈ ins C → x ∈ C.V)
    (hbudget : 3 * m ≤ r)
    {Θ Ψ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hne : Θ ≠ Ψ)
    {R₀ R₁ : Set Z} (hR₀ : R₀ ∈ D.R) (hR₁ : R₁ ∈ D.R)
    (hcap₀ : cap.cuffDisc Θ ⊆ R₀) (hcap₁ : cap.cuffDisc Ψ ⊆ R₁) :
    m ≤ tangleMetric D K ins m R₀ R₁ := by
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let : LocallyConnectedSpace Z := GM11.IsClosedSurface.locallyConnectedSpace cap.isClosedSurface
  have hRne : R₀ ≠ R₁ := fun h =>
    hcaps Θ Ψ hΘ hΨ hne R₀ hR₀ ⟨hcap₀, h.symm ▸ hcap₁⟩
  by_contra! hlt
  obtain ⟨_, W, _, _, ha, hb, hlen, hshort, haW, hbW, _⟩ :=
    GM12.exists_tangleMetric_walk_with_two_visit_bound cap.isClosedSurface hK hslope hRne hlt
  have hhub (R : Set Z) (hR : R ∈ D.R) {q : Set Z} (hq : IsCorrespondingAtom D K R q) :
      ∃ x ∈ K.V ∩ R, q = {x} := by
    have hA : R ∈ D.A := Or.inr hR
    obtain ⟨x, hx, _⟩ := hK.2.1.2.2.1 R hR
    have hcor : IsCorrespondingAtom D K R {x} :=
      ⟨hA, Or.inl (Or.inl ⟨x, hx.2, rfl⟩), Or.inr (Or.inr ⟨hR, x, ⟨hx.2, hx.1⟩, rfl⟩)⟩
    exact ⟨x, ⟨hx.2, hx.1⟩, (GM12.existsUnique_correspondingAtom' hK hA).unique hq hcor⟩
  obtain ⟨x, hx, rfl⟩ := hhub R₀ hR₀ ha
  obtain ⟨y, hy, rfl⟩ := hhub R₁ hR₁ hb
  have hvisit {Cuff : Set π.S} (hCuff : Cuff ∈ cuffs π.S) {R : Set Z} (hR : R ∈ D.R)
      (hcap : cap.cuffDisc Cuff ⊆ R) {v : Z} (hv : v ∈ K.V ∩ R)
      (h : v ∈ insWalk ins K W) : v ∈ W.support := by
    have hV : v ∈ (walkDrawing K W).V := by
      rcases h with hU | hI
      · exact GM19.mem_V_of_mem_U_sub (walkDrawing_isSubdrawing K W) hU hv.1
      · obtain ⟨C, ⟨hc, hcsub⟩, hvC⟩ := mem_iUnion₂.mp hI
        exact hcsub.1 (hinside Cuff hCuff R hR hcap v hv C hc
          (hcsub.trans (walkDrawing_isSubdrawing K W)) (isConfined_walk W hshort C hc hcsub) hvC)
    rwa [walkDrawing_V] at hV
  obtain ⟨P, hP⟩ := walk_between_support_vertices W
    (hvisit hΘ hR₀ hcap₀ hx (haW (mem_singleton x)))
    (hvisit hΨ hR₁ hcap₁ hy (hbW (mem_singleton y)))
  have himpossible := no_short_radial_walk_between_cuffs hT π htrue hw hred hreg cap hDV hK
    hacc hgaps hcaps hΘ hΨ hne hR₀ hR₁ hcap₀ hcap₁ hx.2 hy.2 P
  omega

/-- Small discs that avoid every unvisited open cap determine a slope
in which distinct cuff faces have maximum distance. -/
theorem exists_slope_with_maximum_cuff_distance
    {V E : Type} {G : Hypergraph V E}
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hreg : ∀ q ∈ π.Γ.regions, IsOpenDisc q ∧ IsOArc (closure q \ q))
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (cap : GM19.IsCappedSurface π.S Z) {D K : Drawing Z}
    (hDV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hacc : ∀ R ∈ D.R, CappedFaceAccess π.Γ cap R)
    (hgaps : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
      ∃ L, π.Γ.IsGap c L x y)
    (hcaps : ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S → Θ ≠ Ψ →
      ∀ R ∈ D.R, ¬ (cap.cuffDisc Θ ⊆ R ∧ cap.cuffDisc Ψ ⊆ R))
    (hhub : ∀ Θ ∈ cuffs π.S, ∃ x ∈ K.V, x ∈ cap.cuffDisc Θ)
    (hm : 1 ≤ m) (hbudget : 3 * m ≤ r) (point : Set π.S → Z)
    (hdiscs : ∀ C : Drawing Z, C.IsCircuit → C.IsSubdrawing K → C.length < 2 * m →
      ∃ Δ : Set Z, IsClosedDisc Δ ∧ discBd Δ = C.U ∧ IsSmallWrt T (portrayalGraphAt π point Δ) ∧
        ∀ Θ ∈ cuffs π.S, Disjoint C.V (cap.cuffDisc Θ) → Disjoint Δ (cap.cuffDisc Θ)) :
    ∃ ins, IsSlope K (2 * m) ins ∧
      ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S → Θ ≠ Ψ →
        ∀ R₀ ∈ D.R, ∀ R₁ ∈ D.R, cap.cuffDisc Θ ⊆ R₀ → cap.cuffDisc Ψ ⊆ R₁ →
          m ≤ tangleMetric D K ins m R₀ R₁ := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let ins (C : Drawing Z) := if h : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * m then
    (hdiscs C h.1 h.2.1 h.2.2).choose else ∅
  have hspec (C : Drawing Z) (hc : C.IsCircuit) (hsub : C.IsSubdrawing K) (hl : C.length < 2 * m) :
      IsClosedDisc (ins C) ∧ discBd (ins C) = C.U ∧ IsSmallWrt T (portrayalGraphAt π point (ins C)) ∧
        ∀ Θ ∈ cuffs π.S, Disjoint C.V (cap.cuffDisc Θ) → Disjoint (ins C) (cap.cuffDisc Θ) := by
    have hh : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * m := ⟨hc, hsub, hl⟩
    simpa only [ins, dite_eq_left hh] using (hdiscs C hc hsub hl).choose_spec
  have hs := isSlope_of_small_cell_discs cap.isClosedSurface π point hT (K := K) (ins := ins)
    (k := 2 * m) (by omega) (fun C hc hsub hl =>
      let h := hspec C hc hsub hl
      ⟨h.1, h.2.1, h.2.2.1⟩)
  have hinside (Θ : Set π.S) (hΘ : Θ ∈ cuffs π.S) (R : Set Z) (hR : R ∈ D.R)
      (hcap : cap.cuffDisc Θ ⊆ R) (x : Z) (hx : x ∈ K.V ∩ R)
      (C : Drawing Z) (hc : C.IsCircuit) (hsub : C.IsSubdrawing K) (hl : C.length < 2 * m)
      (hxi : x ∈ ins C) : x ∈ C.V := by
    obtain ⟨y, hyV, hy⟩ := hhub Θ hΘ
    have hxy := hub_unique ⟨hK.1, hK.2.1⟩ hR hx.2 hx.1 (hcap hy) hyV
    have hxcap : x ∈ cap.cuffDisc Θ := hxy ▸ hy
    by_contra hxC
    have hcdis : Disjoint C.V (cap.cuffDisc Θ) := disjoint_left.mpr fun z hzC hzcap => by
      have hzV := hsub.1 hzC
      have hzx := hub_unique ⟨hK.1, hK.2.1⟩ hR hx.2 hx.1 (hcap hzcap) hzV
      exact hxC (hzx ▸ hzC)
    exact disjoint_left.mp ((hspec C hc hsub hl).2.2.2 Θ hΘ hcdis) hxi hxcap
  exact ⟨ins, hs, fun Θ Ψ hΘ hΨ hne R₀ hR₀ R₁ hR₁ hcap₀ hcap₁ =>
    tangleMetric_cuffs_of_inside_visits hT π htrue hw hred hreg cap hDV hK hacc hgaps hcaps hs hinside
      hbudget hΘ hΨ hne hR₀ hR₁ hcap₀ hcap₁⟩

end Paper2.ExtDT2014
