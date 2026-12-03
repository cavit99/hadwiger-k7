module

public import Paper2.Surfaces.MeshTangle
public import Paper2.Surfaces.VortexCore

/-! The separation used after vortex surgery in the spherical case of
Theorem 3.7. Edges between separator vertices go on the core side. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Hypergraph Set SimpleGraph

variable {V : Type} [Finite V] {G : SimpleGraph V}

private def supportedPart {α β : Type} (H : Hypergraph α β)
    (W : Set α) (E : Set β) (hW : W ⊆ H.vertexSet) (hE : E ⊆ H.edgeSet)
    (h : ∀ e ∈ E, H.ends e ⊆ W) : Hypergraph α β where
  vertexSet := W
  edgeSet := E
  Inc e v := H.Inc e v ∧ e ∈ E
  vertex_mem_of_inc e _ hv := h e hv.2 hv.1
  edge_mem_of_inc _ _ hv := hv.2
  vertexSet_finite := H.vertexSet_finite.subset hW
  edgeSet_finite := H.edgeSet_finite.subset hE

private theorem supportedPart_le {α β : Type} {H : Hypergraph α β}
    {W : Set α} {E : Set β} {hW : W ⊆ H.vertexSet} {hE : E ⊆ H.edgeSet}
    {h : ∀ e ∈ E, H.ends e ⊆ W} :
    supportedPart H W E hW hE h ≤ H :=
  ⟨hW, hE, fun _ he => Set.ext (fun _ => ⟨fun hv => ⟨hv, he⟩, And.left⟩)⟩

private theorem delete_separation {α β : Type} {H L R : Hypergraph α β}
    (h : H.IsSeparation L R) (X : Set α) :
    (H.deleteVertices X).IsSeparation (L.deleteVertices X) (R.deleteVertices X) := by
  have sameEnds (S : Hypergraph α β) (hS : S ≤ H) {e : β} (he : e ∈ S.edgeSet) :
      (∀ v ∈ X, ¬ H.Inc e v) ↔ ∀ v ∈ X, ¬ S.Inc e v := by
    have hends := hS.ends_eq e he
    change (∀ v ∈ X, v ∉ H.ends e) ↔ ∀ v ∈ X, v ∉ S.ends e
    rw [hends]
  have hle (S : Hypergraph α β) (hS : S ≤ H) : S.deleteVertices X ≤ H.deleteVertices X := by
    refine ⟨Set.sdiff_subset_sdiff_left hS.vertexSet_subset, ?_, ?_⟩
    · rintro e ⟨he, hf⟩
      exact ⟨hS.edgeSet_subset he, (sameEnds S hS he).mpr hf⟩
    · rintro e ⟨he, hf⟩
      have hs := hS.ends_eq e he
      ext v
      change (v ∈ H.ends e ∧ ∀ w ∈ X, ¬ H.Inc e w) ↔
        (v ∈ S.ends e ∧ ∀ w ∈ X, ¬ S.Inc e w)
      rw [hs, sameEnds S hS he]
  refine ⟨hle L h.left_le, hle R h.right_le, ?_, ?_⟩
  · apply Hypergraph.ext
    · have hV := congrArg Hypergraph.vertexSet h.union_eq
      change L.vertexSet ∪ R.vertexSet = H.vertexSet at hV
      change (L.vertexSet \ X) ∪ (R.vertexSet \ X) = H.vertexSet \ X
      rw [← hV, union_sdiff_distrib]
    · have hE := congrArg Hypergraph.edgeSet h.union_eq
      change L.edgeSet ∪ R.edgeSet = H.edgeSet at hE
      ext e
      change ((e ∈ L.edgeSet ∧ _) ∨ (e ∈ R.edgeSet ∧ _)) ↔ (e ∈ H.edgeSet ∧ _)
      rw [← hE]
      constructor
      · rintro (⟨he, hf⟩ | ⟨he, hf⟩)
        · exact ⟨Or.inl he, (sameEnds L h.left_le he).mpr hf⟩
        · exact ⟨Or.inr he, (sameEnds R h.right_le he).mpr hf⟩
      · rintro ⟨(he | he), hf⟩
        · exact Or.inl ⟨he, (sameEnds L h.left_le he).mp hf⟩
        · exact Or.inr ⟨he, (sameEnds R h.right_le he).mp hf⟩
    · funext e v
      apply propext
      have hI := congrFun (congrFun (congrArg Hypergraph.Inc h.union_eq) e) v
      change (L.Inc e v ∨ R.Inc e v) = H.Inc e v at hI
      change ((L.Inc e v ∧ _) ∨ (R.Inc e v ∧ _)) ↔ (H.Inc e v ∧ _)
      rw [← hI]
      constructor
      · rintro (⟨hi, hf⟩ | ⟨hi, hf⟩)
        · exact ⟨Or.inl hi, (sameEnds L h.left_le (L.edge_mem_of_inc hi)).mpr hf⟩
        · exact ⟨Or.inr hi, (sameEnds R h.right_le (R.edge_mem_of_inc hi)).mpr hf⟩
      · rintro ⟨(hi | hi), hf⟩
        · exact Or.inl ⟨hi, (sameEnds L h.left_le (L.edge_mem_of_inc hi)).mp hf⟩
        · exact Or.inr ⟨hi, (sameEnds R h.right_le (R.edge_mem_of_inc hi)).mp hf⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨heL, heR⟩
    have he : e ∈ (L ∩ R).edgeSet := ⟨heL.1, heR.1⟩
    rwa [h.edgeSet_inter_eq] at he

private theorem bottom_small {α β : Type} {H : Hypergraph α β} {k : ℕ} {T}
    (hT : GM10.IsTangle H k T) : (⊥, H) ∈ T := by
  have hs : H.IsSeparation ⊥ H := {
    left_le := bot_le
    right_le := le_rfl
    union_eq := by
      apply Hypergraph.ext
      · exact Set.empty_union _
      · exact Set.empty_union _
      · funext e v
        exact false_or _
    edgeSet_inter_eq := Set.empty_inter _ }
  have ho : separationOrder (⊥ : Hypergraph α β) H < k := by
    change ((∅ : Set α) ∩ H.vertexSet).ncard < k
    rw [Set.empty_inter, Set.ncard_empty]
    exact Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hT.one_le)
  exact (hT.axiom1 hs ho).resolve_right (fun h => hT.axiom3 h rfl)

theorem asHypergraph_incidence_iff {e : Sym2 V} {v : V} :
    (asHypergraph G).Inc e v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  change (Graph.ofSimpleGraph G).Inc e v ↔ _
  constructor
  · rintro ⟨w, hw⟩
    rw [Graph.ofSimpleGraph_isLink] at hw
    obtain ⟨rfl, hadj⟩ := hw
    exact ⟨hadj, Sym2.mem_mk_left v w⟩
  · rintro ⟨he, hv⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    refine ⟨w, ?_⟩
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨rfl, he⟩

/-- A vertex separation represented as a separation of the host hypergraph,
with every edge whose ends lie in the right side assigned to that side. -/
theorem separation_from_shores {L R : Set V} (hcover : L ∪ R = univ)
    (hnocross : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y) :
    ∃ C D, (asHypergraph G).IsSeparation C D ∧ C.vertexSet = L ∧ D.vertexSet = R ∧
      ∀ e, e ∈ D.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ R := by
  classical
  let H := asHypergraph G
  let E := {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ R}
  have hE : E ⊆ H.edgeSet := fun _ he => he.1
  have hD : ∀ e ∈ E, H.ends e ⊆ R :=
    fun _ he _ hv => he.2 _ ((asHypergraph_incidence_iff.mp hv).2)
  have hC : ∀ e ∈ H.edgeSet \ E, H.ends e ⊆ L := by
    intro e he x hx
    by_contra hxL
    have hxR : x ∈ R := by
      have h : x ∈ L ∪ R := hcover.symm ▸ mem_univ x
      exact h.resolve_left hxL
    have heG : e ∈ G.edgeSet := he.1
    have heR : ¬ ∀ y ∈ e, y ∈ R := fun h => he.2 ⟨heG, h⟩
    push Not at heR
    obtain ⟨y, hy, hyR⟩ := heR
    have hyL : y ∈ L := by
      have h : y ∈ L ∪ R := hcover.symm ▸ mem_univ y
      exact h.resolve_right hyR
    have hex : x ∈ e := (asHypergraph_incidence_iff.mp hx).2
    have hxy : x ≠ y := fun heq => hyR (heq ▸ hxR)
    have heq : e = s(y, x) := (Sym2.mem_and_mem_iff hxy.symm).mp ⟨hy, hex⟩
    have hadj : G.Adj y x := show s(y, x) ∈ G.edgeSet from heq ▸ heG
    exact hnocross y ⟨hyL, hyR⟩ x ⟨hxR, hxL⟩ hadj
  let C := supportedPart H L (H.edgeSet \ E) (subset_univ L) sdiff_subset hC
  let D := supportedPart H R E (subset_univ R) hE hD
  refine ⟨C, D, ⟨supportedPart_le, supportedPart_le, ?_, ?_⟩, rfl, rfl, fun _ => Iff.rfl⟩
  · apply Hypergraph.ext
    · exact hcover
    · change (H.edgeSet \ E) ∪ E = H.edgeSet
      exact sdiff_union_of_subset hE
    · funext e v
      apply propext
      change ((H.Inc e v ∧ e ∈ H.edgeSet \ E) ∨ (H.Inc e v ∧ e ∈ E)) ↔ H.Inc e v
      refine ⟨fun h => h.elim And.left And.left, fun hi => ?_⟩
      by_cases he : e ∈ E
      · exact Or.inr ⟨hi, he⟩
      · exact Or.inl ⟨hi, H.edge_mem_of_inc hi, he⟩
  · change (H.edgeSet \ E) ∩ E = ∅
    exact sdiff_inter_self

namespace VortexCutResult

variable {T : HostTangle G} {s : SurfaceKind} {A₀ : Set V} {a₁ u₁ b₁ h : ℕ}

/-- The conformal core supplies a host tangle separation of order at most
the apex and contact budget, with its strict large shore in the retained set. -/
theorem large_shore (D : VortexCutResult T s A₀ a₁ u₁ b₁ h) (hb : a₁ + u₁ < h) :
    ∃ C' D', (C', D') ∈ T.orientation ∧
      C'.vertexSet ∩ D'.vertexSet ⊆ D.A₁ ∪ D.contacts ∧
      (D'.vertexSet \ C'.vertexSet) \ A₀ ⊆ D.W := by
  let L := D.Wᶜ ∪ D.contacts
  let R := D.W ∪ D.A₁
  have hu : L ∪ R = univ := by ext x; simp [L, R]; tauto
  have hn : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y := by
    rintro x ⟨_, hx⟩ y ⟨hy, hy'⟩ hadj
    have hW : y ∈ D.W := not_not.mp (fun hn => hy' (Or.inl hn))
    exact hy' (Or.inr (D.contacts_cover y hW x hx hadj.symm))
  obtain ⟨C, E, hsep, hC, hE, hRight⟩ := separation_from_shores hu hn
  have hcap : C.vertexSet ∩ E.vertexSet = D.A₁ ∪ D.contacts := by
    rw [hC, hE]
    ext x
    have hd : x ∈ D.A₁ → x ∉ D.W := fun hA hW => Set.disjoint_left.mp D.disjoint hA hW
    have ht : x ∈ D.contacts → x ∈ D.W := fun hx => D.contacts_subset hx
    change ((x ∉ D.W ∨ x ∈ D.contacts) ∧ (x ∈ D.W ∨ x ∈ D.A₁)) ↔
      (x ∈ D.A₁ ∨ x ∈ D.contacts)
    tauto
  have hOrder : separationOrder (C.deleteVertices A₀) (E.deleteVertices A₀) < D.respectful.order := by
    have hsub : ((C.deleteVertices A₀).vertexSet ∩ (E.deleteVertices A₀).vertexSet) ⊆
        C.vertexSet ∩ E.vertexSet := fun _ hx => ⟨hx.1.1, hx.2.1⟩
    have hsum := (Set.ncard_union_le D.A₁ D.contacts).trans
      (Nat.add_le_add D.apices_card D.contacts_card)
    have hle := Set.ncard_le_ncard hsub
    rw [hcap] at hle
    exact ((hle.trans hsum).trans_lt hb).trans_le D.order_bound
  have hCore (e : D.core.graph.edgeSet) :
      Sym2.map Subtype.val e.val ∉ (C.deleteVertices A₀).edgeSet := by
    intro he
    have he' : Sym2.map Subtype.val e.val ∈ C.edgeSet := he.1
    have hHost : Sym2.map Subtype.val e.val ∈ (asHypergraph G).edgeSet :=
      hsep.left_le.edgeSet_subset he'
    have hR : ∀ x ∈ Sym2.map Subtype.val e.val, x ∈ R := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
      exact Or.inl (D.core_subset y.property)
    have hOnRight := (hRight _).mpr ⟨hHost, hR⟩
    have hBoth : Sym2.map Subtype.val e.val ∈ (C ∩ E).edgeSet := ⟨he', hOnRight⟩
    rwa [hsep.edgeSet_inter_eq] at hBoth
  obtain ⟨C', E', hT, hC', hE'⟩ := D.conformal _ _ (delete_separation hsep A₀) hOrder
    ⟨⊥, _, bottom_small D.respectful.tangle, fun e => by
      exact ⟨fun he => (he : False).elim, fun he => (hCore e he).elim⟩⟩
  have hcV := congrArg Hypergraph.vertexSet hC'
  have heV := congrArg Hypergraph.vertexSet hE'
  change C'.vertexSet \ A₀ = C.vertexSet \ A₀ at hcV
  change E'.vertexSet \ A₀ = E.vertexSet \ A₀ at heV
  refine ⟨C', E', hT, ?_, ?_⟩
  · intro x hx
    by_cases hxa : x ∈ A₀
    · exact Or.inl (D.apices_subset hxa)
    · have hl : x ∈ C.vertexSet \ A₀ := hcV ▸ ⟨hx.1, hxa⟩
      have hr : x ∈ E.vertexSet \ A₀ := heV ▸ ⟨hx.2, hxa⟩
      exact hcap ▸ ⟨hl.1, hr.1⟩
  · intro x hx
    by_contra hnW
    have hxL : x ∈ C.vertexSet := hC.symm ▸ Or.inl hnW
    have hxC : x ∈ C'.vertexSet \ A₀ := hcV.symm ▸ ⟨hxL, hx.2⟩
    exact hx.1.2 hxC.1

end VortexCutResult

/-- The persistent region for the full apex and contact separator lifts
into the retained induced graph. -/
theorem PersistentRegions.region_minor_in_spherical_cut {U : Type} {F : SimpleGraph U} {b θ : ℕ}
    (P : PersistentRegions F b) (M : MinorModel F G) (hθ : 1 ≤ θ)
    (hbudget : 3 * (θ - 1) ≤ b)
    {A₀ : Set V} {a₁ u₁ b₁ h : ℕ}
    (D : VortexCutResult (P.hostTangle M hθ hbudget) .sphere A₀ a₁ u₁ b₁ h)
    (hcut : a₁ + u₁ < θ) (hcore : a₁ + u₁ < h) :
    ∃ Z, Z.ncard ≤ b ∧ IsMinor (F.induce (P.region Z)) (G.induce D.W) := by
  obtain ⟨C, E, ht, hcap, hW⟩ := D.large_shore hcore
  let S := D.A₁ ∪ D.contacts
  have hS : S.ncard ≤ b := by
    have hc := (Set.ncard_union_le D.A₁ D.contacts).trans
      (Nat.add_le_add D.apices_card D.contacts_card)
    change S.ncard ≤ _ at hc
    omega
  have hin : P.inHost M S ⊆ D.W := by
    intro x hx
    have hx' := P.inHost_nested M hcap hS hx
    have hh : (C, E) ∈ P.orientation M θ := ht
    exact hW ⟨hh.2.2 hx', fun hA => Set.disjoint_left.mp (P.inHost_avoids M S)
      hx (Or.inl (D.apices_subset hA))⟩
  exact ⟨PersistentRegions.hit M S, (PersistentRegions.hit_card_le M S).trans hS,
    ⟨P.model_in_induced M hin⟩⟩

/-- A spherical cut contradicts a persistent non-planar region. -/
theorem PersistentRegions.no_spherical_cut {U : Type} {F : SimpleGraph U} {b θ : ℕ}
    (P : PersistentRegions F b) (M : MinorModel F G) (hθ : 1 ≤ θ)
    (hbudget : 3 * (θ - 1) ≤ b)
    (hNonplanar : ∀ Z, Z.ncard ≤ b → ¬ IsPlanar (F.induce (P.region Z)))
    {A₀ : Set V} {a₁ u₁ b₁ h : ℕ}
    (D : VortexCutResult (P.hostTangle M hθ hbudget) .sphere A₀ a₁ u₁ b₁ h)
    (hcut : a₁ + u₁ < θ) (hcore : a₁ + u₁ < h)
    (hPlanar : IsPlanar (G.induce D.W))
    (hMinorClosed : ∀ {Z : Set U}, IsMinor (F.induce Z) (G.induce D.W) →
      IsPlanar (G.induce D.W) → IsPlanar (F.induce Z)) : False := by
  obtain ⟨Z,hZ,hMinor⟩ := P.region_minor_in_spherical_cut M hθ hbudget D hcut hcore
  exact hNonplanar Z hZ (hMinorClosed hMinor hPlanar)

end Paper2.Surfaces
