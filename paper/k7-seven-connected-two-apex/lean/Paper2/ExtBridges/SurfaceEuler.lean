module

public import Paper2.Basic
public import GraphMinor.Surface.NormalWord
import GraphMinor.GM19.FeatureDissect
import GraphMinor.GM19.Section6Graph
import GraphMinor.GM19.CapModel
import GraphMinor.Surface.AddCrosscap
import GraphMinor.Surface.CapCoh
import GraphMinor.Surface.Triangulate

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.Surface Set

private theorem graph_edge_bound {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (hX : IsSurface X) (closed : IsClosedSurface X) (hK : Nat.card (KCl X (ZMod 2)) = 2 ^ 2)
    {W : Set X} {E₀ : Set (Set X)} (hg : IsGraph W E₀)
    (simple : ∀ e ∈ E₀, ∀ f ∈ E₀, e ∩ W = f ∩ W → e = f) :
    E₀.ncard ≤ 3 * W.ncard := by
  have := closed.2.1
  by_cases h3 : 3 ≤ E₀.ncard
  · let W₀ := W ∩ ⋃₀ E₀
    have happ {e : Set X} (he : e ∈ E₀) : e ∩ W₀ = e ∩ W := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, ⟨e, he, hx.1⟩⟩⟩
    have hg₀ : IsGraph W₀ E₀ := by
      refine ⟨hg.fin.subset inter_subset_left, hg.fine, fun e he => ?_, fun e he f hf hne x hx => ?_⟩
      · rw [happ he]
        exact hg.edge e he
      · exact ⟨hg.disj e he f hf hne hx, ⟨e, he, hx.1⟩⟩
    have hbd : bd X ⊆ ⋃₀ E₀ := fun x hx => (hx (closed.2.2 x)).elim
    obtain ⟨W₁, E₁, _, hd, hW, hU⟩ :=
      GM19.exists_dissection_graph hX hg₀ inter_subset_right hbd
    have hE : ⋃₀ E₀ ⊆ ⋃₀ E₁ := by
      rintro x ⟨e, he, hx⟩
      obtain ⟨u, v, huv, hl, ends⟩ := hg₀.edge e he
      have hu : u ∈ e ∩ W₀ := ends ▸ .inl rfl
      have hv : v ∈ e ∩ W₀ := ends ▸ .inr rfl
      obtain ⟨Y, hY, _, hcover, _⟩ :=
        hd.graph.exists_subdiv _ rfl hl huv (hW hu.2) (hW hv.2) (fun y hy => hU ⟨e, he, hy⟩)
      exact sUnion_mono hY (hcover ▸ hx)
    obtain ⟨_, _, _, ht, hV, hUE, _⟩ := hd.exists_triang
    obtain ⟨κ, hκ, hEuler⟩ := ht.euler_ncard closed
    have hk : κ = 2 := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) (hκ.symm.trans hK)
    have hbound := ht.graph_bound closed hg₀
      (fun x hx => hV ⟨hW hx, hE hx.2⟩) (hE.trans hUE)
      (fun e he f hf h => simple e he f hf (by rwa [happ he, happ hf] at h)) h3
    have hmono : W₀.ncard ≤ W.ncard := ncard_le_ncard inter_subset_left hg.fin
    omega
  · obtain rfl | ⟨e, he⟩ := E₀.eq_empty_or_nonempty
    · simp
    · obtain ⟨u, _, _, _, ends⟩ := hg.edge e he
      have hu : u ∈ e ∩ W := ends ▸ .inl rfl
      have hpos := (ncard_pos (s := W) (hs := hg.fin)).mpr ⟨u, hu.2⟩
      omega

/-- The Euler edge bound for a labelled simple drawing on the closed Klein model. -/
theorem kleinEuler_model {V X : Type} [Finite V] [TopologicalSpace X] {G : SimpleGraph V}
    (model : X ≃ₜ SurfaceModel 0 2 0) (D : Drawing X)
    (vertex : V ≃ D.V) (edge : G.edgeSet ≃ D.E)
    (incident : ∀ v e, (vertex v).val ∈ closure (edge e).val ↔ v ∈ e.val) :
    edgeCount G ≤ 3 * order V := by
  have hs := isSurface_model 0 2 0
  have hX : IsSurface X := isSurface_of_homeo model.symm hs.1
  have : ConnectedSpace (SurfaceModel 0 2 0) := hs.2
  have : ConnectedSpace X := model.symm.surjective.connectedSpace model.symm.continuous
  have := hX.2.1
  have hclosed : IsClosedSurface X := by
    refine ⟨hX.1, hX.2.1, fun x => ?_⟩
    by_contra hx
    have hm : model x ∈ bd (SurfaceModel 0 2 0) :=
      fun h => hx ((isInteriorPoint_homeomorph_iff model x).mp h)
    rw [GM19.bd_model_zero] at hm
    exact hm
  have hloops : GM19.LoopFree D := by
    intro f hf
    rcases D.edge_cond f hf with ⟨u, v, hne, hends, hl⟩ | ⟨w, hends, _⟩
    · exact ⟨u, v, hne, (GM19.tilde_eq_inter_V D hf).trans hends, hl⟩
    · let e := edge.symm ⟨f, hf⟩
      have hef : (edge e).val = f := congrArg Subtype.val (edge.apply_symm_apply ⟨f, hf⟩)
      obtain ⟨u, v, huv⟩ : ∃ u v, u ≠ v ∧ e.val = s(u, v) := by
        obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective e.val
        change s(u, v) = e.val at he
        have hn := G.not_isDiag_of_mem_edgeSet e.property
        rw [← he, Sym2.mk_isDiag_iff] at hn
        exact ⟨u, v, hn, he.symm⟩
      have memEnd (x : V) (hx : x ∈ e.val) : (vertex x).val = w := by
        have hp := (incident x e).mpr hx
        rw [hef] at hp
        exact mem_singleton_iff.mp (hends ▸
          (show (vertex x).val ∈ closure f ∩ D.V from ⟨hp, (vertex x).property⟩))
      have hu := memEnd u (by rw [huv.2]; simp)
      have hv := memEnd v (by rw [huv.2]; simp)
      exact (huv.1 (vertex.injective (Subtype.ext (hu.trans hv.symm)))).elim
  have hsimple : ∀ e ∈ closure '' D.E, ∀ f ∈ closure '' D.E, e ∩ D.V = f ∩ D.V → e = f := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ h
    let a := edge.symm ⟨e, he⟩
    let b := edge.symm ⟨f, hf⟩
    have ha : (edge a).val = e := congrArg Subtype.val (edge.apply_symm_apply ⟨e, he⟩)
    have hb : (edge b).val = f := congrArg Subtype.val (edge.apply_symm_apply ⟨f, hf⟩)
    have hab : a = b := by
      apply Subtype.ext
      apply Sym2.ext
      intro v
      rw [← incident v a, ← incident v b, ha, hb]
      exact ⟨fun hv => (h ▸ (show (vertex v).val ∈ closure e ∩ D.V from ⟨hv, (vertex v).property⟩)).1,
        fun hv => (h.symm ▸ (show (vertex v).val ∈ closure f ∩ D.V from ⟨hv, (vertex v).property⟩)).1⟩
    rw [← ha, ← hb, hab]
  have hinj : InjOn closure D.E := by
    intro e he f hf h
    rw [← D.closure_diff_V he, ← D.closure_diff_V hf, h]
  have hE : (closure '' D.E).ncard = edgeCount G := by
    rw [hinj.ncard_image, ← Nat.card_coe_set_eq, ← Nat.card_congr edge, Nat.card_coe_set_eq]
    rfl
  have hV : D.V.ncard = order V := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr vertex]
  have bound := graph_edge_bound hX hclosed (card_kCl_of_model model)
    (GM19.isGraph_of_loopFree D hloops) hsimple
  rwa [hE, hV] at bound

end Paper2.ExtBridges
