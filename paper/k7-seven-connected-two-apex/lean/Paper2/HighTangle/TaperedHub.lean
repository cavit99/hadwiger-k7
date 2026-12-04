module

public import Paper2.HighTangle.ReceiverCount
public import Paper2.HighTangle.TaperedDisc
import GraphMinor.GM11.PerimeterPull
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open Set Topology SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

private noncomputable def omitHub [Finite V] {X : Set V}
    (d : PlaneEmbedding (addExteriorVertex G X) univ) : PlaneEmbedding G univ where
  pt v := d.pt (some v)
  line u v := d.line (some u) (some v)
  finite := finite_univ
  injOn := fun _ _ _ _ he => Option.some.inj (d.injOn trivial trivial he)
  line_comm := fun u v => d.line_comm (some u) (some v)
  isLine := fun _ _ _ _ h => d.isLine _ trivial _ trivial h
  inter := by
    intro u _ v _ x _ y _ huv hxy hne z hz
    have hn : s(some u, some v) ≠ s(some x, some y) :=
      fun he => hne (Sym2.map.injective (Option.some_injective V) he)
    obtain ⟨w, hw, hwp⟩ := d.inter (some u) trivial (some v) trivial
      (some x) trivial (some y) trivial huv hxy hn hz
    rcases hw.1 with h | h
    · have he : w = some u := h
      refine ⟨u, ⟨Or.inl rfl, ?_⟩, by simpa only [he] using hwp⟩
      exact hw.2.elim (fun e => Or.inl (Option.some.inj (h.symm.trans e)))
        (fun e => Or.inr (Option.some.inj (h.symm.trans e)))
    · have he : w = some v := h
      refine ⟨v, ⟨Or.inr rfl, ?_⟩, by simpa only [he] using hwp⟩
      exact hw.2.elim (fun e => Or.inl (Option.some.inj (h.symm.trans e)))
        (fun e => Or.inr (Option.some.inj (h.symm.trans e)))
  avoid := fun u _ v _ h w _ hv =>
    (d.avoid (some u) trivial (some v) trivial h (some w) trivial hv).imp Option.some.inj Option.some.inj

/-- Removing a hub from a plane drawing exposes a replacement disc whose
only contacts with the retained graph are the labelled former neighbours. -/
theorem plane_tapered_disc_at_hub [Finite V] {X : Set V}
    (d : PlaneEmbedding (addExteriorVertex G X) univ) :
    ∃ (out : PlaneEmbedding G univ) (Δ : Set ℂ), IsClosedDisc Δ ∧
      (∀ v, out.pt v = d.pt (some v)) ∧ (∀ u v, out.line u v = d.line (some u) (some v)) ∧
      d.pt none ∈ discInt Δ ∧ Δ ∩ out.U = out.pt '' X ∧ discBd Δ ∩ out.U = out.pt '' X := by
  classical
  let H := addExteriorVertex G X
  let out := omitHub d
  let a := d.pt none
  let L (v : X) := d.line none (some v.val)
  let b (v : X) := out.pt v.val
  have hL (v : X) : IsLineWithEnds (L v) a (b v) := d.isLine _ trivial _ trivial v.2
  have ha : a ∉ out.U := by
    rintro (⟨v, _, hv⟩ | hv)
    · exact Option.some_ne_none _ (d.injOn trivial trivial hv)
    · obtain ⟨u, _, hv⟩ := mem_iUnion₂.1 hv
      obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hv
      obtain ⟨e, hv⟩ := mem_iUnion.1 hv
      have hadj : H.Adj (some u) (some v) := e
      have h := d.avoid (some u) trivial (some v) trivial hadj none trivial hv
      exact h.elim (fun h => Option.some_ne_none _ h.symm) (fun h => Option.some_ne_none _ h.symm)
  have contact (v : X) : L v ∩ out.U ⊆ {b v} := by
    rintro z ⟨hz, ⟨w, _, rfl⟩ | hw⟩
    · rcases d.avoid none trivial (some v.val) trivial v.2 (some w) trivial hz with h | h
      · exact (Option.some_ne_none _ h).elim
      · exact congrArg out.pt (Option.some.inj h)
    · obtain ⟨u, _, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨y, _, hw⟩ := mem_iUnion₂.1 hw
      obtain ⟨e, hw⟩ := mem_iUnion.1 hw
      have hadj : H.Adj (some u) (some y) := e
      have hne : s(none, some v.val) ≠ s(some u, some y) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
        all_goals contradiction
      obtain ⟨w, hw, hwp⟩ := d.inter none trivial (some v.val) trivial
        (some u) trivial (some y) trivial v.2 hadj hne ⟨hz, hw⟩
      rcases hw.1 with rfl | rfl
      · exact (hw.2.elim (fun h => Option.some_ne_none _ h.symm)
          (fun h => Option.some_ne_none _ h.symm)).elim
      · exact hwp.symm
  have disj : Pairwise fun u v : X => L u ∩ L v ⊆ ({a} : Set ℂ) := by
    intro u v huv z hz
    have hne : s(none, some u.val) ≠ s(none, some v.val) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
      · exact huv (Subtype.ext (Option.some.inj h))
      · contradiction
    obtain ⟨w, hw, hwp⟩ := d.inter none trivial (some u.val) trivial
      none trivial (some v.val) trivial u.2 v.2 hne hz
    rcases hw.1 with rfl | rfl
    · exact hwp.symm
    · rcases hw.2 with h | h
      · contradiction
      · exact (huv (Subtype.ext (Option.some.inj h))).elim
  let T := OnePoint EuclideanPlane
  have hS : IsClosedSurface T := (GraphMinor.GM11.IsSphere.isClosedSurface
    (show IsSphere T from ⟨Homeomorph.refl _⟩)).1
  let Z : Set T := sph '' out.U ∪ {OnePoint.infty}
  have hZ : IsClosed Z := (out.isCompact_U.image isOpenEmbedding_sph.continuous).isClosed.union isClosed_singleton
  have hSa : sph a ∉ Z := by
    rintro (⟨u, hu, h⟩ | h)
    · exact ha (isOpenEmbedding_sph.injective h ▸ hu)
    · exact sph_ne_infty a h
  have hSL v : IsLineWithEnds (sph '' L v) (sph a) (sph (b v)) := by
    obtain ⟨k, hk, hr, h0, h1⟩ := (hL v).exists_arc
    have h : IsArcMap (sph ∘ k) := ⟨isOpenEmbedding_sph.continuous.comp hk.1,
      isOpenEmbedding_sph.injective.comp hk.2⟩
    simpa only [range_comp, hr, Function.comp_apply, h0, h1] using h.isLineWithEnds
  have hSb (v : X) : sph (b v) ∈ Z := Or.inl (mem_image_of_mem sph (out.pt_mem_U (mem_univ _)))
  have hSZ (v : X) : (sph '' L v) ∩ Z ⊆ {sph (b v)} := by
    rintro z ⟨⟨u, hu, rfl⟩, ⟨w, hw, he⟩ | he⟩
    · have h : w = u := isOpenEmbedding_sph.injective he
      subst w
      exact congrArg sph (contact v ⟨hu, hw⟩ : u = b v)
    · exact (sph_ne_infty u he).elim
  have hSd : Pairwise fun u v : X => (sph '' L u) ∩ (sph '' L v) ⊆ {sph a} := by
    intro u v huv z
    rintro ⟨⟨l, hl, rfl⟩, r, hr, he⟩
    have hre := isOpenEmbedding_sph.injective he
    subst r
    exact congrArg sph (disj huv ⟨hl, hr⟩ : l = a)
  obtain ⟨D, hD, haD, _, hDZ, hDB⟩ := tapered_disc_around_star hS hZ hSa
    (fun v => sph '' L v) (sph ∘ b) hSL hSb hSZ hSd
  have hinf : (OnePoint.infty : T) ∉ D := fun h => by
    obtain ⟨v, hv⟩ := hDZ ▸ (show OnePoint.infty ∈ D ∩ Z from ⟨h, Or.inr rfl⟩)
    exact sph_ne_infty (b v) hv
  have hDplane : D ⊆ range sph := by
    intro z hz
    rcases eq_infty_or_sph z with rfl | ⟨y, hy⟩
    · exact (hinf hz).elim
    · exact ⟨y, hy.symm⟩
  obtain ⟨k, hk, hks⟩ := exists_inv_of_isEmbedding isOpenEmbedding_sph.isEmbedding
  have hki : InjOn k (range sph) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
    rw [hks, hks] at he
    exact congrArg sph he
  obtain ⟨hΔ, hfront⟩ := hD.image_injOn (hk.mono hDplane) (hki.mono hDplane)
  have hmark : range b = out.pt '' X := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hK {R : Set T} (hR : R ⊆ D) (hEq : R ∩ Z = range (sph ∘ b)) :
      (k '' R) ∩ out.U = range b := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have hsp : sph (k w) = w := by
        obtain ⟨u, rfl⟩ := hDplane (hR hw)
        rw [hks]
      have h : w ∈ R ∩ Z := ⟨hw, Or.inl ⟨k w, hz, hsp⟩⟩
      rw [hEq] at h
      obtain ⟨v, he⟩ := h
      exact ⟨v, (hks (b v)).symm.trans (congrArg k he)⟩
    · rintro ⟨v, rfl⟩
      have h : sph (b v) ∈ R ∩ Z := hEq.symm ▸ mem_range_self v
      exact ⟨⟨_, h.1, hks _⟩, out.pt_mem_U (mem_univ _)⟩
  refine ⟨out, k '' D, hΔ, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · refine ⟨⟨_, haD.1, hks a⟩, ?_⟩
    rw [hfront]
    rintro ⟨w, hw, he⟩
    have h : w = sph a := hki (hDplane (discBd_subset _ hw)) (mem_range_self a)
      (he.trans (hks a).symm)
    exact haD.2 (h ▸ hw)
  · rw [← hmark]
    exact hK Subset.rfl hDZ
  · rw [← hmark, hfront]
    exact hK (discBd_subset _) hDB

end Paper2.HighTangle
