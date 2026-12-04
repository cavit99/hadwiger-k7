module

public import Paper2.ClawExteriorFan
public import Paper2.ExtKNTW18.PoorRuralCaps
public import GraphMinor.HP25.Gap43Rural
import GraphMinor.Crossing.PlanarEuler
import GraphMinor.GM02.Separation
import GraphMinor.GM09.Basic
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.RuralExtend
import GraphMinor.GM09.Section6
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import GraphMinor.Surface.OpenDisc

@[expose] public section

open Set Function Relation Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09
open GraphMinor.HP25

namespace Paper2.ExtKNTW18

variable {V E : Type}

/-- Add links between consecutive marked vertices and one exterior vertex incident with every mark. -/
theorem planar_exterior_fan_of_rural_with_boundary_edges
    {C : Society V E} (hr : C.IsRuralSociety) (h3 : 3 ≤ C.Ω.bar.ncard)
    {K : SimpleGraph V(C.G)}
    (hadj : ∀ x y, K.Adj x y → C.G.toSimpleGraph.Adj x y ∨
      IsConsec C.Ω x y ∨ IsConsec C.Ω y x) :
    IsPlanar (ClawAugmentation.exteriorFan K {x | x.val ∈ C.Ω.bar}) := by
  classical
  let : Finite V(C.G) := C.finite_V
  obtain ⟨_, _, _, hrur⟩ := hr
  obtain ⟨P, hclean, _, _⟩ := hrur.exists_clean
  let Γ := P.Γ
  let B := subBd P.Δ
  let ν := vertexPt Γ
  obtain ⟨φ, -, hφ⟩ := P.agrees_Δ
  have hνV : ∀ {v}, v ∈ V(C.G) → graphDrawingVertexSet Γ v = {ν v} :=
    fun hv => vertexSet_eq_vertexPt Γ hv
  have hνB : ∀ v ∈ C.Ω.bar, ν v ∈ B := fun v hv =>
    hφ.1 v hv (by rw [hνV (C.bar_subset hv)]; rfl)
  have hinj : InjOn ν V(C.G) := vertexPt_injOn Γ
  have hag : ∀ v₁ v₂ v₃ : V, C.Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ (t₁ t₂ t₃ : ℝ), t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ (Circle.exp t₁)).1 = ν v₁ ∧ (φ (Circle.exp t₂)).1 = ν v₂ ∧
          (φ (Circle.exp t₃)).1 = ν v₃ := by
    intro v₁ v₂ v₃ hcw
    obtain ⟨t₁, t₂, t₃, h1, h2, h3, m₁, m₂, m₃⟩ := hφ.2 v₁ v₂ v₃ hcw
    have hb := hcw.2.1
    rw [hνV (C.bar_subset (hb v₁ (by simp)))] at m₁
    rw [hνV (C.bar_subset (hb v₂ (by simp)))] at m₂
    rw [hνV (C.bar_subset (hb v₃ (by simp)))] at m₃
    exact ⟨t₁, t₂, t₃, h1, h2, h3, mem_singleton_iff.mp m₁, mem_singleton_iff.mp m₂,
      mem_singleton_iff.mp m₃⟩
  have hUB : ∀ p ∈ Γ.drawing.U, p ∈ B → ∃ v ∈ C.Ω.bar, p = ν v := by
    intro p hpU hpB
    have : p ∈ ⋃ v ∈ C.Ω.bar, graphDrawingVertexSet Γ v := hclean ▸ ⟨hpU, hpB⟩
    obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp this
    rw [hνV (C.bar_subset hv)] at hpv
    exact ⟨v, hv, hpv⟩
  have harc : ∀ u w, ∃ I : Set EuclideanPlane, IsConsec C.Ω u w →
      IsBdArc B I (ν u) (ν w) ∧ ∀ v ∈ C.Ω.bar, ν v ∉ I := by
    intro u w
    by_cases h : IsConsec C.Ω u w
    · obtain ⟨I, hI⟩ := exists_bdArc φ (hinj.mono C.bar_subset) hνB hag h
      exact ⟨I, fun _ => hI⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose I hI using harc
  have hIfree {a b : V} (h : IsConsec C.Ω a b) {p : EuclideanPlane} (hp : p ∈ I a b) :
      p ∈ B ∧ p ∉ Γ.drawing.U := by
    refine ⟨((hI a b h).1.sub hp).1, fun hpU => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hUB p hpU ((hI a b h).1.sub hp).1
    exact (hI a b h).2 v hv hp
  have hνU : ∀ t ∈ V(C.G), ν t ∈ Γ.drawing.U := fun t ht => vertexPt_mem_U Γ ht
  have hνVd : ∀ t ∈ V(C.G), ν t ∈ Γ.drawing.V := fun t ht => by
    change vertexPt Γ t ∈ Γ.drawing.V
    rw [← vertexEquiv_eq_vertexPt Γ ⟨t, ht⟩]
    exact (Γ.iso.vertexEquiv ⟨t, ht⟩).2
  have hsedge : ∀ e : C.G.toSimpleGraph.edgeSet, ∃ f : E(C.G),
      ∀ x y : V(C.G), C.G.IsLink f x y ↔ e.val = s(x,y) := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hadj : C.G.toSimpleGraph.Adj x y := he
      obtain ⟨f, hf⟩ := hadj.2
      refine ⟨⟨f, hf.edge_mem⟩, fun a b => ⟨?_, ?_⟩⟩
      · intro hab
        rcases hf.eq_and_eq_or_eq_and_eq hab with h | h
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
      · intro hab
        rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hf
        · exact hf.symm
  choose f hf using hsedge
  let J₀ : V(C.G) → V(C.G) → Set EuclideanPlane := fun u v =>
    if h : C.G.toSimpleGraph.Adj u v then graphDrawingEdgeSet Γ (f ⟨s(u,v), h⟩).val else ∅
  have hJ₀comm (u v : V(C.G)) : J₀ u v = J₀ v u := by
    have hs (h : C.G.toSimpleGraph.Adj u v) :
        (⟨s(u,v), h⟩ : C.G.toSimpleGraph.edgeSet) = ⟨s(v,u), h.symm⟩ :=
      Subtype.ext Sym2.eq_swap
    by_cases h : C.G.toSimpleGraph.Adj u v
    · simp only [J₀, dite_eq_left h, dite_eq_left h.symm, hs h]
    · have h' : ¬ C.G.toSimpleGraph.Adj v u := fun h' => h h'.symm
      simp only [J₀, dite_eq_right h, dite_eq_right h']
  let J : V(C.G) → V(C.G) → Set EuclideanPlane := fun u v =>
    if IsConsec C.Ω u v then I u v else if IsConsec C.Ω v u then I v u else J₀ u v
  have hJcomm (u v : V(C.G)) : J u v = J v u := by
    by_cases h : IsConsec C.Ω u v
    · simp only [J, h, h.not_swap h3, ↓reduceIte]
    by_cases h' : IsConsec C.Ω v u
    · simp only [J, h, h', ↓reduceIte]
    simp only [J, h, h', ↓reduceIte, hJ₀comm u v]
  have hkind (u v : V(C.G)) (h : K.Adj u v) :
      (∃ a b, IsConsec C.Ω a b ∧ s(a,b) = s(u.val,v.val) ∧ J u v = I a b) ∨
      (∃ e, C.G.IsLink e u v ∧ J u v = graphDrawingEdgeSet Γ e) := by
    by_cases h1 : IsConsec C.Ω u v
    · exact Or.inl ⟨u, v, h1, rfl, by simp only [J, h1, ↓reduceIte]⟩
    by_cases h2 : IsConsec C.Ω v u
    · exact Or.inl ⟨v, u, h2, Sym2.eq_swap, by simp only [J, h1, h2, ↓reduceIte]⟩
    have h' := (hadj u v h).resolve_right (fun h => h.elim h1 h2)
    exact Or.inr ⟨_, (hf ⟨s(u,v), h'⟩ u v).mpr rfl, by simp only [J, h1, h2, ↓reduceIte, J₀, h', dite_eq_left]⟩
  let L (u v : V(C.G)) := J u v ∪ {ν u, ν v}
  have hJline (u v : V(C.G)) (h : K.Adj u v) : IsLineWithEnds (L u v) (ν u) (ν v) := by
    rcases hkind u v h with ⟨a, b, hab, he, hJ'⟩ | ⟨e, he, hJ'⟩
    · change IsLineWithEnds (J u v ∪ _) _ _
      rw [hJ']
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hI _ _ hab).1.line
      · rw [pair_comm]
        exact (hI _ _ hab).1.line.symm
    · have heq : L u v = closure (graphDrawingEdgeSet Γ e) := by
        change J u v ∪ _ = _
        rw [hJ']
        refine subset_antisymm (union_subset subset_closure ?_) (closure_link_subset Γ he)
        have hcl := (closure_inter_V_of_isLink Γ he).2
        intro p hp
        have : p ∈ closure (graphDrawingEdgeSet Γ e) ∩ Γ.drawing.V := hcl ▸ hp
        exact this.1
      rw [heq]
      exact isLineWithEnds_closure_link Γ he (fun h' => h.ne (Subtype.ext h'))
  have hJU (u v : V(C.G)) (h : K.Adj u v) : J u v ⊆ P.Δ := by
    rcases hkind u v h with ⟨a, b, hab, _, hJ'⟩ | ⟨e, he, hJ'⟩
    · rw [hJ']
      intro p hp
      exact subBd_subset_of_isClosed P.isClosedDisc_Δ.isCompact.isClosed (hIfree hab hp).1
    · rw [hJ']
      exact fun p hp => (P.U_subset ((graphDrawingEdgeSet_subset_sdiff_V Γ he.edge_mem hp).1)).1
  have hJavoid (u v : V(C.G)) (h : K.Adj u v) (x : V(C.G)) : ν x ∉ J u v := by
    rcases hkind u v h with ⟨a, b, hab, _, hJ'⟩ | ⟨e, he, hJ'⟩
    · rw [hJ']
      exact fun hp => (hIfree hab hp).2 (hνU x x.property)
    · rw [hJ']
      exact fun hp => ((graphDrawingEdgeSet_subset_sdiff_V Γ he.edge_mem hp).2) (hνVd x x.property)
  have hJdisj (u v u' v' : V(C.G)) (h : K.Adj u v) (h' : K.Adj u' v')
      (hne : s(u,v) ≠ s(u',v')) : Disjoint (J u v) (J u' v') := by
    have hne' : s(u.val,v.val) ≠ s(u'.val,v'.val) := by
      intro he
      apply hne
      rcases Sym2.eq_iff.mp he with h | h
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
    rcases hkind u v h with ⟨a,b,hab,hs,hJ'⟩ | ⟨e,he,hJ'⟩ <;>
      rcases hkind u' v' h' with ⟨a',b',hab',hs',hJ''⟩ | ⟨e',he',hJ''⟩ <;>
      rw [hJ',hJ'']
    · by_contra hd
      rw [Set.not_disjoint_iff_nonempty_inter] at hd
      have hP : ∀ q ∈ ν '' C.Ω.bar, q ∉ I a b := by
        rintro _ ⟨t, ht, rfl⟩
        exact (hI a b hab).2 t ht
      have hP' : ∀ q ∈ ν '' C.Ω.bar, q ∉ I a' b' := by
        rintro _ ⟨t, ht, rfl⟩
        exact (hI a' b' hab').2 t ht
      have hne'₀ : ν a' ≠ ν b' := fun h => hab'.2.2.1 (hinj (C.bar_subset hab'.1)
        (C.bar_subset hab'.2.1) h)
      have h1 := eq_of_bdArc_meet (hI a b hab).1 (hI a' b' hab').1 hne'₀ hP hP'
        (mem_image_of_mem ν hab.1) (mem_image_of_mem ν hab.2.1) (mem_image_of_mem ν hab'.1) hd
      have h2 := eq_of_bdArc_meet (hI a b hab).1 (hI a' b' hab').1.symm hne'₀.symm hP hP'
        (mem_image_of_mem ν hab.1) (mem_image_of_mem ν hab.2.1) (mem_image_of_mem ν hab'.2.1) hd
      have hi := hinj.mono C.bar_subset
      have h1 : a' = a ∨ a' = b := h1.imp (hi hab'.1 hab.1) (hi hab'.1 hab.2.1)
      have h2 : b' = a ∨ b' = b := h2.imp (hi hab'.2.1 hab.1) (hi hab'.2.1 hab.2.1)
      have hq : s(a,b) = s(a',b') := by
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hab'.2.2.1 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab'.2.2.1 rfl).elim
      exact hne' (hs.symm.trans (hq.trans hs'))
    · exact Set.disjoint_left.mpr fun p hp hp' => (hIfree hab hp).2
        (graphDrawingEdgeSet_subset_sdiff_V Γ he'.edge_mem hp').1
    · exact Set.disjoint_left.mpr fun p hp hp' => (hIfree hab' hp').2
        (graphDrawingEdgeSet_subset_sdiff_V Γ he.edge_mem hp).1
    · have hee : e ≠ e' := by
        rintro rfl
        exact hne' (Sym2.eq_iff.mpr (he.eq_and_eq_or_eq_and_eq he'))
      have hd := closure_link_inter Γ he he' hee
      refine Set.disjoint_left.mpr fun p hp hp' => ?_
      have hends := (hd ⟨subset_closure hp, subset_closure hp'⟩).1
      rcases hends with rfl | rfl
      · exact (graphDrawingEdgeSet_subset_sdiff_V Γ he.edge_mem hp).2 (hνVd u u.property)
      · exact (graphDrawingEdgeSet_subset_sdiff_V Γ he.edge_mem hp).2 (hνVd v v.property)
  let ι : EuclideanPlane → ℂ := complexPlane.symm
  have hιinj : Injective ι := complexPlane.symm.injective
  have hιc : Continuous ι := complexPlane.symm.continuous
  let D := ι '' P.Δ
  let F := ι '' B
  have hF : Nonempty (Circle ≃ₜ F) :=
    IsOArc.image ⟨φ⟩ hιc.continuousOn complexPlane.continuous.continuousOn
      (fun x _ => complexPlane.apply_symm_apply x)
  have hD := IsClosedDisc.image P.isClosedDisc_Δ (f := ι) (f' := complexPlane)
    hιc.continuousOn complexPlane.continuous.continuousOn (fun x _ => complexPlane.apply_symm_apply x)
  have hDF : D = closedInner F :=
    eq_closedInner_of_discBd hF hD.1 (by
      rw [hD.2]
      change ι '' discBd P.Δ = ι '' subBd P.Δ
      rw [subBd_eq_discBd_plane P.isClosedDisc_Δ])
  obtain ⟨fF⟩ := hF
  obtain ⟨o⟩ := oArc_sphere
  obtain ⟨h, k, hm, -⟩ := exists_bdMatch (o.symm.trans fF)
  obtain ⟨g, hg⟩ := exists_homeomorph_of_bdMatch ⟨fF⟩ hm
  have hgF : g '' Metric.sphere 0 1 = F := by rw [image_congr hg]; exact hm.image_eq
  have hgD : g '' Metric.closedBall 0 1 = D := hDF.symm ▸ image_closedBall_of_homeomorph g ⟨fF⟩ hgF
  let ψ : EuclideanPlane → ℂ := g.symm ∘ ι
  have hψinj : Injective ψ := g.symm.injective.comp hιinj
  have hψc : Continuous ψ := g.symm.continuous.comp hιc
  have hψΔ {p : EuclideanPlane} (hp : p ∈ P.Δ) : ‖ψ p‖ ≤ 1 := by
    have hp' : ι p ∈ D := mem_image_of_mem _ hp
    rw [← hgD] at hp'
    obtain ⟨q, hq, heq⟩ := hp'
    have hq' : ψ p = q := by change g.symm (ι p) = q; rw [← heq, g.symm_apply_apply]
    exact hq'.symm ▸ mem_closedBall_zero_iff.mp hq
  have hψB {p : EuclideanPlane} (hp : p ∈ B) : ‖ψ p‖ = 1 := by
    have hp' : ι p ∈ F := mem_image_of_mem _ hp
    rw [← hgF] at hp'
    obtain ⟨q, hq, heq⟩ := hp'
    have hq' : ψ p = q := by change g.symm (ι p) = q; rw [← heq, g.symm_apply_apply]
    exact hq'.symm ▸ mem_sphere_zero_iff_norm.mp hq
  let Femb : PlaneEmbedding K univ :=
    { pt := fun v => ψ (ν v)
      line := fun u v => ψ '' L u v
      finite := Set.toFinite _
      injOn := fun u _ v _ he => Subtype.ext (hinj u.property v.property (hψinj he))
      line_comm := fun u v => by simp only [L, hJcomm u v, pair_comm]
      isLine := fun u _ v _ h =>
        GM09.IsLineWithEnds.image_of_injOn (hJline u v h) hψc.continuousOn hψinj.injOn
      inter := by
        intro u _ v _ u' _ v' _ h1 h2 hne
        rw [← image_inter hψinj]
        rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
        have hends : p ∈ ({ν u, ν v} : Set EuclideanPlane) := by
          rcases hp with h | h
          · rcases hp' with h' | rfl | rfl
            · exact (Set.disjoint_left.mp (hJdisj u v u' v' h1 h2 hne) h h').elim
            · exact (hJavoid u v h1 u' h).elim
            · exact (hJavoid u v h1 v' h).elim
          · exact h
        have hends' : p ∈ ({ν u', ν v'} : Set EuclideanPlane) := by
          rcases hp' with h | h
          · rcases hends with rfl | rfl
            · exact (hJavoid u' v' h2 u h).elim
            · exact (hJavoid u' v' h2 v h).elim
          · exact h
        have heq (x y : V(C.G)) (h : ν x = ν y) : x = y := Subtype.ext (hinj x.property y.property h)
        rcases hends with rfl | rfl <;> rcases hends' with h | h
        · exact ⟨u, ⟨Or.inl rfl, Or.inl (heq u u' h)⟩, rfl⟩
        · exact ⟨u, ⟨Or.inl rfl, Or.inr (heq u v' h)⟩, rfl⟩
        · exact ⟨v, ⟨Or.inr rfl, Or.inl (heq v u' h)⟩, rfl⟩
        · exact ⟨v, ⟨Or.inr rfl, Or.inr (heq v v' h)⟩, rfl⟩
      avoid := by
        intro u _ v _ h w _ hw
        obtain ⟨p, hp, hpw⟩ := hw
        obtain rfl := hψinj hpw
        rcases hp with hp | hp | hp
        · exact (hJavoid u v h w hp).elim
        · exact Or.inl (Subtype.ext (hinj w.property u.property hp))
        · exact Or.inr (Subtype.ext (hinj w.property v.property hp)) }
  refine ClawDrawing.planar_exterior_fan Femb ?_ _ (fun v hv => hψB (hνB v hv))
  intro q hq
  simp only [PlaneEmbedding.U] at hq
  rcases hq with ⟨v, _, rfl⟩ | hq
  · exact hψΔ (P.U_subset (hνU v v.property)).1
  · simp only [mem_iUnion] at hq
    obtain ⟨u, _, v, _, h, p, hp, rfl⟩ := hq
    apply hψΔ
    rcases hp with hp | rfl | rfl
    · exact hJU u v h hp
    · exact (P.U_subset (hνU u u.property)).1
    · exact (P.U_subset (hνU v v.property)).1

/-- Interior degree six and boundary degree two force a link between two
nonexceptional marks of a rural cap. -/
theorem exists_boundary_chord_of_rural_minimum_degrees
    {C : Society V E} (hr : C.IsRuralSociety) (h3 : 3 ≤ C.Ω.bar.ncard)
    (z : V(C.G)) (hz : z.val ∈ C.Ω.bar)
    (hB : ∀ x : V(C.G), x.val ∈ C.Ω.bar → x ≠ z → 2 ≤ (C.G.toSimpleGraph.neighborSet x).ncard)
    (hI : ∀ x : V(C.G), x.val ∉ C.Ω.bar → 6 ≤ (C.G.toSimpleGraph.neighborSet x).ncard) :
    ∃ x y : V(C.G), x.val ∈ C.Ω.bar ∧ y.val ∈ C.Ω.bar ∧ x ≠ z ∧ y ≠ z ∧ C.G.toSimpleGraph.Adj x y := by
  classical
  let J := C.G.toSimpleGraph
  let H := V(C.G)
  let : Finite ↥H := C.finite_V
  let : Fintype ↥H := Fintype.ofFinite ↥H
  let A : Set ↥H := {x | x.val ∈ C.Ω.bar}
  let mark (x : C.Ω.bar) : H := ⟨x, C.bar_subset x.property⟩
  let next (x : C.Ω.bar) : C.Ω.bar := ⟨C.Ω x, C.Ω.bijOn.mapsTo x.property⟩
  let Z : C.Ω.bar := ⟨z, hz⟩
  let edge (x : C.Ω.bar) : Sym2 H := s(mark x, mark (next x))
  have hm_inj : Injective mark := fun x y h => Subtype.ext (congrArg (fun u : ↥H => u.val) h)
  have hm_image : range mark = A := by
    ext x
    exact ⟨fun ⟨y, h⟩ => h ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have ha : A.ncard = C.Ω.bar.ncard := by
    rw [← hm_image, ncard_range_of_injective hm_inj, Nat.card_coe_set_eq]
  have hc (x : C.Ω.bar) : IsConsec C.Ω x (next x) := by
    have hh : C.Ω.FirstHitIn C.Ω.bar x (next x) := ⟨1, le_rfl, by simp [next], (next x).property,
      fun j hj hj' => (by omega : False).elim⟩
    have hne : x.val ≠ (next x).val := by
      intro h
      have hp : ∃ y ∈ C.Ω.bar, y ≠ x.val := by
        by_contra hn
        push Not at hn
        have hlt : C.Ω.bar.ncard ≤ ({x.val} : Set V).ncard :=
          ncard_le_ncard (fun y hy => mem_singleton_iff.mpr (hn y hy)) (finite_singleton _)
        simp at hlt
        omega
      obtain ⟨y, hy, hyx⟩ := hp
      exact C.Ω.not_firstHitIn_self x.property hy hy hyx (h.symm ▸ hh)
    have hd := (C.Ω.firstHitIn_iff_disjoint_interval Subset.rfl x.property (next x).property hne).mp hh
    refine ⟨x.property, (next x).property, hne, Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
    exact Set.disjoint_left.mp hd hy hy.1.1
  have he_inj : Injective edge := by
    intro x y h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hm_inj h.1
    · have h1 := hm_inj h.1
      have h2 := hm_inj h.2
      have hrev := hc y
      rw [← h1, ← h2] at hrev
      exact ((hc x).not_swap h3 hrev).elim
  let R := range edge
  have hrCard : R.ncard = A.ncard := by
    rw [ncard_range_of_injective he_inj, Nat.card_coe_set_eq, ha]
  have hRdiag : Disjoint R Sym2.diagSet := by
    apply Set.disjoint_left.mpr
    rintro p ⟨x, rfl⟩ hp
    exact (hc x).2.2.1 (congrArg (fun u : ↥H => u.val) (Sym2.mk_isDiag_iff.mp hp))
  by_contra hno
  push Not at hno
  have hover : (R ∩ J.edgeSet).ncard ≤ 2 := by
    obtain ⟨w, hw, hwz⟩ := C.Ω.bijOn.surjOn hz
    let W : C.Ω.bar := ⟨w, hw⟩
    have hsub : R ∩ J.edgeSet ⊆ {edge Z, edge W} := by
      rintro _ ⟨⟨x,rfl⟩, hx⟩
      have hx' : J.Adj (mark x) (mark (next x)) := hx
      by_cases h1 : mark x = z
      · exact Or.inl (congrArg edge (hm_inj h1))
      right
      have h2 : mark (next x) = z := by
        by_contra h2
        exact hno _ _ x.property (next x).property h1 h2 hx'
      apply congrArg edge
      apply Subtype.ext
      apply C.Ω.bijOn.injOn x.property hw
      exact (congrArg Subtype.val h2).trans hwz.symm
    exact (ncard_le_ncard hsub (Set.toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))
  have hzero (hz0 : (J.neighborSet z).ncard = 0) : (R ∩ J.edgeSet).ncard = 0 := by
    have hEmpty : R ∩ J.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
      rintro _ ⟨⟨x,rfl⟩, hx⟩
      have hx' : J.Adj (mark x) (mark (next x)) := hx
      have hnone : ¬ ∃ y, J.Adj z y := by
        rintro ⟨y,hy⟩
        exact (not_lt_of_ge (le_of_eq hz0)) ((ncard_pos (Set.toFinite _)).2 ⟨y,hy⟩)
      by_cases h1 : mark x = z
      · exact hnone ⟨_, h1 ▸ hx'⟩
      have h2 : mark (next x) = z := by
        by_contra h2
        exact hno _ _ x.property (next x).property h1 h2 hx'
      exact hnone ⟨_, h2 ▸ hx'.symm⟩)
    rw [hEmpty, ncard_empty]
  let K := J ⊔ SimpleGraph.fromEdgeSet R
  have hK : ∀ x y, K.Adj x y → J.Adj x y ∨ IsConsec C.Ω x y ∨ IsConsec C.Ω y x := by
    intro x y h
    rcases h with h | h
    · exact Or.inl h
    · have hm : s(x,y) ∈ R := ((SimpleGraph.fromEdgeSet_adj R).mp h).1
      obtain ⟨a, ha⟩ := hm
      rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl (hc a))
      · exact Or.inr (Or.inr (hc a))
  have hp := planar_exterior_fan_of_rural_with_boundary_edges hr h3 hK
  let F := ClawAugmentation.exteriorFan K A
  let : DecidableRel F.Adj := Classical.decRel _
  let : DecidableRel J.Adj := Classical.decRel _
  have hFv : Fintype.card (H ⊕ Unit) = H.ncard + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hy := GraphMinor.Crossing.planar_edge_bound_univ hp (by
    have hn := ncard_le_ncard C.bar_subset C.finite_V
    rw [hFv]
    change C.Ω.bar.ncard ≤ H.ncard at hn
    omega)
  change F.edgeFinset.card ≤ _ at hy
  have hy' : edgeCount F ≤ 3 * (H.ncard + 1) - 6 := by
    rw [edgeCount, ncard_eq_toFinset_card', ← hFv]
    exact hy
  rw [show edgeCount F = edgeCount K + A.ncard from ClawAugmentation.exteriorFan_edge_count _ _] at hy'
  have hKe : edgeCount K + (R ∩ J.edgeSet).ncard = edgeCount J + A.ncard := by
    have ht : R \ Sym2.diagSet = R := by
      exact subset_antisymm sdiff_subset (fun e he => ⟨he, fun hd => Set.disjoint_left.mp hRdiag he hd⟩)
    rw [edgeCount, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
      ht, Set.inter_comm R]
    rw [← hrCard]
    exact ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _)
  have hs (v : H) : J.degree v = (J.neighborSet v).ncard := by
    rw [SimpleGraph.degree, ← ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  have hsum : 6 * Aᶜ.ncard + 2 * A.ncard - 2 + (J.neighborSet z).ncard ≤ 2 * edgeCount J := by
    let T := Aᶜ.toFinset
    let U := (A \ {z}).toFinset
    have hd : Disjoint T U := by
      rw [Set.disjoint_toFinset]
      exact Set.disjoint_left.mpr fun x hx hy => hx hy.1
    have hd' : Disjoint (T ∪ U) {z} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      simp [T, U, A, hz]
    have hparts : T ∪ U ∪ {z} = Finset.univ := by
      ext x
      simp only [T, U, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, Set.mem_toFinset,
        Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, iff_true]
      tauto
    have ht : 6 * Aᶜ.ncard ≤ ∑ v ∈ T, J.degree v := by
      calc
        6 * Aᶜ.ncard = ∑ _v ∈ T, 6 := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
          congr 1
          exact ncard_eq_toFinset_card' _
        _ ≤ _ := Finset.sum_le_sum fun v hv =>
          (hs v).symm ▸ hI v (Set.mem_toFinset.mp hv)
    have hu : 2 * (A \ {z}).ncard ≤ ∑ v ∈ U, J.degree v := by
      calc
        2 * (A \ {z}).ncard = ∑ _v ∈ U, 2 := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
          congr 1
          exact ncard_eq_toFinset_card' _
        _ ≤ _ := Finset.sum_le_sum fun v hv =>
          (hs v).symm ▸ hB v (Set.mem_toFinset.mp hv).1 (Set.mem_toFinset.mp hv).2
    have hAz : (A \ {z}).ncard + 1 = A.ncard := by
      simpa using (ncard_sdiff_add_ncard_of_subset (show ({z} : Set H) ⊆ A from singleton_subset_iff.mpr hz))
    have hdegs := SimpleGraph.sum_degrees_eq_twice_card_edges J
    rw [← hparts, Finset.sum_union hd', Finset.sum_union hd, Finset.sum_singleton, hs z] at hdegs
    have he : J.edgeFinset.card = edgeCount J := by
      rw [edgeCount, ncard_eq_toFinset_card']
      rfl
    rw [he] at hdegs
    omega
  have hsize : Aᶜ.ncard + A.ncard = H.ncard := by
    rw [← Nat.card_coe_set_eq H]
    exact ncard_compl_add_ncard A
  by_cases hz0 : (J.neighborSet z).ncard = 0
  · have hnil := hzero hz0
    have hn := ncard_le_ncard C.bar_subset C.finite_V
    change C.Ω.bar.ncard ≤ H.ncard at hn
    omega
  · have hn := ncard_le_ncard C.bar_subset C.finite_V
    change C.Ω.bar.ncard ≤ H.ncard at hn
    omega

/-- Rurality restricts to a subgraph with the induced old boundary order. -/
theorem ruralSubgraph_of_rural {C W : Society V E} (hr : C.IsRuralSociety) (hW : W.G ≤ C.G)
    (hΩ : C.Ω.IsRestriction V(W.G) W.Ω) : W.IsRuralSociety := by
  obtain ⟨Ω₀, h₀, h₀empty, hr⟩ := hr
  obtain ⟨Γ, Δ, Δ₀, hΔ, hΔ₀, hU, hb, hb₀, ⟨φ, hφ, hag⟩, hi⟩ := hr
  obtain ⟨Γ', _, hU', _, _, hv, _, _⟩ := GM09.GraphDrawing.ofSubgraph Γ hW
  have h₀' : Ω₀.bar ⊆ V(W.G) := by rw [h₀empty]; exact empty_subset _
  let N : Neighborhood V E := ⟨W.G, W.Ω, Ω₀, W.finite_V, W.finite_E, W.bar_subset, h₀'⟩
  refine ⟨Ω₀, h₀', h₀empty, ?_⟩
  refine ⟨Γ', Δ, Δ₀, hΔ, hΔ₀, hU'.trans hU, ?_, ?_, ⟨φ, hφ, ?_⟩, ?_⟩
  · intro v h
    rw [hv v h, hb v (hW.vertexSet_mono h)]
    change (v ∈ C.Ω.bar) ↔ v ∈ W.Ω.bar
    rw [hΩ.1]
    exact ⟨fun h' => ⟨h', h⟩, And.left⟩
  · intro v h
    rw [hv v h]
    exact hb₀ v (hW.vertexSet_mono h)
  · constructor
    · intro v h
      rw [hv v (W.bar_subset h)]
      exact hag.1 v (hΩ.bar_subset h)
    · intro a b c h
      obtain ⟨t₁, t₂, t₃, h1, h2, h3, ha, hb, hc⟩ := hag.2 a b c (hΩ.isClockwise3_iff.mp h).2.2.2
      have hm := h.2.1
      exact ⟨t₁, t₂, t₃, h1, h2, h3,
        (hv a (W.bar_subset (hm a (by simp)))).symm ▸ ha,
        (hv b (W.bar_subset (hm b (by simp)))).symm ▸ hb,
        (hv c (W.bar_subset (hm c (by simp)))).symm ▸ hc⟩
  · rcases hi with h | ⟨hd, f, hf, ha⟩
    · exact Or.inl h
    · refine Or.inr ⟨hd, f, hf, ?_⟩
      simp [DrawingAgreesWithOArcHomeo, h₀empty]
      intro a b c h
      have ha := (h.2.1 a) (by simp)
      rw [h₀empty] at ha
      exact ha.elim

/-- Every nonboundary vertex has six distinct neighbours in a six-connected society. -/
theorem distinctNeighbour_ncard_ge_six {S : Society V E} (hc : S.IsKConnected 6)
    {x : V} (hx : x ∈ V(S.G)) (hxΩ : x ∉ S.Ω.bar) :
    6 ≤ {y | S.G.Adj x y ∧ y ≠ x}.ncard := by
  let B := {y | S.G.Adj x y ∧ y ≠ x}
  let D := (V(S.G) \ B) \ {x}
  have hBG : B ⊆ V(S.G) := fun y hy => hy.1.right_mem
  have hs : ({x} : Set V) ⊆ V(S.G) \ B := singleton_subset_iff.mpr ⟨hx, fun h => h.2 rfl⟩
  have hcover : {x} ∪ D = V(S.G) \ B := union_sdiff_cancel hs
  have hsep : GM02.Separates S.G B {x} D := by
    intro a ha b hb _ _ hreach
    have hax : a = x := ha
    subst a
    have stay {v : V} (h : ReflTransGen (S.G.induce (V(S.G) \ B)).Adj x v) : v = x := by
      induction h with
      | refl => rfl
      | @tail u v _ huv heu =>
        subst u
        by_contra hv
        obtain ⟨e, h, _, hv'⟩ := huv
        exact hv'.2 ⟨⟨e,h⟩,hv⟩
    exact hb.2 (stay hreach)
  obtain ⟨L, R, hLR, hL, hR⟩ := GM02.exists_separation_of_partition hBG hcover hsep
  have hVR : S.Ω.bar ⊆ V(R) := by
    intro v hv
    rw [hR]
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · exact Or.inr ⟨⟨S.bar_subset hv, hvB⟩, fun h => hxΩ (h ▸ hv)⟩
  have hord : V(L) ∩ V(R) = B := by
    rw [hL, hR, ← union_inter_distrib_left]
    simp [D]
  by_contra! hsmall
  apply hc B.ncard hsmall L R
  refine ⟨⟨hLR, hVR⟩, hord ▸ le_rfl, ?_⟩
  intro h
  have hxR : x ∈ V(R) := h ▸ hx
  rw [hR] at hxR
  exact hxR.elim (fun hB => hB.2 rfl) (fun hD => hD.2 rfl)


/-- A rural cap with one boundary attachment has a strict linked truncation
if no edge joins two other marks and a bump avoids the attachment. -/
theorem strict_truncation_of_chordless_rural_boundary_hub_cap
    {S C : Society V E} (hc : S.IsKConnected 6)
    {D : Graph V E} {z : V} (hsep : IsGraphSeparation S.G C.G D) (hr : C.IsRuralSociety)
    (hI : V(C.G) ∩ V(D) = {z}) (hΩ : S.Ω.IsRestriction V(C.G) C.Ω)
    (hz : z ∈ C.Ω.bar)
    (hchord : ∀ x ∈ C.Ω.bar, ∀ y ∈ C.Ω.bar, x ≠ z → y ≠ z → x ≠ y → ¬ C.G.Adj x y)
    {P : Graph V E} {a b : V} (hP : IsBump C P a b) (hpz : z ∉ V(P)) :
    ∃ W I, IsPlanarTruncation S W I ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard := by
  classical
  let B := {v ∈ C.Ω.bar | v ≠ z ∧ ¬ ∃ w, w ≠ v ∧ w ≠ z ∧ C.G.Adj v w}
  let G := deleteVertices C.G B
  have hGC : G ≤ C.G := deleteVertices_le _ _
  let W : Society V E := ⟨G, C.Ω.restrict (C.Ω.bar ∩ V(G)) inter_subset_left,
    C.finite_V.subset hGC.vertexSet_mono, C.finite_E.subset hGC.edgeSet_mono,
    by rw [C.Ω.restrict_bar]; exact inter_subset_right⟩
  have hWV : W.G = G := rfl
  have hWbar : W.Ω.bar = C.Ω.bar ∩ V(W.G) :=
    C.Ω.restrict_bar (show C.Ω.bar ∩ V(G) ⊆ C.Ω.bar from inter_subset_left)
  have hWres : C.Ω.IsRestriction V(W.G) W.Ω := ⟨hWbar,
    (C.Ω.isRestriction_restrict (show C.Ω.bar ∩ V(G) ⊆ C.Ω.bar from inter_subset_left)).2⟩
  have hW : W.IsRuralSociety := ruralSubgraph_of_rural hr hGC hWres
  have hzG : z ∈ V(W.G) := ⟨C.bar_subset hz, fun h => h.2.1 rfl⟩
  have hzW : z ∈ W.Ω.bar := hWbar ▸ ⟨hz, hzG⟩
  have adj_first : ∀ {x y : V}, GraphWalk P x y → x = y ∨ ∃ w, w ≠ x ∧ P.Adj x w := by
    intro x y p
    induction p with
    | nil => exact Or.inl rfl
    | @cons u v w e hl p ih =>
      by_cases h : u = v
      · subst v
        exact ih
      · exact Or.inr ⟨v, fun he => h he.symm, ⟨e, hl⟩⟩
  have hactive {x y : V} (hx : x ∈ V(P)) (hy : y ∈ V(P)) (hne : x ≠ y) : x ∉ B := by
    obtain ⟨p⟩ := hP.1.1.isGraphConnected.2 x hx y hy
    obtain ⟨w, hwn, hw⟩ := (adj_first p).resolve_left hne
    exact fun hxB => hxB.2.2 ⟨w, hwn, fun he => hpz (he ▸ hw.right_mem), hw.mono hP.1.1.le⟩
  have haP := hP.1.1.left_mem
  have hbP := hP.1.1.right_mem
  have haW : a ∈ W.Ω.bar := hWbar ▸ ⟨hP.1.2.2.1, hP.1.1.le.vertexSet_mono haP, hactive haP hbP hP.1.2.1⟩
  have hbW : b ∈ W.Ω.bar := hWbar ▸ ⟨hP.1.2.2.2, hP.1.1.le.vertexSet_mono hbP, hactive hbP haP hP.1.2.1.symm⟩
  have hthird : 3 ≤ W.Ω.bar.ncard := by
    have h := ncard_le_ncard (show ({z,a,b} : Set V) ⊆ W.Ω.bar from by
      rintro _ (rfl | rfl | rfl)
      exacts [hzW, haW, hbW]) W.Ω.finite_bar
    rw [ncard_insert_of_notMem, ncard_pair hP.1.2.1] at h
    · exact h
    · rintro (he | he)
      · exact hpz (he.symm ▸ haP)
      · exact hpz (he.symm ▸ hbP)
  have host_link {v w : V} {e : E} (hv : v ∈ V(C.G)) (hvz : v ≠ z) (he : S.G.IsLink e v w) :
      C.G.IsLink e v w := by
    have heD : e ∉ E(D) := by
      intro h
      have hD := ((hsep.2.1.isLink_iff h).mpr he).left_mem
      exact hvz (show v ∈ ({z} : Set V) from hI ▸ ⟨hv,hD⟩)
    have heC : e ∈ E(C.G) := by
      have heCD : e ∈ E(C.G) ∪ E(D) := hsep.2.2.2.1.symm ▸ he.edge_mem
      exact heCD.resolve_right heD
    exact (hsep.1.isLink_iff heC).mpr he
  have degree_eq (v : V(W.G)) (hvz : v.val ≠ z) :
      (W.G.toSimpleGraph.neighborSet v).ncard = {w | S.G.Adj v w ∧ w ≠ v.val}.ncard := by
    have heq : Subtype.val '' W.G.toSimpleGraph.neighborSet v = {w | S.G.Adj v w ∧ w ≠ v.val} := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hn, e, he⟩ := hy
        exact ⟨⟨e, he.mono (hGC.trans hsep.1)⟩, fun h => hn (Subtype.ext h.symm)⟩
      · rintro ⟨⟨e, he⟩, hne⟩
        have hvC := hGC.vertexSet_mono v.property
        have heC := host_link hvC hvz he
        have hwB : w ∉ B := fun hw => hw.2.2 ⟨v, hne.symm, hvz, ⟨e, heC.symm⟩⟩
        have hvB : v.val ∉ B := v.property.2
        let y : V(W.G) := ⟨w, heC.right_mem, hwB⟩
        exact ⟨y, ⟨fun h => hne (congrArg Subtype.val h.symm),
          e, (deleteVertices_isLink _ _).2 ⟨heC, hvB, hwB⟩⟩, rfl⟩
    rw [← heq, ncard_image_of_injective _ Subtype.val_injective]
  have hdeg_int (v : V(W.G)) (hv : v.val ∉ W.Ω.bar) :
      6 ≤ (W.G.toSimpleGraph.neighborSet v).ncard := by
    have hn : v.val ≠ z := fun h => hv (h.symm ▸ hzW)
    have hvS : v.val ∉ S.Ω.bar := fun hvS => hv (hWbar ▸ ⟨hΩ.1 ▸ ⟨hvS, hGC.vertexSet_mono v.property⟩,
      v.property⟩)
    rw [degree_eq v hn]
    exact distinctNeighbour_ncard_ge_six hc (hsep.1.vertexSet_mono (hGC.vertexSet_mono v.property)) hvS
  by_contra noDescent
  have hdeg_bdy (v : V(W.G)) (hv : v.val ∈ W.Ω.bar) (hn : v ≠ (⟨z,hzG⟩ : V(W.G))) :
      2 ≤ (W.G.toSimpleGraph.neighborSet v).ncard := by
    have hvz : v.val ≠ z := fun h => hn (Subtype.ext h)
    have hvC := (show v.val ∈ C.Ω.bar ∩ V(W.G) from hWbar ▸ hv).1
    have hvS := (show v.val ∈ S.Ω.bar ∩ V(C.G) from hΩ.1 ▸ hvC).1
    rw [degree_eq v hvz]
    by_contra! hlt
    have hvB : v.val ∉ B := v.property.2
    have hvalid : ∃ w, w ≠ v.val ∧ w ≠ z ∧ C.G.Adj v w := by
      by_contra h
      exact hvB ⟨hvC, hvz, h⟩
    obtain ⟨w, hwv, hwz, hw⟩ := hvalid
    have hwS : w ∉ S.Ω.bar := fun h =>
      hchord v hvC w (hΩ.1 ▸ ⟨h,hw.right_mem⟩) hvz hwz hwv.symm hw
    have hfin : {u | S.G.Adj v u ∧ u ≠ v.val}.Finite := S.finite_V.subset (fun _ h => h.1.right_mem)
    have hcard : {u | S.G.Adj v u ∧ u ≠ v.val}.ncard ≤ 1 := by omega
    exact noDescent (exists_strict_linked_truncation_of_boundary_leaf hvS hwS (hw.mono hsep.1)
      (fun u hu hu' => (ncard_le_one_iff hfin).mp hcard ⟨hu,hu'⟩ ⟨hw.mono hsep.1,hwv⟩))
  obtain ⟨x, y, hx, hy, hxn, hyn, hxy, e, he⟩ :=
    exists_boundary_chord_of_rural_minimum_degrees hW hthird ⟨z,hzG⟩ hzW hdeg_bdy hdeg_int
  exact hchord x (hWbar ▸ hx).1 y (hWbar ▸ hy).1 (fun h => hxn (Subtype.ext h))
    (fun h => hyn (Subtype.ext h)) (fun h => hxy (Subtype.ext h)) ⟨e, he.mono hGC⟩

end Paper2.ExtKNTW18
