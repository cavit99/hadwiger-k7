module

public import Paper2.HighTangle.AnnulusQuotient
public import GraphMinor.Surface.CrossCut
import GraphMinor.GM11.PerimeterPull
import GraphMinor.Surface.Collapse
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open Set Topology SimpleGraph GraphMinor.HP25 GraphMinor.Surface

/-- Collapse a plane arc to one point while keeping every other fibre a
singleton. The sphere collapse is put back into plane coordinates by
moving the image of infinity to infinity. -/
theorem plane_surjective_arc_collapse_closed {a : unitInterval → ℂ} (ha : IsArcMap a) :
    ∃ f : ℂ → ℂ, Continuous f ∧ Function.Surjective f ∧ IsClosedMap f ∧ ∀ x y,
      f x = f y ↔ x = y ∨ x ∈ range a ∧ y ∈ range a := by
  let T := OnePoint EuclideanPlane
  have hS : IsClosedSurface T := (GraphMinor.GM11.IsSphere.isClosedSurface
    (show IsSphere T from ⟨Homeomorph.refl _⟩)).1
  let b := sph ∘ a
  have hb : IsArcMap b := ⟨isOpenEmbedding_sph.continuous.comp ha.1,
    isOpenEmbedding_sph.injective.comp ha.2⟩
  obtain ⟨C, w, hC, _, hArc, hOutside, hInj, honto⟩ := exists_collapse hS hb
  have hinf : (OnePoint.infty : T) ∉ range b := by
    rintro ⟨r, hr⟩
    exact sph_ne_infty (a r) hr
  obtain ⟨e, he⟩ := exists_homeomorph_onePoint (C (1, OnePoint.infty))
  obtain ⟨g, hg, hgs⟩ := exists_inv_of_isEmbedding isOpenEmbedding_sph.isEmbedding
  let k (x : ℂ) := e (C (1, sph x))
  have hpre (x : ℂ) : sph x ∈ range b ↔ x ∈ range a := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, isOpenEmbedding_sph.injective ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  have hk (x : ℂ) : k x ∈ range sph := by
    rcases eq_infty_or_sph (k x) with hx | ⟨z, hz⟩
    · exfalso
      have hc : C (1, sph x) = C (1, OnePoint.infty) := e.injective (hx.trans he.symm)
      by_cases h : sph x ∈ range b
      · exact hOutside _ hinf (hc.symm.trans (hArc _ h))
      · exact sph_ne_infty x (hInj h hinf hc)
    · exact ⟨z, hz.symm⟩
  have hkc : Continuous k := e.continuous.comp
    (hC.comp (continuous_const.prodMk isOpenEmbedding_sph.continuous))
  have hkg (x : ℂ) : sph (g (k x)) = k x := by
    obtain ⟨z, hz⟩ := hk x
    rw [← hz, hgs]
  have hsurj : Function.Surjective (g ∘ k) := by
    intro y
    obtain ⟨z, hz⟩ := honto (e.symm (sph y))
    have hzy : e (C (1, z)) = sph y := (congrArg e hz).trans (e.apply_symm_apply _)
    rcases eq_infty_or_sph z with rfl | ⟨x, rfl⟩
    · exact (sph_ne_infty y (hzy.symm.trans he)).elim
    · exact ⟨x, isOpenEmbedding_sph.injective ((hkg x).trans hzy)⟩
  have hclosed : IsClosedMap (g ∘ k) := by
    intro K hK
    let q (z : T) := e (C (1, z))
    have hqc : Continuous q := e.continuous.comp (hC.comp (continuous_const.prodMk continuous_id))
    have hCpl : ((sph '' K) ∪ {(OnePoint.infty : T)})ᶜ = sph '' Kᶜ := by
      ext z
      constructor
      · intro hz
        rcases eq_infty_or_sph z with hh | ⟨x, hx⟩
        · exact (hz (Or.inr hh)).elim
        · exact ⟨x, fun hxK => hz (Or.inl ⟨x, hxK, hx.symm⟩), hx.symm⟩
      · rintro ⟨x, hx, rfl⟩ (⟨y, hy, he⟩ | he)
        · exact hx (isOpenEmbedding_sph.injective he ▸ hy)
        · exact sph_ne_infty x he
    have hClosedSphere : IsClosed ((sph '' K) ∪ {(OnePoint.infty : T)}) :=
      isOpen_compl_iff.1 (hCpl.symm ▸ isOpenEmbedding_sph.isOpenMap _ hK.isOpen_compl)
    have hEq : (g ∘ k) '' K = sph ⁻¹' (q '' ((sph '' K) ∪ {(OnePoint.infty : T)})) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨sph x, Or.inl ⟨x, hx, rfl⟩, (hkg x).symm⟩
      · rintro ⟨z, hz, hzq⟩
        rcases hz with ⟨x, hx, rfl⟩ | hz
        · exact ⟨x, hx, isOpenEmbedding_sph.injective ((hkg x).trans hzq)⟩
        · have hinf : q z = (OnePoint.infty : T) := (mem_singleton_iff.1 hz).symm ▸ he
          exact (sph_ne_infty y (hzq.symm.trans hinf)).elim
    rw [hEq]
    exact ((hClosedSphere.isCompact.image hqc).isClosed).preimage isOpenEmbedding_sph.continuous
  refine ⟨g ∘ k, hg.comp_continuous hkc hk, hsurj, hclosed, fun x y => ⟨?_, ?_⟩⟩
  · intro heq
    have hxy : C (1, sph x) = C (1, sph y) := e.injective (by
      change k x = k y
      rw [← hkg x, ← hkg y]
      exact congrArg sph heq)
    by_cases hx : sph x ∈ range b <;> by_cases hy : sph y ∈ range b
    · exact Or.inr ⟨(hpre x).1 hx, (hpre y).1 hy⟩
    · exact (hOutside _ hy (hxy.symm.trans (hArc _ hx))).elim
    · exact (hOutside _ hx (hxy.trans (hArc _ hy))).elim
    · exact Or.inl (isOpenEmbedding_sph.injective (hInj hx hy hxy))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact congrArg (fun z => g (e z))
        ((hArc _ ((hpre x).2 hx)).trans (hArc _ ((hpre y).2 hy)).symm)

theorem plane_surjective_arc_collapse {a : unitInterval → ℂ} (ha : IsArcMap a) :
    ∃ f : ℂ → ℂ, Continuous f ∧ Function.Surjective f ∧ ∀ x y,
      f x = f y ↔ x = y ∨ x ∈ range a ∧ y ∈ range a := by
  obtain ⟨f, hc, hs, _, hf⟩ := plane_surjective_arc_collapse_closed ha
  exact ⟨f, hc, hs, hf⟩

/-- A plane arc collapse with the prescribed fibres. -/
theorem plane_arc_collapse {a : unitInterval → ℂ} (ha : IsArcMap a) :
    ∃ f : ℂ → ℂ, Continuous f ∧ ∀ x y,
      f x = f y ↔ x = y ∨ x ∈ range a ∧ y ∈ range a := by
  obtain ⟨f, hf, _, hfibre⟩ := plane_surjective_arc_collapse ha
  exact ⟨f, hf, hfibre⟩

/-- Contract a drawn edge, retaining the labelled images of all vertices.
Parallel edges in the quotient are represented by one original edge. -/
theorem planar_edge_quotient_transport_closed {V W : Type} [Finite V] {G : SimpleGraph V}
    (d : PlaneEmbedding G univ) {s t : V} (e : G.Adj s t) (p : V → W)
    (hsurj : Function.Surjective p)
    (hfibre : ∀ x y, p x = p y ↔ x = y ∨ x ∈ ({s, t} : Set V) ∧ y ∈ ({s, t} : Set V)) :
    ∃ (d' : PlaneEmbedding (quotientGraph G p) univ) (f : ℂ → ℂ),
      Continuous f ∧ Function.Surjective f ∧ IsClosedMap f ∧ (∀ x, d'.pt (p x) = f (d.pt x)) ∧
      (∀ x y, f x = f y ↔ x = y ∨ x ∈ d.line s t ∧ y ∈ d.line s t) ∧
      ∀ u v, (quotientGraph G p).Adj u v →
        ∃ a b, p a = u ∧ p b = v ∧ G.Adj a b ∧ d'.line u v = f '' d.line a b := by
  classical
  let K := quotientGraph G p
  let _ : Finite W := Finite.of_surjective p hsurj
  have hst : p s = p t := (hfibre s t).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  have hline := d.isLine s (mem_univ _) t (mem_univ _) e
  obtain ⟨a, ha, haRange, ha₀, ha₁⟩ := hline.exists_arc
  obtain ⟨f, hfc, honto, hclosed, hf⟩ := plane_surjective_arc_collapse_closed ha
  have hf' (x y : ℂ) : f x = f y ↔ x = y ∨ x ∈ d.line s t ∧ y ∈ d.line s t := by
    simpa only [haRange] using hf x y
  have onContracted (x : V) : d.pt x ∈ d.line s t ↔ x ∈ ({s, t} : Set V) := by
    constructor
    · exact d.avoid s (mem_univ _) t (mem_univ _) e x (mem_univ _)
    · rintro (rfl | rfl)
      · exact haRange ▸ ⟨0, ha₀⟩
      · exact haRange ▸ ⟨1, ha₁⟩
  have hfpt (x y : V) : f (d.pt x) = f (d.pt y) ↔ p x = p y := by
    rw [hf', hfibre, onContracted, onContracted]
    exact or_congr (⟨d.injOn (mem_univ _) (mem_univ _), congrArg d.pt⟩) Iff.rfl
  have contacts {u v : V} {z : ℂ} (huv : G.Adj u v) (hne : p u ≠ p v)
      (hz : z ∈ d.line u v) (ht : z ∈ d.line s t) :
      ∃ x ∈ ({u, v} : Set V), x ∈ ({s, t} : Set V) ∧ d.pt x = z := by
    have he : s(u, v) ≠ s(s, t) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne hst
      · exact hne hst.symm
    obtain ⟨x, hx, heq⟩ := d.inter u (mem_univ _) v (mem_univ _) s (mem_univ _)
      t (mem_univ _) huv e he ⟨hz, ht⟩
    exact ⟨x, hx.1, hx.2, heq⟩
  have embeddedLine {u v : V} (huv : G.Adj u v) (hne : p u ≠ p v) :
      IsLineWithEnds (f '' d.line u v) (f (d.pt u)) (f (d.pt v)) := by
    have hinj : InjOn f (d.line u v) := by
      intro x hx y hy hxy
      rcases (hf' x y).1 hxy with he | ⟨hxC, hyC⟩
      · exact he
      · obtain ⟨a, ha, _, rfl⟩ := contacts huv hne hx hxC
        obtain ⟨b, hb, _, rfl⟩ := contacts huv hne hy hyC
        have hab := (hfpt a b).1 hxy
        rcases ha with (rfl | rfl) <;> rcases hb with (rfl | rfl)
        · rfl
        · exact (hne hab).elim
        · exact (hne hab.symm).elim
        · rfl
    obtain ⟨r, hr, hR, h0, h1⟩ := (d.isLine u (mem_univ _) v (mem_univ _) huv).exists_arc
    have hm (τ : unitInterval) : r τ ∈ d.line u v := hR ▸ mem_range_self τ
    have hfr : IsArcMap (f ∘ r) := ⟨hfc.comp hr.1, fun a b h => hr.2 (hinj (hm a) (hm b) h)⟩
    simpa only [range_comp, hR, Function.comp_apply, h0, h1] using hfr.isLineWithEnds
  have incident {u v w : V} {z : ℂ} (huv : G.Adj u v) (hne : p u ≠ p v)
      (hz : z ∈ d.line u v) (hw : f (d.pt w) = f z) : p w ∈ ({p u, p v} : Set W) := by
    rcases (hf' (d.pt w) z).1 hw with he | ⟨_, hzC⟩
    · rcases d.avoid u (mem_univ _) v (mem_univ _) huv w (mem_univ _) (he ▸ hz) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨a, ha, _, rfl⟩ := contacts huv hne hz hzC
      exact ((hfpt w a).1 hw).symm ▸ (show p a ∈ ({p u, p v} : Set W) from
        ha.elim (fun h => Or.inl (congrArg p h)) (fun h => Or.inr (congrArg p h)))
  have edgeRep (e' : Sym2 W) (he : e' ∈ K.edgeSet) :
      ∃ a b : V, G.Adj a b ∧ s(p a, p b) = e' := by
    induction e' using Sym2.inductionOn with
    | hf u v =>
      obtain ⟨_, a, b, ha, hb, hab⟩ := K.mem_edgeSet.1 he
      exact ⟨a, b, hab, by rw [ha, hb]⟩
  choose us vs hRep using fun e' : K.edgeSet => edgeRep e'.val e'.2
  let line (u v : W) := if h : K.Adj u v then
    f '' d.line (us ⟨s(u, v), h⟩) (vs ⟨s(u, v), h⟩) else ∅
  have rep {u v : W} (h : K.Adj u v) :
      ∃ a b, p a = u ∧ p b = v ∧ G.Adj a b ∧ line u v = f '' d.line a b := by
    let e' : K.edgeSet := ⟨s(u, v), h⟩
    obtain ⟨hab, he⟩ := hRep e'
    rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨us e', vs e', ha, hb, hab, dite_eq_left h⟩
    · exact ⟨vs e', us e', hb, ha, hab.symm, (dite_eq_left h).trans
        (congrArg (fun U : Set ℂ => f '' U) (d.line_comm ..))⟩
  let root : W → V := Function.surjInv hsurj
  have hroot (v : W) : p (root v) = v := Function.rightInverse_surjInv hsurj v
  let pt (u : W) := f (d.pt (root u))
  have hpt (x : V) : pt (p x) = f (d.pt x) := (hfpt _ _).2 (hroot (p x))
  refine ⟨{
    pt := pt
    line := line
    finite := Set.finite_univ
    injOn := fun u _ v _ h => (hroot u).symm.trans (((hfpt _ _).1 h).trans (hroot v))
    line_comm := ?_
    isLine := ?_
    inter := ?_
    avoid := ?_ }, f, hfc, honto, hclosed, hpt, hf', fun _ _ h => rep h⟩
  · intro u v
    by_cases h : K.Adj u v
    · have he : (⟨s(u, v), h⟩ : K.edgeSet) = ⟨s(v, u), h.symm⟩ := Subtype.ext Sym2.eq_swap
      simp only [line, dite_eq_left h, dite_eq_left h.symm, he]
    · simp only [line, dite_eq_right h, dite_eq_right (fun he : K.Adj v u => h he.symm)]
  · intro u _ v _ h
    obtain ⟨a, b, ha, hb, hab, hl⟩ := rep h
    rw [hl, ← ha, ← hb, hpt, hpt]
    exact embeddedLine hab (ha.symm ▸ hb.symm ▸ h.ne)
  · intro u _ v _ x _ y _ euv exy en z hz
    obtain ⟨a, b, ha, hb, eab, hl⟩ := rep euv
    obtain ⟨c, d', hc, hd, ecd, hr⟩ := rep exy
    rw [hl, hr] at hz
    obtain ⟨⟨l, hl, rfl⟩, r, hr, heq⟩ := hz
    have hne : s(a, b) ≠ s(c, d') := fun h => en (by
      simpa only [Sym2.map_mk, ha, hb, hc, hd] using congrArg (Sym2.map p) h)
    have hIn {w : V} (hw : d.pt w = l) (hwA : w ∈ ({a, b} : Set V)) :
        f l ∈ pt '' ({u, v} ∩ {x, y}) := by
      have hov : f (d.pt w) = f r := (congrArg f hw).trans heq.symm
      have hwB := incident ecd (hc.symm ▸ hd.symm ▸ exy.ne) hr hov
      refine ⟨p w, ⟨?_, ?_⟩, (hpt w).trans (congrArg f hw)⟩
      · exact hwA.elim (fun h => Or.inl ((congrArg p h).trans ha))
          (fun h => Or.inr ((congrArg p h).trans hb))
      · simpa only [hc, hd] using hwB
    rcases (hf' r l).1 heq with rfl | ⟨_, hlC⟩
    · obtain ⟨w, hw, hw'⟩ := d.inter a (mem_univ _) b (mem_univ _) c (mem_univ _)
        d' (mem_univ _) eab ecd hne ⟨hl, hr⟩
      exact hIn hw' hw.1
    · obtain ⟨w, hw, _, hw'⟩ := contacts eab (ha.symm ▸ hb.symm ▸ euv.ne) hl hlC
      exact hIn hw' hw
  · intro u _ v _ e w _ hw
    obtain ⟨a, b, ha, hb, eab, hl⟩ := rep e
    rw [hl] at hw
    obtain ⟨z, hz, he⟩ := hw
    have he' : f (d.pt (root w)) = f z := he.symm
    have h := incident eab (ha.symm ▸ hb.symm ▸ e.ne) hz he'
    simpa only [hroot w, ha, hb, mem_insert_iff, mem_singleton_iff] using h

theorem planar_edge_quotient_transport {V W : Type} [Finite V] {G : SimpleGraph V}
    (d : PlaneEmbedding G univ) {s t : V} (e : G.Adj s t) (p : V → W)
    (hsurj : Function.Surjective p)
    (hfibre : ∀ x y, p x = p y ↔ x = y ∨ x ∈ ({s, t} : Set V) ∧ y ∈ ({s, t} : Set V)) :
    ∃ (d' : PlaneEmbedding (quotientGraph G p) univ) (f : ℂ → ℂ),
      Continuous f ∧ Function.Surjective f ∧ (∀ x, d'.pt (p x) = f (d.pt x)) ∧
      (∀ x y, f x = f y ↔ x = y ∨ x ∈ d.line s t ∧ y ∈ d.line s t) ∧
      ∀ u v, (quotientGraph G p).Adj u v →
        ∃ a b, p a = u ∧ p b = v ∧ G.Adj a b ∧ d'.line u v = f '' d.line a b := by
  obtain ⟨d', f, hc, hs, _, hp, hsame, hl⟩ := planar_edge_quotient_transport_closed d e p hsurj hfibre
  exact ⟨d', f, hc, hs, hp, hsame, hl⟩

/-- Edge contraction preserves the drawn vertex labels and has exactly one
non-singleton point fibre. -/
theorem planar_edge_quotient {V W : Type} [Finite V] {G : SimpleGraph V}
    (d : PlaneEmbedding G univ) {s t : V} (e : G.Adj s t) (p : V → W)
    (hsurj : Function.Surjective p)
    (hfibre : ∀ x y, p x = p y ↔ x = y ∨ x ∈ ({s, t} : Set V) ∧ y ∈ ({s, t} : Set V)) :
    ∃ (d' : PlaneEmbedding (quotientGraph G p) univ) (f : ℂ → ℂ),
      Continuous f ∧ (∀ x, d'.pt (p x) = f (d.pt x)) ∧
      ∀ x y, f x = f y ↔ x = y ∨ x ∈ d.line s t ∧ y ∈ d.line s t := by
  obtain ⟨d', f, hf, _, hpt, hsame, _⟩ := planar_edge_quotient_transport d e p hsurj hfibre
  exact ⟨d', f, hf, hpt, hsame⟩

end Paper2.HighTangle
