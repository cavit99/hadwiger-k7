module

public import Paper2.HighTangle.MixedSupportFaces
import GraphMinor.HP25.Embedding
public import Paper2.Elementary

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

private def pullPlaneEmbedding {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (d : PlaneEmbedding G univ) (f : H →g G) (hf : Function.Injective f) : PlaneEmbedding H univ where
  pt := d.pt ∘ f
  line := fun u v => d.line (f u) (f v)
  finite := by
    let _ : Finite V := Finite.of_finite_univ d.finite
    let _ : Finite W := Finite.of_injective f hf
    exact finite_univ
  injOn := fun _ _ _ _ h => hf (d.injOn trivial trivial h)
  line_comm := fun u v => d.line_comm (f u) (f v)
  isLine := fun _ _ _ _ h => d.isLine _ trivial _ trivial (f.map_adj h)
  inter := by
    intro a _ b _ c _ e _ hab hce hne z hz
    have hne' : s(f a, f b) ≠ s(f c, f e) := by
      intro h
      exact hne (Sym2.map.injective hf h)
    obtain ⟨x, ⟨hx₁, hx₂⟩, h⟩ := d.inter _ trivial _ trivial _ trivial _ trivial
      (f.map_adj hab) (f.map_adj hce) hne' hz
    rcases hx₁ with rfl | rfl
    · exact ⟨a, ⟨Or.inl rfl, hx₂.imp (fun e => hf e) (fun e => hf e)⟩, h⟩
    · exact ⟨b, ⟨Or.inr rfl, hx₂.imp (fun e => hf e) (fun e => hf e)⟩, h⟩
  avoid := fun _ _ _ _ hab _ _ h =>
    (d.avoid _ trivial _ trivial (f.map_adj hab) _ trivial h).imp (fun e => hf e) (fun e => hf e)

/-- The drawn edges whose two ends have the same quotient vertex. -/
def drawnFibreEdges {V W : Type} {G : SimpleGraph V}
    (d : PlaneEmbedding G univ) (p : V → W) : Set ℂ :=
  {z | ∃ a b, G.Adj a b ∧ p a = p b ∧ z ∈ d.line a b}

/-- A graph quotient drawing and the continuous plane map that carries
its vertices and edges. Point identifications are confined to the edges
within the prescribed vertex fibres. -/
structure PlaneQuotient {V W : Type} {G : SimpleGraph V}
    (d : PlaneEmbedding G univ) (p : V → W) (H : SimpleGraph W) where
  drawing : PlaneEmbedding H univ
  pointMap : ℂ → ℂ
  continuous : Continuous pointMap
  surjective : Function.Surjective pointMap
  points : ∀ v, drawing.pt (p v) = pointMap (d.pt v)
  lines : ∀ u v, H.Adj u v → ∃ a b, p a = u ∧ p b = v ∧ G.Adj a b ∧
    drawing.line u v = pointMap '' d.line a b
  single : ∀ x ∉ drawnFibreEdges d p, ∀ y, pointMap x = pointMap y → x = y
  faces_of_small_fibres : (∀ w, (p ⁻¹' ({w} : Set W)).ncard ≤ 2) →
    (∀ a b c e, G.Adj a b → G.Adj c e → p a ≠ p b →
      p a = p c → p b = p e → a = c ∧ b = e) →
    ∀ q ∈ drawing.faces, ∃ r ∈ d.faces, ∀ w,
      drawing.pt w ∈ frontier q ↔ ∃ v, p v = w ∧ d.pt v ∈ frontier r

/-- A quotient of a finite planar graph by connected vertex sets is planar.
Each induction step identifies the ends of an edge in one fibre. -/
theorem planar_connected_quotient_transport {V W : Type} [Finite V] {G : SimpleGraph V}
    (d : PlaneEmbedding G univ) (p : V → W) (hp : Function.Surjective p)
    (hconn : ∀ w, (G.induce (p ⁻¹' {w})).Connected) : Nonempty (PlaneQuotient d p (quotientGraph G p)) := by
  suffices key : ∀ n, ∀ {U Z : Type} [Finite U] {H : SimpleGraph U} (d : PlaneEmbedding H univ),
      ∀ (f : U → Z), Function.Surjective f →
        (∀ z, (H.induce (f ⁻¹' {z})).Connected) → order U = n →
          Nonempty (PlaneQuotient d f (quotientGraph H f)) from
    key (order V) d p hp hconn rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U Z _ H d f hf hconn horder
    classical
    by_cases hinj : Function.Injective f
    · let g : Z → U := Function.surjInv hf
      have hg (z : Z) : f (g z) = z := Function.rightInverse_surjInv hf z
      let inc : quotientGraph H f ↪g H := ⟨⟨g, (Function.rightInverse_surjInv hf).injective⟩, by
        intro z z'
        constructor
        · intro he
          refine ⟨?_, g z, g z', hg z, hg z', he⟩
          exact fun h => he.ne (congrArg g h)
        · rintro ⟨_, a, b, ha, hb, e⟩
          have ha' := hinj ((hg z).trans ha.symm)
          have hb' := hinj ((hg z').trans hb.symm)
          change H.Adj (g z) (g z')
          rwa [ha', hb']⟩
      refine ⟨{
        drawing := pullPlaneEmbedding d inc.toHom inc.injective
        pointMap := id
        continuous := continuous_id
        surjective := Function.surjective_id
        points := ?_
        lines := ?_
        single := fun _ _ _ h => h
        faces_of_small_fibres := ?_ }⟩
      · intro x
        change d.pt (g (f x)) = d.pt x
        rw [hinj (hg (f x))]
      · intro u v h
        exact ⟨g u, g v, hg u, hg v, inc.toHom.map_adj h, (image_id _).symm⟩
      · intro _ _ q hq
        let b := pullPlaneEmbedding d inc.toHom inc.injective
        have hgf (x : U) : g (f x) = x := hinj (hg (f x))
        have hGraph : b.U = d.U := by
          ext z
          constructor
          · rintro (⟨u, _, rfl⟩ | hz)
            · exact d.pt_mem_U (u := g u) (mem_univ _)
            · obtain ⟨u, _, hz₁⟩ := mem_iUnion₂.1 hz
              obtain ⟨v, _, hz₂⟩ := mem_iUnion₂.1 hz₁
              obtain ⟨e, he⟩ := mem_iUnion.1 hz₂
              exact d.line_subset_U (u := g u) (v := g v) (mem_univ _) (mem_univ _)
                (inc.toHom.map_adj e) he
          · rintro (⟨x, _, rfl⟩ | hz)
            · have h := b.pt_mem_U (u := f x) (mem_univ _)
              change d.pt (g (f x)) ∈ b.U at h
              exact hgf x ▸ h
            · obtain ⟨u, _, hz₁⟩ := mem_iUnion₂.1 hz
              obtain ⟨v, _, hz₂⟩ := mem_iUnion₂.1 hz₁
              obtain ⟨e, he⟩ := mem_iUnion.1 hz₂
              have hL : z ∈ b.line (f u) (f v) := by
                change z ∈ d.line (g (f u)) (g (f v))
                rwa [hgf, hgf]
              exact b.line_subset_U (mem_univ _) (mem_univ _)
                ⟨fun h => e.ne (hinj h), u, v, rfl, rfl, e⟩ hL
        have hFaces : b.faces = d.faces := by
          unfold PlaneEmbedding.faces
          rw [hGraph]
        have hqb : q ∈ b.faces := hq
        exact ⟨q, hFaces ▸ hqb, fun w => ⟨fun hw => ⟨g w, hg w, hw⟩, by
          rintro ⟨v, rfl, hv⟩
          change d.pt (g (f v)) ∈ frontier q
          simpa only [hgf] using hv⟩⟩
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.1 hinj
    let F := f ⁻¹' ({f x} : Set Z)
    obtain ⟨P⟩ := (hconn (f x)).preconnected (⟨x, rfl⟩ : F) ⟨y, hxy.symm⟩
    have pick {u v : F} (Q : (H.induce F).Walk u v) (hneq : u ≠ v) :
        ∃ a b, H.Adj a b ∧ f a = f b := by
      cases Q with
      | nil => exact (hneq rfl).elim
      | @cons _ b _ e _ =>
        have hu : f u.val = f x := u.2
        have hb : f b.val = f x := b.2
        exact ⟨u.val, b.val, e, hu.trans hb.symm⟩
    obtain ⟨a, b, e, hab⟩ := pick P (fun h => hne (congrArg Subtype.val h))
    let U' := ↥({b}ᶜ : Set U)
    let q (v : U) : U' := if h : v = b then ⟨a, e.ne⟩ else ⟨v, h⟩
    have q_b : (q b).val = a := by simp [q]
    have q_ne {v : U} (h : v ≠ b) : (q v).val = v := by simp [q, h]
    have hq : Function.Surjective q := fun v => ⟨v.val, Subtype.ext (q_ne v.2)⟩
    have hpair (u v : U) : q u = q v ↔ u = v ∨ u ∈ ({a, b} : Set U) ∧ v ∈ ({a, b} : Set U) := by
      constructor
      · intro h
        have he := congrArg Subtype.val h
        by_cases hu : u = b <;> by_cases hv : v = b
        · exact Or.inl (hu.trans hv.symm)
        · rw [hu, q_b, q_ne hv] at he
          exact Or.inr ⟨Or.inr hu, Or.inl he.symm⟩
        · rw [hv, q_ne hu, q_b] at he
          exact Or.inr ⟨Or.inl he, Or.inr hv⟩
        · rw [q_ne hu, q_ne hv] at he
          exact Or.inl he
      · rintro (rfl | ⟨hu, hv⟩)
        · rfl
        · apply Subtype.ext
          have hval {w : U} (hw : w ∈ ({a, b} : Set U)) : (q w).val = a := by
            rcases hw with rfl | rfl
            · exact q_ne e.ne
            · exact q_b
          exact (hval hu).trans (hval hv).symm
    let r : U' → Z := f ∘ Subtype.val
    have hrq (u : U) : r (q u) = f u := by
      change f (q u).val = f u
      by_cases h : u = b
      · subst u
        rw [q_b, hab]
      · rw [q_ne h]
    have hr : Function.Surjective r := fun z => by
      obtain ⟨u, hu⟩ := hf z
      exact ⟨q u, (hrq u).trans hu⟩
    have hsmall : order U' < n := by
      change ({b}ᶜ : Set U).ncard < n
      rw [← horder]
      apply ncard_lt_card
      intro h
      exact (show b ∈ ({b}ᶜ : Set U) from h.symm ▸ mem_univ b) rfl
    obtain ⟨d', c, hcc, hcs, hclosed, hcp, hcf, hcl⟩ := planar_edge_quotient_transport_closed d e q hq hpair
    have hrFib (z : Z) : q '' (f ⁻¹' {z}) = r ⁻¹' {z} := by
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (hrq v).trans hv
      · intro hu
        obtain ⟨v, rfl⟩ := hq u
        exact ⟨v, (hrq v).symm.trans hu, rfl⟩
    have hrc (z : Z) : ((quotientGraph H q).induce (r ⁻¹' {z})).Connected := by
      rw [← hrFib]
      exact quotient_image_connected q (hconn z)
    have heq : quotientGraph (quotientGraph H q) r = quotientGraph H f := by
      ext u v
      constructor
      · rintro ⟨hne, a, b, ha, hb, _, x, y, hx, hy, exy⟩
        exact ⟨hne, x, y, (hrq x).symm.trans ((congrArg r hx).trans ha),
          (hrq y).symm.trans ((congrArg r hy).trans hb), exy⟩
      · rintro ⟨hne, x, y, hx, hy, exy⟩
        have hqx := (hrq x).trans hx
        have hqy := (hrq y).trans hy
        have hqne : q x ≠ q y := fun he => hne (hqx.symm.trans ((congrArg r he).trans hqy))
        exact ⟨hne, q x, q y, hqx, hqy, hqne, x, y, rfl, rfl, exy⟩
    obtain ⟨P⟩ := ih (order U') hsmall d' r hr hrc rfl
    rw [← heq]
    refine ⟨{
      drawing := P.drawing
      pointMap := P.pointMap ∘ c
      continuous := P.continuous.comp hcc
      surjective := P.surjective.comp hcs
      points := ?_
      lines := ?_
      single := ?_
      faces_of_small_fibres := ?_ }⟩
    · intro x
      change P.drawing.pt (f x) = P.pointMap (c (d.pt x))
      rw [← hrq x, P.points, hcp]
    · intro u v h
      obtain ⟨u', v', hu', hv', huv, hp⟩ := P.lines u v h
      obtain ⟨a, b, ha, hb, hab, hl⟩ := hcl u' v' huv
      refine ⟨a, b, (hrq a).symm.trans ((congrArg r ha).trans hu'),
        (hrq b).symm.trans ((congrArg r hb).trans hv'), hab, ?_⟩
      rw [hp, hl, image_comp]
    · intro x hx y hxy
      have hcSingle (z : ℂ) (h : c x = c z) : x = z := by
        rcases (hcf x z).1 h with h | ⟨h, _⟩
        · exact h
        · exact (hx ⟨a, b, e, hab, h⟩).elim
      have hx' : c x ∉ drawnFibreEdges d' r := by
        rintro ⟨u, v, huv, hrv, hm⟩
        obtain ⟨a, b, ha, hb, hab, hl⟩ := hcl u v huv
        rw [hl] at hm
        obtain ⟨z, hz, he⟩ := hm
        have ha' : f a = r u := (hrq a).symm.trans (congrArg r ha)
        have hb' : f b = r v := (hrq b).symm.trans (congrArg r hb)
        exact hx ⟨a, b, hab, ha'.trans (hrv.trans hb'.symm), (hcSingle z he.symm).symm ▸ hz⟩
      exact hcSingle y (P.single _ hx' _ hxy)
    · intro hSmall hUnique face hFace
      have hrSmall (z : Z) : (r ⁻¹' ({z} : Set Z)).ncard ≤ 2 := by
        rw [← hrFib]
        exact (ncard_image_le (toFinite _)).trans (hSmall z)
      have hqUnique (u v w t : U) (e₁ : H.Adj u v) (e₂ : H.Adj w t)
          (hn : q u ≠ q v) (hu : q u = q w) (hv : q v = q t) : u = w ∧ v = t := by
        have hfu : f u = f w := (hrq u).symm.trans ((congrArg r hu).trans (hrq w))
        have hfv : f v = f t := (hrq v).symm.trans ((congrArg r hv).trans (hrq t))
        by_cases h : f u = f v
        · have hp : f ⁻¹' ({f u} : Set Z) = {u, v} := by
            refine (eq_of_subset_of_ncard_le ?_ ?_).symm
            · rintro x (rfl | rfl)
              · rfl
              · exact h.symm
            · rw [ncard_pair e₁.ne]
              exact hSmall (f u)
          have hw : w ∈ ({u, v} : Set U) :=
            hp ▸ (show w ∈ f ⁻¹' ({f u} : Set Z) from hfu.symm)
          have ht : t ∈ ({u, v} : Set U) :=
            hp ▸ (show t ∈ f ⁻¹' ({f u} : Set Z) from hfv.symm.trans h.symm)
          exact ⟨(hw.resolve_right (fun he => hn (he ▸ hu))).symm,
            (ht.resolve_left (fun he => hn (he ▸ hv).symm)).symm⟩
        · exact hUnique u v w t e₁ e₂ h hfu hfv
      have hrUnique (u v w t : U') (e₁ : (quotientGraph H q).Adj u v)
          (e₂ : (quotientGraph H q).Adj w t) (hn : r u ≠ r v)
          (hu : r u = r w) (hv : r v = r t) : u = w ∧ v = t := by
        obtain ⟨_, a, b, ha, hb, e₁⟩ := e₁
        obtain ⟨_, a', b', ha', hb', e₂⟩ := e₂
        have h₁ : f a = r u := (hrq a).symm.trans (congrArg r ha)
        have h₂ : f b = r v := (hrq b).symm.trans (congrArg r hb)
        have h₃ : f a' = r w := (hrq a').symm.trans (congrArg r ha')
        have h₄ : f b' = r t := (hrq b').symm.trans (congrArg r hb')
        obtain ⟨rfl, rfl⟩ := hUnique a b a' b' e₁ e₂ (fun he => hn (h₁.symm.trans (he.trans h₂)))
          (h₁.trans (hu.trans h₃.symm)) (h₂.trans (hv.trans h₄.symm))
        exact ⟨ha.symm.trans ha', hb.symm.trans hb'⟩
      obtain ⟨M, hM, hFin⟩ := P.faces_of_small_fibres hrSmall hrUnique face hFace
      obtain ⟨N, hN, hIni⟩ := pullback_face_vertices_of_edge_quotient d e hq hpair d' (f := c)
        hcc hcs hclosed hcp hcf hcl hqUnique hM
      refine ⟨N, hN, fun w => ⟨?_, ?_⟩⟩
      · intro hw
        obtain ⟨y, hy, hyPt⟩ := (hFin w).1 hw
        obtain ⟨x, hx, hxPt⟩ := (hIni y).1 hyPt
        exact ⟨x, (hrq x).symm.trans ((congrArg r hx).trans hy), hxPt⟩
      · rintro ⟨x, hx, hxPt⟩
        exact (hFin w).2 ⟨q x, (hrq x).trans hx, (hIni (q x)).2 ⟨x, rfl, hxPt⟩⟩

/-- Quotienting the vertices of a finite planar graph by connected fibres
preserves planarity. -/
theorem planar_connected_quotient {V W : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanar G) (p : V → W) (hp : Function.Surjective p)
    (hconn : ∀ w, (G.induce (p ⁻¹' {w})).Connected) : IsPlanar (quotientGraph G p) := by
  obtain ⟨d⟩ := hG
  obtain ⟨P⟩ := planar_connected_quotient_transport d p hp hconn
  exact ⟨P.drawing⟩

/-- The drawn edges internal to the bags of a minor model. -/
def drawnBagEdges {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (d : PlaneEmbedding G univ) (M : MinorModel H G) : Set ℂ :=
  {z | ∃ w, ∃ a ∈ M.bag w, ∃ b ∈ M.bag w, G.Adj a b ∧ z ∈ d.line a b}

/-- A plane drawing inherited from a minor model, with its vertex and edge
images recorded before any face comparisons. -/
structure PlaneMinor {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (d : PlaneEmbedding G univ) (M : MinorModel H G) where
  drawing : PlaneEmbedding H univ
  pointMap : ℂ → ℂ
  continuous : Continuous pointMap
  surjective : Function.Surjective pointMap
  points : ∀ w v, v ∈ M.bag w → drawing.pt w = pointMap (d.pt v)
  lines : ∀ u v, H.Adj u v → ∃ a ∈ M.bag u, ∃ b ∈ M.bag v, G.Adj a b ∧
    drawing.line u v = pointMap '' d.line a b
  single : ∀ x ∉ drawnBagEdges d M, ∀ y, pointMap x = pointMap y → x = y

/-- A finite plane graph's minor model induces a drawing whose point map
contracts only edges internal to branch sets. -/
theorem planar_minor_transport {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (d : PlaneEmbedding G univ) (M : MinorModel H G) : Nonempty (PlaneMinor d M) := by
  classical
  let U := ⋃ w, M.bag w
  let f (v : U) : W := Classical.choose (mem_iUnion.1 v.2)
  have owns (v : U) : v.val ∈ M.bag (f v) := Classical.choose_spec (mem_iUnion.1 v.2)
  have hfibre (v : U) (w : W) : f v = w ↔ v.val ∈ M.bag w := by
    constructor
    · intro h
      exact h ▸ owns v
    · intro h
      by_contra hne
      exact Set.disjoint_left.1 (M.disjoint hne) (owns v) h
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨v, hv⟩ := Set.nonempty_coe_sort.1 (M.connected w).nonempty
    exact ⟨⟨v, mem_iUnion.2 ⟨w, hv⟩⟩, (hfibre _ _).2 hv⟩
  have hconn (w : W) : ((G.induce U).induce (f ⁻¹' {w})).Connected := by
    let into (x : M.bag w) : ↥(f ⁻¹' {w} : Set U) :=
      ⟨⟨x.val, mem_iUnion.2 ⟨w, x.2⟩⟩, (hfibre _ _).2 x.2⟩
    let inc : G.induce (M.bag w) →g (G.induce U).induce (f ⁻¹' {w}) := ⟨into, fun h => h⟩
    apply (M.connected w).map inc
    intro v
    exact ⟨⟨v.val.val, (hfibre _ _).1 v.2⟩, Subtype.ext (Subtype.ext rfl)⟩
  let into : G.induce U →g G := ⟨Subtype.val, fun h => h⟩
  let dU := pullPlaneEmbedding d into Subtype.val_injective
  obtain ⟨P⟩ := planar_connected_quotient_transport dU f hf hconn
  let b := P.drawing
  have hedge {u v : W} (h : H.Adj u v) : (quotientGraph (G.induce U) f).Adj u v := by
    obtain ⟨x, hx, y, hy, e⟩ := M.contact h
    let x' : U := ⟨x, mem_iUnion.2 ⟨u, hx⟩⟩
    let y' : U := ⟨y, mem_iUnion.2 ⟨v, hy⟩⟩
    exact ⟨h.ne, x', y', (hfibre x' u).2 hx, (hfibre y' v).2 hy, e⟩
  let embedding : PlaneEmbedding H univ :=
    { pt := b.pt
      line := b.line
      finite := b.finite
      injOn := b.injOn
      line_comm := b.line_comm
      isLine := fun u hu v hv e => b.isLine u hu v hv (hedge e)
      inter := fun u hu v hv x hx y hy e e' hne => b.inter u hu v hv x hx y hy (hedge e) (hedge e') hne
      avoid := fun u hu v hv e w hw => b.avoid u hu v hv (hedge e) w hw }
  refine ⟨{
    drawing := embedding
    pointMap := P.pointMap
    continuous := P.continuous
    surjective := P.surjective
    points := ?_
    lines := ?_
    single := ?_ }⟩
  · intro w x hx
    let x' : U := ⟨x, mem_iUnion.2 ⟨w, hx⟩⟩
    have he : f x' = w := (hfibre _ _).2 hx
    exact he ▸ P.points x'
  · intro u v h
    obtain ⟨x, y, hx, hy, e, hl⟩ := P.lines u v (hedge h)
    exact ⟨x.val, (hfibre _ _).1 hx, y.val, (hfibre _ _).1 hy, e, hl⟩
  · intro z hz w hzw
    apply P.single z ?_ w hzw
    rintro ⟨x, y, e, hxy, h⟩
    exact hz ⟨f x, x.val, owns x, y.val, (hfibre _ _).1 hxy.symm, e, h⟩

/-- A minor of a finite planar graph is planar. -/
theorem planar_of_minor_model {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsPlanar G) (M : MinorModel H G) : IsPlanar H := by
  obtain ⟨d⟩ := hG
  obtain ⟨P⟩ := planar_minor_transport d M
  exact ⟨P.drawing⟩

end Paper2.HighTangle
