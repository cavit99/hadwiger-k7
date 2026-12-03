module

public import Paper2.HighTangle.PlaneContraction
public import Paper2.Elementary

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

/-- A quotient of a finite planar graph by connected vertex sets is planar.
Each induction step identifies the ends of an edge in one fibre. -/
theorem planar_connected_quotient {V W : Type} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanar G) (p : V → W) (hp : Function.Surjective p)
    (hconn : ∀ w, (G.induce (p ⁻¹' {w})).Connected) : IsPlanar (quotientGraph G p) := by
  suffices key : ∀ n, ∀ {U Z : Type} [Finite U] {H : SimpleGraph U}, IsPlanar H →
      ∀ (f : U → Z), Function.Surjective f →
        (∀ z, (H.induce (f ⁻¹' {z})).Connected) → order U = n → IsPlanar (quotientGraph H f) from
    key (order V) hG p hp hconn rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U Z _ H hH f hf hconn horder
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
      exact hH.ofEmbedding inc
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
    obtain ⟨d⟩ := hH
    obtain ⟨d', _, _, _, _⟩ := planar_edge_quotient d e q hq hpair
    have hrc (z : Z) : ((quotientGraph H q).induce (r ⁻¹' {z})).Connected := by
      have heq : q '' (f ⁻¹' {z}) = r ⁻¹' {z} := by
        ext u
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact (hrq v).trans hv
        · intro hu
          obtain ⟨v, rfl⟩ := hq u
          exact ⟨v, (hrq v).symm.trans hu, rfl⟩
      rw [← heq]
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
    rw [← heq]
    exact ih (order U') hsmall ⟨d'⟩ r hr hrc rfl

/-- A finite planar graph's minor model induces a planar drawing of the
modelled graph. Restrict to the union of the bags before taking the quotient. -/
theorem planar_of_minor_model {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsPlanar G) (M : MinorModel H G) : IsPlanar H := by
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
  have hU : IsPlanar (G.induce U) := hG.ofEmbedding ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  obtain ⟨d⟩ := planar_connected_quotient hU f hf hconn
  have hedge {u v : W} (h : H.Adj u v) : (quotientGraph (G.induce U) f).Adj u v := by
    obtain ⟨x, hx, y, hy, e⟩ := M.contact h
    let x' : U := ⟨x, mem_iUnion.2 ⟨u, hx⟩⟩
    let y' : U := ⟨y, mem_iUnion.2 ⟨v, hy⟩⟩
    exact ⟨h.ne, x', y', (hfibre x' u).2 hx, (hfibre y' v).2 hy, e⟩
  exact ⟨{
    pt := d.pt
    line := d.line
    finite := d.finite
    injOn := d.injOn
    line_comm := d.line_comm
    isLine := fun u hu v hv e => d.isLine u hu v hv (hedge e)
    inter := fun u hu v hv x hx y hy e e' hne => d.inter u hu v hv x hx y hy (hedge e) (hedge e') hne
    avoid := fun u hu v hv e w hw => d.avoid u hu v hv (hedge e) w hw }⟩

end Paper2.HighTangle
