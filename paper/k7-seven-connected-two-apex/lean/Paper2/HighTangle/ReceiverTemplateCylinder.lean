module

public import Paper2.HighTangle.ReceiverCylinderRegistration
public import Paper2.HighTangle.ReceiverCylinderSociety
public import Paper2.HighTangle.ReceiverCylinderReflection
public import Paper2.HighTangle.ReceiverMatchingDrawing
import Paper2.HighTangle.ReceiverDiscDrawing
import GraphMinor.GM11.Section4c
import GraphMinor.GM09.Section3a
import GraphMinor.GM14.AnnulusRural
import GraphMinor.GM16.RectangularGridLinePoints
import GraphMinor.Surface.DiscGrow
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface GraphMinor.Transport Topology

variable {V W : Type}

/-- Relabel a plane drawing, keeping its exact drawn set. -/
theorem receiver_map_plane_drawing [Nonempty V] {G : SimpleGraph V} {A : Set V}
    (d : PlaneEmbedding G A) (f : V ↪ W) :
    ∃ D : PlaneEmbedding (G.map f) (f '' A), (∀ v, D.pt (f v) = d.pt v) ∧ D.U = d.U := by
  classical
  let g := Function.invFun f
  have back (v : V) : g (f v) = v := Function.leftInverse_invFun f.injective v
  have link {u v : V} (h : (G.map f).Adj (f u) (f v)) : G.Adj u v := map_adj_apply.1 h
  let D : PlaneEmbedding (G.map f) (f '' A) := {
    pt := d.pt ∘ g
    line := fun u v => d.line (g u) (g v)
    finite := d.finite.image f
    injOn := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ eq
      simp only [Function.comp_apply, back] at eq
      exact congrArg f (d.injOn hu hv eq)
    line_comm := fun u v => d.line_comm (g u) (g v)
    isLine := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
      simpa only [Function.comp_apply, back] using d.isLine u hu v hv (link h)
    inter := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h e ne z hz
      simp only [back] at hz
      have ne' : s(u, v) ≠ s(a, b) := fun eq => ne (congrArg (Sym2.map f) eq)
      obtain ⟨x, hx, eq⟩ := d.inter u hu v hv a ha b hb (link h) (link e) ne' hz
      exact ⟨f x, ⟨hx.1.imp (congrArg f) (congrArg f), hx.2.imp (congrArg f) (congrArg f)⟩,
        (congrArg d.pt (back x)).trans eq⟩
    avoid := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h _ ⟨w, hw, rfl⟩ hz
      simp only [Function.comp_apply, back] at hz
      exact (d.avoid u hu v hv (link h) w hw hz).imp (congrArg f) (congrArg f) }
  have atPoint (v : V) : D.pt (f v) = d.pt v := congrArg d.pt (back v)
  refine ⟨D, atPoint, Set.Subset.antisymm ?_ ?_⟩
  · rintro z (⟨_, ⟨v, hv, rfl⟩, rfl⟩ | hz)
    · exact (atPoint v).symm ▸ d.pt_mem_U hv
    · obtain ⟨_, ⟨u, hu, rfl⟩, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨_, ⟨v, hv, rfl⟩, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨h, hz⟩ := mem_iUnion.1 hz
      exact d.line_subset_U hu hv (link h) (by simpa only [D, back] using hz)
  · rintro z (⟨u, hu, rfl⟩ | hz)
    · exact atPoint u ▸ D.pt_mem_U ⟨u, hu, rfl⟩
    · obtain ⟨u, hu, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨v, hv, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨h, hz⟩ := mem_iUnion.1 hz
      exact D.line_subset_U ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (map_adj_apply.2 h)
        (by simpa only [D, back] using hz)

/-- Give the completed drawing the finite labels expected by the catalogue. -/
theorem receiver_fin_plane_drawing [Finite V] [Nonempty V] {G : SimpleGraph V}
    (d : PlaneEmbedding G univ) :
    ∃ (e : V ≃ Fin (Nat.card V)) (D : PlaneEmbedding (G.map e.toEmbedding) univ),
      (∀ v, D.pt (e v) = d.pt v) ∧ D.U = d.U := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFinOfCardEq rfl
  have relabel := receiver_map_plane_drawing d e.toEmbedding
  have carrier : e.toEmbedding '' (univ : Set V) = univ := by
    rw [image_univ]
    exact e.surjective.range_eq
  rw [carrier] at relabel
  exact ⟨e, relabel⟩

/-- Join two drawings whose common points are precisely points of common labelled vertices. -/
theorem receiver_glue_at_registered_vertices {G H : SimpleGraph W} {A B : Set W}
    (d : PlaneEmbedding G A) (e : PlaneEmbedding H B)
    (ga : IsSupportedOn G A) (hb : IsSupportedOn H B)
    (points : ∀ v ∈ A ∩ B, d.pt v = e.pt v)
    (overlap : d.U ∩ e.U ⊆ d.pt '' (A ∩ B)) :
    ∃ D : PlaneEmbedding (G ⊔ H) (A ∪ B),
      (∀ v ∈ A, D.pt v = d.pt v) ∧ (∀ v ∈ B, D.pt v = e.pt v) ∧ D.U ⊆ d.U ∪ e.U := by
  classical
  let pt (u : W) := if u ∈ A then d.pt u else e.pt u
  let line (u v : W) := if G.Adj u v then d.line u v else e.line u v
  have atLeft (v : W) (hv : v ∈ A) : pt v = d.pt v := ite_eq_left hv
  have atRight (v : W) (hv : v ∈ B) : pt v = e.pt v := by
    by_cases hv' : v ∈ A
    · rw [atLeft v hv', points v ⟨hv', hv⟩]
    · exact ite_eq_right hv'
  have crossPoint {u v : W} (hu : u ∈ A) (hv : v ∈ B) (eq : pt u = pt v) : u = v := by
    have same : d.pt u = e.pt v := (atLeft u hu).symm.trans (eq.trans (atRight v hv))
    obtain ⟨w, hw, ew⟩ := overlap ⟨d.pt_mem_U hu, same.symm ▸ e.pt_mem_U hv⟩
    have x := d.injOn hu hw.1 ew.symm
    have y := e.injOn hv hw.2 (same.symm.trans (ew.symm.trans (points w hw)))
    exact x.trans y.symm
  have pt_inj : InjOn pt (A ∪ B) := by
    rintro u (hu | hu) v (hv | hv) eq
    · exact d.injOn hu hv ((atLeft u hu).symm.trans (eq.trans (atLeft v hv)))
    · exact crossPoint hu hv eq
    · exact (crossPoint hv hu eq.symm).symm
    · exact e.injOn hu hv ((atRight u hu).symm.trans (eq.trans (atRight v hv)))
  have crossLine {u v x y : W} (h : G.Adj u v) (k : H.Adj x y) :
      d.line u v ∩ e.line x y ⊆ pt '' ({u, v} ∩ {x, y}) := by
    intro z hz
    obtain ⟨t, ht, eq⟩ := overlap ⟨d.line_subset_U (ga h) (ga h.symm) h hz.1,
      e.line_subset_U (hb k) (hb k.symm) k hz.2⟩
    have left := d.avoid u (ga h) v (ga h.symm) h t ht.1 (eq.symm ▸ hz.1)
    have right := e.avoid x (hb k) y (hb k.symm) k t ht.2 ((eq.symm.trans (points t ht)) ▸ hz.2)
    exact ⟨t, ⟨left, right⟩, (atLeft t ht.1).trans eq⟩
  have leftAvoid {u v x : W} (h : G.Adj u v) (hx : x ∈ A ∪ B) (hit : pt x ∈ d.line u v) :
      x = u ∨ x = v := by
    rcases hx with hx | hx
    · exact d.avoid u (ga h) v (ga h.symm) h x hx (atLeft x hx ▸ hit)
    · have inLeft := d.line_subset_U (ga h) (ga h.symm) h hit
      obtain ⟨t, ht, eq⟩ := overlap ⟨inLeft, (atRight x hx).symm ▸ e.pt_mem_U hx⟩
      have same : t = x := pt_inj (Or.inl ht.1) (Or.inr hx) ((atLeft t ht.1).trans eq)
      exact same ▸ d.avoid u (ga h) v (ga h.symm) h t ht.1 (eq.symm ▸ hit)
  have rightAvoid {u v x : W} (h : H.Adj u v) (hx : x ∈ A ∪ B) (hit : pt x ∈ e.line u v) :
      x = u ∨ x = v := by
    rcases hx with hx | hx
    · have inRight := e.line_subset_U (hb h) (hb h.symm) h hit
      obtain ⟨t, ht, eq⟩ := overlap ⟨(atLeft x hx).symm ▸ d.pt_mem_U hx, inRight⟩
      have same : t = x := pt_inj (Or.inl ht.1) (Or.inl hx) ((atLeft t ht.1).trans eq)
      have eq' : e.pt t = pt x := (points t ht).symm.trans eq
      exact same ▸ e.avoid u (hb h) v (hb h.symm) h t ht.2 (eq'.symm ▸ hit)
    · exact e.avoid u (hb h) v (hb h.symm) h x hx (atRight x hx ▸ hit)
  have split {u v : W} (h : (G ⊔ H).Adj u v) (neg : ¬ G.Adj u v) : H.Adj u v := h.resolve_left neg
  let D : PlaneEmbedding (G ⊔ H) (A ∪ B) := {
    pt := pt
    line := line
    finite := d.finite.union e.finite
    injOn := pt_inj
    line_comm := by
      intro u v
      rcases em (G.Adj u v) with h | h
      · simpa only [line, ite_eq_left h, ite_eq_left h.symm] using d.line_comm u v
      · have rev : ¬ G.Adj v u := fun k => h k.symm
        simpa only [line, ite_eq_right h, ite_eq_right rev] using e.line_comm u v
    isLine := by
      intro u _ v _ h
      by_cases left : G.Adj u v
      · simpa only [line, ite_eq_left left, atLeft u (ga left), atLeft v (ga left.symm)] using
          d.isLine u (ga left) v (ga left.symm) left
      · have right := split h left
        simpa only [line, ite_eq_right left, atRight u (hb right), atRight v (hb right.symm)] using
          e.isLine u (hb right) v (hb right.symm) right
    inter := by
      intro u _ v _ x _ y _ h k ne z hz
      by_cases left : G.Adj u v <;> by_cases left' : G.Adj x y
      · simp only [line, ite_eq_left left, ite_eq_left left'] at hz
        obtain ⟨t, ht, eq⟩ := d.inter u (ga left) v (ga left.symm) x (ga left') y (ga left'.symm) left left' ne hz
        have mem : t ∈ A := ht.1.elim (fun ht => ht.symm ▸ ga left) (fun ht => ht.symm ▸ ga left.symm)
        exact ⟨t, ht, (atLeft t mem).trans eq⟩
      · exact crossLine left (split k left') (by simpa only [line, ite_eq_left left, ite_eq_right left'] using hz)
      · rw [inter_comm]
        exact crossLine left' (split h left) (by simpa only [line, ite_eq_right left, ite_eq_left left', inter_comm] using hz)
      · simp only [line, ite_eq_right left, ite_eq_right left'] at hz
        have right := split h left
        have right' := split k left'
        obtain ⟨t, ht, eq⟩ := e.inter u (hb right) v (hb right.symm) x (hb right') y (hb right'.symm)
          right right' ne hz
        have mem : t ∈ B := ht.1.elim (fun ht => ht.symm ▸ hb right) (fun ht => ht.symm ▸ hb right.symm)
        exact ⟨t, ht, (atRight t mem).trans eq⟩
    avoid := by
      intro u _ v _ h x hx hit
      by_cases left : G.Adj u v
      · exact leftAvoid left hx (by simpa only [line, ite_eq_left left] using hit)
      · exact rightAvoid (split h left) hx (by simpa only [line, ite_eq_right left] using hit) }
  refine ⟨D, atLeft, atRight, ?_⟩
  rintro z (⟨v, hv | hv, rfl⟩ | hz)
  · exact Or.inl (show pt v ∈ d.U from (atLeft v hv).symm ▸ d.pt_mem_U hv)
  · exact Or.inr (show pt v ∈ e.U from (atRight v hv).symm ▸ e.pt_mem_U hv)
  · obtain ⟨u, _, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨v, _, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨h, hz⟩ := mem_iUnion.1 hz
    by_cases left : G.Adj u v
    · exact Or.inl (d.line_subset_U (ga left) (ga left.symm) left (by simpa only [D, line, ite_eq_left left] using hz))
    · have right := split h left
      exact Or.inr (e.line_subset_U (hb right) (hb right.symm) right (by simpa only [D, line, ite_eq_right left] using hz))

/-- Add the isolated labels outside a drawing's carrier in the given open set. -/
theorem receiver_extend_plane_drawing [Finite W] {G : SimpleGraph W} {A : Set W}
    (d : PlaneEmbedding G A) (supported : IsSupportedOn G A) {O : Set ℂ}
    (openO : IsOpen O) (nonemptyO : O.Nonempty) :
    ∃ D : PlaneEmbedding G univ, (∀ x ∈ A, D.pt x = d.pt x) ∧ D.U ⊆ d.U ∪ O := by
  classical
  obtain ⟨_, Γ, trace, _⟩ := draw_receiver_disc_portion d le_rfl sph isOpenEmbedding_sph.isEmbedding
  have sphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hclear⟩ := GM11.exists_notMem_U (Γ := Γ.drawing)
    (GM11.IsSphere.isClosedSurface sphere).1 (isOpenEmbedding_sph.isOpenMap _ openO) (nonemptyO.image sph)
  have hzClear : z ∉ d.U := fun hzU => hclear (trace.symm ▸ mem_image_of_mem sph hzU)
  have infinite : (O \ d.U).Infinite := by
    intro h
    have openSingle : IsOpen ({z} : Set ℂ) := by
      have eq : (O \ d.U) \ ((O \ d.U) \ {z}) = {z} := by
        ext w
        simp only [mem_sdiff, mem_singleton_iff]
        constructor
        · exact fun ⟨hw, hn⟩ => Classical.not_not.1 (fun he => hn ⟨hw, he⟩)
        · rintro rfl
          exact ⟨⟨hz, hzClear⟩, fun hh => hh.2 rfl⟩
      rw [← eq]
      exact (openO.sdiff d.isClosed_U).sdiff (h.subset sdiff_subset).isClosed
    exact not_isOpen_singleton _ openSingle
  let rank : ↥(Aᶜ) ≃ Fin (Nat.card (Aᶜ : Set W)) := Finite.equivFinOfCardEq rfl
  let fresh := rank.toEmbedding.trans (Fin.valEmbedding.trans (infinite.natEmbedding _))
  let pt (x : W) := if hx : x ∈ A then d.pt x else (fresh ⟨x, hx⟩).val
  have agree (x : W) (hx : x ∈ A) : pt x = d.pt x := dite_eq_left hx
  have new (x : W) (hx : x ∉ A) : pt x = (fresh ⟨x, hx⟩).val := dite_eq_right hx
  have newAt (x : W) (hx : x ∉ A) : pt x ∈ O \ d.U := (new x hx).symm ▸ (fresh ⟨x, hx⟩).property
  have cross {x y : W} (hx : x ∈ A) (hy : y ∉ A) (eq : pt x = pt y) : False :=
    (newAt y hy).2 (eq ▸ ((agree x hx).symm ▸ d.pt_mem_U hx))
  let D : PlaneEmbedding G univ := {
    pt := pt
    line := d.line
    finite := toFinite _
    injOn := by
      intro x _ y _ eq
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact d.injOn hx hy ((agree x hx).symm.trans (eq.trans (agree y hy)))
      · exact (cross hx hy eq).elim
      · exact (cross hy hx eq.symm).elim
      · rw [new x hx, new y hy] at eq
        exact congrArg Subtype.val (fresh.injective (Subtype.ext eq))
    line_comm := d.line_comm
    isLine := by
      intro u _ v _ h
      simpa only [agree u (supported h), agree v (supported h.symm)] using
        d.isLine u (supported h) v (supported h.symm) h
    inter := by
      intro u _ v _ x _ y _ h k he z hz'
      obtain ⟨t, ht, eq⟩ := d.inter u (supported h) v (supported h.symm) x (supported k)
        y (supported k.symm) h k he hz'
      have htA : t ∈ A := ht.1.elim (fun he => he.symm ▸ supported h) (fun he => he.symm ▸ supported h.symm)
      exact ⟨t, ht, (agree t htA).trans eq⟩
    avoid := by
      intro u _ v _ h x _ hz'
      by_cases hx : x ∈ A
      · exact d.avoid u (supported h) v (supported h.symm) h x hx (agree x hx ▸ hz')
      · exact ((newAt x hx).2 (d.line_subset_U (supported h) (supported h.symm) h hz')).elim }
  refine ⟨D, agree, ?_⟩
  rintro z (⟨x, _, rfl⟩ | hz')
  · by_cases hx : x ∈ A
    · exact Or.inl (show pt x ∈ d.U from (agree x hx).symm ▸ d.pt_mem_U hx)
    · exact Or.inr (newAt x hx).1
  · obtain ⟨u, _, hz'⟩ := mem_iUnion₂.1 hz'
    obtain ⟨v, _, hz'⟩ := mem_iUnion₂.1 hz'
    obtain ⟨h, hz'⟩ := mem_iUnion.1 hz'
    exact Or.inl (d.line_subset_U (supported h) (supported h.symm) h hz')

theorem receiver_cylinder_toe_injective (r q : ℕ) :
    Function.Injective (receiverCylinderToe r (q := q)) := by
  intro i j eq
  have first := congrArg (fun v : ReceiverCylinderVertex r q => v.1.val) eq
  change r + 2 * i.val + 1 = r + 2 * j.val + 1 at first
  exact Fin.ext (by omega)

/-- Identify the old cylinder toes with their prescribed compact forest labels. -/
abbrev ReceiverTemplateVertex (V : Type) (r q : ℕ) :=
  V ⊕ ((range (receiverCylinderToe r (q := q)))ᶜ : Set (ReceiverCylinderVertex r q))

noncomputable def receiverTemplateCylinderLabel {r q : ℕ} (t : Fin q ↪ V) :
    ReceiverCylinderVertex r q ↪ ReceiverTemplateVertex V r q := by
  classical
  let f (v : ReceiverCylinderVertex r q) : ReceiverTemplateVertex V r q :=
    if hv : v ∈ range (receiverCylinderToe r (q := q)) then Sum.inl (t (Classical.choose hv))
    else Sum.inr ⟨v, hv⟩
  refine ⟨f, ?_⟩
  intro u v eq
  by_cases hu : u ∈ range (receiverCylinderToe r (q := q)) <;>
    by_cases hv : v ∈ range (receiverCylinderToe r (q := q))
  · simp only [f, dite_eq_left hu, dite_eq_left hv, Sum.inl.injEq] at eq
    exact (Classical.choose_spec hu).symm.trans ((congrArg (receiverCylinderToe r) (t.injective eq)).trans
      (Classical.choose_spec hv))
  · simp only [f, dite_eq_left hu, dite_eq_right hv, Sum.inl_ne_inr] at eq
  · simp only [f, dite_eq_right hu, dite_eq_left hv, Sum.inr_ne_inl] at eq
  · simp only [f, dite_eq_right hu, dite_eq_right hv, Sum.inr.injEq] at eq
    exact congrArg Subtype.val eq

theorem receiver_template_cylinder_label_eq_inl {r q : ℕ} (t : Fin q ↪ V)
    (v : ReceiverCylinderVertex r q) (u : V) :
    receiverTemplateCylinderLabel t v = Sum.inl u ↔ ∃ i, receiverCylinderToe r i = v ∧ t i = u := by
  classical
  by_cases hv : v ∈ range (receiverCylinderToe r (q := q))
  · change ((if h : v ∈ range (receiverCylinderToe r (q := q)) then
      Sum.inl (t (Classical.choose h)) else Sum.inr ⟨v, h⟩) : ReceiverTemplateVertex V r q) = Sum.inl u ↔ _
    rw [dite_eq_left hv, Sum.inl.injEq]
    refine ⟨fun h => ⟨Classical.choose hv, Classical.choose_spec hv, h⟩, ?_⟩
    rintro ⟨i, hi, ht⟩
    exact (congrArg t (receiver_cylinder_toe_injective r q ((Classical.choose_spec hv).trans hi.symm))).trans ht
  · change ((if h : v ∈ range (receiverCylinderToe r (q := q)) then
      Sum.inl (t (Classical.choose h)) else Sum.inr ⟨v, h⟩) : ReceiverTemplateVertex V r q) = Sum.inl u ↔ _
    rw [dite_eq_right hv]
    exact ⟨fun h => (Sum.inr_ne_inl h).elim, fun ⟨i, hi, _⟩ => (hv ⟨i, hi⟩).elim⟩

theorem receiver_template_cylinder_label_toe {r q : ℕ} (t : Fin q ↪ V) (i : Fin q) :
    receiverTemplateCylinderLabel t (receiverCylinderToe r i) = Sum.inl (t i) :=
  (receiver_template_cylinder_label_eq_inl t _ _).2 ⟨i, rfl, rfl⟩

theorem receiver_template_vertex_card (n r q : ℕ) :
    Nat.card (ReceiverTemplateVertex (Fin n) r q) ≤ n + (2 * r + 2 * q + 4) * (2 * r + 4) := by
  rw [Nat.card_sum, Nat.card_fin]
  refine Nat.add_le_add_left ((Finite.card_subtype_le _).trans_eq ?_) n
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Attach the reference cylinder at the old toes of a compact cut drawing. -/
theorem receiver_template_glue_cylinder [Finite V] {H : SimpleGraph V} {r k : ℕ}
    (d : PlaneEmbedding H univ) (t : Fin (k + 3) ↪ V) (ports : Set V)
    {A B : Set ℂ} (hB : IsClosedDisc B) (inside : B ⊆ interior A)
    (confined : d.U ⊆ interior A ∪ d.pt '' ports)
    (boundary : ∀ i, d.pt (t i) ∈ discBd B)
    (ordered : ∀ i j l, 0 < i → i < j → j < l →
      PairsCrossOn (discBd B) (d.pt (t 0)) (d.pt (t j)) (d.pt (t i)) (d.pt (t l)))
    (meeting : Disjoint d.U (interior B))
    (S : (receiverCylinderGrid r (k + 3)).Subgraph) (e : PlaneEmbedding S.spanningCoe S.verts)
    (toesPresent : ∀ i, receiverCylinderToe r i ∈ S.verts)
    (points : ∀ i, e.pt (receiverCylinderToe r i) = receiverCylinderToePoint r i)
    (within : e.U ⊆ interior (receiverCylinderOuter r (k + 3)) ∪
      range (receiverCylinderToePoint r (q := k + 3))) :
    let X := ReceiverTemplateVertex V r (k + 3)
    let l : V ↪ X := Function.Embedding.inl
    let f := receiverTemplateCylinderLabel (r := r) t
    let J := H.map l ⊔ S.spanningCoe.map f
    ∃ D : PlaneEmbedding J univ,
      (∀ u, D.pt (l u) = d.pt u) ∧ D.U ⊆ interior A ∪ D.pt '' (l '' ports) ∧
      ∀ u, d.pt u ∉ B → ∀ z, J.Adj (l u) z ↔ ∃ v, H.Adj u v ∧ l v = z := by
  classical
  intro X l f J
  let : Nonempty V := ⟨t 0⟩
  let toe : Fin (k + 3) ↪ ℂ := ⟨d.pt ∘ t, fun i j eq => t.injective
    (d.injOn (mem_univ (t i)) (mem_univ (t j)) eq)⟩
  obtain ⟨e', _, _, _, _, _, _, hToe, hWithin⟩ :=
    receiver_cylinder_place_in_disc e points within hB toe boundary ordered
  have inB : e'.U ⊆ B := hWithin.trans (union_subset interior_subset (by
    rintro _ ⟨i, rfl⟩
    exact discBd_subset _ (boundary i)))
  obtain ⟨d₁, p₁, u₁⟩ := receiver_map_plane_drawing d l
  obtain ⟨d₂, p₂, u₂⟩ := receiver_map_plane_drawing e' f
  have left : IsSupportedOn (H.map l) (l '' univ) := by
    intro u v h
    obtain ⟨x, _, _, eq, _⟩ := (map_adj _ _ _ _).1 h
    exact ⟨x, mem_univ _, eq⟩
  have right : IsSupportedOn (S.spanningCoe.map f) (f '' S.verts) := by
    intro u v h
    obtain ⟨x, _, adj, eq, _⟩ := (map_adj _ _ _ _).1 h
    exact ⟨x, S.edge_vert adj, eq⟩
  have align (i : Fin (k + 3)) : f (receiverCylinderToe r i) = l (t i) :=
    receiver_template_cylinder_label_toe t i
  have share : ∀ v ∈ l '' univ ∩ f '' S.verts, d₁.pt v = d₂.pt v := by
    rintro _ ⟨⟨u, _, rfl⟩, ⟨v, _, eq⟩⟩
    obtain ⟨i, rfl, rfl⟩ := (receiver_template_cylinder_label_eq_inl t v u).1 eq
    calc
      d₁.pt (l (t i)) = d.pt (t i) := p₁ _
      _ = e'.pt (receiverCylinderToe r i) := (hToe i).symm
      _ = d₂.pt (l (t i)) := by rw [← align, p₂]
  have overlap : d₁.U ∩ d₂.U ⊆ d₁.pt '' (l '' univ ∩ f '' S.verts) := by
    intro z hz
    rcases hWithin (u₂ ▸ hz.2) with insideB | ⟨i, rfl⟩
    · exact (disjoint_left.1 meeting (u₁ ▸ hz.1) insideB).elim
    · exact ⟨l (t i), ⟨⟨t i, mem_univ _, rfl⟩, ⟨_, toesPresent i, align i⟩⟩, p₁ _⟩
  obtain ⟨d₃, p₃, _, u₃⟩ := receiver_glue_at_registered_vertices d₁ d₂ left right share overlap
  have support : IsSupportedOn J (l '' univ ∪ f '' S.verts) := by
    intro u v h
    rcases (sup_adj _ _ _ _).1 h with h | h
    · exact Or.inl (left h)
    · exact Or.inr (right h)
  have room : (interior B).Nonempty := (interior_eq_discInt_complex hB).symm ▸ hB.nonempty_discInt
  obtain ⟨D, pD, uD⟩ := receiver_extend_plane_drawing d₃ support isOpen_interior room
  have point (u : V) : D.pt (l u) = d.pt u :=
    (pD _ (Or.inl ⟨u, mem_univ _, rfl⟩)).trans ((p₃ _ ⟨u, mem_univ _, rfl⟩).trans (p₁ u))
  refine ⟨D, point, ?_, ?_⟩
  · intro z hz
    rcases uD hz with hz | hz
    · rcases u₃ hz with hz | hz
      · rcases confined (u₁ ▸ hz) with hz | ⟨u, hu, eq⟩
        · exact Or.inl hz
        · exact Or.inr ⟨l u, ⟨u, hu, rfl⟩, (point u).trans eq⟩
      · exact Or.inl (inside (inB (u₂ ▸ hz)))
    · exact Or.inl (inside (interior_subset hz))
  · intro u hu z
    refine ⟨?_, ?_⟩
    · intro h
      rcases (sup_adj _ _ _ _).1 h with h | h
      · obtain ⟨u', v, adj, eq, eq'⟩ := (map_adj _ _ _ _).1 h
        exact ⟨v, l.injective eq ▸ adj, eq'⟩
      · obtain ⟨u', _, _, eq, _⟩ := (map_adj _ _ _ _).1 h
        obtain ⟨i, _, hi⟩ := (receiver_template_cylinder_label_eq_inl t u' u).1 eq
        exact (hu (hi ▸ discBd_subset _ (boundary i))).elim
    · rintro ⟨v, adj, rfl⟩
      exact (sup_adj _ _ _ _).2 (Or.inl (map_adj_apply.2 adj))

/-- The compact replay and attached cylinder give the simple-graph
union on the labels used by the planted model. -/
theorem receiver_join_compact_cylinder [Finite W] {r q : ℕ}
    (K : SimpleGraph W) (A : Set W) (supported : IsSupportedOn K A)
    (f : ReceiverCylinderVertex (r + 1) q ↪ W) (D : (receiverCylinderGrid (r + 1) q).Subgraph)
    {S : Society W (Sym2 W)} {N : Neighborhood W (Sym2 W)}
    (coreGraph : S.G = (Graph.ofSimpleGraph K).induce A)
    (cylinderGraph : N.G = relabelGraph f ⟨Sym2.map f, Sym2.map.injective f.injective⟩
      ((Graph.ofSimpleGraph D.spanningCoe).induce D.verts))
    (cover : A ∪ f '' D.verts = univ)
    (shared : A ∩ f '' D.verts = S.Ω.bar)
    (P : Presentation N) (inner : IsClosedDisc P.Δ₀) (C : Fin r → Graph W (Sym2 W))
    (nest : N.IsNest P C) (rims : Disjoint N.Ω₀.bar N.Ω.bar)
    (nearBar : N.Ω₀.bar = range (f ∘ receiverCylinderToe (r + 1) (q := q)))
    (aRange : range (f ∘ receiverCylinderToe (r + 1) (q := q)) = S.Ω.bar)
    (rail : Fin q → Graph W (Sym2 W))
    (path : ∀ i, IsGraphPathWithEnds N.G (rail i) (f (receiverCylinderToe (r + 1) i))
      (f (receiverCylinderFinish (r + 1) i)))
    (near : ∀ i, (rail i).vertexSet ∩ N.Ω₀.bar = {f (receiverCylinderToe (r + 1) i)})
    (far : ∀ i, (rail i).vertexSet ∩ N.Ω.bar = {f (receiverCylinderFinish (r + 1) i)})
    (apart : Pairwise fun i j => Disjoint (rail i).vertexSet (rail j).vertexSet)
    (orientation :
      let a := f ∘ receiverCylinderToe (r + 1) (q := q)
      let b := f ∘ receiverCylinderFinish (r + 1) (q := q)
      (∀ i j k, S.Ω.IsClockwise3 (a i) (a j) (a k) → N.Ω.IsClockwise3 (b i) (b j) (b k)) ∨
      (∀ i j k, S.Ω.IsClockwise3 (a i) (a j) (a k) → N.Ω.reverse.IsClockwise3 (b i) (b j) (b k)))
    (obstruction : HasSocietyObstruction S) :
    ∃ U : Society W (Sym2 W), U.G = Graph.ofSimpleGraph (K ⊔ D.spanningCoe.map f) ∧
      IsNestedSociety U r ∧ HasSocietyObstruction U := by
  let J := K ⊔ D.spanningCoe.map f
  let G := Graph.ofSimpleGraph J
  let g : Sym2 (ReceiverCylinderVertex (r + 1) q) ↪ Sym2 W := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  have coreV : S.G.vertexSet = A := congrArg Graph.vertexSet coreGraph
  have cylV : N.G.vertexSet = f '' D.verts := congrArg Graph.vertexSet cylinderGraph
  have left : S.G ≤ G := by
    rw [coreGraph]
    refine ⟨subset_univ _, ?_⟩
    intro e x y h
    have eq : e = s(x, y) := h.1.1
    refine ⟨eq, ?_⟩
    subst e
    exact J.mem_edgeSet.2 ((sup_adj _ _ _ _).2 (Or.inl (K.mem_edgeSet.1 h.1.2)))
  have right : N.G ≤ G := by
    rw [cylinderGraph]
    refine ⟨subset_univ _, ?_⟩
    intro e x y h
    obtain ⟨ed, v, w, link, rfl, rfl, rfl⟩ := (relabelGraph_isLink f g).1 h
    have eq : ed = s(v, w) := link.1.1
    subst ed
    refine ⟨rfl, J.mem_edgeSet.2 ((sup_adj _ _ _ _).2 (Or.inr ?_))⟩
    exact map_adj_apply.2 (D.spanningCoe.mem_edgeSet.1 link.1.2)
  have union : subgraphUnion G S.G N.G = G := by
    refine le_antisymm (subgraphUnion_le left right) ⟨?_, ?_⟩
    · rw [vertexSet_subgraphUnion, coreV, cylV, cover]
      exact subset_univ _
    · intro e x y h
      rw [subgraphUnion_isLink left right]
      have eq : e = s(x, y) := h.1
      subst e
      rcases (sup_adj _ _ _ _).1 (J.mem_edgeSet.1 h.2) with leftAdj | rightAdj
      · exact Or.inl (coreGraph.symm ▸ ⟨⟨rfl, K.mem_edgeSet.2 leftAdj⟩, supported leftAdj, supported leftAdj.symm⟩)
      · obtain ⟨v, w, edge, rfl, rfl⟩ := (map_adj f D.spanningCoe x y).1 rightAdj
        have hlink : ((Graph.ofSimpleGraph D.spanningCoe).induce D.verts).IsLink s(v, w) v w :=
          ⟨⟨rfl, D.spanningCoe.mem_edgeSet.2 edge⟩, D.edge_vert edge, D.edge_vert edge.symm⟩
        exact Or.inr (cylinderGraph.symm ▸ (relabelGraph_isLink_apply f g).2 hlink)
  let a : Fin q ↪ W := ⟨f ∘ receiverCylinderToe (r + 1), f.injective.comp (receiver_cylinder_toe_injective _ _)⟩
  have finishInj : Function.Injective (receiverCylinderFinish (r + 1) (q := q)) := by
    intro i j eq
    have same := congrArg (fun v : ReceiverCylinderVertex (r + 1) q => v.1.val) eq
    change (r + 1) + 2 * i.val + 1 = (r + 1) + 2 * j.val + 1 at same
    exact Fin.ext (by omega)
  let b : Fin q ↪ W := ⟨f ∘ receiverCylinderFinish (r + 1), f.injective.comp finishInj⟩
  have actualShare : S.G.vertexSet ∩ N.G.vertexSet = S.Ω.bar := by rwa [coreV, cylV]
  rcases orientation with order | order
  · obtain ⟨U, graph, _, nested, obs⟩ := receiver_join_cylinder_of_near_bar (S := S) P inner G left right union
      (nearBar.trans aRange) actualShare rims C nest a b aRange rail path near far apart order obstruction
    exact ⟨U, graph, nested, obs⟩
  · obtain ⟨Q, hQ, hNest⟩ := receiver_reflect_cylinder_presentation P inner C nest
    obtain ⟨U, graph, _, nested, obs⟩ := receiver_join_cylinder_of_near_bar (S := S) Q hQ G left right union
      (nearBar.trans aRange) actualShare rims C hNest a b aRange rail path near far apart order obstruction
    exact ⟨U, graph, nested, obs⟩

/-- Adding the cylinder edges on the right preserves the matching at the ports. -/
theorem receiver_matched_sum_sup_right {I : Type} (L : SimpleGraph V) (R D : SimpleGraph W)
    (l : I ↪ V) (r : I ↪ W) :
    receiverMatchedSum L (R ⊔ D) l r =
      receiverMatchedSum L R l r ⊔ D.map Function.Embedding.inr := by
  ext (u | u) (v | v) <;> simp [receiverMatchedSum, sup_adj]

/-- The compact replay keeps the labels outside the cylinder and shares its toes. -/
def receiverCylinderCoreCarrier {r q : ℕ} (f : ReceiverCylinderVertex r q ↪ W)
    (vertices : Set (ReceiverCylinderVertex r q)) : Set W :=
  (f '' vertices \ range (f ∘ receiverCylinderToe r (q := q)))ᶜ

theorem receiver_cylinder_core_carrier_split {r q : ℕ} (f : ReceiverCylinderVertex r q ↪ W)
    (vertices : Set (ReceiverCylinderVertex r q)) (toes : ∀ i, receiverCylinderToe r i ∈ vertices) :
    receiverCylinderCoreCarrier f vertices ∪ f '' vertices = univ ∧
    receiverCylinderCoreCarrier f vertices ∩ f '' vertices = range (f ∘ receiverCylinderToe r (q := q)) := by
  classical
  constructor
  · refine eq_univ_iff_forall.2 (fun x => ?_)
    by_cases hx : x ∈ f '' vertices
    · exact Or.inr hx
    · exact Or.inl (fun h => hx h.1)
  · apply Subset.antisymm
    · rintro x ⟨h, hx⟩
      exact Classical.not_not.1 (fun hn => h ⟨hx, hn⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨fun h => h.2 (mem_range_self i), ⟨_, toes i, rfl⟩⟩

theorem receiver_template_inl_mem_cylinder_core {r q : ℕ} (t : Fin q ↪ V)
    (vertices : Set (ReceiverCylinderVertex r q)) (e : ReceiverTemplateVertex V r q ↪ W) (u : V) :
    e (Sum.inl u) ∈ receiverCylinderCoreCarrier ((receiverTemplateCylinderLabel t).trans e) vertices := by
  rintro ⟨⟨v, _, hv⟩, noToe⟩
  obtain ⟨i, hi, _⟩ := (receiver_template_cylinder_label_eq_inl t v u).1 (e.injective hv)
  apply noToe
  refine ⟨i, ?_⟩
  change e (receiverTemplateCylinderLabel t (receiverCylinderToe r i)) = e (Sum.inl u)
  rw [hi]
  exact hv

private theorem receiver_interval_of_clockwise3 {A : Type} {Ω : CyclicPerm A} {x y z : A}
    (h : Ω.IsClockwise3 x y z) : y ∈ Ω.interval x z := by
  obtain ⟨xy, _, yz, _, hy, _, _, _, _⟩ := Ω.isClockwise3_iff.1 h
  exact ⟨⟨hy, fun he => he.elim xy.symm yz⟩, h⟩

private theorem receiver_clockwise_sorted_from_zero {A : Type} {Ω : CyclicPerm A}
    {n : ℕ} {a : Fin (n + 1) → A}
    (zero : ∀ i j, 0 < i → i < j → Ω.IsClockwise3 (a 0) (a i) (a j))
    {i j k : Fin (n + 1)} (ij : i < j) (jk : j < k) : Ω.IsClockwise3 (a i) (a j) (a k) := by
  by_cases first : i = 0
  · subst i
    exact zero j k ij jk
  · exact (Ω.mem_interval_right_of_mem_interval_left
      (receiver_interval_of_clockwise3 (zero j k ((Fin.zero_le i).trans_lt ij) jk))
      (receiver_interval_of_clockwise3 (zero i j (Fin.pos_iff_ne_zero.2 first) ij))).2

/-- Comparing clockwise triples based at the same first index suffices
to compare all triples of the paired boundary marks. -/
theorem receiver_clockwise_transport_from_zero {A B : Type} {Ω : CyclicPerm A} {Ψ : CyclicPerm B}
    {n : ℕ} (a : Fin (n + 1) → A) (b : Fin (n + 1) → B)
    (left : ∀ i j, 0 < i → i < j → Ω.IsClockwise3 (a 0) (a i) (a j))
    (right : ∀ i j, 0 < i → i < j → Ψ.IsClockwise3 (b 0) (b i) (b j)) :
    ∀ i j k, Ω.IsClockwise3 (a i) (a j) (a k) → Ψ.IsClockwise3 (b i) (b j) (b k) := by
  have first {i j k : Fin (n + 1)} (ij : i < j) (ik : i < k)
      (h : Ω.IsClockwise3 (a i) (a j) (a k)) : Ψ.IsClockwise3 (b i) (b j) (b k) := by
    by_cases jk : j < k
    · exact receiver_clockwise_sorted_from_zero right ij jk
    · obtain ⟨ab, ac, bc, ha, hb, hc, _, _, _⟩ := Ω.isClockwise3_iff.1 h
      have kj : k < j := (not_lt.1 jk).lt_of_ne (fun eq => bc (congrArg a eq.symm))
      have wrong := receiver_clockwise_sorted_from_zero left ik kj
      rcases Ω.isClockwise3_trichotomy ha hb hc ab ac bc with h' | h'
      · exact (h'.2 wrong).elim
      · exact (h'.2 h).elim
  intro i j k h
  obtain ⟨ab, ac, bc, _, _, _, _, _, _⟩ := Ω.isClockwise3_iff.1 h
  rcases lt_or_gt_of_ne (fun eq => ab (congrArg a eq)) with ij | ji
  · rcases lt_or_gt_of_ne (fun eq => ac (congrArg a eq)) with ik | ki
    · exact first ij ik h
    · exact Ψ.isClockwise3_rotate (first ki (ki.trans ij) (Ω.isClockwise3_rotate (Ω.isClockwise3_rotate h)))
  · rcases lt_or_gt_of_ne (fun eq => bc (congrArg a eq)) with jk | kj
    · exact Ψ.isClockwise3_rotate (Ψ.isClockwise3_rotate (first jk ji (Ω.isClockwise3_rotate h)))
    · exact Ψ.isClockwise3_rotate (first (kj.trans ji) kj (Ω.isClockwise3_rotate (Ω.isClockwise3_rotate h)))

/-- The reference presentation reads the finishes either in increasing index
order or in its reverse. Only that choice of orientation is needed for replay. -/
theorem receiver_cylinder_finish_index_order (r k : ℕ)
    {Ω : CyclicPerm (ReceiverCylinderVertex (r + 1) (k + 3))}
    (far : Ω.bar = receiverCylinderRingVertices (k + 3) (0 : Fin (r + 1)))
    (pt : ReceiverCylinderVertex (r + 1) (k + 3) → ℂ)
    (coordinates : ∀ v, pt v = receiverComplexCoordinates (GM16.rectangularGridPoint v))
    (φ : Circle ≃ₜ discBd (receiverCylinderRingDisc (k + 3) (0 : Fin (r + 1))))
    (agree : AgreesWithOArcHomeo pt Ω (discBd (receiverCylinderRingDisc (k + 3) (0 : Fin (r + 1)))) φ) :
    (∀ i j : Fin (k + 3), 0 < i → i < j → Ω.IsClockwise3 (receiverCylinderFinish (r + 1) 0)
      (receiverCylinderFinish (r + 1) i) (receiverCylinderFinish (r + 1) j)) ∨
    (∀ i j : Fin (k + 3), 0 < i → i < j → Ω.reverse.IsClockwise3 (receiverCylinderFinish (r + 1) 0)
      (receiverCylinderFinish (r + 1) i) (receiverCylinderFinish (r + 1) j)) := by
  let a : Fin (k + 3) ↪ ReceiverCylinderVertex (r + 1) (k + 3) := ⟨receiverCylinderFinish (r + 1), by
    intro i j eq
    have same := congrArg (fun v : ReceiverCylinderVertex (r + 1) (k + 3) => v.1.val) eq
    change (r + 1) + 2 * i.val + 1 = (r + 1) + 2 * j.val + 1 at same
    exact Fin.ext (by omega)⟩
  have placed (i : Fin (k + 3)) : a i ∈ Ω.bar := by
    rw [far]
    refine Or.inl ⟨Or.inr rfl, ?_, ?_⟩
    · change r + 1 ≤ (r + 1) + 2 * i.val + 1
      omega
    · change (r + 1) + 2 * i.val + 1 ≤ (r + 1) + 2 * (k + 3) + 2
      have := i.isLt
      omega
  have inj : Function.Injective pt := by
    intro u v eq
    rw [coordinates, coordinates] at eq
    exact GM16.rectangularGridPoint_injective _ _ (receiverComplexCoordinates.injective eq)
  refine receiver_clockwise_or_reverse_of_alternation agree inj.injOn a placed (fun i j l hi hij hjl => ?_)
  change PairsCrossOn _ (pt (receiverCylinderFinish (r + 1) (0 : Fin (k + 3))))
    (pt (receiverCylinderFinish (r + 1) j)) (pt (receiverCylinderFinish (r + 1) i))
    (pt (receiverCylinderFinish (r + 1) l))
  rw [coordinates, coordinates, coordinates, coordinates]
  exact receiver_cylinder_finish_alternation r k i j l hi hij hjl

/-- Choose the orientation of the registered far rim that preserves the
order of the paired compact obstruction labels. -/
theorem receiver_cylinder_relabelled_orientation (r k : ℕ)
    (f : ReceiverCylinderVertex (r + 1) (k + 3) ↪ W) (sourceOrder : CyclicPerm W)
    (Ω : CyclicPerm (ReceiverCylinderVertex (r + 1) (k + 3)))
    (source : ∀ i j : Fin (k + 3), 0 < i → i < j → sourceOrder.IsClockwise3
      (f (receiverCylinderToe (r + 1) (0 : Fin (k + 3)))) (f (receiverCylinderToe (r + 1) i))
      (f (receiverCylinderToe (r + 1) j)))
    (target :
      (∀ i j : Fin (k + 3), 0 < i → i < j → Ω.IsClockwise3 (receiverCylinderFinish (r + 1) 0)
        (receiverCylinderFinish (r + 1) i) (receiverCylinderFinish (r + 1) j)) ∨
      (∀ i j : Fin (k + 3), 0 < i → i < j → Ω.reverse.IsClockwise3 (receiverCylinderFinish (r + 1) 0)
        (receiverCylinderFinish (r + 1) i) (receiverCylinderFinish (r + 1) j))) :
    let a := f ∘ receiverCylinderToe (r + 1) (q := k + 3)
    let b := f ∘ receiverCylinderFinish (r + 1) (q := k + 3)
    let Ψ := relabelCyclicPerm f Ω
    (∀ i j l, sourceOrder.IsClockwise3 (a i) (a j) (a l) → Ψ.IsClockwise3 (b i) (b j) (b l)) ∨
    (∀ i j l, sourceOrder.IsClockwise3 (a i) (a j) (a l) → Ψ.reverse.IsClockwise3 (b i) (b j) (b l)) := by
  intro a b Ψ
  rcases target with forward | backward
  · refine Or.inl (receiver_clockwise_transport_from_zero a b source (fun i j hi hij => ?_))
    exact (isClockwiseSeq_relabelCyclicPerm_iff f Ω _).2 (forward i j hi hij)
  · refine Or.inr (receiver_clockwise_transport_from_zero a b source (fun i j hi hij => ?_))
    apply GM14.isClockwise3_reverse_iff.2
    exact (isClockwiseSeq_relabelCyclicPerm_iff f Ω _).2 (GM14.isClockwise3_reverse_iff.1 (backward i j hi hij))

end Paper2.HighTangle
