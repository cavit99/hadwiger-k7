module

public import Paper2.HighTangle.ConnectedPockets
public import Paper2.HighTangle.PlanarMinor
public import Paper2.HighTangle.ReceiverCount
import GraphMinor.Surface.DiscGrow

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- Deleting the open disc inside a retained connected rim preserves
connectivity in a bridge containing that rim. -/
theorem connected_bridge_after_disc_deletion {B S C : Set V}
    (hB : (G.induce B).Connected) (hC : (G.induce C).Connected)
    (hCB : C ⊆ B) (hCS : C ⊆ S)
    (hrim : ∀ {u v}, u ∈ B → u ∈ S → v ∈ B → v ∉ S → G.Adj u v → u ∈ C) :
    ((G.induce S).induce (Subtype.val ⁻¹' B)).Connected := by
  let H := (G.induce S).induce (Subtype.val ⁻¹' B)
  let incl : G.induce C →g H := ⟨fun x => ⟨⟨x.val, hCS x.2⟩, hCB x.2⟩, fun h => h⟩
  obtain ⟨c, hc⟩ := Set.nonempty_coe_sort.1 hC.nonempty
  let start : ↥(Subtype.val ⁻¹' B : Set S) := incl ⟨c, hc⟩
  have reaches {a b : B} (p : (G.induce B).Walk a b)
      (ha : ∀ h : a.val ∈ S, H.Reachable start ⟨⟨a.val, h⟩, a.2⟩) :
      ∀ h : b.val ∈ S, H.Reachable start ⟨⟨b.val, h⟩, b.2⟩ := by
    induction p with
    | nil => exact ha
    | @cons u v w e p ih =>
      apply ih
      intro hv
      by_cases hu : u.val ∈ S
      · exact (ha hu).trans (show H.Adj ⟨⟨u.val, hu⟩, u.2⟩ ⟨⟨v.val, hv⟩, v.2⟩ from e).reachable
      · have hvC : v.val ∈ C := hrim v.2 hv u.2 hu e.symm
        exact (hC.preconnected ⟨c, hc⟩ ⟨v.val, hvC⟩).map incl
  refine (connected_iff_exists_forall_reachable H).2 ⟨start, ?_⟩
  rintro ⟨⟨v, hv⟩, hvB⟩
  obtain ⟨p⟩ := hB.preconnected ⟨c, hCB hc⟩ ⟨v, hvB⟩
  exact reaches p (fun _ => Reachable.rfl) hv

/-- Contract the surviving completed bridge to one hub, retaining every
vertex and edge off the bridge and exactly the original external contacts. -/
theorem bridge_hub_minor_of_completion {I : Type} {B S : Set V} (D : I → Set S)
    (hOutside : Bᶜ ⊆ S)
    (hCollar : ∀ {u v}, u ∈ B → v ∉ B → G.Adj u v → u ∈ S)
    (hD : ∀ i, D i ⊆ Subtype.val ⁻¹' B)
    (hN : ∀ i, boundary (G.induce S) (D i) ⊆ Subtype.val ⁻¹' B)
    (hconn : ((pocketCompletion (G.induce S) D).induce
      (fun w => w.val.val ∈ B)).Connected) :
    IsMinor (addExteriorVertex (G.induce Bᶜ) (Subtype.val ⁻¹' boundary G B))
      (pocketCompletion (G.induce S) D) := by
  let W := ↥((⋃ i, D i)ᶜ)
  let K := pocketCompletion (G.induce S) D
  let incl (v : ↥Bᶜ) : W := ⟨⟨v.val, hOutside v.2⟩, fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact v.2 (hD i hi)⟩
  have hinj : Function.Injective incl := fun _ _ h =>
    Subtype.ext (congrArg (fun x : W => x.val.val) h)
  let bag : Option ↥Bᶜ → Set W
    | none => {w | w.val.val ∈ B}
    | some v => {incl v}
  have hbridge (v : ↥Bᶜ) (hv : v.val ∈ boundary G B) :
      ∃ u ∈ bag none, K.Adj u (incl v) := by
    obtain ⟨_, u, hu, edge⟩ := hv
    let uS : S := ⟨u, hCollar hu v.2 edge.symm⟩
    have huD : uS ∉ ⋃ i, D i := by
      intro huD
      obtain ⟨i, hui⟩ := mem_iUnion.1 huD
      have hvN : (incl v).val ∈ boundary (G.induce S) (D i) :=
        ⟨fun h => v.2 (hD i h), uS, hui, edge⟩
      exact v.2 (hN i hvN)
    refine ⟨⟨uS, huD⟩, hu, ?_⟩
    exact ⟨fun h => edge.ne (congrArg (fun x : W => x.val.val) h).symm, Or.inl edge.symm⟩
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · intro i
    cases i with
    | none => exact hconn
    | some v =>
      refine (connected_iff_exists_forall_reachable _).2 ⟨⟨incl v, rfl⟩, ?_⟩
      rintro ⟨w, hw⟩
      have he : w = incl v := hw
      subst w
      exact Reachable.rfl
  · intro i j hij
    apply Set.disjoint_left.2
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some v =>
        intro w hi hj
        obtain rfl : w = incl v := hj
        exact v.2 hi
    | some u =>
      cases j with
      | none =>
        intro w hi hj
        obtain rfl : w = incl u := hi
        exact u.2 hj
      | some v =>
        intro w hi hj
        have hu : w = incl u := hi
        exact hij (congrArg some (hinj (hu.symm.trans hj)))
  · intro i j h
    cases i with
    | none =>
      cases j with
      | none => exact h.elim
      | some v =>
        obtain ⟨u, hu, e⟩ := hbridge v h
        exact ⟨u, hu, incl v, rfl, e⟩
    | some u =>
      cases j with
      | none =>
        obtain ⟨v, hv, e⟩ := hbridge u h
        exact ⟨incl u, rfl, v, hv, e.symm⟩
      | some v =>
        have e : G.Adj u.val v.val := h
        exact ⟨incl u, rfl, incl v, rfl,
          ⟨fun k => e.ne (congrArg (fun x : W => x.val.val) k), Or.inl e⟩⟩

/-- In the no-cross case of Lemma 4.1 replacing the whole bridge by a hub
joined to the original attachments gives a planar graph.
The annular sets express the separation and contact properties in the
original disc drawing. -/
theorem annular_no_cross_bridge_hub [Finite V] (yu : Yu2003_2_4)
    (hG : IsKConnected 4 G) {S B : Set V} (x : Fin 4 ↪ S)
    (rings rails inside : Fin 4 → Set S) (rim : Set S) (fourth : Fin 4)
    (hxrim : range x ⊆ rim) (hxrail : ∀ i, x i ∈ rails i)
    (hsep : ∀ u ∈ S \ Subtype.val '' rim, ∀ v ∉ S, ¬ G.Adj u v)
    (hn : ¬ ∃ (P : (G.induce S).Walk (x 0) (x 2)) (Q : (G.induce S).Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support})
    (hRconn : ∀ i, ((G.induce S).induce (rings i)).Connected)
    (hPconn : ∀ i, ((G.induce S).induce (rails i)).Connected)
    (hRdis : Pairwise fun i j => Disjoint (rings i) (rings j))
    (hPdis : Pairwise fun i j => Disjoint (rails i) (rails j))
    (hmet : ∀ i j, (rings i ∩ rails j).Nonempty) (hr : ∀ i, rim ⊆ inside i)
    (hinside : ∀ i, inside i ⊆ inside fourth)
    (hboundary : ∀ i, boundary (G.induce S) (inside i) ⊆ rings i)
    (hB : (G.induce B).Connected) (hC : (G.induce (Subtype.val '' rim)).Connected)
    (hOutside : Bᶜ ⊆ S) (hCollar : ∀ {u v}, u ∈ B → v ∉ B → G.Adj u v → u ∈ S)
    (hInner : inside fourth ∪ rings fourth ⊆ Subtype.val ⁻¹' B)
    (hsurvive : (Subtype.val ⁻¹' B \ inside fourth : Set S).Nonempty) :
    IsPlanar (addExteriorVertex (G.induce Bᶜ) (Subtype.val ⁻¹' boundary G B)) := by
  obtain ⟨I, D, _, _, hD, hdd, hplanar⟩ := annular_completion_of_no_cross yu hG
    x rings rails inside rim fourth hxrim hxrail hsep hn hRconn hPconn hRdis hPdis hmet hr hinside hboundary
  have hRimB : Subtype.val '' rim ⊆ B := by
    rintro _ ⟨v, hv, rfl⟩
    exact hInner (Or.inl (hr fourth hv))
  have hRimS : Subtype.val '' rim ⊆ S := by
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hBridge := connected_bridge_after_disc_deletion hB hC hRimB hRimS
    (fun {_ _} _ hu _ hv e => by
      by_contra he
      exact hsep _ ⟨hu, he⟩ _ hv e)
  have hconn := pocketCompletion_connected hdd hBridge (by
    obtain ⟨z, hz, hz'⟩ := hsurvive
    exact ⟨z, hz, fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hz' ((hD i).1 hi)⟩)
  obtain ⟨M⟩ := bridge_hub_minor_of_completion D hOutside hCollar
    (fun i => (hD i).1.trans (subset_union_left.trans hInner))
    (fun i => (hD i).2.trans hInner) hconn
  exact planar_of_minor_model hplanar M

/-- Combine two positioned drawings. Their drawn sets may meet only at the
coincident points of the shared vertices. -/
theorem planar_of_aligned_drawings {G₁ G₂ : SimpleGraph V} {R₁ R₂ : Set V}
    (d₁ : PlaneEmbedding G₁ R₁) (d₂ : PlaneEmbedding G₂ R₂)
    (hcover : ∀ v, v ∈ R₁ ∨ v ∈ R₂)
    (hedge : ∀ {u v}, G.Adj u v →
      (u ∈ R₁ ∧ v ∈ R₁ ∧ G₁.Adj u v) ∨ (u ∈ R₂ ∧ v ∈ R₂ ∧ G₂.Adj u v))
    (hagrees : ∀ v ∈ R₁ ∩ R₂, d₁.pt v = d₂.pt v)
    (hmeet : d₁.U ∩ d₂.U ⊆ d₁.pt '' (R₁ ∩ R₂)) : IsPlanar G := by
  classical
  let pt (v : V) := if v ∈ R₁ then d₁.pt v else d₂.pt v
  let inFirst (u v : V) := u ∈ R₁ ∧ v ∈ R₁ ∧ G₁.Adj u v
  let line (u v : V) := if inFirst u v then d₁.line u v else d₂.line u v
  have pt₁ {v : V} (hv : v ∈ R₁) : pt v = d₁.pt v := ite_eq_left hv
  have pt₂ {v : V} (hv : v ∈ R₂) : pt v = d₂.pt v := by
    by_cases hv₁ : v ∈ R₁
    · exact (pt₁ hv₁).trans (hagrees _ ⟨hv₁, hv⟩)
    · exact ite_eq_right hv₁
  have points {u v : V} (hu : u ∈ R₁) (hv : v ∈ R₂) (he : d₁.pt u = d₂.pt v) : u = v := by
    obtain ⟨w, hw, hw'⟩ := hmeet ⟨d₁.pt_mem_U hu, he ▸ d₂.pt_mem_U hv⟩
    have hwu := d₁.injOn hw.1 hu hw'
    have hwv := d₂.injOn hw.2 hv ((hagrees w hw).symm.trans (hw'.trans he))
    exact hwu.symm.trans hwv
  have route {u v : V} (h : G.Adj u v) :
      (u ∈ R₁ ∧ v ∈ R₁ ∧ G₁.Adj u v ∧ line u v = d₁.line u v) ∨
      (u ∈ R₂ ∧ v ∈ R₂ ∧ G₂.Adj u v ∧ line u v = d₂.line u v) := by
    by_cases he : inFirst u v
    · exact Or.inl ⟨he.1, he.2.1, he.2.2, ite_eq_left he⟩
    · obtain ⟨hu, hv, h₂⟩ := (hedge h).resolve_left he
      exact Or.inr ⟨hu, hv, h₂, ite_eq_right he⟩
  have mixed {u v a b : V} (hu : u ∈ R₁) (hv : v ∈ R₁) (e₁ : G₁.Adj u v)
      (ha : a ∈ R₂) (hb : b ∈ R₂) (e₂ : G₂.Adj a b) :
      d₁.line u v ∩ d₂.line a b ⊆ pt '' ({u, v} ∩ {a, b}) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hmeet ⟨d₁.line_subset_U hu hv e₁ hz.1, d₂.line_subset_U ha hb e₂ hz.2⟩
    have hw₁ := d₁.avoid u hu v hv e₁ w hw.1 hz.1
    have hw₂ := d₂.avoid a ha b hb e₂ w hw.2 ((hagrees w hw) ▸ hz.2)
    exact ⟨w, ⟨hw₁, hw₂⟩, pt₁ hw.1⟩
  refine ⟨{
    pt := pt
    line := line
    finite := (show R₁ ∪ R₂ = univ from eq_univ_of_forall hcover) ▸ d₁.finite.union d₂.finite
    injOn := ?_
    line_comm := ?_
    isLine := ?_
    inter := ?_
    avoid := ?_ }⟩
  · intro u _ v _ h
    rcases hcover u with hu | hu <;> rcases hcover v with hv | hv
    · exact d₁.injOn hu hv ((pt₁ hu).symm.trans (h.trans (pt₁ hv)))
    · exact points hu hv ((pt₁ hu).symm.trans (h.trans (pt₂ hv)))
    · exact (points hv hu ((pt₁ hv).symm.trans (h.symm.trans (pt₂ hu)))).symm
    · exact d₂.injOn hu hv ((pt₂ hu).symm.trans (h.trans (pt₂ hv)))
  · intro u v
    have hc : inFirst u v ↔ inFirst v u := by
      constructor <;> rintro ⟨hu, hv, e⟩ <;> exact ⟨hv, hu, e.symm⟩
    by_cases h : inFirst u v
    · simpa only [line, ite_eq_left h, ite_eq_left (hc.mp h)] using d₁.line_comm u v
    · simpa only [line, ite_eq_right h, ite_eq_right (fun hv => h (hc.mpr hv))] using d₂.line_comm u v
  · intro u _ v _ e
    rcases route e with ⟨hu, hv, e₁, hline⟩ | ⟨hu, hv, e₂, hline⟩
    · simpa only [hline, pt₁ hu, pt₁ hv] using d₁.isLine u hu v hv e₁
    · simpa only [hline, pt₂ hu, pt₂ hv] using d₂.isLine u hu v hv e₂
  · intro u _ v _ a _ b _ e e' hne z hz
    rcases route e with ⟨hu, hv, e, hline⟩ | ⟨hu, hv, e, hline⟩ <;>
      rcases route e' with ⟨ha, hb, e', hline'⟩ | ⟨ha, hb, e', hline'⟩ <;>
      rw [hline, hline'] at hz
    · obtain ⟨w, hw, rfl⟩ := d₁.inter u hu v hv a ha b hb e e' hne hz
      have hw₁ : w ∈ R₁ := hw.1.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)
      exact ⟨w, hw, pt₁ hw₁⟩
    · exact mixed hu hv e ha hb e' hz
    · obtain ⟨w, hw, eh⟩ := mixed ha hb e' hu hv e ⟨hz.2, hz.1⟩
      exact ⟨w, ⟨hw.2, hw.1⟩, eh⟩
    · obtain ⟨w, hw, rfl⟩ := d₂.inter u hu v hv a ha b hb e e' hne hz
      have hw₂ : w ∈ R₂ := hw.1.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)
      exact ⟨w, hw, pt₂ hw₂⟩
  · intro u _ v _ e w _ h
    rcases route e with ⟨hu, hv, e, hline⟩ | ⟨hu, hv, e, hline⟩ <;> rw [hline] at h
    · rcases hcover w with hw | hw
      · exact d₁.avoid u hu v hv e w hw ((pt₁ hw) ▸ h)
      · have hU₁ := d₁.line_subset_U hu hv e h
        have hU₂ : pt w ∈ d₂.U := (pt₂ hw).symm ▸ d₂.pt_mem_U hw
        obtain ⟨z, hz, hp⟩ := hmeet ⟨hU₁, hU₂⟩
        have hzw : z = w := points hz.1 hw (hp.trans (pt₂ hw))
        subst z
        exact d₁.avoid u hu v hv e w hz.1 (hp.symm ▸ h)
    · rcases hcover w with hw | hw
      · have hU₁ : pt w ∈ d₁.U := (pt₁ hw).symm ▸ d₁.pt_mem_U hw
        have hU₂ := d₂.line_subset_U hu hv e h
        obtain ⟨z, hz, hp⟩ := hmeet ⟨hU₁, hU₂⟩
        have hzw : z = w := d₁.injOn hz.1 hw (hp.trans (pt₁ hw))
        subst z
        exact d₂.avoid u hu v hv e w hz.2 ((pt₂ hz.2) ▸ h)
      · exact d₂.avoid u hu v hv e w hw ((pt₂ hw) ▸ h)

/-- Move a plane drawing by a map that is continuous and injective on its
drawn set, preserving the literal vertex and edge labels. -/
theorem plane_drawing_image {R : Set V} (d : PlaneEmbedding G R) (f : ℂ → ℂ)
    (hf : ContinuousOn f d.U) (hi : InjOn f d.U) :
    ∃ d' : PlaneEmbedding G R, d'.pt = f ∘ d.pt ∧ d'.U = f '' d.U := by
  let d' : PlaneEmbedding G R := {
    pt := f ∘ d.pt
    line := fun u v => f '' d.line u v
    finite := d.finite
    injOn := fun u hu v hv he => d.injOn hu hv (hi (d.pt_mem_U hu) (d.pt_mem_U hv) he)
    line_comm := fun u v => congrArg (fun X => f '' X) (d.line_comm u v)
    isLine := by
      intro u hu v hv e
      obtain ⟨a, ha, hr, h₀, h₁⟩ := (d.isLine u hu v hv e).exists_arc
      have hm (t : unitInterval) : a t ∈ d.U := d.line_subset_U hu hv e (hr ▸ mem_range_self t)
      have hfa : IsArcMap (f ∘ a) :=
        ⟨hf.comp_continuous ha.1 hm, fun s t h => ha.2 (hi (hm s) (hm t) h)⟩
      simpa only [range_comp, hr, Function.comp_apply, h₀, h₁] using hfa.isLineWithEnds
    inter := by
      intro u hu v hv a ha b hb e e' hne
      rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
      obtain rfl : y = x := hi (d.line_subset_U ha hb e' hy) (d.line_subset_U hu hv e hx) he
      obtain ⟨w, hw, rfl⟩ := d.inter u hu v hv a ha b hb e e' hne ⟨hx, hy⟩
      exact ⟨w, hw, rfl⟩
    avoid := by
      intro u hu v hv e w hw h
      obtain ⟨x, hx, he⟩ := h
      have heq : x = d.pt w := hi (d.line_subset_U hu hv e hx) (d.pt_mem_U hw) he
      exact d.avoid u hu v hv e w hw (heq ▸ hx)
  }
  refine ⟨d', rfl, ?_⟩
  dsimp only [d', PlaneEmbedding.U]
  rw [image_union, image_image]
  simp only [image_iUnion, Function.comp_def]

end Paper2.HighTangle
