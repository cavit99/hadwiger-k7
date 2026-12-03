module

public import Paper2.HighTangle.LadderLift
public import Paper2.HighTangle.RootedPlanting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor Surface

/-- Index each unordered template edge by its increasing orientation. -/
def TemplateEdge {U : Type} [LinearOrder U] (H : SimpleGraph U) :=
  {e : U × U // e.1 < e.2 ∧ H.Adj e.1 e.2}

/-- A subdivision of a simple template by disjoint replacement paths. -/
structure TemplateSubdivision {U V : Type} [LinearOrder U] (H : SimpleGraph U) (G : SimpleGraph V) where
  vertex : U ↪ V
  path : ∀ e : TemplateEdge H, G.Walk (vertex e.val.1) (vertex e.val.2)
  simple : ∀ e, (path e).IsPath
  branches : ∀ e x, x ∈ (path e).support → x ∈ range vertex →
    x = vertex e.val.1 ∨ x = vertex e.val.2
  disjoint : ∀ e f, e ≠ f → ∀ x, x ∈ (path e).support → x ∈ (path f).support → x ∈ range vertex

private noncomputable def portEdge {U : Type} [LinearOrder U] {H : SimpleGraph U}
    (u : U) (w : H.neighborSet u) : TemplateEdge H :=
  if h : u < w.val then ⟨(u, w.val), h, w.property⟩
  else ⟨(w.val, u), lt_of_le_of_ne (le_of_not_gt h) w.property.ne.symm, w.property.symm⟩

private theorem portEdge_vertex {U : Type} [LinearOrder U] {H : SimpleGraph U}
    (u : U) (w : H.neighborSet u) :
    u = (portEdge u w).val.1 ∨ u = (portEdge u w).val.2 := by
  by_cases h : u < w.val <;> simp [portEdge, h]

/-- The subcubic minor lift used in Theorem 4.2 and Lemma 4.4. Prescribed
roots in distinct branch sets of vertices of degree at most one become
the actual subdivision vertices. -/
theorem subcubic_subdivision_with_leaf_roots {U V : Type} [Finite U] [LinearOrder U]
    {H : SimpleGraph U} {G : SimpleGraph V} (M : MinorModel H G)
    (hdeg : ∀ u, degree H u ≤ 3) (R : Set U) (root : R → V)
    (hroot : ∀ u : R, root u ∈ M.bag u.val) (hleaf : ∀ u : R, degree H u.val ≤ 1) :
    ∃ S : TemplateSubdivision H G, (∀ u : R, S.vertex u.val = root u) ∧
      ∀ e x, x ∈ (S.path e).support → x ∈ M.bag e.val.1 ∪ M.bag e.val.2 := by
  classical
  choose left hl right hr hadj using fun e : TemplateEdge H => M.contact e.property.2
  let port (u : U) (w : H.neighborSet u) : M.bag u :=
    if h : u < w.val then
      let e : TemplateEdge H := ⟨(u, w.val), h, w.property⟩
      ⟨left e, hl e⟩
    else
      let e : TemplateEdge H :=
        ⟨(w.val, u), lt_of_le_of_ne (le_of_not_gt h) w.property.ne.symm, w.property.symm⟩
      ⟨right e, hr e⟩
  have localArms (u : U) : ∃ (c : M.bag u)
      (P : ∀ w : H.neighborSet u, (G.induce (M.bag u)).Walk c (port u w)),
      (∀ w, (P w).IsPath) ∧
      (∀ w w', w ≠ w' → ∀ x ∈ (P w).support, x ∈ (P w').support → x = c) ∧
      ∀ h : u ∈ R, c.val = root ⟨u, h⟩ := by
    by_cases hu : u ∈ R
    · let c : M.bag u := ⟨root ⟨u, hu⟩, hroot ⟨u, hu⟩⟩
      let P (w : H.neighborSet u) := ((M.connected u).preconnected c (port u w)).some.toPath
      have hs (v w : H.neighborSet u) : v = w :=
        Subtype.ext ((Set.ncard_le_one (Set.toFinite _)).1
          (hleaf ⟨u, hu⟩) v.val v.property w.val w.property)
      exact ⟨c, fun w => (P w).val, fun w => (P w).property,
        fun w w' h => (h (hs w w')).elim, fun _ => rfl⟩
    · let := Fintype.ofFinite (H.neighborSet u)
      have hs : Fintype.card (H.neighborSet u) ≤ 3 := by
        rw [← Nat.card_eq_fintype_card]
        exact hdeg u
      let slot := (Fintype.equivFin (H.neighborSet u)).toEmbedding.trans (Fin.castLEEmb hs)
      let a (k : Fin 3) : M.bag u :=
        if h : ∃ w, slot w = k then port u h.choose else (M.connected u).nonempty.some
      have ha (w : H.neighborSet u) : a (slot w) = port u w := by
        unfold a
        split
        · rename_i h
          exact congrArg (port u) (slot.injective h.choose_spec)
        · rename_i hn
          exact (hn ⟨w, rfl⟩).elim
      obtain ⟨c, Q, hQ, hmeet⟩ := paths_from_three_attachments (M.connected u).preconnected a
      refine ⟨c, fun w => (Q (slot w)).copy rfl (ha w), ?_, ?_, fun h => (hu h).elim⟩
      · intro w
        simpa only [Walk.isPath_def, Walk.support_copy] using (hQ (slot w)).support_nodup
      · intro w w' hne x hx hx'
        exact hmeet _ _ (slot.injective.ne hne) x (by simpa using hx) (by simpa using hx')
  choose c arm harm hmeet hroot' using localArms
  let C : U ↪ V := ⟨fun u => (c u).val, by
    intro u v he
    change (c u).val = (c v).val at he
    by_contra hn
    exact Set.disjoint_left.1 (M.disjoint hn) (c u).property (he.symm ▸ (c v).property)⟩
  let P (u : U) (w : H.neighborSet u) : G.Walk (C u) (port u w).val :=
    (arm u w).map ⟨Subtype.val, fun h => h⟩
  have hP (u : U) (w : H.neighborSet u) : (P u w).IsPath :=
    (harm u w).map Subtype.val_injective
  have hbag {u w x} (h : x ∈ (P u w).support) : x ∈ M.bag u := by
    rw [show (P u w).support = (arm u w).support.map Subtype.val from Walk.support_map ..] at h
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 h
    exact y.property
  let first (e : TemplateEdge H) : H.neighborSet e.val.1 := ⟨e.val.2, e.property.2⟩
  let last (e : TemplateEdge H) : H.neighborSet e.val.2 := ⟨e.val.1, e.property.2.symm⟩
  have hfirst (e : TemplateEdge H) : (port e.val.1 (first e)).val = left e := by
    change (port e.val.1 ⟨e.val.2, e.property.2⟩).val = left e
    simp [port, e.property.1]
    cases e
    rfl
  have hlast (e : TemplateEdge H) : (port e.val.2 (last e)).val = right e := by
    change (port e.val.2 ⟨e.val.1, e.property.2.symm⟩).val = right e
    simp [port, e.property.1.not_gt]
    cases e
    rfl
  have portFirst (e : TemplateEdge H) : portEdge e.val.1 (first e) = e := by
    change portEdge e.val.1 ⟨e.val.2, e.property.2⟩ = e
    simp [portEdge, e.property.1]
    cases e
    rfl
  have portLast (e : TemplateEdge H) : portEdge e.val.2 (last e) = e := by
    change portEdge e.val.2 ⟨e.val.1, e.property.2.symm⟩ = e
    simp [portEdge, e.property.1.not_gt]
    cases e
    rfl
  let join (e : TemplateEdge H) :
      G.Adj (port e.val.1 (first e)).val (port e.val.2 (last e)).val :=
    (hfirst e).symm ▸ (hlast e).symm ▸ hadj e
  let Q (e : TemplateEdge H) : G.Walk (C e.val.1) (C e.val.2) :=
    (P e.val.1 (first e)).append (.cons (join e) (P e.val.2 (last e)).reverse)
  have hloc (e : TemplateEdge H) {x : V} (hx : x ∈ (Q e).support) :
      ∃ u w, e = portEdge u w ∧ x ∈ (P u w).support := by
    change x ∈ ((P e.val.1 (first e)).append (.cons (join e) (P e.val.2 (last e)).reverse)).support at hx
    simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse] at hx
    have before (h : x ∈ (P e.val.1 (first e)).support) :
        ∃ u w, e = portEdge u w ∧ x ∈ (P u w).support :=
      ⟨e.val.1, first e, (portFirst e).symm, h⟩
    rcases hx with hx | he | hx
    · exact before hx
    · exact before (he.symm ▸ (P e.val.1 (first e)).end_mem_support)
    · exact ⟨e.val.2, last e, (portLast e).symm, hx⟩
  have hQ (e : TemplateEdge H) : (Q e).IsPath := by
    have hne : e.val.1 ≠ e.val.2 := e.property.1.ne
    have hsep {x} (hx : x ∈ (P e.val.1 (first e)).support)
        (hy : x ∈ (P e.val.2 (last e)).support) : False :=
      Set.disjoint_left.1 (M.disjoint hne) (hbag hx) (hbag hy)
    have hcons : (Walk.cons (join e) (P e.val.2 (last e)).reverse).IsPath :=
      cons_isPath (hP e.val.2 (last e)).reverse fun h =>
        hsep (P e.val.1 (first e)).end_mem_support
          (by simpa only [Walk.support_reverse, List.mem_reverse] using h)
    apply append_isPath (hP e.val.1 (first e)) hcons
    intro x hx hy
    exact (List.mem_cons.1 hy).resolve_right (fun h =>
      hsep hx (by simpa only [Walk.support_reverse, List.mem_reverse] using h))
  have owner {u v x} (hu : x ∈ M.bag u) (hv : x ∈ M.bag v) : u = v := by
    by_contra hne
    exact Set.disjoint_left.1 (M.disjoint hne) hu hv
  refine ⟨⟨C, Q, hQ, ?_, ?_⟩, fun u => hroot' u.val u.property, ?_⟩
  · rintro e x hx ⟨v, rfl⟩
    obtain ⟨u, w, rfl, hu⟩ := hloc e hx
    have he := owner (hbag hu) (c v).property
    subst v
    exact (portEdge_vertex u w).imp (congrArg C) (congrArg C)
  · intro e f hne x hx hy
    obtain ⟨u, w, rfl, hu⟩ := hloc e hx
    obtain ⟨v, z, rfl, hv⟩ := hloc f hy
    have he := owner (hbag hu) (hbag hv)
    subst v
    have hwz : w ≠ z := fun h => hne (congrArg (portEdge u) h)
    have supportMap (w : H.neighborSet u) :
        (P u w).support = (arm u w).support.map Subtype.val := Walk.support_map ..
    rw [supportMap, List.mem_map] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, he⟩ := hv
    exact ⟨u, congrArg Subtype.val (hmeet u w z hwz a ha (Subtype.ext he ▸ hb)).symm⟩
  · intro e x hx
    obtain ⟨u, w, rfl, hu⟩ := hloc e hx
    have h := hbag hu
    exact (portEdge_vertex u w).elim (fun he => Or.inl (he ▸ h)) (fun he => Or.inr (he ▸ h))

/-- Plant a drawn subcubic template with each nominated leaf lying in its
own dispersed supply. This is the rooted planting step of Theorem 4.2. -/
theorem plant_subcubic_from_dispersed_supplies (dt : DT2014_27)
    {S : Type} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S)
    {U : Type} [Finite U] [LinearOrder U] {H : SimpleGraph U}
    (template : SurfaceGraphDrawing S H) (hdeg : ∀ u, degree H u ≤ 3) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V} (D : SurfaceGraphDrawing S G)
      {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
      {dist : Set S → Set S → ℕ}, GM14.HasTangleMetric D.drawing θ T dist →
      d ≤ θ → let δ := fun x y => dist {(D.vertex x).val} {(D.vertex y).val}
      (∀ x, δ x x = 0) → (∀ x y, δ x y = δ y x) →
      (∀ x y z, δ x z ≤ δ x y + δ y z) →
      ∀ {k : ℕ} (leaves : Fin k ↪ U) (supply : Fin k → Set V),
        (∀ i, degree H (leaves i) ≤ 1) → (∀ i, k ≤ (supply i).ncard) →
        (∀ i, Separated δ (2 * d + 1) (supply i)) →
        ∃ P : TemplateSubdivision H G, ∀ i, P.vertex (leaves i) ∈ supply i := by
  obtain ⟨d, hd, hplant⟩ := plant_from_dispersed_supplies dt hS template
  refine ⟨d, hd, ?_⟩
  intro V _ G D θ T dist hmetric hθ δ hself hsymm htri k leaves supply hleaf hsize hsep
  obtain ⟨M, roots, hr⟩ := hplant D hmetric hθ hself hsymm htri leaves supply hsize hsep
  classical
  let R := range leaves
  let i (u : R) : Fin k := u.property.choose
  have hi (u : R) : leaves (i u) = u.val := u.property.choose_spec
  let r (u : R) := roots (i u)
  have hrbag (u : R) : r u ∈ M.bag u.val := hi u ▸ (hr (i u)).1
  have hrleaf (u : R) : degree H u.val ≤ 1 := hi u ▸ hleaf (i u)
  obtain ⟨P, hP, _⟩ := subcubic_subdivision_with_leaf_roots M hdeg R r hrbag hrleaf
  refine ⟨P, fun j => ?_⟩
  let u : R := ⟨leaves j, mem_range_self j⟩
  have hij : i u = j := leaves.injective (hi u)
  have he := hP u
  change P.vertex (leaves j) = roots (i u) at he
  rw [he, hij]
  exact (hr j).2

end Paper2.HighTangle
