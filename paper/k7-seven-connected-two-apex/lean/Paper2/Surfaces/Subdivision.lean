module

public import Paper2.HandoffLifting

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

/-- Distinct edge labels may have the same pair of endpoints. -/
structure LooplessMultigraph (V E : Type) where
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e

namespace LooplessMultigraph

variable {U V E : Type} (C : LooplessMultigraph V E)

def underlying : SimpleGraph V :=
  fromRel fun u v => ∃ e, C.left e = u ∧ C.right e = v

theorem endpoint_adj (e : E) : C.underlying.Adj (C.left e) (C.right e) :=
  ⟨C.loopless e, Or.inl ⟨e, rfl, rfl⟩⟩

/-- Replace every edge by a separate two-edge path. -/
def subdivided : SimpleGraph (V ⊕ E) where
  Adj
    | .inl v, .inr e => v = C.left e ∨ v = C.right e
    | .inr e, .inl v => v = C.left e ∨ v = C.right e
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨by rintro (v | e) (w | f) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) h <;> exact h⟩

def old (B : Set (V ⊕ E)) : Set V :=
  Sum.inl ⁻¹' B

private theorem old_of_adj {e : E} {x : V ⊕ E}
    (h : C.subdivided.Adj (.inr e) x) :
    ∃ v : V, x = .inl v ∧ (v = C.left e ∨ v = C.right e) := by
  cases x with
  | inl v => exact ⟨v, rfl, h⟩
  | inr f => exact h.elim

private theorem adj_or_eq_of_endpoints {e : E} {u v : V}
    (hu : u = C.left e ∨ u = C.right e) (hv : v = C.left e ∨ v = C.right e) :
    u = v ∨ C.underlying.Adj u v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (C.endpoint_adj e)
  · exact Or.inr (C.endpoint_adj e).symm
  · exact Or.inl rfl

private theorem old_nonempty [Finite U] {H : SimpleGraph U}
    (M : MinorModel H C.subdivided) (hmin : MinDegree H 3) (i : U) :
    (old (M.bag i)).Nonempty := by
  by_contra hempty
  obtain ⟨⟨start, hstart⟩⟩ := (M.connected i).nonempty
  cases start with
  | inl v => exact hempty ⟨v, hstart⟩
  | inr e =>
    have hsingle : ∀ x ∈ M.bag i, x = Sum.inr e := by
      intro x hx
      obtain ⟨p⟩ := (M.connected i).preconnected ⟨Sum.inr e, hstart⟩ ⟨x, hx⟩
      cases p with
      | nil => rfl
      | @cons _ z _ h _ =>
        obtain ⟨v, heq, _⟩ := C.old_of_adj h
        exact (hempty ⟨v, show Sum.inl v ∈ M.bag i from heq ▸ z.property⟩).elim
    have hcontacts : ∀ j : H.neighborSet i,
        ∃ v : V, v ∈ ({C.left e, C.right e} : Set V) ∧ Sum.inl v ∈ M.bag j.val := by
      intro j
      obtain ⟨x, hx, y, hy, hxy⟩ := M.contact j.property
      obtain ⟨v, rfl, hv⟩ := C.old_of_adj (hsingle x hx ▸ hxy)
      exact ⟨v, hv, hy⟩
    choose f hf hbag using hcontacts
    have hinj : Function.Injective (fun j : H.neighborSet i =>
        (⟨f j, hf j⟩ : ({C.left e, C.right e} : Set V))) := by
      intro j k heq
      by_contra hne
      have he : f j = f k := congrArg Subtype.val heq
      exact Set.disjoint_left.mp (M.disjoint (fun hjk => hne (Subtype.ext hjk)))
        (hbag j) (he ▸ hbag k)
    have hcard := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_pair (C.loopless e)] at hcard
    have hi := hmin i
    unfold degree at hi
    omega

private theorem internalEndpoint {B : Set (V ⊕ E)} (hB : (C.subdivided.induce B).Connected)
    (hOld : (old B).Nonempty) {e : E} (he : Sum.inr e ∈ B) :
    ∃ v ∈ old B, v = C.left e ∨ v = C.right e := by
  obtain ⟨u, hu⟩ := hOld
  obtain ⟨p⟩ := hB.preconnected ⟨Sum.inr e, he⟩ ⟨Sum.inl u, hu⟩
  cases p with
  | @cons _ z _ h _ =>
    obtain ⟨v, heq, hv⟩ := C.old_of_adj h
    exact ⟨v, show Sum.inl v ∈ B from heq ▸ z.property, hv⟩

private noncomputable def project {B : Set (V ⊕ E)}
    (hB : (C.subdivided.induce B).Connected) (hOld : (old B).Nonempty) :
    B → old B
  | ⟨.inl v, hv⟩ => ⟨v, hv⟩
  | ⟨.inr _, he⟩ =>
      ⟨(C.internalEndpoint hB hOld he).choose, (C.internalEndpoint hB hOld he).choose_spec.1⟩

private theorem project_reachable {B : Set (V ⊕ E)}
    (hB : (C.subdivided.induce B).Connected) (hOld : (old B).Nonempty)
    {x y : B} (p : (C.subdivided.induce B).Walk x y) :
    (C.underlying.induce (old B)).Reachable (C.project hB hOld x) (C.project hB hOld y) := by
  have step : ∀ ⦃u v : B⦄, (C.subdivided.induce B).Adj u v →
      (C.underlying.induce (old B)).Reachable (C.project hB hOld u) (C.project hB hOld v) := by
    rintro ⟨u | e, hu⟩ ⟨v | f, hv⟩ h
    · exact False.elim h
    · obtain hEq | hAdj := C.adj_or_eq_of_endpoints h (C.internalEndpoint hB hOld hv).choose_spec.2
      · have he : C.project hB hOld ⟨.inl u, hu⟩ =
            C.project hB hOld ⟨.inr f, hv⟩ := Subtype.ext hEq
        rw [he]
      · exact Adj.reachable hAdj
    · obtain hEq | hAdj := C.adj_or_eq_of_endpoints (C.internalEndpoint hB hOld hu).choose_spec.2 h
      · have he : C.project hB hOld ⟨.inr e, hu⟩ =
            C.project hB hOld ⟨.inl v, hv⟩ := Subtype.ext hEq
        rw [he]
      · exact Adj.reachable hAdj
    · exact False.elim h
  induction p with
  | nil => exact Reachable.rfl
  | cons h _ ih => exact (step h).trans ih

/-- In a model of a graph of minimum degree three, removing the subdivision
vertices from each bag leaves a model in the underlying simple graph. -/
def liftMinor [Finite U] {H : SimpleGraph U} (hmin : MinDegree H 3)
    (M : MinorModel H C.subdivided) : MinorModel H C.underlying where
  bag i := old (M.bag i)
  connected i := by
    have hOld := C.old_nonempty M hmin i
    have : Nonempty (old (M.bag i)) := hOld.to_subtype
    refine ⟨?_⟩
    intro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p⟩ := (M.connected i).preconnected ⟨Sum.inl u, hu⟩ ⟨Sum.inl v, hv⟩
    exact C.project_reachable (M.connected i) hOld p
  disjoint i j hij := (M.disjoint hij).preimage _
  contact := by
    intro i j hij
    obtain ⟨u, hu, v, hv, h⟩ := M.contact hij
    cases u with
    | inl a =>
      cases v with
      | inl b => exact h.elim
      | inr e =>
        obtain ⟨b, hb, hbe⟩ := C.internalEndpoint (M.connected j)
          (C.old_nonempty M hmin j) hv
        obtain heq | hadj := C.adj_or_eq_of_endpoints h hbe
        · exact (Set.disjoint_left.mp (M.disjoint hij.ne) hu (show Sum.inl a ∈ M.bag j from heq ▸ hb)).elim
        · exact ⟨a, hu, b, hb, hadj⟩
    | inr e =>
      cases v with
      | inl b =>
        obtain ⟨a, ha, hae⟩ := C.internalEndpoint (M.connected i)
          (C.old_nonempty M hmin i) hu
        obtain heq | hadj := C.adj_or_eq_of_endpoints hae h
        · exact (Set.disjoint_left.mp (M.disjoint hij.ne) ha (show Sum.inl a ∈ M.bag j from heq ▸ hv)).elim
        · exact ⟨a, ha, b, hv, hadj⟩
      | inr f => exact h.elim

theorem isMinor_underlying [Finite U] {H : SimpleGraph U} (hmin : MinDegree H 3)
    (h : IsMinor H C.subdivided) : IsMinor H C.underlying :=
  h.map (C.liftMinor hmin)

end LooplessMultigraph

end Paper2.Surfaces
