module

public import Paper2.ExtLinkages.CylinderCertificates
public import Paper2.RootedCylinderMinor
public import GraphMinor.GM09.Defs
import Paper2.HandoffLifting
import Paper2.ExtLinkages.SubdivisionMinor

/-! Assemble the three-ring cap minors while preserving the individual
attachment vertices on the innermost rim. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

/-- The cap alone, indexed first by its attachments on the rim and then by
the interior junctions. -/
def capGraph {r j : ℕ} (edges : List (Fin (r + j) × Fin (r + j))) : SimpleGraph (Fin (r + j)) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ edges ∨ (b, a) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem capVertex_castAdd {r j : ℕ} (i : Fin r) :
    capVertex (rails := r) (junctions := j) (i.castAdd j) = Sum.inl (toLex (0, i)) := by
  simp only [capVertex, Fin.addCases_left]

private theorem capVertex_natAdd {r j : ℕ} (i : Fin j) :
    capVertex (rails := r) (junctions := j) (i.natAdd r) = Sum.inr i := by
  simp only [capVertex, Fin.addCases_right]

private def extendCapBags {V : Type} {r j : ℕ} (B : Fin (r + j) → Set V) :
    CappedCylinderVertex r j → Set V
  | .inl k => if (ofLex k).1 = 0 then B ((ofLex k).2.castAdd j) else ∅
  | .inr k => B (k.natAdd r)

private theorem extendCapBags_at_capVertex {V : Type} {r j : ℕ}
    (B : Fin (r + j) → Set V) (i : Fin (r + j)) :
    extendCapBags B (capVertex i) = B i := by
  refine Fin.addCases (motive := fun i => extendCapBags B (capVertex i) = B i) ?_ ?_ i
  · intro a
    rw [capVertex_castAdd]
    exact ite_eq_left rfl
  · intro a
    rw [capVertex_natAdd]
    rfl

private theorem extendCapBags_index {V : Type} {r j : ℕ}
    (B : Fin (r + j) → Set V) (x : CappedCylinderVertex r j) :
    extendCapBags B x = ∅ ∨ ∃ k, capVertex k = x ∧ extendCapBags B x = B k := by
  cases x with
  | inl x =>
    by_cases hi : (ofLex x).1 = 0
    · refine Or.inr ⟨(ofLex x).2.castAdd j, ?_, ?_⟩
      · rw [capVertex_castAdd]
        congr 1
        exact ofLex.injective (Prod.ext hi.symm rfl)
      · exact ite_eq_left hi
    · exact Or.inl (ite_eq_right hi)
  | inr x => exact Or.inr ⟨x.natAdd r, capVertex_natAdd x, rfl⟩

/-- Glue a cap minor model to a three-ring minor model. A cap attachment
meets its own rim bag and stays disjoint from every other cylinder bag.
Interior cap junctions stay completely outside the cylinder bags. -/
theorem cappedCylinder_minor_of_models {V : Type} {G : SimpleGraph V} {r j : ℕ}
    {edges : List (Fin (r + j) × Fin (r + j))}
    (R : MinorModel (ringGrid 3 r) G) (B : MinorModel (capGraph edges) G)
    (hroot : ∀ i : Fin r, (R.bag (toLex (0, i)) ∩ B.bag (i.castAdd j)).Nonempty)
    (hdisj : ∀ (i : Fin (r + j)) (k : CylinderCoordinate 3 r), capVertex i ≠ Sum.inl k →
      Disjoint (R.bag k) (B.bag i)) : IsMinor (cappedCylinder edges) G := by
  let cyl : CappedCylinderVertex r j → Set V := Sum.elim R.bag (fun _ => ∅)
  let cap := extendCapBags B.bag
  have hcap (i : Fin (r + j)) : cap (capVertex i) = B.bag i :=
    extendCapBags_at_capVertex B.bag i
  have hcyl_d {a b : CappedCylinderVertex r j} (h : a ≠ b) : Disjoint (cyl a) (cyl b) := by
    cases a <;> cases b
    · exact R.disjoint (fun he => h (congrArg Sum.inl he))
    all_goals simp [cyl]
  have hcap_d {a b : CappedCylinderVertex r j} (h : a ≠ b) : Disjoint (cap a) (cap b) := by
    rcases extendCapBags_index B.bag a with ha | ⟨i, hi, ha⟩
    · change cap a = ∅ at ha
      rw [ha]
      exact empty_disjoint _
    rcases extendCapBags_index B.bag b with hb | ⟨k, hk, hb⟩
    · change cap b = ∅ at hb
      rw [hb]
      exact disjoint_empty _
    change cap a = B.bag i at ha
    change cap b = B.bag k at hb
    rw [ha, hb]
    exact B.disjoint (fun e => h (hi.symm.trans ((congrArg capVertex e).trans hk)))
  have hmix {a b : CappedCylinderVertex r j} (h : a ≠ b) : Disjoint (cyl a) (cap b) := by
    cases a with
    | inr a => exact empty_disjoint _
    | inl a =>
      rcases extendCapBags_index B.bag b with hb | ⟨k, hk, hb⟩
      · change cap b = ∅ at hb
        rw [hb]
        exact disjoint_empty _
      · change cap b = B.bag k at hb
        rw [hb]
        exact hdisj k a (fun he => h (he.symm.trans hk))
  refine ⟨{ bag := fun i => cyl i ∪ cap i, connected := ?_, disjoint := ?_, contact := ?_ }⟩
  · intro a
    cases a with
    | inr a =>
      change (G.induce (∅ ∪ B.bag (a.natAdd r))).Connected
      rw [empty_union]
      exact B.connected _
    | inl a =>
      by_cases ha : (ofLex a).1 = 0
      · let i := (ofLex a).2
        have heq : a = toLex (0, i) := ofLex.injective (Prod.ext ha rfl)
        change (G.induce (R.bag a ∪ (if (ofLex a).1 = 0 then B.bag (i.castAdd j) else ∅))).Connected
        rw [ite_eq_left ha]
        exact G.induce_union_connected (R.connected _).preconnected (B.connected _).preconnected
          (heq ▸ hroot i)
      · change (G.induce (R.bag a ∪ (if (ofLex a).1 = 0 then B.bag ((ofLex a).2.castAdd j) else ∅))).Connected
        rw [ite_eq_right ha, union_empty]
        exact R.connected _
  · intro a b h
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hcyl_d h, hmix h⟩, ⟨(hmix h.symm).symm, hcap_d h⟩⟩
  · intro a b h
    rcases h.2 with hr | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · cases a <;> cases b
      · obtain ⟨x, hx, y, hy, hxy⟩ := R.contact hr
        exact ⟨x, Or.inl hx, y, Or.inl hy, hxy⟩
      all_goals exact hr.elim
    · have hne : e.1 ≠ e.2 := fun heq => h.1 (congrArg capVertex heq)
      obtain ⟨x, hx, y, hy, hxy⟩ := B.contact ⟨hne, Or.inl he⟩
      exact ⟨x, Or.inr ((hcap _).symm ▸ hx), y, Or.inr ((hcap _).symm ▸ hy), hxy⟩
    · have hne : e.2 ≠ e.1 := fun heq => h.1 (congrArg capVertex heq)
      obtain ⟨x, hx, y, hy, hxy⟩ := B.contact ⟨hne, Or.inr he⟩
      exact ⟨x, Or.inr ((hcap _).symm ▸ hx), y, Or.inr ((hcap _).symm ▸ hy), hxy⟩

/-- Attach a cap to a rooted ring-grid model inside a prescribed set.
Only the nominated attachment vertices are shared with that set. -/
theorem minor_of_cap_on_rooted_model {V U : Type} {G : SimpleGraph V} {F : SimpleGraph U}
    {r j : ℕ} {S : Set V} {edges : List (Fin (r + j) × Fin (r + j))}
    (R : MinorModel (ringGrid 3 r) G) (B : MinorModel (capGraph edges) G)
    (foot : Fin r → V) (hRroot : ∀ i, foot i ∈ R.bag (toLex (0, i)))
    (hsub : ∀ k, R.bag k ⊆ S)
    (hroot : ∀ i : Fin r, B.bag (i.castAdd j) ∩ S = {foot i})
    (hinside : ∀ i : Fin j, Disjoint (B.bag (i.natAdd r)) S)
    (certificate : IsMinor F (cappedCylinder edges)) : IsMinor F G := by
  have hroot' (i : Fin r) : foot i ∈ B.bag (i.castAdd j) := by
    have hx : foot i ∈ B.bag (i.castAdd j) ∩ S := by
      rw [hroot]
      exact mem_singleton _
    exact hx.1
  apply certificate.trans
  apply cappedCylinder_minor_of_models R B (fun i => ⟨foot i, hRroot i, hroot' i⟩)
  intro i
  refine Fin.addCases (motive := fun i => ∀ k, capVertex i ≠ Sum.inl k →
    Disjoint (R.bag k) (B.bag i)) ?_ ?_ i
  · intro a k hne
    rw [Set.disjoint_left]
    intro x hxR hxB
    have hx : x ∈ B.bag (a.castAdd j) ∩ S := ⟨hxB, hsub k hxR⟩
    rw [hroot] at hx
    rcases hx with rfl
    exact Set.disjoint_left.mp (R.disjoint (fun he => hne ((capVertex_castAdd a).trans (congrArg Sum.inl he.symm))))
      hxR (hRroot a)
  · intro a k _
    exact (hinside a).symm.mono_left (hsub k)

/-- Glue a subdivided cap directly to a rooted three-ring model. The
subdivision may have interior junctions. Every nominated rim attachment
keeps its branch and all other cap vertices stay away from the model. -/
theorem minor_of_subdivided_cap_on_rooted_model
    {V U : Type} {G : SimpleGraph V} {F : SimpleGraph U} {r j : ℕ} [Nonempty (Fin (r + j))]
    {X S : Set V} {edges : List (Fin (r + j) × Fin (r + j))}
    (R : MinorModel (ringGrid 3 r) G) (hR : ∀ k, R.bag k ⊆ S)
    (c : Fin (r + j) → V) (hc : Function.Injective c) (hcX : ∀ i, c i ∈ X)
    (foot : Fin r → V) (hf : ∀ i, c (i.castAdd j) = foot i)
    (hroot : ∀ i, foot i ∈ R.bag (toLex (0, i))) (hXS : X ∩ S ⊆ range foot)
    (P : (capGraph edges).edgeSet → Graph V (Sym2 V)) (hX : ∀ e, V(P e) ⊆ X)
    (hP : ∀ e : (capGraph edges).edgeSet, ∃ a b, e.val = s(a, b) ∧
      IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P e) (c a) (c b) ∧
      V(P e) ∩ range c = {c a, c b})
    (hd : ∀ e f : (capGraph edges).edgeSet, e ≠ f → V(P e) ∩ V(P f) ⊆ range c)
    (certificate : IsMinor F (cappedCylinder edges)) : IsMinor F G := by
  obtain ⟨B, hBroot, hsub⟩ := model_of_subdivision_with_centres c hc hcX P hX hP hd
  have hB (i : Fin (r + j)) {z : V} (hz : z ∈ B.bag i) (hS : z ∈ S) :
      ∃ k : Fin r, i = k.castAdd j ∧ z = foot k := by
    obtain ⟨k, rfl⟩ := hXS ⟨hsub i hz, hS⟩
    refine ⟨k, ?_, rfl⟩
    by_contra hn
    exact Set.disjoint_left.mp (B.disjoint hn) hz (hf k ▸ hBroot (k.castAdd j))
  refine minor_of_cap_on_rooted_model R B foot hroot hR ?_ ?_ certificate
  · intro i
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hf i ▸ hBroot _, hR _ (hroot i)⟩)
    rintro z ⟨hz, hS⟩
    obtain ⟨k, he, rfl⟩ := hB _ hz hS
    have hik : i = k := Fin.ext (congrArg (fun z : Fin (r + j) => z.val) he)
    exact mem_singleton_iff.mpr (congrArg foot hik.symm)
  · intro i
    refine Set.disjoint_left.mpr (fun z hz hS => ?_)
    obtain ⟨k, he, _⟩ := hB _ hz hS
    have hval := congrArg Fin.val he
    change r + i.val = k.val at hval
    have := k.isLt
    omega

/-- Attach a cap to the nominated portals of a three-ring cylinder and
lift any of the finite cap certificates. -/
theorem minor_of_cap_on_rooted_cylinder {V U : Type} {G : SimpleGraph V} {F : SimpleGraph U}
    {r j : ℕ} {S : Set V} {edges : List (Fin (r + j) × Fin (r + j))}
    (P : CylindricalPortion G S 5 r) (B : MinorModel (capGraph edges) G)
    (hroot : ∀ i : Fin r, B.bag (i.castAdd j) ∩ P.core.verts = {P.portal 0 i})
    (hinside : ∀ i : Fin j, Disjoint (B.bag (i.natAdd r)) P.core.verts)
    (certificate : IsMinor F (cappedCylinder edges)) : IsMinor F G := by
  obtain ⟨R, hRroot, _, hsub⟩ := P.rooted_ring_grid (r := 2)
  exact minor_of_cap_on_rooted_model R B (P.portal 0) hRroot hsub hroot hinside certificate

end Paper2.ExtLinkages
