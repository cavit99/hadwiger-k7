module

public import Paper2.CylinderCaps

/-! The two-cross alternative in the singleton case of Theorem 5.3. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {t r : ℕ}

def firstCrossEnd (i : Fin 2) : Fin 4 := ⟨i.val, by have := i.isLt; omega⟩

def secondCrossEnd (i : Fin 2) : Fin 4 := ⟨2 + i.val, by have := i.isLt; omega⟩

def capRing (r : ℕ) (i : Fin 2) : Fin (r + 1) := if i = 0 then 0 else Fin.last r

/-- The ring grid with a pair of alternating chords on each end, as in
KNTWbdtw Lemma 8.1. The order of the chord ends is given separately. -/
def doubleCrossedRingGrid (r : ℕ) {t : ℕ} (ends : Fin 2 → Fin 4 → Fin t) :
    SimpleGraph (CylinderCoordinate (r + 1) t) where
  Adj i j := (ringGrid (r + 1) t).Adj i j ∨ i ≠ j ∧ ∃ (s p : Fin 2),
    (i = toLex (capRing r s, ends s (firstCrossEnd p)) ∧
      j = toLex (capRing r s, ends s (secondCrossEnd p))) ∨
    (j = toLex (capRing r s, ends s (firstCrossEnd p)) ∧
      i = toLex (capRing r s, ends s (secondCrossEnd p)))
  symm := ⟨by
    rintro i j (he | ⟨hne, s, p, he⟩)
    · exact Or.inl he.symm
    · exact Or.inr ⟨hne.symm, s, p, he.symm⟩⟩
  loopless := ⟨by
    rintro i (he | ⟨hne, -⟩)
    · exact he.ne rfl
    · exact hne rfl⟩

/-- KNTWbdtw Lemma 8.1 in the ordered rail coordinates. -/
def KNTWbdtw_8_1 : Prop :=
  ∀ {t r : ℕ}, 5 ≤ t → 16 ≤ r + 1 → ∀ ends : Fin 2 → Fin 4 → Fin t,
    (∀ s, StrictMono (ends s)) → IsMinor (clique 6) (doubleCrossedRingGrid r ends)

/-- A cross in a host graph, with actual paths in the specified cap. -/
structure RimCrossIn (G : SimpleGraph V) (portal : Fin t ↪ V) (A : Set V) where
  ends : Fin 4 → Fin t
  ordered : StrictMono ends
  path : ∀ i, G.Walk (portal (ends (firstCrossEnd i))) (portal (ends (secondCrossEnd i)))
  isPath : ∀ i, (path i).IsPath
  inside : ∀ i, walkVertices (path i) ⊆ A
  avoids : ∀ i x, x ∈ (path i).support → x ≠ portal (ends (firstCrossEnd i)) →
    x ≠ portal (ends (secondCrossEnd i)) → x ∉ range portal
  disjoint : Disjoint (walkVertices (path 0)) (walkVertices (path 1))

theorem DiscSociety.lift_cross {W : Type} {H : SimpleGraph W}
    (D : DiscSociety H t) (hD : D.HasCross) (f : H →g G) (hinj : Function.Injective f)
    (portal : Fin t ↪ V) (hf : ∀ i, f (D.boundary i) = portal i)
    (A : Set V) (hA : ∀ x, f x ∈ A) : Nonempty (RimCrossIn G portal A) := by
  classical
  obtain ⟨a, b, c, d, p, q, hab, hbc, hcd, hp, hq, hd, hp', hq'⟩ := hD
  let ends (k : Fin 4) : Fin t :=
    if k.val = 0 then a else if k.val = 1 then b else if k.val = 2 then c else d
  have hEnds : StrictMono ends := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [ends] <;> omega
  let P := (p.map f).copy (hf a) (hf c)
  let Q := (q.map f).copy (hf b) (hf d)
  let paths (i : Fin 2) : G.Walk (portal (ends (firstCrossEnd i))) (portal (ends (secondCrossEnd i))) :=
    Fin.cases (motive := fun i => G.Walk (portal (ends (firstCrossEnd i)))
      (portal (ends (secondCrossEnd i)))) P (fun k => by
        obtain rfl := Fin.eq_zero k
        exact Q) i
  have support (i) {u v} (p : H.Walk u v) (wa : f u = portal (ends (firstCrossEnd i)))
      (wb : f v = portal (ends (secondCrossEnd i))) :
      ((p.map f).copy wa wb).support = p.support.map f :=
    (Walk.support_copy (p.map f) wa wb).trans (Walk.support_map f p)
  have hsP : P.support = p.support.map f := support 0 p (hf a) (hf c)
  have hsQ : Q.support = q.support.map f := support 1 q (hf b) (hf d)
  have inside {x : V} {u v : W} {p : H.Walk u v} (hx : x ∈ p.support.map f) : x ∈ A := by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    exact hA w
  have avoids {x : V} {i j : Fin t} {p : H.Walk (D.boundary i) (D.boundary j)}
      (hp : ∀ y ∈ p.support, y ≠ D.boundary i → y ≠ D.boundary j → y ∉ range D.boundary)
      (hx : x ∈ p.support.map f) (hi : x ≠ portal i) (hj : x ≠ portal j) :
      x ∉ range portal := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    rintro ⟨k, hk⟩
    exact hp w hw (fun h => hi ((congrArg f h).trans (hf i)))
      (fun h => hj ((congrArg f h).trans (hf j))) ⟨k, hinj ((hf k).trans hk)⟩
  refine ⟨⟨ends, hEnds, paths, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact (Walk.isPath_copy (p.map f) (hf a) (hf c)).mpr (hp.map hinj)
    · exact (Walk.isPath_copy (q.map f) (hf b) (hf d)).mpr (hq.map hinj)
  · intro i x hx
    fin_cases i
    · change x ∈ P.support at hx
      exact inside (hsP ▸ hx)
    · change x ∈ Q.support at hx
      exact inside (hsQ ▸ hx)
  · intro i x hx h₁ h₂
    fin_cases i
    · change x ∈ P.support at hx
      exact avoids hp' (hsP ▸ hx) h₁ h₂
    · change x ∈ Q.support at hx
      exact avoids hq' (hsQ ▸ hx) h₁ h₂
  · apply Set.disjoint_left.mpr
    intro x hx hy
    change x ∈ P.support at hx
    change x ∈ Q.support at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hsP ▸ hx)
    obtain ⟨v, hv, he⟩ := List.mem_map.mp (hsQ ▸ hy)
    exact Set.disjoint_left.mp hd hu (hinj he ▸ hv)

namespace CylindricalPortion

def capPortal (r : ℕ) (s : Fin 2) : Fin (2 * r + 1 + 1) :=
  if s = 0 then 0 else Fin.last (2 * r + 1)

/-- Two crosses on opposite ends, retained as four actual disjoint
paths. The interior avoids the middle portion and the deleted vertices. -/
structure CapCrosses (P : CylindricalPortion G S (2 * r + 1) t) where
  ends : Fin 2 → Fin 4 → Fin t
  ordered : ∀ s, StrictMono (ends s)
  path : ∀ s p : Fin 2, G.Walk (P.portal (capPortal r s) (ends s (firstCrossEnd p)))
    (P.portal (capPortal r s) (ends s (secondCrossEnd p)))
  isPath : ∀ s p, (path s p).IsPath
  outside : ∀ s p x, x ∈ (path s p).support →
    x ≠ P.portal (capPortal r s) (ends s (firstCrossEnd p)) →
    x ≠ P.portal (capPortal r s) (ends s (secondCrossEnd p)) → x ∉ P.core.verts
  avoids_deleted : ∀ s p, Disjoint (walkVertices (path s p)) S
  disjoint_paths : ∀ s p u q, (s, p) ≠ (u, q) →
    Disjoint (walkVertices (path s p)) (walkVertices (path u q))

namespace CapCrosses

variable {P : CylindricalPortion G S (2 * r + 1) t} (C : CapCrosses P)

private theorem edge_path {l k : CylinderCoordinate (r + 1) t}
    (M : MinorModel (ringGrid (r + 1) t) G)
    (rooted : ∀ s p, P.portal (capPortal r s) p ∈ M.bag (toLex (capRing r s, p)))
    (hlt : l < k) (he : (doubleCrossedRingGrid r C.ends).Adj l k) :
    ∃ p : ConnectingPath G (M.bag l) (M.bag k), p.interior = ∅ ∨
      ∃ s q, l = toLex (capRing r s, C.ends s (firstCrossEnd q)) ∧
        p.interior ⊆ walkVertices (C.path s q) ∧ Disjoint p.interior P.core.verts := by
  rcases he with hr | ⟨hne, s, q, hr⟩
  · obtain ⟨u, hu, v, hv, he⟩ := M.contact hr
    refine ⟨⟨u, v, hu, hv, he.toWalk, by simp [Adj.toWalk, Walk.isPath_def, he.ne]⟩, Or.inl ?_⟩
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, hu, hv⟩
    change x ∈ he.toWalk.support at hx
    simp [Adj.toWalk, hu, hv] at hx
  · have hf : firstCrossEnd q < secondCrossEnd q := by change q.val < 2 + q.val; omega
    have ho := C.ordered s hf
    have hforward : toLex (capRing r s, C.ends s (firstCrossEnd q)) <
        toLex (capRing r s, C.ends s (secondCrossEnd q)) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, ho⟩)
    have he := hr.resolve_right (by
      rintro ⟨rfl, rfl⟩
      exact hlt.not_ge hforward.le)
    obtain ⟨rfl, rfl⟩ := he
    let p : ConnectingPath G _ _ := ⟨_, _, rooted _ _, rooted _ _, C.path s q, C.isPath s q⟩
    exact ⟨p, Or.inr ⟨s, q, rfl, fun _ hw => hw.1,
      Set.disjoint_left.mpr (fun x hx => C.outside s q x hx.1 hx.2.1 hx.2.2)⟩⟩

/-- The four exterior cross paths turn the actual rooted ring grid into
a double-crossed cylinder minor. The original ring bags are retained. -/
theorem double_crossed_grid :
    ∃ M : MinorModel (doubleCrossedRingGrid r C.ends) G,
      ∀ i, (M.bag i ∩ P.core.verts).Nonempty ∧ Disjoint (M.bag i) S := by
  classical
  obtain ⟨M, hleft, hright, hcore⟩ := P.rooted_ring_grid
  have rooted (s : Fin 2) (p : Fin t) :
      P.portal (capPortal r s) p ∈ M.bag (toLex (capRing r s, p)) := by
    fin_cases s
    · exact hleft p
    · exact hright p
  let path := fun i j (h : i < j) (ha : (doubleCrossedRingGrid r C.ends).Adj i j) =>
    (C.edge_path M rooted h ha).choose
  let R : RoutedModel (doubleCrossedRingGrid r C.ends) G := {
    region := M.bag
    connected := M.connected
    disjoint := fun _ _ h => M.disjoint h
    path := by intro i j h he; exact path i j h he
    clean := by
      intro i j h he k
      rcases (C.edge_path M rooted h he).choose_spec with hn | ⟨s, q, ho, hd, hc⟩
      · change (path i j h he).interior = ∅ at hn
        rw [hn]
        simp
      · exact hc.mono Set.Subset.rfl (hcore k)
    independent := by
      intro i j k l hij hkl he hf hne
      rcases (C.edge_path M rooted hij he).choose_spec with hi | ⟨s, p, hp, hi, hc⟩
      · change (path i j hij he).interior = ∅ at hi
        rw [hi]; simp
      rcases (C.edge_path M rooted hkl hf).choose_spec with hk | ⟨u, q, hq, hk, hd⟩
      · change (path k l hkl hf).interior = ∅ at hk
        rw [hk]; simp
      have hsu : (s, p) ≠ (u, q) := by
        intro he
        have h₁ : s = u := congrArg Prod.fst he
        have h₂ : p = q := congrArg Prod.snd he
        subst u q
        exact hne (hp.trans hq.symm)
      exact (C.disjoint_paths s p u q hsu).mono hi hk }
  refine ⟨R.toMinorModel, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨x⟩ := (M.connected i).nonempty
    exact ⟨x.val, Or.inl x.property, hcore i x.property⟩
  · rw [Set.disjoint_left]
    rintro x (hx | ⟨j, hij, he, hx⟩) hs
    · exact Set.disjoint_left.mp P.core_disjoint_deleted (hcore i hx) hs
    · rcases (C.edge_path M rooted hij he).choose_spec with hn | ⟨s, p, ho, hsub, hc⟩
      · exact (show x ∈ (∅ : Set V) from hn ▸ hx).elim
      · exact Set.disjoint_left.mp (C.avoids_deleted s p) (hsub hx) hs

/-- Lemma 8.1 closes a clean middle portion with crosses at both ends. -/
theorem hasK7Minor_of_clean (C : CapCrosses P) (input : KNTWbdtw_8_1)
    (ht : 5 ≤ t) (hr : 16 ≤ r + 1)
    (a : V) (ha : a ∈ S) (clean : ∀ x ∈ P.core.verts, G.Adj x a) : HasK7Minor G := by
  obtain ⟨M, hM⟩ := C.double_crossed_grid
  obtain ⟨N⟩ := input ht hr C.ends C.ordered
  apply hasK7Minor_of_clean_clique (N.comp M) a
  · rintro i ⟨v, -, hv⟩
    exact Set.disjoint_left.mp (hM v).2 hv ha
  · intro i
    obtain ⟨v⟩ := (N.connected i).nonempty
    obtain ⟨x, hx, hc⟩ := (hM v.val).1
    exact ⟨x, ⟨v.val, v.property, hx⟩, (clean x hc).symm⟩

end CapCrosses

namespace ExteriorShores

variable {P : CylindricalPortion G S 41 t} {Z : Set P.exterior.verts}
variable (C : ExteriorShores P Z)

theorem lift_left_cross (hL : (C.leftSociety (by decide)).HasCross) :
    Nonempty (RimCrossIn G ((P.steppedMiddle (by decide)).portal 0)
      (C.steppedLeft.verts \ capDeletion (P := P) (Z := Z))) := by
  let D := capDeletion (P := P) (Z := Z)
  let f : (delete G D).induce C.leftSurvivors →g G := ⟨fun x => x.val.val, fun h => h⟩
  exact DiscSociety.lift_cross (C.leftSociety (by decide)) hL f
    (fun _ _ he => Subtype.ext (Subtype.ext he)) _ (fun _ => rfl) _
    (fun x => ⟨x.property, x.val.property⟩)

theorem lift_right_cross (hR : (C.rightSociety (by decide)).HasCross) :
    Nonempty (RimCrossIn G ((P.steppedMiddle (by decide)).portal (Fin.last 39))
      (C.steppedRight.verts \ capDeletion (P := P) (Z := Z))) := by
  let D := capDeletion (P := P) (Z := Z)
  let f : (delete G D).induce C.rightSurvivors →g G := ⟨fun x => x.val.val, fun h => h⟩
  exact DiscSociety.lift_cross (C.rightSociety (by decide)) hR f
    (fun _ _ he => Subtype.ext (Subtype.ext he)) _ (fun _ => rfl) _
    (fun x => ⟨x.property, x.val.property⟩)

/-- The two cap crosses give a forbidden minor. One of them may use
the shared separator when the other avoids it. -/
theorem reject_cap_cross_pair {AL AR : Set V} (input : KNTWbdtw_8_1) (ht : 5 ≤ t)
    (a : V) (ha : a ∈ S)
    (clean : ∀ x ∈ (P.steppedMiddle (by decide)).core.verts, G.Adj x a)
    (hfree : ¬ HasK7Minor G)
    (L : RimCrossIn G ((P.steppedMiddle (by decide)).portal 0) AL)
    (R : RimCrossIn G ((P.steppedMiddle (by decide)).portal (Fin.last 39)) AR)
    (hL : AL ⊆ C.steppedLeft.verts \ S) (hR : AR ⊆ C.steppedRight.verts \ S)
    (avoids : Disjoint AL (Subtype.val '' Z) ∨ Disjoint AR (Subtype.val '' Z)) : False := by
  let T := P.steppedMiddle (by decide)
  let ends : Fin 2 → Fin 4 → Fin t := Fin.cases L.ends (fun _ => R.ends)
  let paths (s p : Fin 2) : G.Walk (T.portal (capPortal 19 s) (ends s (firstCrossEnd p)))
      (T.portal (capPortal 19 s) (ends s (secondCrossEnd p))) :=
    Fin.cases (motive := fun s => ∀ p, G.Walk (T.portal (capPortal 19 s) (ends s (firstCrossEnd p)))
      (T.portal (capPortal 19 s) (ends s (secondCrossEnd p)))) L.path (fun _ => R.path) s p
  have opp (p q : Fin 2) : Disjoint (walkVertices (L.path p)) (walkVertices (R.path q)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hl := L.inside p hx
    have hr := R.inside q hy
    have hz : x ∈ Subtype.val '' Z := C.stepped_overlap (by decide) ▸ And.intro (hL hl).1 (hR hr).1
    exact avoids.elim (fun h => Set.disjoint_left.mp h hl hz) (fun h => Set.disjoint_left.mp h hr hz)
  have same {P : Fin 2 → Set V} (d : Disjoint (P 0) (P 1)) {p q : Fin 2} (h : p ≠ q) :
      Disjoint (P p) (P q) := by
    have cases : ∀ p q : Fin 2, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by decide
    rcases cases p q h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact d
    · exact d.symm
  let K : CapCrosses (r := 19) T := {
    ends := ends
    ordered := by intro s; fin_cases s; exact L.ordered; exact R.ordered
    path := paths
    isPath := by intro s p; fin_cases s; exact L.isPath p; exact R.isPath p
    outside := by
      intro s p x hx h₁ h₂ hT
      fin_cases s
      · have h := hL (L.inside p hx)
        have hrim : x ∈ range (T.portal 0) :=
          C.stepped_left_rim (by decide) ▸ And.intro h.1 hT
        exact L.avoids p x hx h₁ h₂ hrim
      · have h := hR (R.inside p hx)
        have hrim : x ∈ range (T.portal (Fin.last 39)) :=
          C.stepped_right_rim (by decide) ▸ And.intro h.1 hT
        exact R.avoids p x hx h₁ h₂ hrim
    avoids_deleted := by
      intro s p
      rw [Set.disjoint_left]
      intro x hx hs
      fin_cases s
      · exact (hL (L.inside p hx)).2 hs
      · exact (hR (R.inside p hx)).2 hs
    disjoint_paths := by
      intro s p u q hne
      fin_cases s <;> fin_cases u
      · exact same (P := fun p => walkVertices (L.path p)) L.disjoint (fun h => hne (Prod.ext rfl h))
      · exact opp p q
      · exact (opp q p).symm
      · exact same (P := fun p => walkVertices (R.path p)) R.disjoint (fun h => hne (Prod.ext rfl h)) }
  exact hfree (K.hasK7Minor_of_clean input ht (by decide) a ha clean)

/-- Two actual cap crosses after deleting the shared separator are a
special case of the double-crossed cylinder construction. -/
theorem reject_two_cap_crosses (input : KNTWbdtw_8_1) (ht : 5 ≤ t) (a : V) (ha : a ∈ S)
    (clean : ∀ x ∈ (P.steppedMiddle (by decide)).core.verts, G.Adj x a)
    (hfree : ¬ HasK7Minor G) (hL : (C.leftSociety (by decide)).HasCross)
    (hR : (C.rightSociety (by decide)).HasCross) : False := by
  obtain ⟨L⟩ := C.lift_left_cross hL
  obtain ⟨R⟩ := C.lift_right_cross hR
  exact C.reject_cap_cross_pair input ht a ha clean hfree L R
    (fun x hx => ⟨hx.1, fun hs => hx.2 (Or.inl hs)⟩)
    (fun x hx => ⟨hx.1, fun hs => hx.2 (Or.inl hs)⟩)
    (Or.inl (Set.disjoint_left.mpr (fun _ hx hz => hx.2 (Or.inr hz))))

end ExteriorShores
end CylindricalPortion
end Paper2
