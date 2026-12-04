module

public import Paper2.HighTangle.RimOrder
public import Paper2.HighTangle.NestedLadder
public import Paper2.HighTangle.SplicedRim

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- The intervals between disjoint drawn through-paths do not alternate. -/
theorem fan_feet_are_nonalternating {ι : Type} {x : V}
    (φ : PlaneEmbedding G univ) (C : G.Walk x x) (hc : C.IsCycle)
    (p : Fin 2 × ι → ℕ) (hp : ∀ a, p a < C.length)
    (P : ∀ i, G.Walk (C.getVert (p (0, i))) (C.getVert (p (1, i))))
    (hP : ∀ i, (P i).IsPath)
    (hPinside : ∀ i, φ.pathImage (P i).support ⊆ closedInner (φ.cycleImage C.support.dropLast))
    (hPdis : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) :
    ∀ i j, ¬ (p (0, i) < p (0, j) ∧ p (0, j) < p (1, i) ∧ p (1, i) < p (1, j)) := by
  let L := C.support.dropLast
  have hlen : L.length = C.length := by simp [L]
  intro i j
  rintro ⟨ha, hb, hc'⟩
  have hi : i ≠ j := fun h => ha.ne (congrArg (fun a => p (0, a)) h)
  have hpL (s : Fin 2) (a : ι) : p (s, a) < L.length := by rw [hlen]; exact hp (s, a)
  let Q (a : ι) := (P a).copy (cycle_list_get C _ (hpL 0 a)).symm (cycle_list_get C _ (hpL 1 a)).symm
  exact paths_in_disc_nonalternating φ (cycle_list_of_walk C hc) ha hb hc' (hpL 1 j) (Q i) (Q j)
    (by simpa [Q] using hP i) (by simpa [Q] using hP j)
    (by simpa only [Q, Walk.support_copy] using hPinside i)
    (by simpa only [Q, Walk.support_copy] using hPinside j)
    (by simpa only [Q, walkVertices, Walk.support_copy] using hPdis hi)

/-- Construct the ladder from overlapping intervals once nonalternation
is known. The paths may already have been projected through a quotient. -/
theorem ladder_of_nonalternating_fan_intervals {ι : Type} {x y : V}
    (C : G.Walk x x) (D : G.Walk y y)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (p q : Fin 2 × ι → ℕ) (hp : ∀ a, p a < C.length) (hq : ∀ a, q a < D.length)
    (hpInj : Function.Injective p) (registered : ∀ a b, p a < p b → q a < q b)
    (rail : ∀ a, G.Walk (C.getVert (p a)) (D.getVert (q a)))
    (hr : ∀ a, (rail a).IsPath)
    (hrd : Pairwise fun a b => Disjoint (walkVertices (rail a)) (walkVertices (rail b)))
    (hrout : ∀ a, Disjoint (walkInterior (rail a)) (walkVertices C ∪ walkVertices D))
    (P : ∀ i, G.Walk (C.getVert (p (0, i))) (C.getVert (p (1, i))))
    (hP : ∀ i, (P i).IsPath)
    (nonalt : ∀ i j, ¬ (p (0, i) < p (0, j) ∧ p (0, j) < p (1, i) ∧ p (1, i) < p (1, j)))
    (hPdis : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (hPout : ∀ i, Disjoint (walkInterior (P i)) (walkVertices C ∪ walkVertices D))
    (hPrail : ∀ i a, Disjoint (walkInterior (P i)) (walkVertices (rail a)))
    (centre : ι → V) (hcentre : ∀ i, centre i ∈ walkInterior (P i))
    (J : Finset ι) (hJ : 104 ≤ J.card) (t : ℕ)
    (hJhit : ∀ i ∈ J, t ∈ Icc (p (0, i)) (p (1, i))) :
    ∃ (S : LadderSubdivision G) (select : Fin 104 ↪ ι),
      (∀ i, select i ∈ J ∧ centre (select i) ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (walkVertices C ∪ walkVertices D) ∪
        ((⋃ a, walkVertices (rail a)) ∪ ⋃ i, walkVertices (P i)) := by
  obtain ⟨select, hmem, hleft, hright, hgap⟩ :=
    order_nested_intervals J (fun i => p (0, i)) (fun i => p (1, i))
      (fun _ _ h => congrArg Prod.snd (hpInj h)) (fun _ _ h => congrArg Prod.snd (hpInj h))
      (fun i j he => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst (hpInj he))) hJ t hJhit nonalt
  let f : Fin 2 × Fin 104 → Fin 2 × ι := fun a => (a.1, select a.2)
  have hf : Function.Injective f := fun _ _ he =>
    Prod.ext (congrArg (fun a : Fin 2 × ι => a.1) he) (select.injective (congrArg Prod.snd he))
  obtain ⟨S, hS, hcarrier⟩ := ladder_of_nested_intervals C D hc hd hCD
    (fun s i => p (s, select i)) (fun s i => q (s, select i)) hleft hright
    (fun _ _ h => registered _ _ (hleft h)) (fun _ _ h => registered _ _ (hright h))
    (fun s i => hp (s, select i)) (fun s i => hq (s, select i)) (hgap 103 103)
    (registered _ _ (hgap 103 103)) (fun a => rail (f a)) (fun a => hr (f a))
    (fun _ _ he => hrd (hf.ne he)) (fun a => hrout (f a))
    (fun i => P (select i)) (fun i => hP (select i))
    (fun _ _ he => hPdis (select.injective.ne he)) (fun i => hPout (select i))
    (fun i a => hPrail (select i) (f a)) (centre ∘ select) (fun i => hcentre (select i))
  refine ⟨S, select, fun i => ⟨hmem i, hS i⟩, hcarrier.trans ?_⟩
  exact union_subset_union Subset.rfl (union_subset_union
    (iUnion_subset fun a => subset_iUnion (fun a => walkVertices (rail a)) (f a))
    (iUnion_subset fun i => subset_iUnion (fun i => walkVertices (P i)) (select i)))

/-- Join the two groups of feet of overlapping fan intervals to their
registered feet on the second rim. Jordan separation gives the nesting
required by the marked ladder construction. -/
theorem ladder_of_overlapping_fan_intervals {ι : Type} {x y : V}
    (φ : PlaneEmbedding G univ) (C : G.Walk x x) (D : G.Walk y y)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (p q : Fin 2 × ι → ℕ) (hp : ∀ a, p a < C.length) (hq : ∀ a, q a < D.length)
    (hpInj : Function.Injective p) (registered : ∀ a b, p a < p b → q a < q b)
    (rail : ∀ a, G.Walk (C.getVert (p a)) (D.getVert (q a)))
    (hr : ∀ a, (rail a).IsPath)
    (hrd : Pairwise fun a b => Disjoint (walkVertices (rail a)) (walkVertices (rail b)))
    (hrout : ∀ a, Disjoint (walkInterior (rail a)) (walkVertices C ∪ walkVertices D))
    (P : ∀ i, G.Walk (C.getVert (p (0, i))) (C.getVert (p (1, i))))
    (hP : ∀ i, (P i).IsPath)
    (hPinside : ∀ i, φ.pathImage (P i).support ⊆ closedInner (φ.cycleImage C.support.dropLast))
    (hPdis : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (hPout : ∀ i, Disjoint (walkInterior (P i)) (walkVertices C ∪ walkVertices D))
    (hPrail : ∀ i a, Disjoint (walkInterior (P i)) (walkVertices (rail a)))
    (centre : ι → V) (hcentre : ∀ i, centre i ∈ walkInterior (P i))
    (J : Finset ι) (hJ : 104 ≤ J.card) (t : ℕ)
    (hJhit : ∀ i ∈ J, t ∈ Icc (p (0, i)) (p (1, i))) :
    ∃ (S : LadderSubdivision G) (select : Fin 104 ↪ ι),
      (∀ i, select i ∈ J ∧ centre (select i) ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (walkVertices C ∪ walkVertices D) ∪
        ((⋃ a, walkVertices (rail a)) ∪ ⋃ i, walkVertices (P i)) := by
  exact ladder_of_nonalternating_fan_intervals C D hc hd hCD p q hp hq hpInj registered rail hr hrd hrout
    P hP (fan_feet_are_nonalternating φ C hc p hp P hP hPinside hPdis) hPdis hPout hPrail
    centre hcentre J hJ t hJhit

/-- Replace separated fan intervals by their bypasses, rebasing each rim
at its first selected foot. The marked rungs lift through the rim blocks. -/
theorem ladder_of_separated_fan_intervals {ι : Type} {x y : V}
    (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    (hCD : Disjoint (walkVertices C) (walkVertices D))
    (left right q : ι → ℕ) (hleft : Function.Injective left) (width : ∀ i, left i < right i)
    (hcL : ∀ i, right i < C.length) (hdL : ∀ i, q i < D.length)
    (registered : ∀ i j, right i < left j → q i < q j)
    (bypass : ∀ i, G.Walk (C.getVert (left i)) (C.getVert (right i)))
    (hb : Pairwise fun i j => Disjoint (walkVertices (bypass i)) (walkVertices (bypass j)))
    (hbC : ∀ i, Disjoint (walkInterior (bypass i)) (walkVertices C))
    (hbD : ∀ i, Disjoint (walkVertices (bypass i)) (walkVertices D))
    (port : ι → V) (hport : ∀ i, port i ∈ walkVertices (bypass i))
    (rung : ∀ i, G.Walk (port i) (D.getVert (q i))) (hr : ∀ i, (rung i).IsPath)
    (hrd : Pairwise fun i j => Disjoint (walkVertices (rung i)) (walkVertices (rung j)))
    (hrC : ∀ i, walkInterior (rung i) ∩ walkVertices C ⊆ C.getVert '' Ioo (left i) (right i))
    (hrD : ∀ i, Disjoint (walkInterior (rung i)) (walkVertices D))
    (hrB : ∀ i j, Disjoint (walkInterior (rung i)) (walkVertices (bypass j)))
    (centre : ι → V) (hcentre : ∀ i, centre i ∈ walkInterior (rung i))
    (J : Finset ι) (hJ : 104 ≤ J.card)
    (hJdis : (J : Set ι).Pairwise fun i j => Disjoint (Icc (left i) (right i)) (Icc (left j) (right j))) :
    ∃ (S : LadderSubdivision G) (select : Fin 104 ↪ ι),
      (∀ i, select i ∈ J ∧ centre (select i) ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (walkVertices C ∪ walkVertices D) ∪
        ((⋃ i, walkVertices (bypass i)) ∪ ⋃ i, walkVertices (rung i)) := by
  obtain ⟨f, hf, order⟩ := order_disjoint_intervals J left right hleft (fun i => (width i).le) hJ hJdis
  let a := left (f 0)
  let b := q (f 0)
  have hc₀ : a < C.length := (width _).trans (hcL _)
  have hd₀ : b < D.length := hdL _
  obtain ⟨C', hC', hlenC, hvertsC, hshiftC⟩ := rotate_cycle_at_index C hc hc₀
  obtain ⟨D', hD', hlenD, hvertsD, hshiftD⟩ := rotate_cycle_at_index D hd hd₀
  have lower (i) : a ≤ left (f i) := by
    rcases (show (0 : Fin 104) ≤ i by omega).eq_or_lt with rfl | hi
    · exact le_rfl
    · exact ((width _).trans (order 0 i hi)).le
  have ordered : StrictMono (q ∘ f) := fun i j hij => registered _ _ (order i j hij)
  have lowerD (i) : b ≤ q (f i) := ordered.monotone (by omega : (0 : Fin 104) ≤ i)
  let l (i) := left (f i) - a
  let r (i) := right (f i) - a
  let d (i) := q (f i) - b
  have eqL (i) : C'.getVert (l i) = C.getVert (left (f i)) :=
    hshiftC _ (lower i) ((width _).trans (hcL _))
  have eqR (i) : C'.getVert (r i) = C.getVert (right (f i)) :=
    hshiftC _ ((lower i).trans (width _).le) (hcL _)
  have eqD (i) : D'.getVert (d i) = D.getVert (q (f i)) := hshiftD _ (lowerD i) (hdL _)
  let B (i) := (bypass (f i)).copy (eqL i).symm (eqR i).symm
  let R (i) := (rung (f i)).copy rfl (eqD i).symm
  have hBV (i) : walkVertices (B i) = walkVertices (bypass (f i)) := by ext z; simp [B, walkVertices]
  have hRV (i) : walkVertices (R i) = walkVertices (rung (f i)) := by ext z; simp [R, walkVertices]
  have hBI (i) : walkInterior (B i) = walkInterior (bypass (f i)) := by
    simp only [walkInterior, hBV, eqL, eqR]
  have hRI (i) : walkInterior (R i) = walkInterior (rung (f i)) := by
    simp only [walkInterior, hRV, eqD]
  have onC (i) : walkInterior (R i) ∩ walkVertices C' ⊆ C'.getVert '' Ioo (l i) (r i) := by
    intro z hz
    rw [hRI, hvertsC] at hz
    obtain ⟨j, ⟨hj₁, hj₂⟩, rfl⟩ := hrC (f i) hz
    have hja := (lower i).trans hj₁.le
    have hjL := hj₂.trans (hcL (f i))
    refine ⟨j - a, ?_, hshiftC j hja hjL⟩
    exact ⟨by change left (f i) - a < j - a; have := lower i; omega,
      by change j - a < right (f i) - a; omega⟩
  obtain ⟨M, hM, hsub⟩ := ladder_of_disjoint_bypasses C' D' hC' hD'
    (by rwa [hvertsC, hvertsD]) l r d (Nat.sub_self _) (Nat.sub_self _)
    (fun i => by change left (f i) - a < right (f i) - a; have := lower i; have := width (f i); omega)
    (fun i => by rw [hlenC]; exact (Nat.sub_le ..).trans_lt (hcL _))
    (fun i j hij => by
      change right (f i) - a < left (f j) - a
      have := (lower i).trans (width (f i)).le
      have := order i j hij
      omega)
    (fun i j hij => by
      change q (f i) - b < q (f j) - b
      have := lowerD i
      have hlt : q (f i) < q (f j) := ordered hij
      omega)
    (fun i => by rw [hlenD]; exact (Nat.sub_le ..).trans_lt (hdL _)) B
    (fun i j hij => by simpa only [hBV] using hb (f.injective.ne hij))
    (fun i => by rw [hBI, hvertsC]; exact hbC _)
    (fun i => by rw [hBV, hvertsD]; exact hbD _)
    (port ∘ f) (fun i => hBV i ▸ hport (f i)) R
    (fun i => by simpa [R] using hr (f i))
    (fun i j hij => by simpa only [hRV] using hrd (f.injective.ne hij)) onC
    (fun i => by rw [hRI, hvertsD]; exact hrD _)
    (fun i j => by rw [hRI, hBV]; exact hrB _ _) (centre ∘ f)
    (fun i => hRI i ▸ hcentre (f i))
  obtain ⟨S, hS, hSsub⟩ := M.lift
  refine ⟨S, f, fun i => ⟨hf i, by simpa only [hM i, Function.comp_apply] using hS i⟩,
    (hSsub.trans hsub).trans ?_⟩
  rw [hvertsC, hvertsD]
  exact union_subset_union Subset.rfl (union_subset_union
    (iUnion_subset fun i => (hBV i).symm ▸ subset_iUnion (fun j => walkVertices (bypass j)) (f i))
    (iUnion_subset fun i => (hRV i).symm ▸ subset_iUnion (fun j => walkVertices (rung j)) (f i)))

/-- The two routings furnished by a retained fan at the working cycles.
The outer arms supply a through-path and two rails for overlapping intervals.
The local bypass and the middle arm supply the paths for separated intervals. -/
structure FanLadderRouting {x y : V}
    (C : G.Walk x x) (D : G.Walk y y) where
  left : ℕ
  right : ℕ
  other : Fin 2 → ℕ
  middle : ℕ
  width : left < right
  bound : right < C.length
  other_bound : ∀ s, other s < D.length
  middle_bound : middle < D.length
  centre : V
  port : V
  across : G.Walk (C.getVert left) (C.getVert right)
  across_path : across.IsPath
  across_off_rims : Disjoint (walkInterior across) (walkVertices C ∪ walkVertices D)
  centre_across : centre ∈ walkInterior across
  rail : ∀ s, G.Walk (C.getVert (if s = (0 : Fin 2) then left else right)) (D.getVert (other s))
  rail_path : ∀ s, (rail s).IsPath
  rail_off_rims : ∀ s, Disjoint (walkInterior (rail s)) (walkVertices C ∪ walkVertices D)
  rails_disjoint : Pairwise fun s t => Disjoint (walkVertices (rail s)) (walkVertices (rail t))
  across_off_rail : ∀ s, Disjoint (walkInterior across) (walkVertices (rail s))
  bypass : G.Walk (C.getVert left) (C.getVert right)
  bypass_on_rim : Disjoint (walkInterior bypass) (walkVertices C)
  bypass_off_other_rim : Disjoint (walkVertices bypass) (walkVertices D)
  port_mem : port ∈ walkVertices bypass
  rung : G.Walk port (D.getVert middle)
  rung_path : rung.IsPath
  rung_on_rim : walkInterior rung ∩ walkVertices C ⊆ C.getVert '' Ioo left right
  rung_off_other_rim : Disjoint (walkInterior rung) (walkVertices D)
  rung_off_bypass : Disjoint (walkInterior rung) (walkVertices bypass)
  centre_rung : centre ∈ walkInterior rung

/-- All vertices used by the two routings of a fan. -/
def FanLadderRouting.vertices {x y : V}
    {C : G.Walk x x} {D : G.Walk y y} (R : FanLadderRouting C D) : Set V :=
  (walkVertices R.across ∪ ⋃ s, walkVertices (R.rail s)) ∪
    (walkVertices R.bypass ∪ walkVertices R.rung)

/-- A routing drawn in the centre-side disc of the first working cycle. -/
structure RegisteredFanRouting (φ : PlaneEmbedding G univ) {x y : V}
    (C : G.Walk x x) (D : G.Walk y y) extends FanLadderRouting C D where
  across_inside : φ.pathImage across.support ⊆ closedInner (φ.cycleImage C.support.dropLast)

def RegisteredFanRouting.vertices {φ : PlaneEmbedding G univ} {x y : V}
    {C : G.Walk x x} {D : G.Walk y y} (R : RegisteredFanRouting φ C D) : Set V :=
  R.toFanLadderRouting.vertices

/-- Assemble the marked ladder after nonalternation and registration
of the foot orders have been established in the original drawing. -/
theorem ladder_of_fan_routings {ι : Type} [Fintype ι] {x y : V}
    (C : G.Walk x x) (D : G.Walk y y)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (R : ι → FanLadderRouting C D) (many : (104 - 1) ^ 2 < Fintype.card ι)
    (apart : Pairwise fun i j => Disjoint (R i).vertices (R j).vertices)
    (foot_inj : Function.Injective fun a : Fin 2 × ι => if a.1 = 0 then (R a.2).left else (R a.2).right)
    (registered : ∀ a b : Fin 2 × ι,
      (if a.1 = 0 then (R a.2).left else (R a.2).right) <
        (if b.1 = 0 then (R b.2).left else (R b.2).right) → (R a.2).other a.1 < (R b.2).other b.1)
    (nonalt : ∀ i j, ¬ ((R i).left < (R j).left ∧ (R j).left < (R i).right ∧ (R i).right < (R j).right))
    (middle_registered : ∀ i j, (R i).right < (R j).left → (R i).middle < (R j).middle) :
    ∃ (S : LadderSubdivision G) (f : Fin 104 ↪ ι),
      (∀ i, (R (f i)).centre ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (walkVertices C ∪ walkVertices D) ∪ ⋃ i, (R i).vertices := by
  let left (i) := (R i).left
  let right (i) := (R i).right
  have hwidth (i) : left i ≤ right i := (R i).width.le
  have hinj : Function.Injective left := fun i j he => by
    have h : (0, i) = ((0 : Fin 2), j) := foot_inj (by simpa [left] using he)
    exact congrArg Prod.snd h
  have across_mem (i) : walkVertices (R i).across ⊆ (R i).vertices :=
    subset_union_left.trans subset_union_left
  have rail_mem (a : Fin 2 × ι) : walkVertices ((R a.2).rail a.1) ⊆ (R a.2).vertices :=
    (subset_iUnion (fun s => walkVertices ((R a.2).rail s)) a.1).trans
      (subset_union_right.trans subset_union_left)
  have bypass_mem (i) : walkVertices (R i).bypass ⊆ (R i).vertices :=
    subset_union_left.trans subset_union_right
  have rung_mem (i) : walkVertices (R i).rung ⊆ (R i).vertices :=
    subset_union_right.trans subset_union_right
  rcases intervals_disjoint_or_overlap left right hwidth 104 many with
    ⟨J, hJ, hdis⟩ | ⟨t, J, hJ, hhit⟩
  · obtain ⟨S, f, hS, hsub⟩ := ladder_of_separated_fan_intervals C D hc hd hCD left right
      (fun i => (R i).middle) hinj (fun i => (R i).width) (fun i => (R i).bound)
      (fun i => (R i).middle_bound) middle_registered (fun i => (R i).bypass)
      (fun i j h => (apart h).mono (bypass_mem i) (bypass_mem j))
      (fun i => (R i).bypass_on_rim) (fun i => (R i).bypass_off_other_rim)
      (fun i => (R i).port) (fun i => (R i).port_mem) (fun i => (R i).rung)
      (fun i => (R i).rung_path) (fun i j h => (apart h).mono (rung_mem i) (rung_mem j))
      (fun i => (R i).rung_on_rim) (fun i => (R i).rung_off_other_rim)
      (fun i j => by
        by_cases he : i = j
        · subst j; exact (R i).rung_off_bypass
        · exact (apart he).mono (sdiff_subset.trans (rung_mem i)) (bypass_mem j))
      (fun i => (R i).centre) (fun i => (R i).centre_rung) J hJ hdis
    exact ⟨S, f, fun i => (hS i).2, hsub.trans (union_subset_union Subset.rfl
      (union_subset (iUnion_mono bypass_mem) (iUnion_mono rung_mem)))⟩
  · let p (a : Fin 2 × ι) := if a.1 = 0 then left a.2 else right a.2
    have hp (a) : p a < C.length := by
      by_cases h : a.1 = 0
      · simpa [p, h] using (R a.2).width.trans (R a.2).bound
      · simpa [p, h] using (R a.2).bound
    have hrail (a b : Fin 2 × ι) (h : a ≠ b) :
        Disjoint (walkVertices ((R a.2).rail a.1)) (walkVertices ((R b.2).rail b.1)) := by
      obtain ⟨s, i⟩ := a
      obtain ⟨t, j⟩ := b
      by_cases hij : i = j
      · subst j
        exact (R i).rails_disjoint (fun he => h (Prod.ext he rfl))
      · exact (apart hij).mono (rail_mem (s, i)) (rail_mem (t, j))
    have hPrail (i : ι) (a : Fin 2 × ι) :
        Disjoint (walkInterior (R i).across) (walkVertices ((R a.2).rail a.1)) := by
      obtain ⟨s, j⟩ := a
      by_cases hij : i = j
      · subst j; exact (R i).across_off_rail s
      · exact (apart hij).mono (sdiff_subset.trans (across_mem i)) (rail_mem (s, j))
    have lp (i) : C.getVert (p (0, i)) = C.getVert (left i) := by simp [p]
    have rp (i) : C.getVert (p (1, i)) = C.getVert (right i) := by simp [p]
    let P (i) := (R i).across.copy (lp i).symm (rp i).symm
    have hV (i) : walkVertices (P i) = walkVertices (R i).across := by ext z; simp [P, walkVertices]
    have hI (i) : walkInterior (P i) = walkInterior (R i).across := by
      simp only [walkInterior, hV, lp, rp]; rfl
    obtain ⟨S, f, hS, hsub⟩ := ladder_of_nonalternating_fan_intervals C D hc hd hCD p
      (fun a => (R a.2).other a.1) hp (fun a => (R a.2).other_bound a.1) foot_inj registered
      (fun a => (R a.2).rail a.1) (fun a => (R a.2).rail_path a.1) hrail
      (fun a => (R a.2).rail_off_rims a.1) P (fun i => by simpa [P] using (R i).across_path)
      (by simpa [p, left, right] using nonalt)
      (fun i j hij => by simpa only [hV] using (apart hij).mono (across_mem i) (across_mem j))
      (fun i => by rw [hI]; exact (R i).across_off_rims)
      (fun i a => by rw [hI]; exact hPrail i a) (fun i => (R i).centre)
      (fun i => hI i ▸ (R i).centre_across) J hJ t (fun i hi => by simpa [p] using hhit i hi)
    have hr (a : Fin 2 × ι) : walkVertices ((R a.2).rail a.1) ⊆ ⋃ i, (R i).vertices :=
      (rail_mem a).trans (subset_iUnion (fun i => (R i).vertices) a.2)
    have hp' (i) : walkVertices (P i) ⊆ (R i).vertices := (hV i).symm ▸ across_mem i
    exact ⟨S, f, fun i => (hS i).2, hsub.trans (union_subset_union Subset.rfl
      (union_subset (iUnion_subset hr) (iUnion_mono hp')))⟩

/-- Both interval alternatives yield a subdivision with all 104 centres
after the fan arms have been registered and their bypasses constructed. -/
theorem ladder_of_registered_fan_routings {ι : Type} [Fintype ι] {x y : V}
    (φ : PlaneEmbedding G univ) (C : G.Walk x x) (D : G.Walk y y)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (R : ι → RegisteredFanRouting φ C D) (many : (104 - 1) ^ 2 < Fintype.card ι)
    (apart : Pairwise fun i j => Disjoint (R i).vertices (R j).vertices)
    (foot_inj : Function.Injective fun a : Fin 2 × ι => if a.1 = 0 then (R a.2).left else (R a.2).right)
    (registered : ∀ a b : Fin 2 × ι,
      (if a.1 = 0 then (R a.2).left else (R a.2).right) <
        (if b.1 = 0 then (R b.2).left else (R b.2).right) → (R a.2).other a.1 < (R b.2).other b.1)
    (middle_registered : ∀ i j, (R i).right < (R j).left → (R i).middle < (R j).middle) :
    ∃ (S : LadderSubdivision G) (f : Fin 104 ↪ ι),
      (∀ i, (R (f i)).centre ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (walkVertices C ∪ walkVertices D) ∪ ⋃ i, (R i).vertices := by
  let p (a : Fin 2 × ι) := if a.1 = 0 then (R a.2).left else (R a.2).right
  have hp (a : Fin 2 × ι) : p a < C.length := by
    by_cases h : a.1 = 0
    · simpa [p, h] using (R a.2).width.trans (R a.2).bound
    · simpa [p, h] using (R a.2).bound
  have l i : C.getVert (p (0, i)) = C.getVert (R i).left := by simp [p]
  have r i : C.getVert (p (1, i)) = C.getVert (R i).right := by simp [p]
  let P i := (R i).across.copy (l i).symm (r i).symm
  have hnonalt := fan_feet_are_nonalternating φ C hc p hp P
    (fun i => ((R i).across.isPath_copy _ _).2 (R i).across_path)
    (fun i => by simpa only [P, Walk.support_copy] using (R i).across_inside)
    (fun i j h => by
      simpa only [P, walkVertices, Walk.support_copy] using (apart h).mono
        (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left))
  exact ladder_of_fan_routings C D hc hd hCD (fun i => (R i).toFanLadderRouting) many
    apart foot_inj registered (by simpa [p] using hnonalt) middle_registered

/-- Apply the pinwheel theorem to a family of registered fan routings in
the host graph, with a common pair of neighbours at their centres. -/
theorem planar_of_registered_fan_routings [Finite V] {ι : Type} [Fintype ι] {x y : V}
    (nt : NT2016_10_2) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (φ : PlaneEmbedding G univ) (C : G.Walk x x) (D : G.Walk y y)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (R : ι → RegisteredFanRouting φ C D) (many : (104 - 1) ^ 2 < Fintype.card ι)
    (apart : Pairwise fun i j => Disjoint (R i).vertices (R j).vertices)
    (foot_inj : Function.Injective fun a : Fin 2 × ι => if a.1 = 0 then (R a.2).left else (R a.2).right)
    (registered : ∀ a b : Fin 2 × ι,
      (if a.1 = 0 then (R a.2).left else (R a.2).right) <
        (if b.1 = 0 then (R b.2).left else (R b.2).right) → (R a.2).other a.1 < (R b.2).other b.1)
    (middle_registered : ∀ i j, (R i).right < (R j).left → (R i).middle < (R j).middle)
    (hubs : Fin 2 ↪ V)
    (outside : Disjoint (range hubs) ((walkVertices C ∪ walkVertices D) ∪ ⋃ i, (R i).vertices))
    (contacts : ∀ i j, G.Adj (hubs j) (R i).centre) : IsPlanar (delete G (range hubs)) := by
  obtain ⟨S, f, hS, hsub⟩ := ladder_of_registered_fan_routings φ C D hc hd hCD R many
    apart foot_inj registered middle_registered
  exact planar_of_ladder_centres nt hconn hfree S hubs (outside.mono_right hsub)
    (fun i => (R (f i)).centre) hS (fun i => contacts (f i))

end Paper2.HighTangle
