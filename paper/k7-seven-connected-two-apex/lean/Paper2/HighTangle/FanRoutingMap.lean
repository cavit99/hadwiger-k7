module

public import Paper2.HighTangle.CavityFanRouting
public import Paper2.HighTangle.FanExteriorOrder
import GraphMinor.HP25.SplitTools

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 OrdinaryPinwheel

variable {U V W : Type} {H : SimpleGraph U} {G : SimpleGraph V}

private theorem copied_walk_vertices {a b c d : V} (P : G.Walk a b) (ha : a = c) (hb : b = d) :
    walkVertices (P.copy ha hb) = walkVertices P := by
  cases ha
  cases hb
  rfl

private theorem copied_walk_interior {a b c d : V} (P : G.Walk a b) (ha : a = c) (hb : b = d) :
    walkInterior (P.copy ha hb) = walkInterior P := by
  cases ha
  cases hb
  rfl

/-- An injective graph homomorphism preserves every routing condition and
the precise vertex carrier of a registered fan. -/
theorem FanLadderRouting.map_routing (f : H →g G) (hf : Function.Injective f)
    {u v : U} {C : H.Walk u u} {D : H.Walk v v} (R : FanLadderRouting C D) :
    ∃ M : FanLadderRouting (C.map f) (D.map f),
      M.left = R.left ∧ M.right = R.right ∧ M.other = R.other ∧ M.middle = R.middle ∧
      M.centre = f R.centre ∧ M.vertices = f '' R.vertices := by
  have hC (k : ℕ) : f (C.getVert k) = (C.map f).getVert k := by rw [Walk.getVert_map]
  have hD (k : ℕ) : f (D.getVert k) = (D.map f).getVert k := by rw [Walk.getVert_map]
  let A := (R.across.map f).copy (hC R.left) (hC R.right)
  let B := (R.bypass.map f).copy (hC R.left) (hC R.right)
  let Q := (R.rung.map f).copy rfl (hD R.middle)
  let P (s : Fin 2) := (R.rail s).map f |>.copy (hC _) (hD _)
  have hAV : walkVertices A = f '' walkVertices R.across :=
    (copied_walk_vertices ..).trans (walkVertices_map_eq_image ..)
  have hAI : walkInterior A = f '' walkInterior R.across :=
    (copied_walk_interior ..).trans (walkInterior_map_eq_image f hf _)
  have hBV : walkVertices B = f '' walkVertices R.bypass :=
    (copied_walk_vertices ..).trans (walkVertices_map_eq_image ..)
  have hBI : walkInterior B = f '' walkInterior R.bypass :=
    (copied_walk_interior ..).trans (walkInterior_map_eq_image f hf _)
  have hQV : walkVertices Q = f '' walkVertices R.rung :=
    (copied_walk_vertices ..).trans (walkVertices_map_eq_image ..)
  have hQI : walkInterior Q = f '' walkInterior R.rung :=
    (copied_walk_interior ..).trans (walkInterior_map_eq_image f hf _)
  have hPV (s : Fin 2) : walkVertices (P s) = f '' walkVertices (R.rail s) :=
    (copied_walk_vertices ..).trans (walkVertices_map_eq_image ..)
  have hPI (s : Fin 2) : walkInterior (P s) = f '' walkInterior (R.rail s) :=
    (copied_walk_interior ..).trans (walkInterior_map_eq_image f hf _)
  have rims : walkVertices (C.map f) ∪ walkVertices (D.map f) = f '' (walkVertices C ∪ walkVertices D) := by
    rw [walkVertices_map_eq_image, walkVertices_map_eq_image, image_union]
  let M : FanLadderRouting (C.map f) (D.map f) := {
    left := R.left
    right := R.right
    other := R.other
    middle := R.middle
    width := R.width
    bound := by simpa only [Walk.length_map] using R.bound
    other_bound := fun i => by simpa only [Walk.length_map] using R.other_bound i
    middle_bound := by simpa only [Walk.length_map] using R.middle_bound
    centre := f R.centre
    port := f R.port
    across := A
    across_path := ((R.across.map f).isPath_copy _ _).2 (R.across_path.map hf)
    across_off_rims := by
      rw [hAI, rims]
      exact Set.disjoint_image_of_injective hf R.across_off_rims
    centre_across := hAI.symm ▸ mem_image_of_mem f R.centre_across
    rail := P
    rail_path := fun i => ((Walk.map f (R.rail i)).isPath_copy _ _).2 ((R.rail_path i).map hf)
    rail_off_rims := fun i => by
      rw [hPI, rims]
      exact Set.disjoint_image_of_injective hf (R.rail_off_rims i)
    rails_disjoint := fun i j h => by
      change Disjoint (walkVertices (P i)) (walkVertices (P j))
      rw [hPV, hPV]
      exact Set.disjoint_image_of_injective hf (R.rails_disjoint h)
    across_off_rail := fun i => by
      rw [hAI, hPV]
      exact Set.disjoint_image_of_injective hf (R.across_off_rail i)
    bypass := B
    bypass_on_rim := by
      rw [hBI, walkVertices_map_eq_image]
      exact Set.disjoint_image_of_injective hf R.bypass_on_rim
    bypass_off_other_rim := by
      rw [hBV, walkVertices_map_eq_image]
      exact Set.disjoint_image_of_injective hf R.bypass_off_other_rim
    port_mem := hBV.symm ▸ mem_image_of_mem f R.port_mem
    rung := Q
    rung_path := ((R.rung.map f).isPath_copy _ _).2 (R.rung_path.map hf)
    rung_on_rim := by
      rw [hQI, walkVertices_map_eq_image,
        ← hf.injOn.image_inter (subset_univ _) (subset_univ _)]
      have hi := image_mono (f := f) R.rung_on_rim
      rw [image_image] at hi
      exact hi.trans (Set.image_congr (fun k _ => hC k)).subset
    rung_off_other_rim := by
      rw [hQI, walkVertices_map_eq_image]
      exact Set.disjoint_image_of_injective hf R.rung_off_other_rim
    rung_off_bypass := by
      rw [hQI, hBV]
      exact Set.disjoint_image_of_injective hf R.rung_off_bypass
    centre_rung := hQI.symm ▸ mem_image_of_mem f R.centre_rung }
  refine ⟨M, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change (walkVertices A ∪ ⋃ i, walkVertices (P i)) ∪ (walkVertices B ∪ walkVertices Q) = f '' R.vertices
  simp only [FanLadderRouting.vertices, hAV, hPV, hBV, hQV, image_union, image_iUnion]

/-- The through-path between the two outside feet of each sorted fan is
formed by its whole arms. Exterior confinement and disjointness of those
paths give the required nonalternation on the original rim. -/
theorem sorted_fan_feet_nonalternating {ι : Type} {u : U}
    (φ : PlaneEmbedding H univ) (C : H.Walk u u) (hC : C.IsCycle)
    (x : ι → U) (F : ∀ i, Fan H (x i) (walkVertices C) 3) (p : ι → Fin 3 → ℕ)
    (hp : ∀ i j, p i j < C.length) (feet : ∀ i j, (F i).last j = C.getVert (p i j))
    (outside : ∀ i j, φ.pathImage (((F i).walk j).cons ((F i).edge j)).support ⊆
      (GraphMinor.Surface.inner (φ.cycleImage C.support.dropLast))ᶜ)
    (apart : Pairwise fun i j => Disjoint (F i).vertices (F j).vertices) :
    ∀ i j, ¬ (p i (Tuple.sort (p i) 0) < p j (Tuple.sort (p j) 0) ∧
      p j (Tuple.sort (p j) 0) < p i (Tuple.sort (p i) 2) ∧
      p i (Tuple.sort (p i) 2) < p j (Tuple.sort (p j) 2)) := by
  let a (i : ι) (j : Fin 3) := ((F i).walk j).cons ((F i).edge j)
  let lo (i : ι) := Tuple.sort (p i) 0
  let hi (i : ι) := Tuple.sort (p i) 2
  let idx (k : Fin 2 × ι) := p k.2 (if k.1 = 0 then lo k.2 else hi k.2)
  have hIdx (k : Fin 2 × ι) : idx k < C.length := hp _ _
  have hLo (i : ι) : (F i).last (lo i) = C.getVert (idx (0, i)) := feet _ _
  have hHi (i : ι) : (F i).last (hi i) = C.getVert (idx (1, i)) := feet _ _
  let raw (i : ι) := (a i (lo i)).reverse.append (a i (hi i))
  let P (i : ι) := (raw i).copy (hLo i) (hHi i)
  have hArm (i : ι) (j : Fin 3) : (a i j).IsPath := ((F i).isPath j).cons ((F i).center_avoided j)
  have hArmV (i : ι) (j : Fin 3) : walkVertices (a i j) ⊆ (F i).vertices := by
    intro z hz
    rcases List.mem_cons.1 hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (mem_iUnion.2 ⟨j, hz⟩)
  have hP (i : ι) : (P i).IsPath := by
    apply ((raw i).isPath_copy _ _).2
    apply append_isPath (hArm i (lo i)).reverse (hArm i (hi i))
    intro z hz hw
    have hz' : z ∈ (a i (lo i)).support := by rwa [Walk.support_reverse, List.mem_reverse] at hz
    rcases List.mem_cons.1 hz' with he | he
    · exact he
    · rcases List.mem_cons.1 hw with hf | hf
      · exact hf
      · exact (Set.disjoint_left.1 ((F i).disjoint ((Tuple.sort (p i)).injective.ne (by decide))) he hf).elim
  have hPsub (i : ι) : walkVertices (P i) ⊆ (F i).vertices := by
    change walkVertices ((raw i).copy (hLo i) (hHi i)) ⊆ (F i).vertices
    rw [copied_walk_vertices]
    intro z hz
    change z ∈ ((a i (lo i)).reverse.append (a i (hi i))).support at hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.elim (fun hz => hArmV i (lo i) hz) (fun hz => hArmV i (hi i) hz)
  have hPside (i : ι) : φ.pathImage (P i).support ⊆
      (GraphMinor.Surface.inner (φ.cycleImage C.support.dropLast))ᶜ := by
    change φ.pathImage ((raw i).copy (hLo i) (hHi i)).support ⊆ _
    rw [Walk.support_copy]
    let Q := (a i (lo i)).reverse
    let R := a i (hi i)
    change φ.pathImage (Q.append R).support ⊆ _
    have h : φ.pathImage (Q.append R).support = φ.pathImage Q.support ∪ φ.pathImage R.support := by
      calc
        _ = φ.pathImage (Q.support.dropLast ++ x i :: R.support.tail) := by
          rw [Walk.support_append_eq_support_dropLast_append, R.cons_tail_support]
        _ = φ.pathImage (Q.support.dropLast ++ [x i]) ∪ φ.pathImage (x i :: R.support.tail) :=
          φ.pathImage_append _ _ _
        _ = _ := by rw [Q.dropLast_support_concat, R.cons_tail_support]
    rw [h, show φ.pathImage Q.support = φ.pathImage (a i (lo i)).support from by
      rw [show Q.support = (a i (lo i)).support.reverse from Walk.support_reverse _, φ.pathImage_reverse]]
    exact union_subset (outside i (lo i)) (outside i (hi i))
  exact fan_feet_are_nonalternating_on_exterior φ C hC idx hIdx P hP hPside
    (fun i j h => (apart h).mono (hPsub i) (hPsub j))

/-- The component quotient supplies the ladder, while the lifted quotient
includes the original hubs and all ambient edges needed for the pinwheel. -/
theorem planar_of_component_fan_routings [Finite V] [Finite W] {ι : Type} [Fintype ι]
    (nt : NT2016_10_2) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (A : Set V) (q : A → W) (fibres : ∀ w, ((G.induce A).induce (q ⁻¹' {w})).Connected)
    {u v : W} (C : (quotientGraph (G.induce A) q).Walk u u) (D : (quotientGraph (G.induce A) q).Walk v v)
    (hC : C.IsCycle) (hD : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (R : ι → FanLadderRouting C D) (stars fans : ι → Set W)
    (hstars : ∀ i, (stars i).ncard ≤ 16)
    (apartStars : Pairwise fun i j => Disjoint (stars i) (stars j))
    (apartFans : Pairwise fun i j => Disjoint (fans i) (fans j))
    (hRoute : ∀ i, (R i).vertices ⊆ stars i ∪ fans i)
    (many : 33 * ((104 - 1) ^ 2 + 1) ≤ Fintype.card ι)
    (foot_inj : Function.Injective fun a : Fin 2 × ι => if a.1 = 0 then (R a.2).left else (R a.2).right)
    (registered : ∀ a b : Fin 2 × ι,
      (if a.1 = 0 then (R a.2).left else (R a.2).right) <
        (if b.1 = 0 then (R b.2).left else (R b.2).right) → (R a.2).other a.1 < (R b.2).other b.1)
    (nonalt : ∀ i j, ¬ ((R i).left < (R j).left ∧ (R j).left < (R i).right ∧ (R i).right < (R j).right))
    (mid_registered : ∀ i j, (R i).right < (R j).left → (R i).middle < (R j).middle)
    (hubs : Fin 2 ↪ V) (hHub : range hubs ⊆ Aᶜ)
    (centre : ι → A) (centre_eq : ∀ i, (R i).centre = q (centre i))
    (fixed : ∀ i, q ⁻¹' {q (centre i)} = {centre i}) (sees : ∀ i j, G.Adj (hubs j) (centre i).val) :
    IsPlanar (delete G (range hubs)) := by
  classical
  obtain ⟨f, I, fI, injI, hFibres, hFixed, hOutside⟩ := extend_induced_contact_quotient A q fibres
  choose M hL hR hO hM hCentre hV using fun i => (R i).map_routing I injI
  have hApart : Disjoint (walkVertices (C.map I)) (walkVertices (D.map I)) := by
    rw [walkVertices_map_eq_image, walkVertices_map_eq_image]
    exact Set.disjoint_image_of_injective injI hCD
  have hStars (i : ι) : (I '' stars i).ncard ≤ 16 := by
    rw [ncard_image_of_injective _ injI]
    exact hstars i
  have hLift (i : ι) : (M i).vertices ⊆ I '' stars i ∪ I '' fans i := by
    rw [hV, ← image_union]
    exact image_mono (hRoute i)
  have hCentre' (i : ι) : (M i).centre = f (centre i).val := by
    rw [hCentre, centre_eq, fI]
  have hInRange {U : Set W} : I '' U ⊆ range I := by
    rintro w ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  have hRange : (walkVertices (C.map I) ∪ walkVertices (D.map I)) ∪ ⋃ i, (M i).vertices ⊆ range I := by
    rw [walkVertices_map_eq_image, walkVertices_map_eq_image]
    refine union_subset (union_subset hInRange hInRange) (iUnion_subset fun i => ?_)
    rw [hV]
    exact hInRange
  exact planar_of_fan_routings_in_quotient nt hconn hfree f hFibres (C.map I) (D.map I)
    (hC.map injI) (hD.map injI) hApart M (fun i => I '' stars i) (fun i => I '' fans i)
    hStars (fun _ _ h => Set.disjoint_image_of_injective injI (apartStars h))
    (fun _ _ h => Set.disjoint_image_of_injective injI (apartFans h)) hLift many
    (by simpa only [hL, hR] using foot_inj) (by simpa only [hL, hR, hO] using registered)
    (by simpa only [hL, hR] using nonalt) (by simpa only [hL, hR, hM] using mid_registered)
    hubs (fun i => (centre i).val) hCentre' (fun i => hFixed _ (fixed i)) sees
    (hOutside.mono (image_mono hHub) hRange)

end Paper2.HighTangle
