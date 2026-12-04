module

public import Paper2.HighTangle.TaperedHub
public import Paper2.HighTangle.AnnularCross
public import Paper2.HighTangle.DiscRouting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface

/-- If the separator is incident with a single exterior hub, the retained
graph has a disc drawing with every separator vertex on its boundary. -/
theorem disc_drawing_of_planar_hub {V : Type} [Finite V] {G : SimpleGraph V} (Y : Set V)
    (hplan : IsPlanar (addExteriorVertex G Y)) :
    ∃ d : PlaneEmbedding G univ, d.U ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      ∀ y ∈ Y, d.pt y ∈ Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨d⟩ := hplan
  obtain ⟨out, A, hA, _, _, _, hAU, hBdy⟩ := plane_tapered_disc_at_hub d
  let F := discBd A
  have hF : IsOArc F := hA.isOArc_discBd
  have hcl : A = closedInner F := eq_closedInner_of_discBd hF hA rfl
  have him : ∀ y ∈ Y, out.pt y ∈ F := fun y hy =>
    (show out.pt y ∈ discBd A ∩ out.U from hBdy.symm ▸ mem_image_of_mem out.pt hy).1
  have hout : out.U ⊆ (inner F)ᶜ := by
    intro z hz hi
    have hzA : z ∈ A := hcl.symm ▸ (show z ∈ closedInner F from Or.inl hi)
    obtain ⟨y, hy, rfl⟩ := (show z ∈ out.pt '' Y from hAU ▸ ⟨hzA, hz⟩)
    exact (isJordanParts hF.some).inner_subset_compl hi (him y hy)
  obtain ⟨H, hFimage, hIimage⟩ := jordan_circle_chart hF
  let f (z : ℂ) := (H.symm z)⁻¹
  have hinj : Function.Injective f := by
    intro x y h
    exact H.symm.injective (inv_injective h)
  have hnorm {z : ℂ} (hz : z ∈ out.U) : 1 ≤ ‖H.symm z‖ := by
    by_contra! h
    exact hout hz (hIimage ▸ ⟨H.symm z, mem_ball_zero_iff.mpr h, H.apply_symm_apply z⟩)
  have hcon : ContinuousOn f out.U := H.symm.continuous.continuousOn.inv₀ (fun z hz he => by
    have := hnorm hz
    rw [he, norm_zero] at this
    norm_num at this)
  obtain ⟨D, hpt, hU⟩ := plane_drawing_image out f hcon hinj.injOn
  refine ⟨D, ?_, ?_⟩
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hnorm hz))
  · intro y hy
    have hyF := him y hy
    rw [← hFimage] at hyF
    obtain ⟨z, hz, he⟩ := hyF
    have hz' := mem_sphere_zero_iff_norm.1 hz
    rw [hpt, Function.comp_apply, mem_sphere_zero_iff_norm]
    change ‖(H.symm (out.pt y))⁻¹‖ = 1
    rw [← he, H.symm_apply_apply, norm_inv, hz', inv_one]

/-- The DeVos–Seymour bound for the receiver cut, expressed in terms of
the planar graph with its exterior component contracted to a hub. -/
theorem receiver_disc_bound_of_planar_hub {V : Type} [Finite V] {G : SimpleGraph V}
    (ds : DS2003_disc) (Y : Set V) (hplan : IsPlanar (addExteriorVertex G Y))
    (hdeg : ∀ v ∉ Y, 6 ≤ degree G v) :
    12 * order V ≤ Y.ncard ^ 2 + 6 * Y.ncard + 12 := by
  obtain ⟨d, hsub, hrim⟩ := disc_drawing_of_planar_hub Y hplan
  exact ds d Y hsub hrim hdeg

/-- A protected region whose entire boundary sees one exterior component
obeys the disc bound in terms of its boundary size. All the protected
vertices keep their original degrees. -/
theorem receiver_protected_region_bound {V : Type} [Finite V] {G : SimpleGraph V}
    (ds : DS2003_disc) (hplan : IsPlanar G) (U W : Set V)
    (hW : (G.induce W).Connected) (apart : Disjoint W (U ∪ boundary G U))
    (access : ∀ v ∈ boundary G U, ∃ w ∈ W, G.Adj w v)
    (hdeg : ∀ v ∈ U, 6 ≤ degree G v) :
    12 * (U ∪ boundary G U).ncard ≤ (boundary G U).ncard ^ 2 + 6 * (boundary G U).ncard + 12 := by
  let B := boundary G U
  let Z := U ∪ B
  let Y : Set Z := Subtype.val ⁻¹' B
  let H := G.induce Z
  let bag : Option Z → Set V
    | none => W
    | some z => {z.val}
  let M : MinorModel (addExteriorVertex H Y) G :=
    { bag := bag
      connected := by
        intro z
        cases z with
        | none => exact hW
        | some z =>
          rw [connected_iff]
          exact ⟨Preconnected.of_subsingleton, ⟨⟨z.val, rfl⟩⟩⟩
      disjoint := by
        intro i j hij
        refine Set.disjoint_left.2 fun t ht hs => ?_
        cases i with
        | none =>
          cases j with
          | none => exact hij rfl
          | some j => exact Set.disjoint_left.1 apart ht (hs.symm ▸ j.property)
        | some i =>
          cases j with
          | none => exact Set.disjoint_left.1 apart hs (ht.symm ▸ i.property)
          | some j => exact hij (congrArg some (Subtype.ext (ht.symm.trans hs)))
      contact := by
        intro i j h
        cases i with
        | none =>
          cases j with
          | none => exact h.elim
          | some j =>
            obtain ⟨w, hw, he⟩ := access j.val h
            exact ⟨w, hw, j.val, rfl, he⟩
        | some i =>
          cases j with
          | none =>
            obtain ⟨w, hw, he⟩ := access i.val h
            exact ⟨i.val, rfl, w, hw, he.symm⟩
          | some j => exact ⟨i.val, rfl, j.val, rfl, h⟩ }
  have hHdeg (z : Z) (hz : z ∉ Y) : 6 ≤ degree H z := by
    have hzU : z.val ∈ U := z.property.resolve_right hz
    have he : Subtype.val '' H.neighborSet z = G.neighborSet z.val := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hw
        have hwZ : w ∈ Z := by
          by_cases hu : w ∈ U
          · exact Or.inl hu
          · exact Or.inr ⟨hu, z.val, hzU, hw.symm⟩
        exact ⟨⟨w, hwZ⟩, hw, rfl⟩
    have same : degree H z = degree G z.val := by
      rw [degree, degree, ← he, ncard_image_of_injective _ Subtype.val_injective]
    exact same.symm ▸ hdeg _ hzU
  have hY : Subtype.val '' Y = B := by
    ext v
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun h => ⟨⟨v, Or.inr h⟩, h, rfl⟩⟩
  have hcount : Y.ncard = B.ncard := by rw [← hY, ncard_image_of_injective _ Subtype.val_injective]
  have h := receiver_disc_bound_of_planar_hub ds Y (planar_of_minor_model hplan M) hHdeg
  change 12 * Z.ncard ≤ B.ncard ^ 2 + 6 * B.ncard + 12
  rw [hcount] at h
  exact h

/-- Each vertex of an inclusion-minimal annular separator has a neighbour
in the component of an exterior hub joined to the entire outer rim. -/
theorem minimal_annular_cut_sees_exterior {V : Type} {G K : SimpleGraph V}
    (hle : K ≤ G) (A B Z : Set V) {s : V} (hs : s ∉ Z) (outer : ∀ v ∈ B, G.Adj v s)
    (cuts : ∀ P : PathFromTo K A B, ∃ z ∈ P.walk.support, z ∈ Z)
    (minimal : ∀ z ∈ Z, ∃ P : PathFromTo K A B,
      Disjoint (walkVertices P.walk) (Z \ {z})) :
    ∀ z ∈ Z, ∃ w ∈ componentVertices ((delete G Z).connectedComponentMk ⟨s, hs⟩), G.Adj w z := by
  classical
  intro z hz
  obtain ⟨P, hP⟩ := minimal z hz
  obtain ⟨v, hv, hvZ⟩ := cuts P
  have hvz : v = z := by
    by_contra hn
    exact Set.disjoint_left.1 hP hv ⟨hvZ, hn⟩
  subst v
  by_cases he : z = P.last
  · exact ⟨s, ⟨⟨s, hs⟩, rfl, rfl⟩, (outer _ (he.symm ▸ P.last_mem)).symm⟩
  let Q := P.walk.dropUntil z hv
  have hQ := P.isPath.dropUntil hv
  have hnil : ¬ Q.Nil := fun hn => he hn.eq
  have tailOutside (w : V) (hw : w ∈ Q.tail.support) : w ∈ Zᶜ := by
    have hh : Q.support = z :: Q.tail.support := (Walk.cons_support_tail hnil).symm
    have hn : w ≠ z := by
      have h := hQ.support_nodup
      rw [hh] at h
      exact fun e => (List.nodup_cons.1 h).1 (e ▸ hw)
    have hwQ : w ∈ Q.support := hh.symm ▸ List.mem_cons_of_mem _ hw
    have hwP : w ∈ P.walk.support := P.walk.support_dropUntil_subset_support hv hwQ
    exact fun h => Set.disjoint_left.1 hP hwP ⟨h, hn⟩
  let tail := (Q.tail.mapLe hle).induce Zᶜ (fun w hw => tailOutside w (by simpa using hw))
  have hreach : (delete G Z).Reachable ⟨Q.snd, tailOutside _ Q.tail.start_mem_support⟩ ⟨s, hs⟩ :=
    tail.reachable.trans ((show (delete G Z).Adj ⟨P.last, tailOutside _ Q.tail.end_mem_support⟩ ⟨s, hs⟩
      from outer _ P.last_mem).reachable)
  exact ⟨Q.snd, ⟨_, ConnectedComponent.sound hreach, rfl⟩,
    (hle (Q.adj_snd hnil)).symm⟩

/-- Choose a small inclusion-minimal separator when Menger's alternative
of the required number of disjoint paths fails. -/
theorem exists_small_minimal_annular_cut {V : Type} [Finite V] (K : SimpleGraph V)
    (A B : Set V) (q : ℕ) (hn : ¬ HasDisjointPaths K A B q) :
    ∃ Z : Set V, Z.ncard < q ∧
      (∀ P : PathFromTo K A B, ∃ z ∈ P.walk.support, z ∈ Z) ∧
      ∀ z ∈ Z, ∃ P : PathFromTo K A B, Disjoint (walkVertices P.walk) (Z \ {z}) := by
  classical
  let sep (Z : Set V) := ∀ P : PathFromTo K A B, ∃ z ∈ P.walk.support, z ∈ Z
  have hex : ∃ Z : Set V, sep Z ∧ Z.ncard < q := by
    by_contra! h
    exact hn (Menger.exists_disjointPaths K A B inferInstance q h)
  let _ : Fintype (Set V) := Fintype.ofFinite _
  let all := Finset.univ.filter fun Z : Set V => sep Z ∧ Z.ncard < q
  have hall : all.Nonempty := by
    obtain ⟨Z, hZ⟩ := hex
    exact ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ⟩⟩
  obtain ⟨Z, hZ, hmin⟩ := Finset.exists_min_image all (fun Z => Z.ncard) hall
  obtain ⟨hsep, hcard⟩ := (Finset.mem_filter.1 hZ).2
  refine ⟨Z, hcard, hsep, fun z hz => ?_⟩
  let R := Z \ {z}
  have hlt : R.ncard < Z.ncard := by
    have he := ncard_sdiff_singleton_add_one hz (Set.toFinite Z)
    exact Nat.lt_of_succ_le he.le
  have hn : ¬ sep R := fun hr =>
    hlt.not_ge (hmin R (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hlt.trans hcard⟩))
  change ¬ (∀ P : PathFromTo K A B, ∃ z ∈ P.walk.support, z ∈ R) at hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  exact ⟨P, Set.disjoint_left.2 hP⟩

/-- A protected region is large enough to rule out a separator of size less
than `q` when its strict interior keeps degree six, and the separator is
accessible from the outside of the annulus. -/
theorem disjoint_paths_of_protected_receiver_minimal {V : Type} [Finite V] {G K : SimpleGraph V}
    (ds : DS2003_disc) (hplan : IsPlanar G) (hle : K ≤ G) (A B : Set V) (s : V)
    (outer : ∀ v ∈ B, G.Adj v s) (q P : ℕ)
    (hlarge : (q - 1) ^ 2 + 6 * (q - 1) + 12 < 12 * P)
    (region : ∀ Z : Set V, Z.ncard < q →
      (∀ L : PathFromTo K A B, ∃ z ∈ L.walk.support, z ∈ Z) →
      (∀ z ∈ Z, ∃ L : PathFromTo K A B, Disjoint (walkVertices L.walk) (Z \ {z})) →
      ∃ hs : s ∉ Z, ∃ U : Set V,
        P ≤ U.ncard ∧ boundary G U ⊆ Z ∧
        Disjoint (componentVertices ((delete G Z).connectedComponentMk ⟨s, hs⟩)) U ∧
        ∀ v ∈ U, 6 ≤ degree G v) : HasDisjointPaths K A B q := by
  by_contra ht
  obtain ⟨Z, hsmall, hcuts, hminimal⟩ := exists_small_minimal_annular_cut K A B q ht
  obtain ⟨hs, U, hP, hbound, hdis, hdegree⟩ := region Z hsmall hcuts hminimal
  let W := componentVertices ((delete G Z).connectedComponentMk ⟨s, hs⟩)
  have hWZ : Disjoint W (boundary G U) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, _, rfl⟩ hv
    exact v.property (hbound hv)
  have h := receiver_protected_region_bound ds hplan U W
    (componentVertices_connected _) (hdis.union_right hWZ)
    (fun z hz => minimal_annular_cut_sees_exterior hle A B Z hs outer hcuts hminimal z (hbound hz)) hdegree
  have hcard : (boundary G U).ncard ≤ q - 1 := (ncard_le_ncard hbound).trans (by omega)
  have hPow := Nat.pow_le_pow_left hcard 2
  have hU := hP.trans (ncard_le_ncard (subset_union_left : U ⊆ U ∪ boundary G U))
  omega

/-- The protected-region bound also applies to a region provided for
every small cut, with no minimality needed for its construction. -/
theorem disjoint_paths_of_protected_receiver {V : Type} [Finite V] {G K : SimpleGraph V}
    (ds : DS2003_disc) (hplan : IsPlanar G) (hle : K ≤ G) (A B : Set V) (s : V)
    (outer : ∀ v ∈ B, G.Adj v s) (q P : ℕ)
    (hlarge : (q - 1) ^ 2 + 6 * (q - 1) + 12 < 12 * P)
    (region : ∀ Z : Set V, Z.ncard < q →
      (∀ L : PathFromTo K A B, ∃ z ∈ L.walk.support, z ∈ Z) →
      ∃ hs : s ∉ Z, ∃ U : Set V,
        P ≤ U.ncard ∧ boundary G U ⊆ Z ∧
        Disjoint (componentVertices ((delete G Z).connectedComponentMk ⟨s, hs⟩)) U ∧
        ∀ v ∈ U, 6 ≤ degree G v) : HasDisjointPaths K A B q :=
  disjoint_paths_of_protected_receiver_minimal ds hplan hle A B s outer q P hlarge
    fun Z hZ hcuts _ => region Z hZ hcuts

end Paper2.HighTangle
