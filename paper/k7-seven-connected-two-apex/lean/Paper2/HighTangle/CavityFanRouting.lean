module

public import Paper2.HighTangle.StarFanBypass
public import Paper2.HighTangle.FanRouting
public import Paper2.HighTangle.FanRimQuotient
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface OrdinaryPinwheel

variable {U V W : Type} {H : SimpleGraph U} {G : SimpleGraph V}

private theorem two_le_support_of_ne {a b : U} (P : H.Walk a b) (hne : a ≠ b) :
    2 ≤ P.support.length := by
  have hpos : 0 < P.length := by
    by_contra! hh
    have hz : P.length = 0 := by omega
    exact hne ((Walk.getVert_zero P).symm.trans (hz ▸ P.getVert_length))
  rw [Walk.length_support]
  omega

/-- The complementary arc of the working cycle supplies the exterior
return path. The middle arm cannot meet it because its only rim vertex is
the strictly intervening foot. -/
theorem Fan.bypass_on_ordered_rim [Finite U] {x u : U} (C : H.Walk u u) (hC : C.IsCycle)
    (F : Fan H x (walkVertices C) 3) (p : Fin 3 → ℕ) (hp : StrictMono p)
    (hpos : ∀ i, p i < C.length) (feet : ∀ i, F.last i = C.getVert (p i))
    (ofRim : x ∉ walkVertices C) (touch : ∀ i, walkVertices (F.walk i) ∩ walkVertices C = {F.last i})
    (d : PlaneEmbedding H univ) {L : List U} (hL : IsCycleList H L)
    (cavity : GraphMinor.Surface.inner (d.cycleImage L) ∈ (induced_plane_drawing d ({x}ᶜ : Set U)).faces)
    (hcentre : d.pt x ∈ GraphMinor.Surface.inner (d.cycleImage L))
    (starOff : Disjoint {a | a ∈ L} (walkVertices C)) :
    ∃ z : U, ∃ B : H.Walk (F.last 0) (F.last 2), ∃ P : H.Walk z (F.last 1),
      B.IsPath ∧ P.IsPath ∧ x ∈ walkInterior P ∧ walkVertices B ∩ walkVertices P = {z} ∧
      Disjoint (walkVertices B) (walkVertices (F.walk 1)) ∧
      walkVertices B ⊆ F.vertices ∪ {a | a ∈ L} ∧ walkVertices P ⊆ F.vertices := by
  have h02 : p 0 < p 2 := hp (by decide)
  have h01 : p 0 < p 1 := hp (by decide)
  have h12 : p 1 < p 2 := hp (by decide)
  obtain ⟨O, hO, hOV⟩ := (cycle_arcs C hC h02 (hpos 2)).2
  let Q := O.reverse.copy (feet 0).symm (feet 2).symm
  have hQ : Q.IsPath := (O.reverse.isPath_copy _ _).2 hO.reverse
  have hQV : walkVertices Q = cycleComplementArc C (p 0) (p 2) := by
    ext a
    change a ∈ Q.support ↔ _
    rw [show Q.support = O.reverse.support from Walk.support_copy .., Walk.support_reverse, List.mem_reverse]
    exact Set.ext_iff.1 hOV a
  have hQRim : walkVertices Q ⊆ walkVertices C := by
    rw [hQV]
    rintro _ ⟨k, _, rfl⟩
    exact C.getVert_mem_support k
  have hApart : Disjoint (walkVertices Q) (walkVertices (F.walk 1)) := by
    refine Set.disjoint_left.2 ?_
    intro a ha hM
    have he : a = F.last 1 := by
      have h : a ∈ walkVertices (F.walk 1) ∩ walkVertices C := ⟨hM, hQRim ha⟩
      rwa [touch 1] at h
    obtain ⟨k, hk, hka⟩ := hQV ▸ ha
    have hk' := cycle_vertex_inj hC hk.1 (hpos 1) (hka.trans (he.trans (feet 1)))
    exact hk.2.elim (fun h => h01.not_ge (hk' ▸ h)) (fun h => h12.not_ge (hk' ▸ h))
  have hQne : F.last 0 ≠ F.last 2 := by
    intro he
    rw [feet 0, feet 2] at he
    exact h02.ne (cycle_vertex_inj hC (hpos 0) (hpos 2) he)
  have hLen (i : Fin 3) : 2 ≤ (F.walk i).support.length := by
    apply two_le_support_of_ne
    intro he
    exact Set.disjoint_left.1 starOff (neighbor_on_star_cavity_rim d hL (F.edge i) cavity hcentre)
      (he.symm ▸ F.last_mem i)
  exact F.bypass_of_star_cavity d hL cavity hcentre (l := 0) (m := 1) (r := 2)
    (by decide) (by decide) (by decide) hLen Q hQ (two_le_support_of_ne Q hQne)
    (fun h => ofRim (hQRim h)) hApart

theorem walkVertices_map_eq_image (inc : H →g G) {a b : U} (P : H.Walk a b) :
    walkVertices (P.map inc) = inc '' walkVertices P := by
  ext a
  change a ∈ (P.map inc).support ↔ _
  rw [Walk.support_map]
  exact List.mem_map

theorem walkInterior_map_eq_image (inc : H →g G) (hinj : Function.Injective inc) {a b : U} (P : H.Walk a b) :
    walkInterior (P.map inc) = inc '' walkInterior P := by
  rw [walkInterior, walkInterior, walkVertices_map_eq_image, Set.image_sdiff hinj, image_pair]

private theorem project_labelled_path (inc : H →g G) (hinj : Function.Injective inc) (p : V → W)
    {a b : U} (P : H.Walk a b) (hP : P.IsPath) (hf : InjOn (p ∘ inc) (walkVertices P)) :
    ∃ Q : (quotientGraph G p).Walk (p (inc a)) (p (inc b)), Q.IsPath ∧
      walkVertices Q = (p ∘ inc) '' walkVertices P := by
  let K := P.map inc
  have hK : K.IsPath := hP.map hinj
  have hV : walkVertices K = inc '' walkVertices P := walkVertices_map_eq_image inc P
  have hInj : InjOn p (walkVertices K) := by
    rw [hV]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
    exact congrArg inc (hf hu hv he)
  obtain ⟨Q, hQ, _, hPath, _⟩ := project_quotient_walk p K
  have hSimple := hPath fun i j k hij hjk hk he => by
    have he' := hInj (K.getVert_mem_support i) (K.getVert_mem_support k) he
    have hik := hK.getVert_injOn (hij.trans (hjk.trans hk)) hk he'
    have h : i = j := by omega
    rw [h]
  exact ⟨Q, hSimple, hQ.trans (by
    change p '' walkVertices K = _
    rw [hV, image_image]
    rfl)⟩

private def reorder_fan {x : U} {Y : Set U} (F : Fan H x Y 3) (σ : Equiv.Perm (Fin 3)) : Fan H x Y 3 :=
  ⟨F.first ∘ σ, F.last ∘ σ, fun k => F.edge (σ k), fun k => F.walk (σ k),
    fun k => F.isPath (σ k), fun k => F.last_mem (σ k), fun k => F.center_avoided (σ k),
    fun _ _ h => F.disjoint (σ.injective.ne h)⟩

private theorem reorder_fan_vertices {x : U} {Y : Set U} (F : Fan H x Y 3) (σ : Equiv.Perm (Fin 3)) :
    (reorder_fan F σ).vertices = F.vertices := by
  ext a
  change a ∈ insert x (⋃ k, walkVertices (F.walk (σ k))) ↔ a ∈ F.vertices
  simp only [Fan.vertices, mem_insert_iff, mem_iUnion, walkVertices, mem_ofPred_eq]
  exact or_congr Iff.rfl ⟨fun ⟨k, hk⟩ => ⟨σ k, hk⟩,
    fun ⟨k, hk⟩ => ⟨σ.symm k, (σ.apply_symm_apply k).symm ▸ hk⟩⟩

/-- A union of complete quotient fibres retains its exact preimage. This
applies separately to both rims since every contraction lies on one rim. -/
theorem quotient_preimage_of_whole_contact_blocks {ι : Type} (f : V → W) (B : ι → Set V)
    (label : ι → W) (blocks : ∀ i, f ⁻¹' {label i} = B i)
    (fixed : ∀ a, (∀ i, a ∉ B i) → f ⁻¹' {f a} = {a}) {A : Set V}
    (whole : ∀ i, B i ⊆ A ∨ Disjoint (B i) A) : f ⁻¹' (f '' A) = A := by
  classical
  refine Subset.antisymm ?_ (fun a ha => ⟨a, ha, rfl⟩)
  rintro a ⟨b, hb, he⟩
  by_cases h : ∃ i, b ∈ B i
  · obtain ⟨i, hi⟩ := h
    rcases whole i with hs | hd
    · apply hs
      rw [← blocks i] at hi ⊢
      exact he.symm.trans (show f b = label i from hi)
    · exact (Set.disjoint_left.1 hd hi hb).elim
  · have h' : a ∈ f ⁻¹' {f b} := he.symm
    rw [fixed b (fun i hi => h ⟨i, hi⟩)] at h'
    exact (show a = b from h').symm ▸ hb

/-- Outside its feet, the carrier of a fan and its cavity stays off both
rims. Singleton off-rim fibres and distinct feet therefore preserve it. -/
theorem Fan.cavity_carrier_injOn {x : U} {A B S : Set U} {k : ℕ} (F : Fan H x A k)
    (f : U → W) (centreOff : x ∉ A) (fanOff : Disjoint F.vertices B)
    (touch : ∀ i, walkVertices (F.walk i) ∩ A = {F.last i})
    (starOff : Disjoint S (A ∪ B)) (feet : Function.Injective (f ∘ F.last))
    (fixed : ∀ a ∉ A ∪ B, f ⁻¹' {f a} = {a}) : InjOn f (F.vertices ∪ S) := by
  classical
  have onRim {a : U} (ha : a ∈ F.vertices ∪ S) (hr : a ∈ A ∪ B) : ∃ k, a = F.last k := by
    rcases ha with ha | ha
    · rcases hr with hr | hr
      · rcases ha with rfl | ha
        · exact (centreOff hr).elim
        · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
          have hh : a ∈ walkVertices (F.walk i) ∩ A := ⟨hi, hr⟩
          rw [touch i] at hh
          exact ⟨i, hh⟩
      · exact (Set.disjoint_left.1 fanOff ha hr).elim
    · exact (Set.disjoint_left.1 starOff ha hr).elim
  intro a ha b hb he
  by_cases hA : a ∈ A ∪ B
  · by_cases hB : b ∈ A ∪ B
    · obtain ⟨i, rfl⟩ := onRim ha hA
      obtain ⟨j, rfl⟩ := onRim hb hB
      exact congrArg F.last (feet he)
    · have hh : a ∈ f ⁻¹' {f b} := he
      rwa [fixed b hB] at hh
  · have hh : b ∈ f ⁻¹' {f a} := he.symm
    rw [fixed a hA] at hh
    exact (show b = a from hh).symm

set_option maxHeartbeats 600000 in
/-- Sort the first rim contacts, construct the bypass on the original
cavity, and carry both routings through the contact quotient without losing
any branch vertex. The quotient's injectivity is confined to this fan and
its cavity. Other fans may use the same cavity vertices before thinning. -/
theorem fan_ladder_routing_of_cavity [Finite U] (inc : H →g G) (hinj : Function.Injective inc)
    (f : V → W) {x u v : U} {u' v' : W} (C₀ : H.Walk u u) (D₀ : H.Walk v v) (hC₀ : C₀.IsCycle)
    (C : (quotientGraph G f).Walk u' u') (D : (quotientGraph G f).Walk v' v')
    (F : Fan H x (walkVertices C₀) 3) (positions left right : Fin 3 → ℕ)
    (hp₀ : ∀ i, positions i < C₀.length) (hp : ∀ i, left i < C.length) (hq : ∀ i, right i < D.length)
    (horder : ∀ i j, positions i < positions j → left i < left j)
    (feet₀ : ∀ i, F.last i = C₀.getVert (positions i)) (feet : ∀ i, f (inc (F.last i)) = C.getVert (left i))
    (centreOff : x ∉ walkVertices C₀) (fanOff : Disjoint F.vertices (walkVertices D₀))
    (touch : ∀ i, walkVertices (F.walk i) ∩ walkVertices C₀ = {F.last i})
    (preC : ∀ a, f (inc a) ∈ walkVertices C → a ∈ walkVertices C₀)
    (preD : ∀ a, f (inc a) ∈ walkVertices D → a ∈ walkVertices D₀)
    (d : PlaneEmbedding H univ) {L : List U} (hL : IsCycleList H L)
    (cavity : GraphMinor.Surface.inner (d.cycleImage L) ∈ (induced_plane_drawing d ({x}ᶜ : Set U)).faces)
    (hcentre : d.pt x ∈ GraphMinor.Surface.inner (d.cycleImage L))
    (starOff : Disjoint {a | a ∈ L} (walkVertices C₀ ∪ walkVertices D₀))
    (hInj : InjOn (f ∘ inc) (F.vertices ∪ {a | a ∈ L}))
    (rail : ∀ i, (quotientGraph G f).Walk (f (inc (F.last i))) (D.getVert (right i)))
    (railPath : ∀ i, (rail i).IsPath)
    (railApart : Pairwise fun i j => Disjoint (walkVertices (rail i)) (walkVertices (rail j)))
    (railRims : ∀ i, Disjoint (walkInterior (rail i)) (walkVertices C ∪ walkVertices D))
    (railFan : ∀ i, walkVertices (rail i) ∩ ((f ∘ inc) '' F.vertices) = {f (inc (F.last i))})
    (starRail : ∀ i, Disjoint ((f ∘ inc) '' {a | a ∈ L}) (walkVertices (rail i))) :
    ∃ R : FanLadderRouting C D,
      R.left = left (Tuple.sort positions 0) ∧ R.right = left (Tuple.sort positions 2) ∧
      R.middle = right (Tuple.sort positions 1) ∧ R.other 0 = right (Tuple.sort positions 0) ∧
      R.other 1 = right (Tuple.sort positions 2) ∧ R.centre = f (inc x) ∧
      R.vertices ⊆ ((f ∘ inc) '' F.vertices ∪ ⋃ i, walkVertices (rail i)) ∪
        ((f ∘ inc) '' {a | a ∈ L}) := by
  classical
  let π := f ∘ inc
  let S : Set U := {a | a ∈ L}
  let σ := Tuple.sort positions
  let A := reorder_fan F σ
  have hAV : A.vertices = F.vertices := reorder_fan_vertices F σ
  have hposInj : Function.Injective positions := by
    intro i j he
    by_contra hne
    have hh : F.last i = F.last j := (feet₀ i).trans ((congrArg C₀.getVert he).trans (feet₀ j).symm)
    exact Set.disjoint_left.1 (F.disjoint hne) (F.walk i).end_mem_support (hh.symm ▸ (F.walk j).end_mem_support)
  have hpos : StrictMono (positions ∘ σ) :=
    (Tuple.monotone_sort positions).strictMono_of_injective (hposInj.comp σ.injective)
  have hleft : StrictMono (left ∘ σ) := fun i j h => horder _ _ (hpos h)
  have hxA : x ∈ A.vertices := mem_insert _ _
  have tailA (i : Fin 3) : walkVertices (A.walk i) ⊆ A.vertices :=
    fun _ h => Or.inr (mem_iUnion.2 ⟨i, h⟩)
  have hInj' : InjOn π (A.vertices ∪ S) := by rwa [hAV]
  obtain ⟨z, B, P, hB, hP, hxP, hBP, hBM, hBsub, hPsub⟩ :=
    A.bypass_on_ordered_rim C₀ hC₀ (positions ∘ σ) hpos (fun i => hp₀ (σ i)) (fun i => feet₀ (σ i))
      centreOff (fun i => touch (σ i)) d hL cavity hcentre (starOff.mono_right subset_union_left)
  obtain ⟨B', hB', hB'V⟩ := project_labelled_path inc hinj f B hB (hInj'.mono hBsub)
  obtain ⟨P', hP', hP'V⟩ := project_labelled_path inc hinj f P hP
    (hInj'.mono (hPsub.trans subset_union_left))
  choose T hT hTV using fun i : Fin 3 => project_labelled_path inc hinj f (A.walk i) (A.isPath i)
    (hInj'.mono ((tailA i).trans subset_union_left))
  have hProjFoot (i : Fin 3) : π (A.last i) = C.getVert (left (σ i)) := feet (σ i)
  let F' : Fan (quotientGraph G f) (π x) (walkVertices C) 3 := {
    first := π ∘ A.first
    last := π ∘ A.last
    edge i := ⟨fun he => (A.edge i).ne (hInj' (Or.inl hxA)
      (Or.inl (tailA i (A.walk i).start_mem_support)) he), inc x, inc (A.first i), rfl, rfl,
      inc.map_adj (A.edge i)⟩
    walk := T
    isPath := hT
    last_mem i := by
      change π (A.last i) ∈ walkVertices C
      rw [hProjFoot]
      exact C.getVert_mem_support _
    center_avoided i := by
      intro h
      have h' : π x ∈ π '' walkVertices (A.walk i) := hTV i ▸ h
      obtain ⟨a, ha, he⟩ := h'
      exact A.center_avoided i ((hInj' (Or.inl (tailA i ha)) (Or.inl hxA) he) ▸ ha)
    disjoint i j h := by
      change Disjoint (walkVertices (T i)) (walkVertices (T j))
      have hh : Disjoint (walkVertices (A.walk i)) (walkVertices (A.walk j)) := A.disjoint h
      rw [hTV, hTV, Set.disjoint_iff_inter_eq_empty,
        ← hInj'.image_inter ((tailA i).trans subset_union_left) ((tailA j).trans subset_union_left),
        Set.disjoint_iff_inter_eq_empty.1 hh, image_empty] }
  have hF'V : F'.vertices = π '' F.vertices := by
    rw [← hAV]
    ext a
    change (a ∈ insert (π x) (⋃ i, walkVertices (T i))) ↔ a ∈ π '' insert x (⋃ i, walkVertices (A.walk i))
    rw [image_insert_eq, image_iUnion]
    simp only [hTV, π]
  have hCentre' : π x ∉ walkVertices C ∪ walkVertices D := by
    rintro (hc | hd)
    · exact centreOff (preC x hc)
    · exact Set.disjoint_left.1 fanOff (hAV ▸ hxA) (preD x hd)
  have touch' (i : Fin 3) : walkVertices (F'.walk i) ∩ walkVertices C = {F'.last i} := by
    change walkVertices (T i) ∩ walkVertices C = {π (A.last i)}
    rw [hTV]
    ext b
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc⟩
      have hh : a ∈ walkVertices (F.walk (σ i)) ∩ walkVertices C₀ := ⟨ha, preC a hc⟩
      rw [touch (σ i)] at hh
      exact congrArg π (show a = A.last i from hh)
    · rintro rfl
      exact ⟨mem_image_of_mem π (A.walk i).end_mem_support, F'.last_mem i⟩
  have far' (i : Fin 3) : Disjoint (walkVertices (F'.walk i)) (walkVertices D) := by
    change Disjoint (walkVertices (T i)) (walkVertices D)
    rw [hTV]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ hd
    exact Set.disjoint_left.1 fanOff (hAV ▸ tailA i ha) (preD a hd)
  have starOff' : Disjoint (π '' S) (walkVertices C ∪ walkVertices D) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ (hc | hd)
    · exact Set.disjoint_left.1 starOff ha (Or.inl (preC a hc))
    · exact Set.disjoint_left.1 starOff ha (Or.inr (preD a hd))
  have hxP' : π x ∈ walkInterior P' := by
    refine ⟨hP'V.symm ▸ mem_image_of_mem π hxP.1, ?_⟩
    rintro (he | he)
    · exact hxP.2 (Or.inl (hInj' (Or.inl hxA) (Or.inl (hPsub P.start_mem_support)) he))
    · exact hxP.2 (Or.inr (hInj' (Or.inl hxA) (Or.inl (hPsub P.end_mem_support)) he))
  have hBP' : walkVertices B' ∩ walkVertices P' = {π z} := by
    rw [hB'V, hP'V, ← hInj'.image_inter hBsub (hPsub.trans subset_union_left), hBP, image_singleton]
  have hBM' : Disjoint (walkVertices B') (walkVertices (F'.walk 1)) := by
    change Disjoint (walkVertices B') (walkVertices (T 1))
    rw [hB'V, hTV, Set.disjoint_iff_inter_eq_empty,
      ← hInj'.image_inter hBsub ((tailA 1).trans subset_union_left), Set.disjoint_iff_inter_eq_empty.1 hBM,
      image_empty]
  have hB'S : walkVertices B' ⊆ F'.vertices ∪ π '' S := by
    rw [hB'V, hF'V, ← hAV, ← image_union]
    exact image_mono hBsub
  have hP'S : walkVertices P' ⊆ F'.vertices := by
    rw [hP'V, hF'V, ← hAV]
    exact image_mono hPsub
  obtain ⟨R, hLr, hRr, hM, hO₀, hO₂, hX, hRsub⟩ :=
    fan_ladder_routing_of_arms C D F' (left ∘ σ) (right ∘ σ) hleft (fun i => hp (σ i)) (fun i => hq (σ i))
      hProjFoot hCentre' touch' far' (fun i => rail (σ i)) (fun i => railPath (σ i))
      (fun _ _ h => railApart (σ.injective.ne h)) (fun i => railRims (σ i))
      (fun i => hF'V.symm ▸ railFan (σ i)) starOff' (fun i => starRail (σ i))
      B' P' hP' hxP' hBP' hBM' hB'S hP'S
  refine ⟨R, hLr, hRr, hM, hO₀, hO₂, hX, ?_⟩
  rw [hF'V] at hRsub
  exact hRsub.trans (union_subset_union
    (union_subset_union Subset.rfl (iUnion_subset fun i => subset_iUnion (fun k => walkVertices (rail k)) (σ i)))
    Subset.rfl)

/-- The component contact quotient extends to the original host by keeping
every outside vertex in a singleton fibre. The embedded component routes
retain their labels and stay disjoint from all outside vertices. -/
theorem extend_induced_contact_quotient (A : Set V) (q : A → W)
    (hconn : ∀ w, ((G.induce A).induce (q ⁻¹' {w})).Connected) :
    ∃ (f : V → W ⊕ ↥Aᶜ) (I : quotientGraph (G.induce A) q →g quotientGraph G f),
      (∀ a : A, f a.val = I (q a)) ∧ Function.Injective I ∧
      (∀ w, (G.induce (f ⁻¹' {w})).Connected) ∧
      (∀ a : A, q ⁻¹' {q a} = {a} → f ⁻¹' {f a.val} = {a.val}) ∧
      Disjoint (f '' Aᶜ) (range I) := by
  classical
  let f (a : V) : W ⊕ ↥Aᶜ := if h : a ∈ A then .inl (q ⟨a, h⟩) else .inr ⟨a, h⟩
  have f_in (a : A) : f a.val = Sum.inl (q a) := dite_eq_left a.2
  have f_out (a : ↥Aᶜ) : f a.val = Sum.inr a := dite_eq_right a.2
  let I : quotientGraph (G.induce A) q →g quotientGraph G f := ⟨Sum.inl, by
    intro a b e
    obtain ⟨hne, u, v, hu, hv, he⟩ := e
    exact ⟨Sum.inl_injective.ne hne, u.val, v.val, (f_in u).trans (congrArg Sum.inl hu),
      (f_in v).trans (congrArg Sum.inl hv), he⟩⟩
  have fibre_in (w : W) : f ⁻¹' {Sum.inl w} = Subtype.val '' (q ⁻¹' {w}) := by
    ext a
    by_cases h : a ∈ A
    · let b : A := ⟨a, h⟩
      refine ⟨fun ha => ⟨b, ?_, rfl⟩, ?_⟩
      · change q b = w
        exact Sum.inl.inj ((f_in b).symm.trans ha)
      · rintro ⟨u, hu, he⟩
        have he' : u = b := Subtype.ext he
        change f b.val = Sum.inl w
        rw [f_in, ← he']
        exact congrArg Sum.inl (show q u = w from hu)
    · refine ⟨fun ha => ?_, ?_⟩
      · have ha' : f (⟨a, h⟩ : ↥Aᶜ).val = Sum.inl w := ha
        rw [f_out] at ha'
        contradiction
      · rintro ⟨u, _, rfl⟩
        exact (h u.2).elim
  have fibre_out (b : ↥Aᶜ) : f ⁻¹' {Sum.inr b} = {b.val} := by
    ext a
    constructor
    · intro ha
      by_cases h : a ∈ A
      · have ha' : f (⟨a, h⟩ : A).val = Sum.inr b := ha
        rw [f_in] at ha'
        contradiction
      · have ha' : f (⟨a, h⟩ : ↥Aᶜ).val = Sum.inr b := ha
        rw [f_out] at ha'
        exact congrArg Subtype.val (Sum.inr.inj ha')
    · rintro rfl
      exact f_out b
  refine ⟨f, I, f_in, Sum.inl_injective, ?_, ?_, ?_⟩
  · intro w
    cases w with
    | inl w =>
      rw [fibre_in]
      let X : Set A := q ⁻¹' {w}
      let lift : (G.induce A).induce X →g G.induce (Subtype.val '' X) :=
        ⟨fun a => ⟨a.val.val, ⟨a.val, a.2, rfl⟩⟩, fun h => h⟩
      apply (hconn w).map lift
      rintro ⟨a, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    | inr w =>
      rw [fibre_out, connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨w.val, rfl⟩⟩⟩
  · intro a ha
    rw [f_in, fibre_in, ha, image_singleton]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨w, hw⟩
    have ha' : f a = Sum.inr (⟨a, ha⟩ : ↥Aᶜ) := f_out ⟨a, ha⟩
    change Sum.inl w = f a at hw
    have he := hw.trans ha'
    cases he

/-- Select the cavity routings simultaneously and apply the ladder theorem
with the prescribed orders and original centres. The avoidance condition
uses the registered fan and star carriers before any conflicts are thinned. -/
theorem planar_of_registered_cavity_routings [Finite V] [Finite W] {ι : Type} [Fintype ι]
    (nt : NT2016_10_2) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (f : V → W) (fibres : ∀ w, (G.induce (f ⁻¹' {w})).Connected)
    {u v : W} (C : (quotientGraph G f).Walk u u) (D : (quotientGraph G f).Walk v v)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (lo hi mid : ι → ℕ) (outer : ι → Fin 2 → ℕ) (stars fans : ι → Set W) (centre : ι → V)
    (routes : ∀ i, ∃ R : FanLadderRouting C D, R.left = lo i ∧ R.right = hi i ∧
      R.middle = mid i ∧ R.other = outer i ∧ R.centre = f (centre i) ∧ R.vertices ⊆ stars i ∪ fans i)
    (hstars : ∀ i, (stars i).ncard ≤ 16)
    (apartStars : Pairwise fun i j => Disjoint (stars i) (stars j))
    (apartFans : Pairwise fun i j => Disjoint (fans i) (fans j))
    (many : 33 * ((104 - 1) ^ 2 + 1) ≤ Fintype.card ι)
    (foot_inj : Function.Injective fun a : Fin 2 × ι => if a.1 = 0 then lo a.2 else hi a.2)
    (registered : ∀ a b : Fin 2 × ι,
      (if a.1 = 0 then lo a.2 else hi a.2) < (if b.1 = 0 then lo b.2 else hi b.2) →
      outer a.2 a.1 < outer b.2 b.1)
    (nonalt : ∀ i j, ¬ (lo i < lo j ∧ lo j < hi i ∧ hi i < hi j))
    (mid_registered : ∀ i j, hi i < lo j → mid i < mid j)
    (hubs : Fin 2 ↪ V) (fixed : ∀ i, f ⁻¹' {f (centre i)} = {centre i})
    (sees : ∀ i j, G.Adj (hubs j) (centre i))
    (outside : Disjoint (f '' range hubs) ((walkVertices C ∪ walkVertices D) ∪ ⋃ i, stars i ∪ fans i)) :
    IsPlanar (delete G (range hubs)) := by
  classical
  choose R hLo hHi hMid hOuter hCentre hRoute using routes
  exact planar_of_fan_routings_in_quotient nt hconn hfree f fibres C D hc hd hCD R stars fans
    hstars apartStars apartFans hRoute many (by simpa only [hLo, hHi] using foot_inj)
    (by simpa only [hLo, hHi, hOuter] using registered) (by simpa only [hLo, hHi] using nonalt)
    (by simpa only [hLo, hHi, hMid] using mid_registered) hubs centre hCentre fixed sees
    (outside.mono_right (union_subset_union Subset.rfl (iUnion_mono hRoute)))

end Paper2.HighTangle
