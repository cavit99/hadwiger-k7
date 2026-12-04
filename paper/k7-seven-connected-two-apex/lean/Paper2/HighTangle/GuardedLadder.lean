module

public import Paper2.HighTangle.GuardedFanRerouting
public import Paper2.HighTangle.PackedContactQuotient
public import Paper2.HighTangle.FanRoutingMap
public import Paper2.HighTangle.FanPrefixTrace

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface OrdinaryPinwheel Topology

variable {V : Type} {G : SimpleGraph V}

/-- With the geometric confinement and contact ownership of the rerouted
prefixes established, construct and lift the marked circular ladder in the
full host. -/
theorem planar_of_guarded_prefix_fans [Finite V] (nt : NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G) {X : Set V}
    (d : PlaneEmbedding (G.induce X) univ) {u : ℕ} (many : 33 * ((104 - 1) ^ 2 + 1) ≤ u)
    (hub : Fin 2 ↪ V) (hHub : range hub ⊆ Xᶜ) (centre : Fin u → X)
    (seen : ∀ i j, G.Adj (hub j) (centre i).val)
    (star : ∀ i, ShortClosedStar d (centre i))
    (hstar : Pairwise fun i j => Disjoint (star i).vertices (star j).vertices)
    (cavity : ∀ i, inner (d.cycleImage (star i).rim) ∈ (induced_plane_drawing d ({centre i}ᶜ : Set X)).faces ∧
      d.pt (centre i) ∈ inner (d.cycleImage (star i).rim))
    {x y : X} (C : (G.induce X).Walk x x) (D : (G.induce X).Walk y y)
    (hC : C.IsCycle) (hD : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (F : ∀ i, Fan (G.induce X) (centre i) (walkVertices C) 3)
    (hF : Pairwise fun i j => Disjoint (F i).vertices (F j).vertices)
    (touch : ∀ i j, walkVertices ((F i).walk j) ∩ walkVertices C = {(F i).last j})
    (exterior : ∀ i j, d.pathImage (((F i).walk j).cons ((F i).edge j)).support ⊆
      (inner (d.cycleImage C.support.dropLast))ᶜ)
    {a b : Fin (u * 3) → X} (P : ∀ j, (G.induce X).Walk (a j) (b j))
    (A : ∀ j, AnnularArm (P j) C D)
    (e : Fin u × Fin 3 ≃ Fin (u * 3))
    (apart : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (centreAvoid : ∀ i j, centre i ∉ walkVertices (P j))
    (hPrefix : ∀ i j, walkVertices ((F i).walk j) ⊆ walkVertices (P (e (i, j))))
    (hFoot : ∀ i j, (F i).last j ∈ walkVertices ((A (e (i, j))).contact false))
    (apartBlocks : Pairwise fun k l : Fin (u * 3) × Bool =>
      Disjoint (walkVertices ((A k.1).contact k.2)) (walkVertices ((A l.1).contact l.2)))
    (reg : ∀ i k j l,
      PairsCrossOn (d.cycleImage C.support.dropLast) (d.pt (A i).left) (d.pt (A k).left)
        (d.pt (A j).left) (d.pt (A l).left) →
      PairsCrossOn (d.cycleImage D.support.dropLast) (d.pt (A i).right) (d.pt (A k).right)
        (d.pt (A j).right) (d.pt (A l).right))
    (starOff : ∀ i, Disjoint (star i).vertices (walkVertices C ∪ walkVertices D))
    (fanOff : ∀ i, Disjoint (F i).vertices (walkVertices D))
    (railInteriorOff : ∀ k i, Disjoint (walkInterior (A k).rail) ((star i).vertices ∪ (F i).vertices)) :
    IsPlanar (delete G (range hub)) := by
  classical
  have enough : 3 ≤ Fintype.card (Fin (u * 3)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨W, f, block, x', y', C₀, C', D', r, p, q, rail, hW, hConn, hfibre, hFixed, hC₀, hC₀V,
    hC₀U, hc', hd', hC'V, hD'V, hCD', _, hp, hq, _, hreg, hAll, hRail⟩ :=
    quotient_of_registered_annular_arms enough d P C D hC hD hCD A apartBlocks reg
  let _ : Finite W := hW
  let B (k : Fin (u * 3) × Bool) := walkVertices ((A k.1).contact k.2)
  have hB (k : Fin (u * 3) × Bool) : B k ⊆ (if k.2 then walkVertices D else walkVertices C) := by
    rw [show B k = _ from (A k.1).contact_vertices k.2]
    exact inter_subset_right
  have hBL (k) : B (k, false) ⊆ walkVertices C := hB (k, false)
  have hBR (k) : B (k, true) ⊆ walkVertices D := hB (k, true)
  have fixed (v : X) (hv : v ∉ walkVertices C ∪ walkVertices D) : f ⁻¹' {f v} = {v} := by
    apply hFixed v
    rintro ⟨k, s⟩ hk
    cases s
    · exact hv (Or.inl (hBL k hk))
    · exact hv (Or.inr (hBR k hk))
  have preC (v : X) (hv : f v ∈ walkVertices C') : v ∈ walkVertices C₀ := by
    rw [hC₀V]
    have h : f ⁻¹' (f '' walkVertices C) = walkVertices C :=
      quotient_preimage_of_whole_contact_blocks f B block hfibre hFixed fun ⟨k,s⟩ => by
        cases s
        · exact Or.inl (hBL k)
        · exact Or.inr (hCD.symm.mono_left (hBR k))
    exact h ▸ (show v ∈ f ⁻¹' (f '' walkVertices C) from hC'V ▸ hv)
  have preD (v : X) (hv : f v ∈ walkVertices D') : v ∈ walkVertices D := by
    have h : f ⁻¹' (f '' walkVertices D) = walkVertices D :=
      quotient_preimage_of_whole_contact_blocks f B block hfibre hFixed fun ⟨k,s⟩ => by
        cases s
        · exact Or.inr (hCD.mono_left (hBL k))
        · exact Or.inl (hBR k)
    exact h ▸ (show v ∈ f ⁻¹' (f '' walkVertices D) from hD'V ▸ hv)
  have hLeft (k) : (A k).left ∈ walkVertices (A k).rail ∩ walkVertices C :=
    (A k).left_contact.symm ▸ mem_singleton _
  have hRight (k) : (A k).right ∈ walkVertices (A k).rail ∩ walkVertices D :=
    (A k).right_contact.symm ▸ mem_singleton _
  have hEquals (i j) : f ((F i).last j) = f (A (e (i, j))).left := by
    let k : Fin (u * 3) × Bool := (e (i, j), false)
    have h1 : (F i).last j ∈ f ⁻¹' {block k} := (hfibre k).symm ▸ hFoot i j
    have h2 : (A (e (i, j))).left ∈ f ⁻¹' {block k} := (hfibre k).symm ▸ (by
      rw [(A (e (i, j))).contact_vertices false]
      exact ⟨(A _).rail_subset (hLeft _).1, (hLeft _).2⟩)
    exact (show f ((F i).last j) = block k from h1).trans (show f (A (e (i, j))).left = block k from h2).symm
  let F₀ (i) : Fan (G.induce X) (centre i) (walkVertices C₀) 3 :=
    { first := (F i).first, last := (F i).last, edge := (F i).edge, walk := (F i).walk
      isPath := (F i).isPath, last_mem := fun j => hC₀V.symm ▸ (F i).last_mem j
      center_avoided := (F i).center_avoided, disjoint := (F i).disjoint }
  let left (i : Fin u) (j : Fin 3) := p (e (i, j))
  let right (i : Fin u) (j : Fin 3) := q (e (i, j))
  have hPinj : Function.Injective p := by
    intro i j eq
    have hi : (A i).left ∈ B (i, false) := by
      rw [show B (i, false) = _ from (A i).contact_vertices false]
      exact ⟨(A i).rail_subset (hLeft i).1, (hLeft i).2⟩
    have hj : (A j).left ∈ B (j, false) := by
      rw [show B (j, false) = _ from (A j).contact_vertices false]
      exact ⟨(A j).rail_subset (hLeft j).1, (hLeft j).2⟩
    have hi' : (A i).left ∈ f ⁻¹' {block (i, false)} := (hfibre (i, false)).symm ▸ hi
    have hj' : (A j).left ∈ f ⁻¹' {block (j, false)} := (hfibre (j, false)).symm ▸ hj
    exact congrArg Prod.fst (block.injective ((show f (A i).left = block (i, false) from hi').symm.trans
      (((hp i).2.symm.trans ((congrArg C'.getVert eq).trans (hp j).2)).trans
        (show f (A j).left = block (j, false) from hj'))))
  let tgt (k : Fin u × Fin 3) := (F₀ k.1).last k.2
  have tgtEq (k : Fin u × Fin 3) : C'.getVert (p (e k)) = f (tgt k) :=
    (hp (e k)).2.trans (hEquals k.1 k.2).symm
  have htInj : Function.Injective (f ∘ tgt) := by
    intro i j h
    apply e.injective
    apply hPinj
    exact cycle_vertex_inj hc' (hp (e i)).1 (hp (e j)).1 ((tgtEq i).trans (h.trans (tgtEq j).symm))
  obtain ⟨p₀, hp₀, ord⟩ := replace_registered_feet_by_representatives f C₀ hC₀ tgt
    (fun i => (F₀ i.1).last_mem i.2) C' hc' (p ∘ e) (fun k => ⟨(hp (e k)).1, tgtEq k⟩) htInj hAll
  have cOff (i) : centre i ∉ walkVertices C₀ := fun h =>
    Set.disjoint_left.1 (starOff i) (mem_insert (centre i) _) (Or.inl (hC₀V ▸ h))
  have cFixed (i) : f ⁻¹' {f (centre i)} = {centre i} :=
    fixed _ (fun h => Set.disjoint_left.1 (starOff i) (mem_insert (centre i) _) h)
  have hStarOff (i) : Disjoint {v | v ∈ (star i).rim} (walkVertices C₀ ∪ walkVertices D) := by
    rw [hC₀V]
    exact (starOff i).mono_left (star i).rim_subset_vertices
  have touch₀ (i j) : walkVertices ((F₀ i).walk j) ∩ walkVertices C₀ = {(F₀ i).last j} := by
    change walkVertices ((F i).walk j) ∩ walkVertices C₀ = {(F i).last j}
    rw [hC₀V]
    exact touch i j
  let rail₀ (i : Fin u) (j : Fin 3) :=
    (rail (e (i, j))).copy (hEquals i j).symm (hq (e (i, j))).2.symm
  have hRailV (i j) : walkVertices (rail₀ i j) = f '' walkVertices (A (e (i, j))).rail := by
    simpa only [rail₀, walkVertices, Walk.support_copy] using (hRail (e (i, j))).2.1
  have hRailPath (i j) : (rail₀ i j).IsPath := ((rail (e (i,j))).isPath_copy _ _).2 (hRail _).1
  have hRailRims (i j) : Disjoint (walkInterior (rail₀ i j)) (walkVertices C' ∪ walkVertices D') := by
    simpa only [rail₀, walkInterior, walkVertices, Walk.support_copy, hEquals, (hq (e (i, j))).2] using (hRail _).2.2
  have same_arm_of_equal_fibre {v z : X} {i j : Fin (u * 3)}
      (hv : v ∈ walkVertices (P i)) (hz : z ∈ walkVertices (P j)) (eq : f v = f z) : i = j := by
    by_cases hb : ∃ k, v ∈ B k
    · obtain ⟨k, hk⟩ := hb
      have hv' : v ∈ f ⁻¹' {block k} := (hfibre k).symm ▸ hk
      have hz' : z ∈ f ⁻¹' {block k} := eq.symm.trans hv'
      have hk' : z ∈ B k := by rwa [show B k = _ from (hfibre k).symm]
      have hm : B k ⊆ walkVertices (P k.1) := by
        rw [show B k = _ from (A k.1).contact_vertices k.2]
        exact inter_subset_left
      have hi : i = k.1 := by
        by_contra h
        exact Set.disjoint_left.1 (apart h) hv (hm hk)
      have hj : j = k.1 := by
        by_contra h
        exact Set.disjoint_left.1 (apart h) hz (hm hk')
      exact hi.trans hj.symm
    · have hh : z ∈ f ⁻¹' {f v} := eq.symm
      rw [hFixed v (fun k h => hb ⟨k, h⟩)] at hh
      by_contra hi
      exact Set.disjoint_left.1 (apart hi) ((mem_singleton_iff.1 hh).symm ▸ hv) hz
  have railDis (i : Fin u) : Pairwise fun j k => Disjoint (walkVertices (rail₀ i j)) (walkVertices (rail₀ i k)) := by
    intro j k h
    rw [hRailV, hRailV]
    refine Set.disjoint_left.2 ?_
    rintro z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩
    have he := same_arm_of_equal_fibre ((A _).rail_subset ha) ((A _).rail_subset hb) (hza.trans hzb.symm)
    exact h (congrArg Prod.snd (e.injective he))
  have railMeetsFan (i j) : walkVertices (rail₀ i j) ∩ (f '' (F₀ i).vertices) = {f ((F₀ i).last j)} := by
    have hl : f ((F₀ i).last j) ∈ walkVertices (rail₀ i j) ∩ (f '' (F₀ i).vertices) :=
      ⟨(rail₀ i j).start_mem_support, mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨j, ((F₀ i).walk j).end_mem_support⟩))⟩
    apply subset_antisymm _ (singleton_subset_iff.2 hl)
    rw [hRailV]
    rintro z ⟨⟨v, hvr, hvz⟩, w, hw, hwz⟩
    have eq : f v = f w := hvz.trans hwz.symm
    by_cases hl : v = (A (e (i, j))).left
    · exact hvz.symm.trans ((congrArg f hl).trans (hEquals i j).symm)
    by_cases hr : v = (A (e (i, j))).right
    · have hwD := preD w (by rw [hD'V, ← eq, hr]; exact mem_image_of_mem _ (hRight _).2)
      exact (Set.disjoint_left.1 (fanOff i) hw hwD).elim
    have hin : v ∈ walkInterior (A (e (i, j))).rail := ⟨hvr, fun h => h.elim hl hr⟩
    have hvOff : v ∉ walkVertices C ∪ walkVertices D := by
      rintro (hc | hd)
      · have hh : v ∈ walkVertices (A (e (i, j))).rail ∩ walkVertices C := ⟨hvr, hc⟩
        rw [(A (e (i, j))).left_contact] at hh
        exact hl hh
      · have hh : v ∈ walkVertices (A (e (i, j))).rail ∩ walkVertices D := ⟨hvr, hd⟩
        rw [(A (e (i, j))).right_contact] at hh
        exact hr hh
    have hw' : w ∈ f ⁻¹' {f v} := eq.symm
    rw [fixed v hvOff] at hw'
    exact (Set.disjoint_left.1 (railInteriorOff _ i) hin (Or.inr ((mem_singleton_iff.1 hw') ▸ hw))).elim
  have railOffStar (i j) : Disjoint (f '' {v | v ∈ (star i).rim}) (walkVertices (rail₀ i j)) := by
    rw [hRailV]
    refine Set.disjoint_left.2 ?_
    rintro z ⟨v, hv, hvz⟩ ⟨w, hw, hwz⟩
    have hs := (star i).rim_subset_vertices hv
    have hvOff : v ∉ walkVertices C ∪ walkVertices D := fun h => Set.disjoint_left.1 (starOff i) hs h
    have he : w ∈ f ⁻¹' {f v} := hwz.trans hvz.symm
    rw [fixed v hvOff] at he
    have hw' : v ∈ walkVertices (A (e (i, j))).rail := (mem_singleton_iff.1 he) ▸ hw
    have hin : v ∈ walkInterior (A (e (i, j))).rail := ⟨hw', fun h => h.elim
      (fun h => hvOff (Or.inl (h.symm ▸ (hLeft _).2)))
      (fun h => hvOff (Or.inr (h.symm ▸ (hRight _).2)))⟩
    exact Set.disjoint_left.1 (railInteriorOff _ i) hin (Or.inl hs)
  let inc : (G.induce X) →g (G.induce X) := ⟨id, fun h => h⟩
  have routed (i : Fin u) := fan_ladder_routing_of_cavity inc Function.injective_id f
    C₀ D hC₀ C' D' (F₀ i) (fun j => p₀ (i, j)) (left i) (right i)
    (fun j => (hp₀ (i, j)).1) (fun j => (hp (e (i, j))).1) (fun j => (hq (e (i, j))).1)
    (fun j k h => (ord (i, j) (i, k)).1 h) (fun j => (hp₀ (i, j)).2.symm) (fun j => (tgtEq (i, j)).symm)
    (cOff i) (fanOff i) (touch₀ i) preC preD d (star i).rim_cycle (cavity i).1 (cavity i).2 (hStarOff i)
    ((F₀ i).cavity_carrier_injOn f (cOff i) (fanOff i) (touch₀ i) (hStarOff i)
      (fun j k h => congrArg Prod.snd (htInj (show (f ∘ tgt) (i,j) = (f ∘ tgt) (i,k) from h)))
      (fun v h => fixed v (by simpa only [hC₀V] using h)))
    (rail₀ i) (hRailPath i) (railDis i) (hRailRims i) (railMeetsFan i) (railOffStar i)
  choose R hL hR hM hO₀ hO₁ hCentre hRoute using routed
  let fans (i : Fin u) := f '' (F₀ i).vertices ∪ ⋃ j, walkVertices (rail₀ i j)
  let stars (i : Fin u) := f '' (star i).vertices
  have hsBound (i : Fin u) : (stars i).ncard ≤ 16 :=
    (ncard_image_le (f := f) (Set.toFinite (star i).vertices)).trans (star i).card_le
  have starsDis : Pairwise fun i j => Disjoint (stars i) (stars j) := by
    intro i j h
    refine Set.disjoint_left.2 ?_
    rintro z ⟨v, hv, he⟩ ⟨w, hw, he'⟩
    have hfixed := fixed v (fun hh => Set.disjoint_left.1 (starOff i) hv hh)
    have hw' : w ∈ f ⁻¹' {f v} := he'.trans he.symm
    rw [hfixed] at hw'
    exact Set.disjoint_left.1 (hstar h) hv ((mem_singleton_iff.1 hw') ▸ hw)
  have fanOwner (i : Fin u) : fans i ⊆ f '' ({centre i} ∪ ⋃ j : Fin 3, walkVertices (P (e (i, j)))) := by
    apply union_subset
    · rintro z ⟨v, (rfl | hv), rfl⟩
      · exact mem_image_of_mem _ (Or.inl (mem_singleton _))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hv
        exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨j, hPrefix i j hj⟩))
    · apply iUnion_subset
      intro j
      rw [hRailV]
      exact image_mono (fun _ hv => Or.inr (mem_iUnion.2 ⟨j, (A _).rail_subset hv⟩))
  have fansDis : Pairwise fun i j => Disjoint (fans i) (fans j) := by
    intro i j hne
    refine Set.disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨v, (rfl | hv), hvz⟩ := fanOwner i hz
    · have hfv := cFixed i
      obtain ⟨w, (rfl | hw), hwz⟩ := fanOwner j hz'
      · have eq : centre j ∈ f ⁻¹' {f (centre i)} := hwz.trans hvz.symm
        rw [hfv] at eq
        exact Set.disjoint_left.1 (hF hne) (mem_insert (centre i) _) ((mem_singleton_iff.1 eq) ▸ mem_insert (centre j) _)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hw
        have eq : w ∈ f ⁻¹' {f (centre i)} := hwz.trans hvz.symm
        rw [hfv] at eq
        exact centreAvoid i (e (j, k)) ((mem_singleton_iff.1 eq) ▸ hk)
    · obtain ⟨w, (rfl | hw), hwz⟩ := fanOwner j hz'
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hv
        have eq : v ∈ f ⁻¹' {f (centre j)} := hvz.trans hwz.symm
        rw [cFixed j] at eq
        exact centreAvoid j (e (i, k)) ((mem_singleton_iff.1 eq) ▸ hk)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hv
        obtain ⟨l, hl⟩ := mem_iUnion.1 hw
        have eq := same_arm_of_equal_fibre hk hl (hvz.trans hwz.symm)
        exact hne (congrArg Prod.fst (e.injective eq))
  have hcarrier (i) : (R i).vertices ⊆ stars i ∪ fans i :=
    (hRoute i).trans (union_subset subset_union_right ((image_mono (star i).rim_subset_vertices).trans subset_union_left))
  let ix (i : Fin u) (j : Fin 3) := Tuple.sort (fun j => p₀ (i, j)) j
  let pick (a : Fin 2 × Fin u) : Fin u × Fin 3 := (a.2, if a.1 = 0 then ix a.2 0 else ix a.2 2)
  have hPick : Function.Injective pick := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h
    have h₂ : i = j := congrArg Prod.fst h
    apply Prod.ext _ h₂
    have e₂ := congrArg Prod.snd h
    change (if s = 0 then ix i 0 else ix i 2) = (if t = 0 then ix j 0 else ix j 2) at e₂
    rw [← h₂] at e₂
    by_cases hs : s = 0
    · by_cases ht : t = 0
      · exact hs.trans ht.symm
      · have he : ix i 0 = ix i 2 := by simpa only [hs, ht, ite_true, ite_false] using e₂
        exact ((show (0 : Fin 3) ≠ 2 by decide) ((Tuple.sort _).injective he)).elim
    · by_cases ht : t = 0
      · have he : ix i 2 = ix i 0 := by simpa only [hs, ht, ite_true, ite_false] using e₂
        exact ((show (2 : Fin 3) ≠ 0 by decide) ((Tuple.sort _).injective he)).elim
      · exact (Fin.eq_one_of_ne_zero s hs).trans (Fin.eq_one_of_ne_zero t ht).symm
  have hPickL (a : Fin 2 × Fin u) : (if a.1 = 0 then (R a.2).left else (R a.2).right) = p (e (pick a)) := by
    by_cases h : a.1 = 0
    · simpa only [pick, h, ite_true] using hL a.2
    · simpa only [pick, h, ite_false] using hR a.2
  have hPickR (a : Fin 2 × Fin u) : (R a.2).other a.1 = q (e (pick a)) := by
    rcases a with ⟨s, i⟩
    fin_cases s
    · exact hO₀ i
    · exact hO₁ i
  have hNo := sorted_fan_feet_nonalternating d C₀ hC₀ centre F₀ (fun i j => p₀ (i, j))
    (fun i j => (hp₀ (i, j)).1) (fun i j => (hp₀ (i, j)).2.symm)
    (fun i j => by simpa only [hC₀U] using exterior i j) hF
  apply planar_of_component_fan_routings nt hc hfree X f hConn C' D' hc' hd' hCD' R stars fans hsBound
    starsDis fansDis hcarrier (by simpa only [Fintype.card_fin] using many) _ _ _ _ hub hHub centre hCentre cFixed seen
  · intro a b h
    apply hPick
    apply e.injective
    apply hPinj
    rwa [← hPickL, ← hPickL]
  · intro a b h
    rw [hPickR, hPickR]
    apply hreg
    rwa [← hPickL, ← hPickL]
  · intro i j
    rintro ⟨hij, hj, hj'⟩
    rw [hL, hL] at hij
    rw [hL, hR] at hj
    rw [hR, hR] at hj'
    exact hNo i j ⟨(ord _ _).2 hij, (ord _ _).2 hj, (ord _ _).2 hj'⟩
  · intro i j h
    rw [hR, hL] at h
    rw [hM, hM]
    apply hreg
    apply (ord _ _).1
    have hleft (i : Fin u) : StrictMono (fun j => p₀ (i, ix i j)) := by
      have hm : Monotone (fun j : Fin 3 => p₀ (i, ix i j)) := Tuple.monotone_sort (fun j => p₀ (i, j))
      apply hm.strictMono_of_injective
      intro j k he
      apply (Tuple.sort (fun j => p₀ (i, j))).injective
      change ix i j = ix i k
      have eq : (f ∘ tgt) (i, ix i j) = (f ∘ tgt) (i, ix i k) :=
        congrArg f ((hp₀ (i, ix i j)).2.symm.trans ((congrArg C₀.getVert he).trans (hp₀ (i, ix i k)).2))
      exact congrArg (fun k : Fin u × Fin 3 => k.2) (htInj eq)
    exact ((hleft i) (show (1 : Fin 3) < 2 by decide)).trans
      (((ord _ _).2 h).trans ((hleft j) (show (0 : Fin 3) < 1 by decide)))


variable {n a₁ u₁ b₁ h : ℕ} {G₀ : SimpleGraph (Fin n)} {T : HostTangle G₀} {A₀ : Set (Fin n)}

/-- Lemma 4.8 for the literal packed guarded-wall system. The only
external inputs in this step are annulus rerouting and the pinwheel
theorem. -/
theorem SphericalCut.CleanWallSystem.two_apex_of_packed_fans [ConnectedSpace SphereSpace]
    (dkw : DKW2012_5_1) (nt : NT2016_10_2) {cut : SphericalCut T A₀ a₁ u₁ b₁ h}
    {b u guards width : ℕ} (many : 33 * ((104 - 1) ^ 2 + 1) ≤ u)
    {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (S : cut.CleanWallSystem C (20 + (u * 3 + 5)) guards width)
    (hc : IsSevenConnected G₀) (hfree : ¬ HasK7Minor G₀) (pack : cut.HasPackedWallFans S u) : IsTwoApex G₀ := by
  classical
  obtain ⟨X, inc, d, chart, hCore, hChart, hRangeW, hRange, hPt, hLine, centre, star, P, hubs,
    hHubs, hCard, hLabels, hStars, hFans, cavity⟩ := pack
  let incG : (G₀.induce X) ↪g (G₀.induce cut.vertices) :=
    ⟨⟨fun v => ⟨v.val, inc v.2⟩, fun _ _ e => Subtype.ext (congrArg (fun a : cut.vertices => a.val) e)⟩,
      fun {_ _} => Iff.rfl⟩
  obtain ⟨dS, _, hPt', hEdge⟩ := literal_subdrawing_in_chart cut.drawing incG d chart hChart.isEmbedding hRange hPt hLine
  have hVertex (v : X) : dS.vertexPoint v = chart (d.pt v) := (hPt' v).trans (hPt v).symm
  have hLine' (v w : X) (e : (G₀.induce X).Adj v w) :
      closure (dS.edge ⟨s(v,w), e⟩).val = chart '' d.line v w := by
    rw [hEdge v w e]
    change closure (cut.drawing.edge ⟨s(⟨v.val, inc v.2⟩, ⟨w.val, inc w.2⟩), e⟩).val = _
    rw [hLine v w e, image_preimage_eq_of_subset]
    exact (cut.drawing.drawing.closure_subset_U (cut.drawing.edge ⟨s(incG v, incG w), e⟩).property).trans hRange
  let hub : Fin 2 ↪ Fin n := (hubs.orderEmbOfFin hCard).toEmbedding
  have hH : range hub = (hubs : Set (Fin n)) := hubs.range_orderEmbOfFin hCard
  have hubAdj (i : Fin u) (j : Fin 2) : G₀.Adj (hub j) (centre i).val := by
    have hj : hub j ∈ (hubs : Set (Fin n)) := hH ▸ mem_range_self j
    have h := (hLabels i).symm ▸ hj
    exact h.2.symm
  have hubOff : range hub ⊆ Xᶜ := by
    intro v hv hx
    exact Set.disjoint_left.1 cut.disjoint (hHubs (hH ▸ hv)) (inc hx)
  have seen (i : Fin u) : ∃ z ∈ cut.apices, G₀.Adj (centre i).val z :=
    ⟨hub 0, hHubs (hH ▸ mem_range_self 0), (hubAdj i 0).symm⟩
  let Z := (S.workingDisc (Fin.last (20 + (u * 3 + 5)))).disc
  let Δ := (interior Z)ᶜ
  let P' (i : Fin u) : Fan (G₀.induce X) (centre i) {v | dS.vertexPoint v ∈ interior Z} 3 :=
    { first := (P i).first, last := (P i).last, edge := (P i).edge, walk := (P i).walk
      isPath := (P i).isPath, last_mem := fun j => by
        change dS.vertexPoint ((P i).last j) ∈ interior Z
        rw [hPt']
        exact (P i).last_mem j
      center_avoided := (P i).center_avoided, disjoint := (P i).disjoint }
  obtain ⟨e, K, x, y, L, R, ends, arms, rail, Q, hK, hL, hR, hLV, hRV, hLE, hRE, hAB, hLR,
    hQ, hQd, harms, hCentreOff, hStar, hBlocks, hRail, order⟩ :=
    S.reroute_packed_fans dkw (by omega : 0 < u) inc hCore dS d hPt' hEdge centre star seen P' hFans
  let A := GM14.discIns Δ (K 0)
  let B := GM14.discIns Δ (K 1)
  have drawMatch {v : X} (W : (G₀.induce X).Walk v v) (J : Drawing SphereSpace)
      (hV : J.V = dS.vertexPoint '' walkVertices W) (hE : J.E = dS.edgePoint '' {e | e ∈ W.edges}) :
      J = GM11.walkDrawing dS.drawing (dS.walk W) := by
    apply Drawing.ext_of_V_E
    · rw [hV, GM11.walkDrawing_V, dS.walk_support]
      ext z
      exact List.mem_map.symm
    · rw [hE, GM11.walkDrawing_E, dS.walk_edges]
      ext z
      exact List.mem_map.symm
  have hK₀ := drawMatch L (K 0) hLV hLE
  have hK₁ := drawMatch R (K 1) hRV hRE
  have traceL := (congrArg Drawing.U hK₀).trans (cycle_trace_in_chart dS d chart hLine' L hL)
  have traceR := (congrArg Drawing.U hK₁).trans (cycle_trace_in_chart dS d chart hLine' R hR)
  have reg (i k j l) : PairsCrossOn (d.cycleImage L.support.dropLast) (d.pt (rail i).left)
      (d.pt (rail k).left) (d.pt (rail j).left) (d.pt (rail l).left) →
      PairsCrossOn (d.cycleImage R.support.dropLast) (d.pt (rail i).right)
      (d.pt (rail k).right) (d.pt (rail j).right) (d.pt (rail l).right) := by
    have hh := order i k j l
    rw [traceL, traceR, hVertex, hVertex, hVertex, hVertex, hVertex, hVertex, hVertex, hVertex,
      pairsCrossOn_image_iff hChart.isEmbedding, pairsCrossOn_image_iff hChart.isEmbedding] at hh
    exact hh.1
  have hΔ := (sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere
    (S.workingDisc (Fin.last (20 + (u * 3 + 5)))).isClosedDisc).1
  have hA := (GM14.discIns_spec hΔ (hK 0).2.1 ((hK 0).2.2.1.trans sdiff_subset)).1
  have hB := (GM14.discIns_spec hΔ (hK 1).2.1 ((hK 1).2.2.1.trans sdiff_subset)).1
  have hFrontL : frontier A = (K 0).U :=
    (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hA.2.1).trans hA.2.2
  have hFrontR : frontier B = (K 1).U :=
    (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hB.2.1).trans hB.2.2
  let Lout := (interior A)ᶜ
  have hOutChart : Lout ⊆ range chart := by
    have hOutSmall : Lout ⊆ (S.workingDisc ⟨20, by omega⟩).disc := by
      simpa only [Lout, compl_compl] using compl_subset_compl.2 (hK 0).2.2.2
    exact hOutSmall.trans ((S.ordered (by change 0 < 20; decide)).trans (interior_subset.trans hRangeW))
  have hSinside (i v) (hv : v ∈ (star i).vertices) : dS.vertexPoint v ∈ interior A :=
    hStar i (mem_image_of_mem _ hv)
  have hQinside (i v) (hv : v ∈ (Q i).vertices) : dS.vertexPoint v ∈ A := by
    rcases hv with rfl | hv
    · exact interior_subset (hSinside i (centre i) (mem_insert _ _))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hv
      exact (hQ i j).2.2.2.1 (dS.vertex_mem_walkTrace ((Q i).walk j) hj)
  have hCbd (v) (hv : v ∈ walkVertices L) : dS.vertexPoint v ∈ frontier A :=
    hFrontL.symm ▸ (K 0).V_subset_U (hLV.symm ▸ mem_image_of_mem _ hv)
  have hDbd (v) (hv : v ∈ walkVertices R) : dS.vertexPoint v ∈ frontier B :=
    hFrontR.symm ▸ (K 1).V_subset_U (hRV.symm ▸ mem_image_of_mem _ hv)
  have starOff (i) : Disjoint (star i).vertices (walkVertices L ∪ walkVertices R) := by
    refine Set.disjoint_left.2 ?_
    rintro v hv (hl | hr)
    · exact (hCbd v hl).2 (hSinside i v hv)
    · exact (hDbd v hr).2 (hAB (interior_subset (hSinside i v hv)))
  have fanOff (i) : Disjoint (Q i).vertices (walkVertices R) :=
    Set.disjoint_left.2 fun v hv hr => (hDbd v hr).2 (hAB (hQinside i v hv))
  have hOff (k i) : Disjoint (walkInterior (rail k).rail) ((star i).vertices ∪ (Q i).vertices) := by
    refine Set.disjoint_left.2 ?_
    rintro v hv (hv' | hv')
    · exact (hRail k (mem_image_of_mem _ hv)).2 (interior_subset (hSinside i v hv'))
    · exact (hRail k (mem_image_of_mem _ hv)).2 (hQinside i v hv')
  have exterior (i j) : d.pathImage (((Q i).walk j).cons ((Q i).edge j)).support ⊆
      (inner (d.cycleImage L.support.dropLast))ᶜ := by
    have hStart := hSinside i (centre i) (mem_insert _ _)
    have hFirst : dS.vertexPoint ((Q i).first j) ∈ interior A :=
      hSinside i _ (Or.inr (Or.inl ((Q i).edge j)))
    exact dS.cons_pathImage_exterior d chart hChart hVertex hLine' ((Q i).walk j) ((Q i).edge j)
      L hL hA.2.1 (hFrontL.trans (congrArg Drawing.U hK₀)) hOutChart hStart hFirst
      (hQ i j).2.2.2.1 (((Q i).isPath j).cons ((Q i).center_avoided j))
  have hp := planar_of_guarded_prefix_fans nt hc hfree d many hub hubOff centre hubAdj star hStars cavity
    L R hL hR hLR Q hQd (fun i j => (hQ i j).2.2.1) exterior arms rail e harms hCentreOff
    (fun i j => (hQ i j).2.1) (fun i j => (hQ i j).2.2.2.2) hBlocks reg starOff fanOff hOff
  exact ⟨range hub, by rw [ncard_range_of_injective hub.injective, Nat.card_fin], hp⟩

end Paper2.HighTangle
