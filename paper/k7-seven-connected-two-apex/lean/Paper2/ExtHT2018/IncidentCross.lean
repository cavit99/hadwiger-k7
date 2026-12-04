module

public import Paper2.ExtHT2018.CubicCross
public import Paper2.ExtHT2018.CrossCorners
public import Paper2.ExtHT2018.RimArcs

/-! A weakly free cross confined to two incident segments. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem two_feet_factor_of_index_lt {a b x y : V} (r : G.Walk a b)
    (hr : r.IsPath) {i j : ℕ} (hij : i < j) (hj : j ≤ r.length)
    (hi : r.getVert i = x) (hj' : r.getVert j = y) :
    ∃ (r₀ : G.Walk a x) (r₁ : G.Walk x y) (r₂ : G.Walk y b),
      (r₀.append r₁).append r₂ = r := by
  classical
  have hx : x ∈ r.support := hi ▸ r.getVert_mem_support _
  have hy : y ∈ r.support := hj' ▸ r.getVert_mem_support _
  have hlen := r.length_takeUntil_le_length hx
  have hI := hr.getVert_injOn hlen (show i ≤ r.length by omega)
    ((r.getVert_length_takeUntil hx).trans hi.symm)
  have hy' : y ∈ (r.dropUntil x hx).support := by
    have hy'' := hy
    rw [← r.take_spec hx,Walk.mem_support_append_iff] at hy''
    refine hy''.resolve_left (fun hy₀ => ?_)
    obtain ⟨k,hk,hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hy₀
    have he := hr.getVert_injOn (show k ≤ r.length by omega) hj
      ((Walk.getVert_takeUntil hx hk').symm.trans (hk.trans hj'.symm))
    omega
  refine ⟨r.takeUntil x hx,(r.dropUntil x hx).takeUntil y hy',(r.dropUntil x hx).dropUntil y hy',?_⟩
  rw [← Walk.append_assoc,Walk.take_spec,Walk.take_spec]

private theorem two_feet_factor {a b x y : V} (r : G.Walk a b)
    (hr : r.IsPath) (hx : x ∈ r.support) (hy : y ∈ r.support) (hne : x ≠ y) :
    (∃ (r₀ : G.Walk a x) (r₁ : G.Walk x y) (r₂ : G.Walk y b),
      (r₀.append r₁).append r₂ = r) ∨
    (∃ (r₀ : G.Walk a y) (r₁ : G.Walk y x) (r₂ : G.Walk x b),
      (r₀.append r₁).append r₂ = r) := by
  obtain ⟨i,hi,hi'⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j,hj,hj'⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hIJ : i ≠ j := fun e => hne (hi.symm.trans (e.symm ▸ hj))
  rcases lt_or_gt_of_ne hIJ with h | h
  · exact Or.inl (two_feet_factor_of_index_lt r hr h hj' hi hj)
  · exact Or.inr (two_feet_factor_of_index_lt r hr h hi' hj hi)

namespace Subdivision

private theorem not_same_near_pair [Finite U] [Finite V] (M : Subdivision F G)
    {C : F.Subgraph} (hC : IsCircuit C) {a b c : U} (hab : C.Adj a b) (hac : C.Adj a c)
    (hbc : b ≠ c) {x₁ x₂ y₁ y₂ : V}
    (hcyc : CyclicFour (M.image C) x₂ x₁ y₂ y₁)
    (hx₂ : x₂ ≠ M.branch a)
    (p₀ : G.Walk (M.branch a) x₁) (p₁ : G.Walk x₁ x₂) (p₂ : G.Walk x₂ (M.branch b))
    (q₀ : G.Walk (M.branch a) y₁) (q₁ : G.Walk y₁ y₂) (q₂ : G.Walk y₂ (M.branch c))
    (hP : (p₀.append p₁).append p₂ = M.path (C.adj_sub hab))
    (hQ : (q₀.append q₁).append q₂ = M.path (C.adj_sub hac)) : False := by
  let P := p₀.append p₁
  let Q := q₀.append q₁
  have hPs : (P.append p₂).IsPath := hP.symm ▸ M.isPath (C.adj_sub hab)
  have hQs : (Q.append q₂).IsPath := hQ.symm ▸ M.isPath (C.adj_sub hac)
  have hPP := hPs.of_append_left
  have hQP := hQs.of_append_left
  have hsep {z : V} (hp : z ∈ P.support) (hq : z ∈ Q.support) : z = M.branch a := by
    have hne : s(a,b) ≠ s(a,c) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h,_⟩
      · exact hbc h
      · exact (C.adj_sub hac).ne h
    have hP' : z ∈ (M.path (C.adj_sub hab)).support := by
      rw [← hP,Walk.mem_support_append_iff]
      exact Or.inl hp
    have hQ' : z ∈ (M.path (C.adj_sub hac)).support := by
      rw [← hQ,Walk.mem_support_append_iff]
      exact Or.inl hq
    obtain ⟨r,hr,hrP,hrQ⟩ := M.disjoint_paths (C.adj_sub hab) (C.adj_sub hac) hne z hP' hQ'
    rcases hrP with ha | hb
    · exact hr.trans (congrArg M.branch ha)
    · exact (hrQ.elim (fun e => (C.adj_sub hab).ne (e.symm.trans hb))
        (fun e => hbc (hb.symm.trans e))).elim
  let r := P.reverse.append Q
  have hRP : r.IsPath := by
    apply (Walk.isPath_append' _ _).mpr
    refine ⟨hPP.reverse.dropLast,hQP,?_⟩
    rw [← P.reverse.support_dropLast (Walk.not_nil_of_ne hx₂),List.disjoint_left]
    intro z hz hz'
    have hmem := support_prefix_mem P.reverse hx₂ hz
    rw [Walk.support_reverse,List.mem_reverse] at hmem
    exact support_prefix_ne_end P.reverse hPP.reverse hx₂ hz (hsep hmem hz')
  have segment_le {b : U} (h : C.Adj a b) : (M.path (C.adj_sub h)).toSubgraph ≤ M.image C :=
    ⟨fun _ hr => Or.inr ⟨a,b,h,(Walk.mem_verts_toSubgraph _).mp hr⟩,
      fun _ _ hr => ⟨a,b,h,hr⟩⟩
  have hPsub : P.toSubgraph ≤ M.image C := by
    calc
      P.toSubgraph ≤ (P.append p₂).toSubgraph := by
        rw [Walk.toSubgraph_append P p₂]
        exact le_sup_left
      _ ≤ M.image C := (show P.append p₂ = M.path (C.adj_sub hab) from hP).symm ▸ segment_le hab
  have hQsub : Q.toSubgraph ≤ M.image C := by
    calc
      Q.toSubgraph ≤ (Q.append q₂).toSubgraph := by
        rw [Walk.toSubgraph_append Q q₂]
        exact le_sup_left
      _ ≤ M.image C := (show Q.append q₂ = M.path (C.adj_sub hac) from hQ).symm ▸ segment_le hac
  have hRsub : r.toSubgraph ≤ M.image C := by
    change (P.reverse.append Q).toSubgraph ≤ M.image C
    rw [Walk.toSubgraph_append,Walk.toSubgraph_reverse]
    exact sup_le hPsub hQsub
  have hx₁ : x₁ ∈ r.support := by
    change x₁ ∈ (P.reverse.append Q).support
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse,Walk.mem_support_append_iff]
    exact Or.inl (Or.inr p₁.start_mem_support)
  have hy₁ : y₁ ∈ r.support := by
    change y₁ ∈ (P.reverse.append Q).support
    rw [Walk.mem_support_append_iff]
    exact Or.inr ((Walk.mem_support_append_iff _ _).mpr (Or.inr q₁.start_mem_support))
  exact (hcyc.path_contains_one_alternating_foot (M.image_isCircuit hC) r hRP hRsub).elim
    (fun h => h.2 hy₁) (fun h => h.2 hx₁)

/-- A weakly free cross on two incident segments, with one foot of
each leg on either segment, supplies a split or a cubic twin. -/
theorem incident_cross_split_or_twin [Finite U] [Finite V] (M : Subdivision F G)
    {C : F.Subgraph} (hC : IsCircuit C) {a b c : U} (hab : C.Adj a b) (hac : C.Adj a c)
    (hbc : b ≠ c) (hmin : 3 ≤ (F.neighborSet a).ncard)
    {x₁ x₂ y₁ y₂ : V} (hcyc : CyclicFour (M.image C) x₁ x₂ y₁ y₂)
    (hx₁ : x₁ ∈ (M.path (C.adj_sub hab)).support) (hx₂ : x₂ ∈ (M.path (C.adj_sub hab)).support)
    (hy₁ : y₁ ∈ (M.path (C.adj_sub hac)).support) (hy₂ : y₂ ∈ (M.path (C.adj_sub hac)).support)
    (hxa₁ : x₁ ≠ M.branch a) (hxa₂ : x₂ ≠ M.branch a)
    (hya₁ : y₁ ≠ M.branch a) (hya₂ : y₂ ≠ M.branch a)
    (p : G.Walk x₁ y₁) (q : G.Walk x₂ y₂) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support)
    (hpOld : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x₁ ∨ z = y₁)
    (hqOld : ∀ z ∈ q.support, z ∈ (M.image ⊤).verts → z = x₂ ∨ z = y₂) :
    (∃ S : Split F a, IsMinor S.graph G) ∨
      ((F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G) := by
  classical
  obtain ⟨_,hxx,hxy,_,_,hxy',hyy⟩ := hcyc.corner_facts
  have hb := C.adj_sub hab
  have hc := C.adj_sub hac
  rcases two_feet_factor (M.path hb) (M.isPath hb) hx₁ hx₂ hxx with ⟨p₀,p₁,p₂,hP⟩ | ⟨p₀,p₁,p₂,hP⟩ <;>
    rcases two_feet_factor (M.path hc) (M.isPath hc) hy₁ hy₂ hyy with ⟨q₀,q₁,q₂,hQ⟩ | ⟨q₀,q₁,q₂,hQ⟩
  · exact (M.not_same_near_pair hC hab hac hbc hcyc.rotate_one.reverse hxa₂ p₀ p₁ p₂ q₀ q₁ q₂ hP hQ).elim
  · exact M.split_or_cubicTwin_minor_of_cross_at_branch hb hc hbc hmin p₀ p₁ p₂ q₀ q₁ q₂
      hP hQ hxa₁.symm hya₂.symm hxx hyy.symm hxy' hxy q p hq hp hd.symm hqOld hpOld
  · exact M.split_or_cubicTwin_minor_of_cross_at_branch hb hc hbc hmin p₀ p₁ p₂ q₀ q₁ q₂
      hP hQ hxa₂.symm hya₁.symm hxx.symm hyy hxy hxy' p q hp hq hd hpOld hqOld
  · exact (M.not_same_near_pair hC hab hac hbc hcyc hxa₁ p₀ p₁ p₂ q₀ q₁ q₂ hP hQ).elim

/-- Failure of the two-segment condition for a weakly free cross
gives a split or a cubic twin minor at the common branch. -/
theorem weakly_free_cross_on_incident_segments [Finite U] [Finite V] (M : Subdivision F G)
    {C : F.Subgraph} (hC : IsCircuit C) {a b c : U} (hab : C.Adj a b) (hac : C.Adj a c)
    (hbc : b ≠ c) (hmin : 3 ≤ (F.neighborSet a).ncard)
    {x y z w : V} (hcyc : CyclicFour (M.image C) x y z w)
    (hCover : ∀ t ∈ ({x,y,z,w} : Set V),
      t ∈ (M.path (C.adj_sub hab)).support ∨ t ∈ (M.path (C.adj_sub hac)).support)
    (hF1 : ∀ ⦃a b⦄ (e : C.Adj a b),
      ¬ (x ∈ (M.path (C.adj_sub e)).support ∧ z ∈ (M.path (C.adj_sub e)).support) ∧
      ¬ (y ∈ (M.path (C.adj_sub e)).support ∧ w ∈ (M.path (C.adj_sub e)).support))
    (p : G.Walk x z) (q : G.Walk y w) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support)
    (hpOld : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = z)
    (hqOld : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = y ∨ t = w) :
    (∃ S : Split F a, IsMinor S.graph G) ∨
      ((F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G) := by
  let L : Set V := {t | t ∈ (M.path (C.adj_sub hab)).support}
  let R : Set V := {t | t ∈ (M.path (C.adj_sub hac)).support}
  have hLa : M.branch a ∈ L := (M.path (C.adj_sub hab)).start_mem_support
  have hRa : M.branch a ∈ R := (M.path (C.adj_sub hac)).start_mem_support
  have leg {u v : V} (hu : u ∈ L ∨ u ∈ R) (hv : v ∈ L ∨ v ∈ R)
      (hL : ¬ (u ∈ L ∧ v ∈ L)) (hR : ¬ (u ∈ R ∧ v ∈ R)) :
      u ≠ M.branch a ∧ v ≠ M.branch a ∧ (u ∈ L ∧ v ∈ R ∨ v ∈ L ∧ u ∈ R) := by
    refine ⟨fun he => hv.elim (fun h => hL ⟨he.symm ▸ hLa,h⟩) (fun h => hR ⟨he.symm ▸ hRa,h⟩),
      fun he => hu.elim (fun h => hL ⟨h,he.symm ▸ hLa⟩) (fun h => hR ⟨h,he.symm ▸ hRa⟩),?_⟩
    rcases hu with h | h
    · exact Or.inl ⟨h,hv.resolve_left (fun h' => hL ⟨h,h'⟩)⟩
    · exact Or.inr ⟨hv.resolve_right (fun h' => hR ⟨h,h'⟩),h⟩
  obtain ⟨hx,hz,hP⟩ := leg (hCover x (Or.inl rfl)) (hCover z (Or.inr (Or.inr (Or.inl rfl))))
    (hF1 hab).1 (hF1 hac).1
  obtain ⟨hy,hw,hQ⟩ := leg (hCover y (Or.inr (Or.inl rfl))) (hCover w (Or.inr (Or.inr (Or.inr rfl))))
    (hF1 hab).2 (hF1 hac).2
  have memRev {u v t : V} {s : G.Walk u v} (h : t ∈ s.reverse.support) : t ∈ s.support := by
    rwa [Walk.support_reverse,List.mem_reverse] at h
  have hpRev : ∀ t ∈ p.reverse.support, t ∈ (M.image ⊤).verts → t = z ∨ t = x :=
    fun t ht h => (hpOld t (memRev ht) h).symm
  have hqRev : ∀ t ∈ q.reverse.support, t ∈ (M.image ⊤).verts → t = w ∨ t = y :=
    fun t ht h => (hqOld t (memRev ht) h).symm
  rcases hP with ⟨hxL,hzR⟩ | ⟨hzL,hxR⟩ <;> rcases hQ with ⟨hyL,hwR⟩ | ⟨hwL,hyR⟩
  · exact M.incident_cross_split_or_twin hC hab hac hbc hmin hcyc hxL hyL hzR hwR
      hx hy hz hw p q hp hq hd hpOld hqOld
  · exact M.incident_cross_split_or_twin hC hab hac hbc hmin hcyc.reverse hxL hwL hzR hyR
      hx hw hz hy p q.reverse hp hq.reverse (List.disjoint_left.mpr (fun _ ht ht' => hd ht (memRev ht'))) hpOld hqRev
  · exact M.incident_cross_split_or_twin hC hab hac hbc hmin hcyc.rotate_one.rotate_one.reverse hzL hyL hxR hwR
      hz hy hx hw p.reverse q hp.reverse hq (List.disjoint_left.mpr (fun _ ht ht' => hd (memRev ht) ht')) hpRev hqOld
  · exact M.incident_cross_split_or_twin hC hab hac hbc hmin hcyc.rotate_one.rotate_one hzL hwL hxR hyR
      hz hw hx hy p.reverse q.reverse hp.reverse hq.reverse (List.disjoint_left.mpr (fun _ ht ht' => hd (memRev ht) (memRev ht'))) hpRev hqRev

end Subdivision

end Paper2.Surfaces.HegdeThomas
