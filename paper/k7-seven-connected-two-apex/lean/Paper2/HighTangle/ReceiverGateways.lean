module

public import Paper2.HighTangle.ReceiverDisc
public import Paper2.HighTangle.Linkage

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V}

private theorem annular_support {Q : Set V} {u v : V}
    (P : (G.induce Q).spanningCoe.Walk u v) (hu : u ∈ Q) :
    ∀ w ∈ P.support, w ∈ Q := by
  induction P with
  | nil =>
    intro w hw
    exact (List.mem_singleton.1 hw).symm ▸ hu
  | @cons u v _ e P ih =>
    obtain ⟨_, _, b, _, _, hb⟩ := e
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hu
    · exact ih (hb ▸ b.2) w hw

private theorem walk_to_inner_ring {I A Z : Set V} {s : V}
    (guard : boundary G I ⊆ A) {u v : ↥(Zᶜ)} (P : (delete G Z).Walk u v)
    (hu : u.val ∈ Iᶜ \ {s}) (hv : v.val ∈ I)
    (avoid : ∀ w ∈ P.support, w.val ≠ s) :
    ∃ x ∈ A, ∃ R : (G.induce (Iᶜ \ {s})).spanningCoe.Walk u.val x,
      ∀ w ∈ R.support, w ∉ Z := by
  induction P with
  | nil => exact (hu.1 hv).elim
  | @cons u a v e P ih =>
    by_cases hA : u.val ∈ A
    · exact ⟨u.val, hA, .nil, fun w hw => (List.mem_singleton.1 hw).symm ▸ u.2⟩
    · have e' : G.Adj u.val a.val := e
      have haI : a.val ∉ I := fun ha => hA (guard ⟨hu.1, a.val, ha, e'⟩)
      have has : a.val ≠ s := avoid a (List.mem_cons_of_mem _ P.start_mem_support)
      have ha : a.val ∈ Iᶜ \ {s} := ⟨haI, has⟩
      obtain ⟨x, hx, R, hR⟩ := ih ha hv (fun w hw => avoid w (List.mem_cons_of_mem _ hw))
      have edge : (G.induce (Iᶜ \ {s})).spanningCoe.Adj u.val a.val :=
        ⟨e'.ne, ⟨u.val, hu⟩, ⟨a.val, ha⟩, e', rfl, rfl⟩
      exact ⟨x, hx, .cons edge R, fun w hw => (List.mem_cons.1 hw).elim
        (fun h => h.symm ▸ u.2) (hR w)⟩

/-- In the capped disc, any minimum annular cut is confined to the
annulus. The component of the protected set avoids the hub and outer
rim, and therefore keeps the strict interior degree bound. -/
theorem protected_disc_has_annular_paths [Finite V]
    (ds : DS2003_disc) (hplan : IsPlanar G) (I A B P : Set V) (s : V)
    (hsI : s ∉ I) (hA : A ⊆ Iᶜ \ {s}) (hB : B ⊆ Iᶜ \ {s})
    (guard : boundary G I ⊆ A)
    (outer : ∀ v, G.Adj v s ↔ v ∈ B)
    (interiorDegree : ∀ v ∉ B, v ≠ s → 6 ≤ degree G v)
    (protect : P ⊆ I) (hPc : (G.induce P).Connected) (q L : ℕ) (hP : L ≤ P.ncard)
    (hlarge : (q - 1) ^ 2 + 6 * (q - 1) + 12 < 12 * L) :
    HasDisjointPaths (G.induce (Iᶜ \ {s})).spanningCoe A B q := by
  classical
  let Q : Set V := Iᶜ \ {s}
  apply disjoint_paths_of_protected_receiver_minimal ds hplan (G.spanningCoe_induce_le Q)
    A B s (fun v hv => (outer v).2 hv) q L hlarge
  intro Z _ cuts minimal
  have hZQ : Z ⊆ Q := by
    intro z hz
    obtain ⟨R, hR⟩ := minimal z hz
    obtain ⟨w, hw, hwZ⟩ := cuts R
    have hwz : w = z := by
      by_contra h
      exact disjoint_left.1 hR hw ⟨hwZ, h⟩
    exact hwz ▸ annular_support R.walk (hA R.first_mem) w hw
  have hsZ : s ∉ Z := fun h => (hZQ h).2 rfl
  have hPZ : P ⊆ Zᶜ := fun x hx hz => (hZQ hz).1 (protect hx)
  let embed : G.induce P →g delete G Z := ⟨fun x => ⟨x.val, hPZ x.2⟩, fun e => e⟩
  obtain ⟨x⟩ := hPc.nonempty
  let C := (delete G Z).connectedComponentMk (embed x)
  let D := (delete G Z).connectedComponentMk ⟨s, hsZ⟩
  let U := componentVertices C
  have hPU : P ⊆ U := by
    intro w hw
    exact ⟨embed ⟨w, hw⟩, ConnectedComponent.sound ((hPc.preconnected ⟨w, hw⟩ x).map embed), rfl⟩
  have findCut {u v : ↥(Zᶜ)} (W : (delete G Z).Walk u v) (hRs : W.support.Nodup)
      (hu : u.val = s) (hv : v.val ∈ I) : False := by
    cases W with
    | nil => exact hsI (hu ▸ hv)
    | @cons u v w e W =>
      have eb' : G.Adj v.val u.val := e.symm
      have eb : G.Adj v.val s := hu ▸ eb'
      have hb := (outer v.val).1 eb
      have htail : ∀ y ∈ W.support, y.val ≠ s := by
        intro y hy he
        exact (List.nodup_cons.1 hRs).1 ((Subtype.ext (he.trans hu.symm) : y = u) ▸ hy)
      obtain ⟨a, ha, W', hW'⟩ := walk_to_inner_ring guard W (hB hb) hv htail
      obtain ⟨z, hz, hzZ⟩ := cuts ⟨a, v.val, W'.reverse.toPath.val,
        W'.reverse.toPath.property, ha, hb⟩
      have hzR := W'.reverse.support_toPath_subset_support hz
      rw [Walk.support_reverse, List.mem_reverse] at hzR
      exact hW' z hzR hzZ
  have hCD : C ≠ D := by
    intro h
    have r : (delete G Z).Reachable ⟨s, hsZ⟩ (embed x) := ConnectedComponent.exact h.symm
    obtain ⟨R⟩ := r
    exact findCut R.toPath.val R.toPath.property.support_nodup rfl (protect x.2)
  have hUD := componentVertices_disjoint hCD
  refine ⟨hsZ, U, hP.trans (ncard_le_ncard hPU), componentVertices_boundary_subset C, hUD.symm, ?_⟩
  intro w hw
  have hsD : s ∈ componentVertices D := ⟨⟨s, hsZ⟩, rfl, rfl⟩
  have hws : w ≠ s := fun h => disjoint_left.1 hUD hw (h.symm ▸ hsD)
  apply interiorDegree w _ hws
  intro hwB
  obtain ⟨w', hw', rfl⟩ := hw
  have e : (delete G Z).Adj w' ⟨s, hsZ⟩ := (outer w'.val).2 hwB
  exact disjoint_left.1 hUD ⟨w', hw', rfl⟩ ⟨w', ConnectedComponent.sound e.reachable, rfl⟩

/-- The stems of the active ports meet every guard. Enough independent
guards and inward stems let each active port have its own gateway path. -/
theorem link_through_receiver_guards_of_le [Finite V] {A B : Set V} {t q : ℕ}
    (le : t ≤ q) (outward : Fin t → Set V) (inward guard : Fin q → Set V)
    (connOut : ∀ i, (G.induce (outward i)).Connected)
    (connIn : ∀ i, (G.induce (inward i)).Connected)
    (connGuard : ∀ i, (G.induce (guard i)).Connected)
    (disjOut : Pairwise fun i j => Disjoint (outward i) (outward j))
    (disjIn : Pairwise fun i j => Disjoint (inward i) (inward j))
    (disjGuard : Pairwise fun i j => Disjoint (guard i) (guard j))
    (start : ∀ i, (outward i ∩ A).Nonempty) (finish : ∀ i, (inward i ∩ B).Nonempty)
    (meetOut : ∀ i j, (outward i ∩ guard j).Nonempty)
    (meetIn : ∀ i j, (guard i ∩ inward j).Nonempty) : HasDisjointPaths G A B t := by
  classical
  refine Menger.exists_disjointPaths G A B inferInstance t fun Z cut => ?_
  by_contra! hZ
  obtain ⟨i, hi⟩ := exists_disjoint_member_of_small_set disjOut hZ
  obtain ⟨j, hj⟩ := exists_disjoint_member_of_small_set disjIn (hZ.trans_le le)
  obtain ⟨k, hk⟩ := exists_disjoint_member_of_small_set disjGuard (hZ.trans_le le)
  obtain ⟨u, hu, huA⟩ := start i
  obtain ⟨v, hv, hvB⟩ := finish j
  obtain ⟨w, hw, hwg⟩ := meetOut i k
  obtain ⟨z, hzg, hz⟩ := meetIn k j
  let U := outward i ∪ guard k ∪ inward j
  have hc : (G.induce U).Connected := induce_union_connected
    (induce_union_connected (connOut i).preconnected (connGuard k).preconnected ⟨w, hw, hwg⟩).preconnected
    (connIn j).preconnected ⟨z, Or.inr hzg, hz⟩
  have hUZ : Disjoint U Z := (hi.union_left hk).union_left hj
  obtain ⟨P⟩ := hc.preconnected ⟨u, Or.inl (Or.inl hu)⟩ ⟨v, Or.inr hv⟩
  let Q := P.map (SimpleGraph.Embedding.induce U).toHom
  obtain ⟨a, ha, haZ⟩ := cut ⟨u, v, Q.toPath.val, Q.toPath.property, huA, hvB⟩
  have ha' := Q.support_toPath_subset_support ha
  change a ∈ (P.map (SimpleGraph.Embedding.induce U).toHom).support at ha'
  rw [Walk.support_map] at ha'
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha'
  exact disjoint_left.1 hUZ b.2 haZ

/-- Equal numbers of stems and guards force that many disjoint links. -/
theorem link_through_receiver_guards [Finite V] {A B : Set V} {q : ℕ}
    (outward inward guard : Fin q → Set V)
    (connOut : ∀ i, (G.induce (outward i)).Connected)
    (connIn : ∀ i, (G.induce (inward i)).Connected)
    (connGuard : ∀ i, (G.induce (guard i)).Connected)
    (disjOut : Pairwise fun i j => Disjoint (outward i) (outward j))
    (disjIn : Pairwise fun i j => Disjoint (inward i) (inward j))
    (disjGuard : Pairwise fun i j => Disjoint (guard i) (guard j))
    (start : ∀ i, (outward i ∩ A).Nonempty) (finish : ∀ i, (inward i ∩ B).Nonempty)
    (meetOut : ∀ i j, (outward i ∩ guard j).Nonempty)
    (meetIn : ∀ i j, (guard i ∩ inward j).Nonempty) : HasDisjointPaths G A B q :=
  link_through_receiver_guards_of_le le_rfl outward inward guard connOut connIn connGuard
    disjOut disjIn disjGuard start finish meetOut meetIn

/-- A linkage indexed by all active ports meets the port set at its own
source and the gateway set at its own target. Apply this inside the
induced annulus to confine the links to the allowed vertices. -/
theorem link_receiver_ports_through_guards [Finite V] (A B : Set V) {q : ℕ}
    (le : A.ncard ≤ q) (outward : Fin A.ncard → Set V) (inward guard : Fin q → Set V)
    (connOut : ∀ i, (G.induce (outward i)).Connected)
    (connIn : ∀ i, (G.induce (inward i)).Connected)
    (connGuard : ∀ i, (G.induce (guard i)).Connected)
    (disjOut : Pairwise fun i j => Disjoint (outward i) (outward j))
    (disjIn : Pairwise fun i j => Disjoint (inward i) (inward j))
    (disjGuard : Pairwise fun i j => Disjoint (guard i) (guard j))
    (start : ∀ i, (outward i ∩ A).Nonempty) (finish : ∀ i, (inward i ∩ B).Nonempty)
    (meetOut : ∀ i j, (outward i ∩ guard j).Nonempty)
    (meetIn : ∀ i j, (guard i ∩ inward j).Nonempty) :
    ∃ L : SourceLinkage G A B, ∀ i : A,
      {v | v ∈ (L.walk i).support} ∩ A = {i.val} ∧
      {v | v ∈ (L.walk i).support} ∩ B = {L.finish i} := by
  classical
  obtain ⟨L⟩ := linkable_iff_sourceLinkage.1
    (link_through_receiver_guards_of_le le outward inward guard connOut connIn connGuard
      disjOut disjIn disjGuard start finish meetOut meetIn)
  let F := (Set.toFinite B).toFinset
  have firstHit (i : A) : ∃ b ∈ B, ∃ P : G.Walk i.val b, P.IsPath ∧
      {v | v ∈ P.support} ⊆ {v | v ∈ (L.walk i).support} ∧ {v | v ∈ P.support} ∩ B = {b} := by
    have hit : (F.filter fun v => v ∈ (L.walk i).support).Nonempty :=
      ⟨L.finish i, Finset.mem_filter.2 ⟨(Set.toFinite B).mem_toFinset.2 (L.finish_mem i),
        (L.walk i).end_mem_support⟩⟩
    obtain ⟨b, hb, hP, first⟩ := (L.walk i).exists_mem_support_forall_mem_support_imp_eq F hit
    have hB := (Set.toFinite B).mem_toFinset.1 hb
    let P := (L.walk i).takeUntil b hP
    refine ⟨b, hB, P, (L.isPath i).takeUntil hP, fun _ hx =>
      (L.walk i).support_takeUntil_subset_support hP hx, ?_⟩
    exact subset_antisymm (fun x hx => first x ((Set.toFinite B).mem_toFinset.2 hx.2) hx.1)
      (singleton_subset_iff.2 ⟨P.end_mem_support, hB⟩)
  choose target target_mem path simple sub meet using firstHit
  let L' : SourceLinkage G A B := ⟨target, target_mem, path, simple,
    fun i j h => (L.disjoint h).mono (sub i) (sub j)⟩
  refine ⟨L', fun i => ⟨?_, meet i⟩⟩
  refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨(L'.walk i).start_mem_support, i.2⟩)
  rintro v ⟨hv, hA⟩
  let j : A := ⟨v, hA⟩
  by_contra ne
  have hij : i ≠ j := fun eq => ne (congrArg Subtype.val eq.symm)
  exact disjoint_left.1 (L'.disjoint hij) hv (L'.walk j).start_mem_support

end Paper2.HighTangle
