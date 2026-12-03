module

public import Paper2.ExtHT2018.Expansion

/-! Descending a split through an earlier split at a different vertex. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Split

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {v w : U} (S : Split F v)

private theorem recover_endpoint (x y : U) : (S.endpoint x y).getD v = x := by
  classical
  by_cases h : x = v ∧ y ∉ S.first <;> simp [Split.endpoint, h]

private theorem adj_at_unchanged (h : w ≠ v) (z : Option U) :
    S.graph.Adj (some w) z ↔ ∃ x, F.Adj w x ∧ z = S.endpoint x w := by
  constructor
  · rintro (he | ⟨_, ⟨a,b,hab,ha,hb⟩ | ⟨a,b,hab,ha,hb⟩⟩)
    · rcases he with he | ⟨_, ⟨he,_⟩ | ⟨he,_⟩⟩
      · exact he.elim
      · exact (h (Option.some.inj he)).elim
      · exact (Option.some_ne_none _ ‹some w = (none : Option U)›).elim
    · have hw : w = a := by
        simpa only [Option.getD_some, recover_endpoint] using
          congrArg (fun x : Option U => x.getD v) ha
      subst a
      exact ⟨b, hab, hb⟩
    · have hw : w = b := by
        simpa only [Option.getD_some, recover_endpoint] using
          congrArg (fun x : Option U => x.getD v) hb
      subst b
      exact ⟨a, hab.symm, ha⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [S.endpoint_of_ne h] using S.adj_endpoint hx

private theorem endpoint_inj_at (w : U) : Function.Injective (fun x => S.endpoint x w) :=
  fun a b h => by
    simpa only [recover_endpoint] using congrArg (fun t : Option U => t.getD v) h

/-- A split at an unchanged vertex induces a split of that vertex in the
original graph. The neighbour retraction preserves the two shore sizes. -/
noncomputable def pullbackOther (hn : w ≠ v) (T : Split S.graph (some w)) : Split F w where
  first := {x ∈ F.neighborSet w | S.endpoint x w ∈ T.first}
  subset := fun _ h => h.1
  first_size := by
    have hBij : Set.BijOn (fun x => S.endpoint x w)
        {x ∈ F.neighborSet w | S.endpoint x w ∈ T.first} T.first := by
      refine ⟨fun _ h => h.2, (S.endpoint_inj_at w).injOn, ?_⟩
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (S.adj_at_unchanged hn z).mp (T.subset hz)
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    exact hBij.ncard_eq.symm ▸ T.first_size
  second_size := by
    have hBij : Set.BijOn (fun x => S.endpoint x w)
        (F.neighborSet w \ {x ∈ F.neighborSet w | S.endpoint x w ∈ T.first})
        (S.graph.neighborSet (some w) \ T.first) := by
      refine ⟨?_, (S.endpoint_inj_at w).injOn, ?_⟩
      · intro x hx
        exact ⟨(S.adj_at_unchanged hn _).mpr ⟨x, hx.1, rfl⟩, fun h => hx.2 ⟨hx.1, h⟩⟩
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := (S.adj_at_unchanged hn z).mp hz.1
        exact ⟨x, ⟨hx, fun he => hz.2 he.2⟩, rfl⟩
    exact hBij.ncard_eq.symm ▸ T.second_size

theorem crosses_pullbackOther_iff (hn : w ≠ v) (T : Split S.graph (some w)) (C : F.Subgraph) :
    (S.pullbackOther hn T).Crosses C ↔ T.Crosses (S.lift C) := by
  constructor
  · rintro ⟨a, ha, b, hb, hwa, hwb⟩
    exact ⟨S.endpoint a w, ha.2, S.endpoint b w, fun h => hb ⟨C.adj_sub hwb,h⟩,
      (S.lift_adj_at_unchanged C hn _).mpr ⟨a,hwa,rfl⟩,
      (S.lift_adj_at_unchanged C hn _).mpr ⟨b,hwb,rfl⟩⟩
  · rintro ⟨a, ha, b, hb, hwa, hwb⟩
    obtain ⟨a', ha', rfl⟩ := (S.lift_adj_at_unchanged C hn _).mp hwa
    obtain ⟨b', hb', rfl⟩ := (S.lift_adj_at_unchanged C hn _).mp hwb
    exact ⟨a', ⟨C.adj_sub ha', ha⟩, b', fun h => hb h.2, ha', hb'⟩

private theorem lift_vert_projects (C : F.Subgraph) {z : Option U} (h : z ∈ (S.lift C).verts) :
    z.getD v ∈ C.verts := by
  obtain ⟨⟨a,b⟩, h, rfl⟩ := h
  rw [recover_endpoint]
  exact h.fst_mem

/-- Conformance of the pulled-back split implies conformance of the split
at the unchanged vertex. -/
theorem conforming_of_pullbackOther (hn : w ≠ v) (T : Split S.graph (some w)) {D : Disks F}
    (h : (S.pullbackOther hn T).Conforming D) : T.Conforming (S.disks D) := by
  obtain ⟨C, hC, P, hP, _, hc, hp, honly, he⟩ := h
  have hC' := (S.crosses_pullbackOther_iff hn T C).mp hc
  have hP' := (S.crosses_pullbackOther_iff hn T P).mp hp
  have hInter : (S.lift C).verts ∩ (S.lift P).verts = {some w} := by
    ext z
    constructor
    · intro hz
      have hz' : z.getD v ∈ C.verts ∩ P.verts :=
        ⟨S.lift_vert_projects C hz.1, S.lift_vert_projects P hz.2⟩
      rw [he] at hz'
      cases z with
      | none => exact (hn (Set.mem_singleton_iff.mp hz').symm).elim
      | some z => exact congrArg some (Set.mem_singleton_iff.mp hz')
    · rintro (rfl : z = some w)
      obtain ⟨_, _, _, _, ha, _⟩ := hC'
      obtain ⟨_, _, _, _, hb, _⟩ := hP'
      exact ⟨ha.fst_mem, hb.fst_mem⟩
  have hCP : S.lift C ≠ S.lift P := by
    intro hEq
    obtain ⟨a, _, _, _, ha, _⟩ := hC'
    have hz : a ∈ (S.lift C).verts ∩ (S.lift P).verts := ⟨ha.snd_mem, hEq ▸ ha.snd_mem⟩
    exact ((S.lift C).adj_sub ha).ne (Set.mem_singleton_iff.mp (hInter ▸ hz)).symm
  refine ⟨S.lift C, ⟨C,hC,rfl⟩, S.lift P, ⟨P,hP,rfl⟩, hCP, hC', hP', ?_, hInter⟩
  rintro _ ⟨Q,hQ,rfl⟩ hT
  exact (honly Q hQ ((S.crosses_pullbackOther_iff hn T Q).mpr hT)).imp
    (congrArg S.lift) (congrArg S.lift)

private theorem split_link (S : Split F v) : S.graph.Adj (some v) none :=
  Or.inl (Or.inr ⟨Option.some_ne_none _, Or.inl ⟨rfl,rfl⟩⟩)

private def collapseEarlier (v : U) : Option (Option U) → Option U
  | none => none
  | some z => some (z.getD v)

private theorem collapse_endpoints (hn : w ≠ v) (T : Split S.graph (some w))
    {a b : U} (hab : F.Adj a b) :
    collapseEarlier v (T.endpoint (S.endpoint a b) (S.endpoint b a)) =
      (S.pullbackOther hn T).endpoint a b := by
  classical
  by_cases ha : a = w
  · subst a
    rw [S.endpoint_of_ne hn]
    by_cases hb : S.endpoint b w ∈ T.first
    · rw [T.endpoint_of_first hb, (S.pullbackOther hn T).endpoint_of_first ⟨hab,hb⟩]
      rfl
    · have h : b ∉ (S.pullbackOther hn T).first := fun h => hb h.2
      have he : T.endpoint (some w) (S.endpoint b w) = none :=
        ite_eq_left (And.intro rfl hb)
      have he' : (S.pullbackOther hn T).endpoint w b = none :=
        ite_eq_left (And.intro rfl h)
      rw [he, he']
      rfl
  · have hnot : S.endpoint a b ≠ some w := by
      intro h
      have he := congrArg (fun x : Option U => x.getD v) h
      exact ha (by simpa only [recover_endpoint, Option.getD_some] using he)
    rw [T.endpoint_of_ne hnot, (S.pullbackOther hn T).endpoint_of_ne ha]
    change some ((S.endpoint a b).getD v) = some a
    rw [recover_endpoint]

private theorem connected_pair {X : Type} {H : SimpleGraph X} {x y : X} (h : H.Adj x y) :
    (H.induce ({x,y} : Set X)).Connected := by
  have hs : ({x,y} : Set X) = {x} ∪ {y} := by ext; simp [or_comm]
  rw [hs]
  exact connected_induce_union (by simp) (by simp) rfl rfl h

/-- The two splits may be performed in the opposite order for extracting
the second split as a minor. Contract the edge introduced by the earlier
split while retaining the two vertices of the later split. -/
theorem pullbackOther_isMinor (hn : w ≠ v) (T : Split S.graph (some w)) :
    IsMinor (S.pullbackOther hn T).graph T.graph := by
  classical
  let q := collapseEarlier v
  let bag (i : Option U) := {z | q z = i}
  have hlink : T.graph.Adj (some (some v)) (some none) := by
    simpa only [T.endpoint_of_ne (show some v ≠ some w from fun h => hn (Option.some.inj h).symm),
      T.endpoint_of_ne (show none ≠ some w from fun h => Option.some_ne_none _ h.symm)] using T.adj_endpoint S.split_link
  have hNone : bag none = {none} := by
    ext z
    cases z with
    | none => simp [bag,q,collapseEarlier]
    | some z => cases z <;> simp [bag,q,collapseEarlier]
  have hSome i : bag (some i) = if i = v then {some none,some (some i)} else {some (some i)} := by
    ext z
    by_cases h : i = v
    · subst i
      cases z with
      | none => simp [bag,q,collapseEarlier]
      | some z => cases z <;> simp [bag,q,collapseEarlier]
    · cases z with
      | none => simp [bag,q,collapseEarlier,h]
      | some z => cases z <;> simp [bag,q,collapseEarlier,h,Ne.symm h]
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · intro i
    cases i with
    | none => rw [hNone]; simp
    | some i =>
      by_cases h : i = v
      · subst i
        rw [hSome, ite_eq_left (Eq.refl v)]
        exact connected_pair hlink.symm
      · rw [hSome, ite_eq_right h]
        simp
  · intro i j h
    exact Set.disjoint_left.mpr (fun _ hi hj => h (hi.symm.trans hj))
  · intro i j h
    rcases h with (h | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_, ⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩⟩
    · exact h.elim
    · exact ⟨some (some w), rfl, none, rfl, T.split_link⟩
    · exact ⟨none, rfl, some (some w), rfl, T.split_link.symm⟩
    · exact ⟨T.endpoint (S.endpoint a b) (S.endpoint b a), S.collapse_endpoints hn T hab,
        T.endpoint (S.endpoint b a) (S.endpoint a b), S.collapse_endpoints hn T hab.symm,
        T.adj_endpoint (S.adj_endpoint hab)⟩
    · exact ⟨T.endpoint (S.endpoint b a) (S.endpoint a b), S.collapse_endpoints hn T hab.symm,
        T.endpoint (S.endpoint a b) (S.endpoint b a), S.collapse_endpoints hn T hab,
        (T.adj_endpoint (S.adj_endpoint hab)).symm⟩

/-- A nonconforming split at an unchanged vertex descends to a
nonconforming split of the original graph. -/
theorem enlargement_of_nonconforming_other (hn : w ≠ v) (T : Split S.graph (some w)) {D : Disks F}
    (hT : ¬ T.Conforming (S.disks D)) :
    ∃ R : Split F w, Enlargement D R.graph ∧ IsMinor R.graph T.graph :=
  ⟨S.pullbackOther hn T, .split _ _ (fun h => hT (S.conforming_of_pullbackOther hn T h)),
    S.pullbackOther_isMinor hn T⟩

end Paper2.Surfaces.HegdeThomas.Split
