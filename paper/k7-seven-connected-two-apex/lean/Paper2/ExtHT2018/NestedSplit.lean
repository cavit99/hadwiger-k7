module

public import Paper2.ExtHT2018.DiskLinks

/-! Descending a split inside a previously split Klein-mesh vertex. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Split

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {v : U} (S : Split F v) (T : Split S.graph (some v))

private theorem recovers (x y : U) : (S.endpoint x y).getD v = x := by
  classical
  by_cases h : x = v ∧ y ∉ S.first <;> simp [Split.endpoint, h]

private theorem lift_mate_mem (C : F.Subgraph) (h : none ∈ (S.lift C).verts) :
    ∃ b ∉ S.first, C.Adj v b := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := h
  change S.endpoint a b = none at he
  by_cases ha : a = v
  · subst a
    have hn : b ∉ S.first := by
      intro hb
      rw [S.endpoint_of_first hb] at he
      exact Option.some_ne_none _ he
    exact ⟨b, hn, hab⟩
  · rw [S.endpoint_of_ne ha] at he
    exact (Option.some_ne_none _ he).elim

private theorem lift_mem_projects (C : F.Subgraph) {x : Option (U)}
    (h : x ∈ (S.lift C).verts) : x.getD v ∈ C.verts := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := h
  rw [recovers]
  exact hab.fst_mem

theorem nested_subset {x : U} (h : some x ∈ T.first) : x ∈ S.first :=
  S.first_edge_iff.mp (T.subset h)

/-- Pull the second split back to the original vertex. The mate remains
on the second side, so each neighbour on the first side has its original
label. -/
noncomputable def nestedPullback [Finite U] (ht : none ∉ T.first) : Split F v where
  first := {x | some x ∈ T.first}
  subset := fun _ h => S.subset (nested_subset S T h)
  first_size := by
    have he : some '' {x | some x ∈ T.first} = T.first := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro hz
        cases z with
        | none => exact (ht hz).elim
        | some z => exact ⟨z,hz,rfl⟩
    have h := T.first_size
    rw [← he, ncard_image_of_injective _ (Option.some_injective (U))] at h
    exact h
  second_size := S.second_size.trans (Set.ncard_le_ncard
    (fun _ hx => ⟨hx.1, fun h => hx.2 (nested_subset S T h)⟩))

private theorem nested_proper [Finite U] (ht : none ∉ T.first) :
    ∃ x ∈ S.first, x ∉ (nestedPullback S T ht).first := by
  have h := T.second_size
  have hn : ¬ S.graph.neighborSet (some v) \ T.first ⊆ ({none} : Set _) := by
    intro hs
    have hd := h.trans (Set.ncard_le_ncard hs)
    rw [Set.ncard_singleton] at hd
    omega
  obtain ⟨z,hz,hne⟩ := Set.not_subset.mp hn
  cases z with
  | none => exact (hne rfl).elim
  | some x => exact ⟨x, S.first_edge_iff.mp hz.1, hz.2⟩

private theorem nested_crosses_iff [Finite U] (ht : none ∉ T.first) (C : F.Subgraph) :
    (nestedPullback S T ht).Crosses C ↔ T.Crosses (S.lift C) := by
  constructor
  · rintro ⟨a,ha,b,hb,hwa,hwb⟩
    have hsa := nested_subset S T ha
    have hw₁ := (S.lift_first_adj C a).mpr ⟨hwa,hsa⟩
    by_cases hs : b ∈ S.first
    · exact ⟨some a,ha,some b,hb,hw₁,(S.lift_first_adj C b).mpr ⟨hwb,hs⟩⟩
    · exact ⟨some a,ha,none,ht,hw₁,(S.lift_first_mate C).mpr ⟨a,hsa,b,hs,hwa,hwb⟩⟩
  · rintro ⟨a,ha,b,hb,hwa,hwb⟩
    cases a with
    | none => exact (ht ha).elim
    | some a =>
      obtain ⟨hwa',hsa⟩ := (S.lift_first_adj C a).mp hwa
      cases b with
      | none =>
        obtain ⟨_,_,b,hs,_,hwb'⟩ := (S.lift_first_mate C).mp hwb
        exact ⟨a,ha,b,fun h => hs (nested_subset S T h),hwa',hwb'⟩
      | some b => exact ⟨a,ha,b,hb,hwa',(S.lift_first_adj C b).mp hwb |>.1⟩

private theorem nested_cuts_differ [Finite U] (ht : none ∉ T.first) {D : Disks F}
    (hD : (diskLink D v).Connected)
    (hEq : ∀ C ∈ D, S.Crosses C ↔ (nestedPullback S T ht).Crosses C) : False := by
  classical
  let R := nestedPullback S T ht
  let mid : Set (F.neighborSet v) := {x | x.val ∈ S.first ∧ x.val ∉ R.first}
  have hle : R.first ⊆ S.first := fun _ h => nested_subset S T h
  have stay {x y : F.neighborSet v} (hxy : (diskLink D v).Adj x y)
      (hx : x ∈ mid) : y ∈ mid := by
    obtain ⟨_,C,hC,hAdj⟩ := hxy
    have hS := S.crosses_iff_of_sector hAdj
    have hR := R.crosses_iff_of_sector hAdj
    have he := hS.symm.trans ((hEq C hC).trans hR)
    change x.val ∈ S.first ∧ x.val ∉ R.first at hx
    change y.val ∈ S.first ∧ y.val ∉ R.first
    constructor
    · by_contra hn
      have hc := he.mp (Or.inl ⟨hx.1,hn⟩)
      exact hc.elim (fun h => hx.2 h.1) (fun h => hn (hle h.1))
    · intro h
      have hc := he.mpr (Or.inr ⟨h,hx.2⟩)
      exact hc.elim (fun he => he.2 (hle h)) (fun he => he.2 hx.1)
  have keep {x y : F.neighborSet v} (p : (diskLink D v).Walk x y)
      (h : x ∈ mid) : y ∈ mid := by
    induction p with
    | nil => exact h
    | cons e p ih => exact ih (stay e h)
  obtain ⟨a,ha,har⟩ := nested_proper S T ht
  obtain ⟨b,hb⟩ := ((Set.ncard_pos (s := R.first)).mp (show 0 < R.first.ncard by
    have := R.first_size; omega))
  obtain ⟨p⟩ := hD ⟨a, S.subset ha⟩ ⟨b, R.subset hb⟩
  exact (keep p ⟨ha,har⟩).2 hb

/-- A nested split of the fixed mesh is conforming if its pullback is
conforming and the earlier split was conforming. -/
theorem conforming_of_nestedPullback [Finite U] (ht : none ∉ T.first) {D : Disks F}
    (hD : (diskLink D v).Connected) (hS : S.Conforming D)
    (hR : (nestedPullback S T ht).Conforming D) : T.Conforming (S.disks D) := by
  obtain ⟨C,hC,P,hP,hCP,hc,hp,honly,hInt⟩ := hR
  have hct := (nested_crosses_iff S T ht C).mp hc
  have hpt := (nested_crosses_iff S T ht P).mp hp
  have hNot : ¬ (none ∈ (S.lift C).verts ∧ none ∈ (S.lift P).verts) := by
    intro ⟨hcn,hpn⟩
    have cross {Q : F.Subgraph} (hQ : (nestedPullback S T ht).Crosses Q)
        (hn : none ∈ (S.lift Q).verts) : S.Crosses Q := by
      obtain ⟨a, ha, _, _, hqa, _⟩ := hQ
      obtain ⟨b, hb, hqb⟩ := lift_mate_mem S Q hn
      exact ⟨a, nested_subset S T ha, b, hb, hqa, hqb⟩
    have hcs := cross hc hcn
    have hps := cross hp hpn
    obtain ⟨A,hA,B,hB,hAB,_,_,hSonly,_⟩ := hS
    apply nested_cuts_differ S T ht hD
    intro Q hQ
    have hOnlyS : ∀ Q ∈ D, S.Crosses Q → Q = C ∨ Q = P := by
      have h₁ := hSonly C hC hcs
      have h₂ := hSonly P hP hps
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact (hCP rfl).elim
      · exact hSonly
      · exact fun Q hQ h => (hSonly Q hQ h).symm
      · exact (hCP rfl).elim
    exact ⟨fun h => (hOnlyS Q hQ h).elim (fun he => he ▸ hc) (fun he => he ▸ hp),
      fun h => (honly Q hQ h).elim (fun he => he ▸ hcs) (fun he => he ▸ hps)⟩
  have hIntersection : (S.lift C).verts ∩ (S.lift P).verts = {some v} := by
    ext z
    constructor
    · intro hz
      cases z with
      | none => exact (hNot hz).elim
      | some x =>
        have hx : x ∈ C.verts ∩ P.verts := ⟨lift_mem_projects S C hz.1, lift_mem_projects S P hz.2⟩
        rw [hInt] at hx
        exact congrArg some (Set.mem_singleton_iff.mp hx)
    · rintro (rfl : z = some v)
      obtain ⟨_,_,_,_,hC',_⟩ := hct
      obtain ⟨_,_,_,_,hP',_⟩ := hpt
      exact ⟨hC'.fst_mem,hP'.fst_mem⟩
  have hn : S.lift C ≠ S.lift P := by
    intro he
    obtain ⟨x,_,_,_,hx,_⟩ := hct
    have hh : x ∈ (S.lift C).verts ∩ (S.lift P).verts := ⟨hx.snd_mem, he ▸ hx.snd_mem⟩
    rw [hIntersection] at hh
    exact ((S.lift C).adj_sub hx).ne (Set.mem_singleton_iff.mp hh).symm
  refine ⟨_,⟨C,hC,rfl⟩,_,⟨P,hP,rfl⟩,hn,hct,hpt,?_ ,hIntersection⟩
  rintro _ ⟨Q,hQ,rfl⟩ h
  exact (honly Q hQ ((nested_crosses_iff S T ht Q).mpr h)).imp (congrArg _) (congrArg _)

private theorem nested_mate_adj : S.graph.Adj (some v) none :=
  Or.inl (Or.inr ⟨Option.some_ne_none _, Or.inl ⟨rfl,rfl⟩⟩)

private theorem nested_endpoint_none {X : Type} {H : SimpleGraph X} {v : X}
    (S : Split H v) {b : X} (hb : b ∉ S.first) : S.endpoint v b = none := by
  classical
  exact ite_eq_left ⟨rfl,hb⟩

private def nestedCollapse {U : Type} : Option (Option (U)) → Option (U)
  | some (some x) => some x
  | _ => none

private theorem nested_endpoints [Finite U] (ht : none ∉ T.first) {x y : U}
    (h : F.Adj x y) :
    nestedCollapse (T.endpoint (S.endpoint x y) (S.endpoint y x)) =
      (nestedPullback S T ht).endpoint x y := by
  classical
  by_cases hx : x = v
  · subst x
    rw [S.endpoint_of_ne h.ne.symm]
    by_cases hy : y ∈ S.first
    · rw [S.endpoint_of_first hy]
      by_cases ht' : some y ∈ T.first
      · rw [T.endpoint_of_first ht', (nestedPullback S T ht).endpoint_of_first ht']
        rfl
      · rw [nested_endpoint_none T ht', nested_endpoint_none (nestedPullback S T ht) ht']
        rfl
    · rw [nested_endpoint_none S hy,
        T.endpoint_of_ne (show none ≠ some v from fun h => Option.some_ne_none _ h.symm),
        nested_endpoint_none (nestedPullback S T ht) (fun h => hy (nested_subset S T h))]
      rfl
  · rw [S.endpoint_of_ne hx, T.endpoint_of_ne (fun h => hx (Option.some.inj h)),
      (nestedPullback S T ht).endpoint_of_ne hx]
    rfl

/-- Contract the edge from the mate to the second side of a nested split,
keeping the remote side and every other original vertex. -/
theorem nestedPullback_isMinor [Finite U] (ht : none ∉ T.first) :
    IsMinor (nestedPullback S T ht).graph T.graph := by
  classical
  let bag (i : Option (U)) := {z | nestedCollapse z = i}
  have hNone : bag none = {none,some none} := by
    ext z
    cases z with
    | none => simp [bag,nestedCollapse]
    | some z => cases z <;> simp [bag,nestedCollapse]
  have hSome i : bag (some i) = {some (some i)} := by
    ext z
    cases z with
    | none => simp [bag,nestedCollapse]
    | some z => cases z <;> simp [bag,nestedCollapse]
  have hLink : T.graph.Adj none (some none) := by
    simpa only [nested_endpoint_none T ht, T.endpoint_of_ne
      (show none ≠ some v from fun h => Option.some_ne_none _ h.symm)]
      using T.adj_endpoint (nested_mate_adj S)
  have hTlink : T.graph.Adj (some (some v)) none :=
    Or.inl (Or.inr ⟨Option.some_ne_none _, Or.inl ⟨rfl,rfl⟩⟩)
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · intro i
    cases i with
    | some i => rw [hSome]; simp
    | none =>
      rw [hNone, show ({none, some none} : Set (Option (Option (U)))) =
        {none} ∪ {some none} by ext; simp [or_comm]]
      exact connected_induce_union (by simp) (by simp) rfl rfl hLink
  · intro i j h
    exact Set.disjoint_left.mpr (fun _ hi hj => h (hi.symm.trans hj))
  · intro i j h
    rcases h with (h | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_, ⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩⟩
    · exact h.elim
    · exact ⟨some (some v), rfl, none, rfl, hTlink⟩
    · exact ⟨none, rfl, some (some v), rfl, hTlink.symm⟩
    · exact ⟨_, nested_endpoints S T ht hab, _, nested_endpoints S T ht hab.symm,
        T.adj_endpoint (S.adj_endpoint hab)⟩
    · exact ⟨_, nested_endpoints S T ht hab.symm, _, nested_endpoints S T ht hab,
        (T.adj_endpoint (S.adj_endpoint hab)).symm⟩

end Paper2.Surfaces.HegdeThomas.Split
