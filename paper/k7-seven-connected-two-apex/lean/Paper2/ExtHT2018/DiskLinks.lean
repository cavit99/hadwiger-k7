module

public import Paper2.ExtHT2018.SplitMate

/-! Connected links of disk sectors survive vertex splitting. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

/-- Two neighbours are joined in the link when they are precisely the
two neighbours at the vertex in one of its disks. -/
def diskLink (D : Disks F) (v : U) : SimpleGraph (F.neighborSet v) where
  Adj x y := x ≠ y ∧ ∃ C ∈ D, ∀ z, C.Adj v z ↔ z = x.val ∨ z = y.val
  symm.symm := by
    rintro _ _ ⟨h,C,hC,hz⟩
    exact ⟨h.symm,C,hC,fun z => (hz z).trans or_comm⟩
  loopless.irrefl := fun _ h => h.1 rfl

private theorem connected_of_projection {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y}
    (hG : G.Connected) (f : X → Y) (hs : Function.Surjective f)
    (h : ∀ ⦃a b⦄, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b)) : H.Connected := by
  have reach {a b : X} (p : G.Walk a b) : H.Reachable (f a) (f b) := by
    induction p with
    | nil => exact Reachable.rfl
    | cons ha p ih =>
      rcases h ha with he | ha
      · exact he.symm ▸ ih
      · exact ha.reachable.trans ih
  rw [SimpleGraph.connected_iff] at hG ⊢
  refine ⟨?_, hG.2.map f⟩
  intro a b
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨y,rfl⟩ := hs b
  obtain ⟨p⟩ := hG.1 x y
  exact reach p

namespace Split

variable {v : U} (S : Split F v)

private theorem getD_endpoint (a b : U) : (S.endpoint a b).getD v = a := by
  classical
  by_cases h : a = v ∧ b ∉ S.first <;> simp [Split.endpoint,h]

theorem lift_first_adj (C : F.Subgraph) (x : U) :
    (S.lift C).Adj (some v) (some x) ↔ C.Adj v x ∧ x ∈ S.first := by
  constructor
  · rintro (⟨a,b,hab,he,he'⟩ | ⟨_,h⟩)
    · have ha : v = a := by
        simpa only [Option.getD_some, getD_endpoint] using congrArg (fun z : Option U => z.getD v) he
      have hb : x = b := by
        simpa only [Option.getD_some, getD_endpoint] using congrArg (fun z : Option U => z.getD v) he'
      subst a
      subst b
      refine ⟨hab, ?_⟩
      by_contra hn
      simp [Split.endpoint, hn] at he
    · rcases h with h | ⟨_, (⟨_,h⟩ | ⟨h,_⟩)⟩
      · exact h.elim
      · exact (Option.some_ne_none _ h).elim
      · exact (Option.some_ne_none _ ‹some v = (none : Option U)›).elim
  · rintro ⟨h, hx⟩
    simpa only [S.endpoint_of_first hx, S.endpoint_of_ne (C.adj_sub h).ne.symm] using S.lift_adj_of_adj C h

theorem lift_first_mate (C : F.Subgraph) :
    (S.lift C).Adj (some v) none ↔ S.Crosses C := by
  constructor
  · rintro (⟨a,b,hab,ha,hb⟩ | ⟨h,_⟩)
    · have ha' : v = a := by
        simpa only [Option.getD_some, getD_endpoint] using congrArg (fun z : Option U => z.getD v) ha
      have hb' : v = b := by
        simpa only [Option.getD_none, getD_endpoint] using congrArg (fun z : Option U => z.getD v) hb
      exact ((C.adj_sub hab).ne (ha'.symm.trans hb')).elim
    · exact h
  · exact fun h => Or.inr ⟨h, Or.inr ⟨Option.some_ne_none _, Or.inl ⟨rfl,rfl⟩⟩⟩

theorem first_mate_adj : S.graph.Adj (some v) none :=
  Or.inl (Or.inr ⟨Option.some_ne_none _, Or.inl ⟨rfl,rfl⟩⟩)

theorem diskLink_preserved_first [Finite U] {D : Disks F} (hD : (diskLink D v).Connected) :
    (diskLink (S.disks D) (some v)).Connected := by
  classical
  let f (a : F.neighborSet v) : S.graph.neighborSet (some v) :=
    if h : a.val ∈ S.first then ⟨some a.val,S.first_edge h⟩ else ⟨none,S.first_mate_adj⟩
  have hsome {a : F.neighborSet v} (h : a.val ∈ S.first) : (f a).val = some a.val := by simp [f,h]
  have hnone {a : F.neighborSet v} (h : a.val ∉ S.first) : (f a).val = none := by simp [f,h]
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨x,hx⟩ := x
    cases x with
    | none =>
      obtain ⟨a,ha⟩ := (Set.ncard_pos (s := F.neighborSet v \ S.first)).mp (show 0 < (F.neighborSet v \ S.first).ncard by
        have := S.second_size; omega)
      exact ⟨⟨a,ha.1⟩,Subtype.ext (hnone ha.2)⟩
    | some x =>
      have hx' := S.first_edge_iff.mp hx
      exact ⟨⟨x,S.subset hx'⟩, Subtype.ext (hsome hx')⟩
  apply connected_of_projection hD f hs
  intro a b h
  by_cases hne : f a = f b
  · exact Or.inl hne
  · right
    obtain ⟨_,C,hC,hAdj⟩ := h
    refine ⟨hne,S.lift C,⟨C,hC,rfl⟩,fun z => ?_⟩
    have hkeep : a.val ∈ S.first ∨ b.val ∈ S.first := by
      by_contra! h
      exact hne (Subtype.ext ((hnone h.1).trans (hnone h.2).symm))
    cases z with
    | none =>
      rw [S.lift_first_mate C, S.crosses_iff_of_sector hAdj]
      by_cases ha : a.val ∈ S.first <;> by_cases hb : b.val ∈ S.first
      · simp [ha,hb,hsome ha,hsome hb]
      · simp [ha,hb,hsome ha,hnone hb]
      · simp [ha,hb,hnone ha,hsome hb]
      · exact (hkeep.elim ha hb).elim
    | some z =>
      rw [S.lift_first_adj C z, hAdj z]
      by_cases ha : a.val ∈ S.first <;> by_cases hb : b.val ∈ S.first
      · simp [hsome ha,hsome hb]
        rintro (rfl | rfl)
        · exact ha
        · exact hb
      · simp [hsome ha,hnone hb]
        exact ⟨fun h => h.1.resolve_right (fun he => hb (he ▸ h.2)),fun he => ⟨Or.inl he,he.symm ▸ ha⟩⟩
      · simp [hnone ha,hsome hb]
        exact ⟨fun h => h.1.resolve_left (fun he => ha (he ▸ h.2)),fun he => ⟨Or.inr he,he.symm ▸ hb⟩⟩
      · exact (hkeep.elim ha hb).elim

theorem diskLink_preserved_other {D : Disks F} {w : U} (h : w ≠ v) (hD : (diskLink D w).Connected) :
    (diskLink (S.disks D) (some w)).Connected := by
  let f (a : F.neighborSet w) : S.graph.neighborSet (some w) :=
    ⟨S.endpoint a.val w, (S.adj_at_unchanged h _).mpr ⟨a.val,a.property,rfl⟩⟩
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,hx,he⟩ := (S.adj_at_unchanged h z.val).mp z.property
    exact ⟨⟨x,hx⟩,Subtype.ext he.symm⟩
  apply connected_of_projection hD f hs
  intro a b ⟨_,C,hC,hAdj⟩
  by_cases he : f a = f b
  · exact Or.inl he
  · refine Or.inr ⟨he,S.lift C,⟨C,hC,rfl⟩,fun z => ?_⟩
    rw [S.lift_adj_at_unchanged C h]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((hAdj x).mp hx).imp (fun e => congrArg (fun z => S.endpoint z w) e)
        (fun e => congrArg (fun z => S.endpoint z w) e)
    · rintro (rfl | rfl)
      · exact ⟨a.val,(hAdj a.val).mpr (Or.inl rfl),rfl⟩
      · exact ⟨b.val,(hAdj b.val).mpr (Or.inr rfl),rfl⟩

theorem diskLink_preserved_mate [Finite U] {D : Disks F} (hD : (diskLink D v).Connected) :
    (diskLink (S.disks D) none).Connected := by
  classical
  let e := Equiv.swap (none : Option U) (some v)
  have hmap {x : Option U} : S.flip.graph.Adj (some v) x ↔ S.graph.Adj none (e x) := by
    simpa only [e,Equiv.swap_apply_right] using S.flip_adj_iff (some v) x
  have hE (x : Option U) : e (e x) = x := Equiv.swap_apply_self _ _ _
  let f (a : S.flip.graph.neighborSet (some v)) : S.graph.neighborSet none := ⟨e a.val,hmap.mp a.property⟩
  have hs : Function.Surjective f := by
    intro x
    have hx : S.flip.graph.Adj (some v) (e x.val) := hmap.mpr (by
      rw [hE]
      exact x.property)
    exact ⟨⟨e x.val,hx⟩,Subtype.ext (hE x.val)⟩
  apply connected_of_projection (S.flip.diskLink_preserved_first hD) f hs
  intro a b ⟨hne,_,⟨C,hC,rfl⟩,hAdj⟩
  refine Or.inr ⟨fun he => hne (Subtype.ext (e.injective (congrArg Subtype.val he))),
    S.lift C,⟨C,hC,rfl⟩,fun z => ?_⟩
  have hLift {x : Option U} : (S.flip.lift C).Adj (some v) x ↔ (S.lift C).Adj none (e x) := by
    simpa only [e,Equiv.swap_apply_right] using S.flip_lift_adj_iff C (a := some v) (b := x)
  have hh : (S.lift C).Adj none z ↔ e z = a.val ∨ e z = b.val := by
    simpa only [hE] using (hLift (x := e z)).symm.trans (hAdj (e z))
  refine hh.trans ⟨?_,?_⟩
  · rintro (ha | hb)
    · exact Or.inl ((hE z).symm.trans (congrArg e ha))
    · exact Or.inr ((hE z).symm.trans (congrArg e hb))
  · rintro (ha | hb)
    · exact Or.inl ((congrArg e ha).trans (hE a.val))
    · exact Or.inr ((congrArg e hb).trans (hE b.val))

/-- Connected disk links are preserved by a split, including both
copies of the split vertex. -/
theorem connected_diskLinks_of_split [Finite U] {D : Disks F} (hD : ∀ w, (diskLink D w).Connected) :
    ∀ w, (diskLink (S.disks D) w).Connected := by
  intro w
  cases w with
  | none => exact S.diskLink_preserved_mate (hD v)
  | some w =>
    by_cases he : w = v
    · subst w
      exact S.diskLink_preserved_first (hD v)
    · exact S.diskLink_preserved_other he (hD w)

end Split

end Paper2.Surfaces.HegdeThomas
