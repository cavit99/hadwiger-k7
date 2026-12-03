module

public import Paper2.Surfaces.ArcDrawing
public import Paper2.Surfaces.RobustMesh

/-! Produce compact minor templates directly from finite embedded graphs. -/

public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Topology

namespace ArcLayout

variable {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
  (A : ArcLayout s (fun (v : V) (e : G.edgeSet) => v ∈ e.val))

private noncomputable def lo : unitInterval := ⟨1/3, by norm_num, by norm_num⟩
private noncomputable def hi : unitInterval := ⟨2/3, by norm_num, by norm_num⟩

private theorem lo_mem : lo ∈ arcInterior := by
  change (0 : ℝ) < 1/3 ∧ 1/3 < 1
  norm_num

private theorem hi_mem : hi ∈ arcInterior := by
  change (0 : ℝ) < 2/3 ∧ 2/3 < 1
  norm_num

private theorem lo_lt_hi : lo < hi := by
  change (1/3 : ℝ) < 2/3
  norm_num

private theorem ends_ne (e : G.edgeSet) : A.first e ≠ A.last e := by
  intro he
  exact zero_ne_one (A.injective e ((A.at_first e).trans
    ((congrArg A.point he).trans (A.at_last e).symm)))

private noncomputable def endPiece (v : V) (e : G.edgeSet) : Set s.Space := by
  classical
  exact if v = A.first e then A.arc e '' Icc 0 lo
    else if v = A.last e then A.arc e '' Icc hi 1 else {A.point v}

private noncomputable def piece (v : V) (e : Option G.edgeSet) : Set s.Space :=
  e.elim {A.point v} (A.endPiece v)

private noncomputable def star (v : V) : Set s.Space := ⋃ e, A.piece v e

private theorem piece_first (v : V) (e : G.edgeSet) (h : v = A.first e) :
    A.piece v (some e) = A.arc e '' Icc 0 lo := by
  classical
  simp only [piece, Option.elim_some, endPiece, ite_eq_left h]

private theorem piece_last (v : V) (e : G.edgeSet) (h : v = A.last e) :
    A.piece v (some e) = A.arc e '' Icc hi 1 := by
  classical
  have hn : v ≠ A.first e := fun he => A.ends_ne e (he.symm.trans h)
  simp only [piece, Option.elim_some, endPiece, ite_eq_right hn, ite_eq_left h]

private theorem piece_point (v : V) (e : Option G.edgeSet) : A.point v ∈ A.piece v e := by
  cases e with
  | none => exact rfl
  | some e =>
    classical
    by_cases h : v = A.first e
    · rw [A.piece_first v e h]
      exact ⟨0, ⟨le_rfl, lo.property.1⟩, (A.at_first e).trans (congrArg A.point h).symm⟩
    · by_cases h' : v = A.last e
      · rw [A.piece_last v e h']
        exact ⟨1, ⟨hi.property.2, le_rfl⟩, (A.at_last e).trans (congrArg A.point h').symm⟩
      · simp [piece,endPiece,h,h']

private theorem piece_connected (v : V) (e : Option G.edgeSet) :
    IsConnected (A.piece v e) ∧ IsCompact (A.piece v e) := by
  cases e with
  | none => exact ⟨isConnected_singleton, isCompact_singleton⟩
  | some e =>
    classical
    have image {a b : unitInterval} (h : a ≤ b) :
        IsConnected (A.arc e '' Icc a b) ∧ IsCompact (A.arc e '' Icc a b) :=
      ⟨(isConnected_Icc h).image _ (A.continuous e).continuousOn,
        isCompact_Icc.image (A.continuous e)⟩
    by_cases h : v = A.first e
    · rw [A.piece_first v e h]
      exact image (a := 0) (b := lo) lo.property.1
    · by_cases h' : v = A.last e
      · rw [A.piece_last v e h']
        exact image (a := hi) (b := 1) hi.property.2
      · simp [piece,endPiece,h,h',isConnected_singleton]

private theorem star_connected [Finite G.edgeSet] (v : V) :
    IsConnected (A.star v) ∧ IsCompact (A.star v) := by
  refine ⟨IsConnected.iUnion_of_reflTransGen (fun e => (A.piece_connected v e).1)
    (fun e f => .single ⟨A.point v, A.piece_point v e, A.piece_point v f⟩), ?_⟩
  exact isCompact_iUnion (fun e => (A.piece_connected v e).2)

private theorem star_cases {v : V} {x : s.Space} (hx : x ∈ A.star v) :
    x = A.point v ∨ ∃ (e : G.edgeSet) (t : unitInterval), t ∈ arcInterior ∧ A.arc e t = x ∧
      (v = A.first e ∧ t ≤ lo ∨ v = A.last e ∧ hi ≤ t) := by
  classical
  obtain ⟨e, he⟩ := mem_iUnion.mp hx
  cases e with
  | none => exact Or.inl he
  | some e =>
    by_cases h : v = A.first e
    · rw [A.piece_first _ _ h] at he
      obtain ⟨t, ht, rfl⟩ := he
      rcases endpoint_or_interior t with rfl | rfl | hmid
      · exact Or.inl (h.symm ▸ A.at_first e)
      · exact ((lo_mem.2.not_ge) ht.2).elim
      · exact Or.inr ⟨e,t,hmid,rfl,Or.inl ⟨h,ht.2⟩⟩
    · by_cases h' : v = A.last e
      · rw [A.piece_last _ _ h'] at he
        obtain ⟨t, ht, rfl⟩ := he
        rcases endpoint_or_interior t with rfl | rfl | hmid
        · exact ((hi_mem.1.not_ge) ht.1).elim
        · exact Or.inl (h'.symm ▸ A.at_last e)
        · exact Or.inr ⟨e,t,hmid,rfl,Or.inr ⟨h',ht.1⟩⟩
      · exact Or.inl (by simpa [piece,endPiece,h,h'] using he)

private theorem star_disjoint : Pairwise fun v w => Disjoint (A.star v) (A.star w) := by
  intro v w hvw
  refine Set.disjoint_left.2 ?_
  intro x hx hy
  rcases A.star_cases hx with he | ⟨e,t,ht,he,hv⟩ <;>
    rcases A.star_cases hy with hf | ⟨f,r,hr,hf,hw⟩
  · exact hvw (A.point.injective (he.symm.trans hf))
  · exact Set.disjoint_left.mp (A.avoids_vertices f) ⟨r,hr,hf⟩ ⟨v,he.symm⟩
  · exact Set.disjoint_left.mp (A.avoids_vertices e) ⟨t,ht,he⟩ ⟨w,hf.symm⟩
  · by_cases hef : e = f
    · subst f
      have htr := A.injective e (he.trans hf.symm)
      subst r
      rcases hv with ⟨hv,hvt⟩ | ⟨hv,hvt⟩ <;> rcases hw with ⟨hw,hwt⟩ | ⟨hw,hwt⟩
      · exact hvw (hv.trans hw.symm)
      · exact lo_lt_hi.not_ge (hwt.trans hvt)
      · exact lo_lt_hi.not_ge (hvt.trans hwt)
      · exact hvw (hv.trans hw.symm)
    · exact Set.disjoint_left.mp (A.disjoint hef) ⟨t,ht,he⟩ ⟨r,hr,hf⟩

private theorem middle_is_open (e : G.edgeSet) : A.arc e '' Icc lo hi ⊆ A.openEdge e := by
  apply image_mono
  rintro t ⟨ht₁,ht₂⟩
  change lo.val ≤ t.val at ht₁
  change t.val ≤ hi.val at ht₂
  exact ⟨lo_mem.1.trans_le ht₁, ht₂.trans_lt hi_mem.2⟩

private theorem mid_meets_star (e : G.edgeSet) {v : V} (hv : v ∈ e.val) :
    (A.star v ∩ (A.arc e '' Icc lo hi)).Nonempty := by
  classical
  rcases (A.incident v e).mp hv with h | h
  · refine ⟨A.arc e lo, mem_iUnion.mpr ⟨some e, ?_⟩, lo, ⟨le_rfl, lo_lt_hi.le⟩, rfl⟩
    rw [A.piece_first _ _ h]
    exact ⟨lo, ⟨lo.property.1, le_rfl⟩, rfl⟩
  · refine ⟨A.arc e hi, mem_iUnion.mpr ⟨some e, ?_⟩, hi, ⟨lo_lt_hi.le, le_rfl⟩, rfl⟩
    rw [A.piece_last _ _ h]
    exact ⟨hi, ⟨le_rfl, hi.property.2⟩, rfl⟩

/-- Trim each edge at one third and two thirds. The end pieces form
connected vertex stars and the middle arcs supply the contacts. -/
noncomputable def compactTemplate [Finite V] [LinearOrder V] : CompactTemplate G s.Space := by
  classical
  let lead (u v : V) : Set s.Space :=
    if h : G.Adj u v then A.arc ⟨s(u,v),h⟩ '' Icc lo hi else ∅
  refine {
    support := A.support
    compact := (finite_range A.point).isCompact.union
      (isCompact_iUnion fun e => isCompact_range (A.continuous e))
    disc := A.star
    lead := lead
    disc_connected := A.star_connected
    lead_connected := ?_
    disc_disjoint := A.star_disjoint
    lead_clean := ?_
    leads_disjoint := ?_
    disc_in_support := ?_
    lead_in_support := ?_ }
  · intro u v _ h
    let e : G.edgeSet := ⟨s(u,v),h⟩
    change IsConnected (lead u v) ∧ _
    rw [show lead u v = A.arc e '' Icc lo hi by simp [lead,h,e]]
    exact ⟨(isConnected_Icc lo_lt_hi.le).image _ (A.continuous e).continuousOn,
      isCompact_Icc.image (A.continuous e), A.mid_meets_star e (Sym2.mem_mk_left ..),
      A.mid_meets_star e (Sym2.mem_mk_right ..)⟩
  · intro u v _ h k hki hkj
    let e : G.edgeSet := ⟨s(u,v),h⟩
    change Disjoint (lead u v) (A.star k)
    rw [show lead u v = A.arc e '' Icc lo hi by simp [lead,h,e]]
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    have hxe := A.middle_is_open e hx
    rcases A.star_cases hy with hf | ⟨f,t,ht,hf,hk⟩
    · exact Set.disjoint_left.mp (A.avoids_vertices e) hxe ⟨k,hf.symm⟩
    · by_cases he : e = f
      · subst f
        have hv : k ∈ e.val := (A.incident k e).mpr (hk.imp And.left And.left)
        exact (Sym2.mem_iff.mp hv).elim hki hkj
      · exact Set.disjoint_left.mp (A.disjoint he) hxe ⟨t,ht,hf⟩
  · intro i j k l hij hkl h g hik
    let e : G.edgeSet := ⟨s(i,j),h⟩
    let f : G.edgeSet := ⟨s(k,l),g⟩
    have hef : e ≠ f := by
      intro he
      rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨he,_⟩ | ⟨he,hf⟩
      · exact hik he
      · exact hij.not_ge (he.symm ▸ hf.symm ▸ hkl.le)
    change Disjoint (lead i j) (lead k l)
    rw [show lead i j = A.arc e '' Icc lo hi by simp [lead,h,e],
      show lead k l = A.arc f '' Icc lo hi by simp [lead,g,f]]
    exact (A.disjoint hef).mono (A.middle_is_open e) (A.middle_is_open f)
  · intro v x hx
    rcases A.star_cases hx with h | ⟨e,t,_,h,_⟩
    · exact Or.inl ⟨v,h.symm⟩
    · exact Or.inr (mem_iUnion.mpr ⟨e,t,h⟩)
  · intro u v _ h x hx
    simp only [lead,h,dite_true] at hx
    obtain ⟨t,_,rfl⟩ := hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨s(u,v),h⟩,t,rfl⟩)

end ArcLayout

/-- A finite simple drawing supplies a compact template inside its drawn
set. A placement avoiding a finite set therefore keeps the whole
template away from that set. -/
theorem SimpleDrawing.exists_compactTemplate {s : SurfaceKind} [T2Space s.Space]
    {V : Type} [LinearOrder V] [Finite V] {G : SimpleGraph V} (D : SimpleDrawing s G) :
    ∃ T : CompactTemplate G s.Space, T.support ⊆ D.drawing.U ∧
      ∀ v, (D.vertex v).val ∈ T.disc v := by
  have hloopless (e : G.edgeSet) :
      ∃ u v : V, u ≠ v ∧ u ∈ e.val ∧ v ∈ e.val := by
    obtain ⟨⟨u,v⟩, he⟩ := Sym2.mk_surjective e.val
    change s(u,v) = e.val at he
    have hadj := e.property
    rw [← he] at hadj
    refine ⟨u,v,hadj.ne,?_,?_⟩ <;> rw [← he]
    · exact Sym2.mem_mk_left ..
    · exact Sym2.mem_mk_right ..
  obtain ⟨A,hpoint,hedge⟩ := D.exists_arcLayout hloopless
  refine ⟨A.compactTemplate, ?_, ?_⟩
  · change A.support ⊆ D.drawing.U
    rintro x (⟨v,rfl⟩ | hx)
    · exact D.drawing.V_subset_U (hpoint v ▸ (D.vertex v).property)
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp hx
      have hcl := closure_arcInterior_image (A.continuous e)
      change closure (A.openEdge e) = range (A.arc e) at hcl
      rw [hedge e] at hcl
      have hsub := closure_minimal (fun _ hz => ((D.edge e).property.2.1 hz).1)
        D.drawing.isClosed_U
      exact hsub (hcl.symm ▸ mem_range_self t)
  · intro v
    change (D.vertex v).val ∈ A.star v
    exact mem_iUnion.mpr ⟨none, (hpoint v).symm ▸ A.piece_point v none⟩

end Paper2.Surfaces
