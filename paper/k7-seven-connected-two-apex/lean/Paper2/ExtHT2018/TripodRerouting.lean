module

public import Paper2.ExtHT2018.Reroute
public import Paper2.ExtHT2018.FaceEscape

/-! The three legs and two interchangeable centres of a tripod. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- A tripod based on one segment. Naming the pieces separately retains
the order of its three feet on that segment, including feet that are
branch vertices. The third leg may have length zero. -/
structure Tripod (M : Subdivision F G) where
  a : U
  b : U
  edge : F.Adj a b
  x₁ : V
  x₂ : V
  y₁ : V
  y₂ : V
  x₃ : V
  y₃ : V
  left : G.Walk (M.branch a) x₁
  middleLeft : G.Walk x₁ x₂
  middleRight : G.Walk x₂ y₁
  right : G.Walk y₁ (M.branch b)
  segment_eq : ((left.append middleLeft).append middleRight).append right = M.path edge
  hx₁₂ : x₁ ≠ x₂
  hx₂y₁ : x₂ ≠ y₁
  sideLeft : G.Walk x₁ x₃
  sideRight : G.Walk x₃ y₁
  centre : G.Walk x₂ y₃
  tail : G.Walk y₃ y₂
  link : G.Walk x₃ y₃
  side_path : (sideLeft.append sideRight).IsPath
  centre_path : (centre.append tail).IsPath
  link_path : link.IsPath
  side_meets : ∀ z ∈ (sideLeft.append sideRight).support,
    z ∈ (M.image ⊤).verts → z = x₁ ∨ z = y₁
  centre_meets : ∀ z ∈ (centre.append tail).support,
    z ∈ (M.image ⊤).verts → z = x₂ ∨ z = y₂
  link_meets : ∀ z ∈ link.support, z ∈ (M.image ⊤).verts → z = y₂
  side_centre_disjoint : (sideLeft.append sideRight).support.Disjoint (centre.append tail).support
  link_side : ∀ z ∈ link.support, z ∈ (sideLeft.append sideRight).support → z = x₃
  link_centre : ∀ z ∈ link.support, z ∈ (centre.append tail).support → z = y₃
  outside : y₂ ∈ (M.image ⊤).verts
  outside_segment : y₂ ∉ (M.path edge).support

namespace Tripod

variable {M : Subdivision F G} (P : Tripod M)

def legLength : ℕ := P.left.length + P.right.length + P.tail.length

def cut : Set V := {P.x₁,P.y₁,P.y₃}

def core : Set V :=
  {z | z ∈ P.middleLeft.support} ∪ {z | z ∈ P.middleRight.support} ∪
    {z | z ∈ (P.sideLeft.append P.sideRight).support} ∪ {z | z ∈ P.centre.support} ∪
    {z | z ∈ P.link.support}

def far : Set V := ((M.image ⊤).verts ∪ {z | z ∈ P.tail.support}) \ P.core

/-- The side of the core outside the segment, together with its link
to the third leg. Interchanging the centres exchanges the two sides. -/
def outer : Set V :=
  {z | z ∈ (P.sideLeft.append P.sideRight).support} ∪ {z | z ∈ P.link.support}

theorem cut_subset_core : P.cut ⊆ P.core := by
  rintro z (rfl | rfl | rfl)
  · exact Or.inl (Or.inl (Or.inl (Or.inl P.middleLeft.start_mem_support)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr P.middleRight.end_mem_support)))
  · exact Or.inr P.link.end_mem_support

theorem middle_mem_segment {z : V}
    (h : z ∈ P.middleLeft.support ∨ z ∈ P.middleRight.support) : z ∈ (M.path P.edge).support := by
  rw [← P.segment_eq,Walk.mem_support_append_iff,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
  exact h.elim (fun h => Or.inl (Or.inl (Or.inr h))) (fun h => Or.inl (Or.inr h))

private theorem middle_mem_image {z : V}
    (h : z ∈ P.middleLeft.support ∨ z ∈ P.middleRight.support) : z ∈ (M.image ⊤).verts :=
  Or.inr ⟨P.a,P.b,P.edge,P.middle_mem_segment h⟩

theorem centres_card [Finite V] : 1 < (P.core \ P.cut).ncard := by
  have hs : P.x₃ ∈ (P.sideLeft.append P.sideRight).support :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inl P.sideLeft.end_mem_support)
  have hc : P.y₃ ∈ (P.centre.append P.tail).support :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inl P.centre.end_mem_support)
  have hx : P.x₂ ∈ (P.centre.append P.tail).support := (P.centre.append P.tail).start_mem_support
  have hn : P.x₂ ≠ P.x₃ := fun h => (List.disjoint_left.mp P.side_centre_disjoint) hs (h ▸ hx)
  have hnx : P.x₂ ≠ P.y₃ := by
    intro h
    have he := P.link_meets _ P.link.end_mem_support
      (h ▸ P.middle_mem_image (Or.inl P.middleLeft.end_mem_support))
    exact P.outside_segment (he ▸ h ▸ P.middle_mem_segment (Or.inl P.middleLeft.end_mem_support))
  have hny : P.x₃ ≠ P.y₃ := fun h => (List.disjoint_left.mp P.side_centre_disjoint) hs (h.symm ▸ hc)
  have hxx {z : V} (hz : z ∈ (M.path P.edge).support) (hzS : z ∈ (M.image ⊤).verts) : P.x₃ ≠ z := by
    intro he
    have he' := P.link_meets _ P.link.start_mem_support (he.symm ▸ hzS)
    exact P.outside_segment (he' ▸ he.symm ▸ hz)
  have hx₁ := hxx (P.middle_mem_segment (Or.inl P.middleLeft.start_mem_support))
    (P.middle_mem_image (Or.inl P.middleLeft.start_mem_support))
  have hy₁ := hxx (P.middle_mem_segment (Or.inr P.middleRight.end_mem_support))
    (P.middle_mem_image (Or.inr P.middleRight.end_mem_support))
  exact (Set.one_lt_ncard (s := P.core \ P.cut)).mpr
    ⟨P.x₂,⟨Or.inl (Or.inl (Or.inl (Or.inl P.middleLeft.end_mem_support))),
      fun h => h.elim P.hx₁₂.symm (fun h => h.elim P.hx₂y₁ hnx)⟩,
      P.x₃,⟨Or.inr P.link.start_mem_support,fun h => h.elim hx₁ (fun h => h.elim hy₁ hny)⟩,hn⟩

theorem far_card [Finite U] [Finite V] (hsize : 5 ≤ Nat.card U) : 1 < P.far.ncard := by
  let R : Set U := {i | M.branch i ∈ P.core}
  let T : Set U := {i | M.branch i = P.y₂}
  have onSegment {i : U} (h : M.branch i ∈ (M.path P.edge).support) : i ∈ ({P.a,P.b} : Set U) :=
    M.no_inner_branch P.edge i h
  have hR : R ⊆ ({P.a,P.b} : Set U) ∪ T := by
    intro i hi
    have hbase : M.branch i ∈ (M.image ⊤).verts := Or.inl ⟨i,trivial,rfl⟩
    rcases hi with ((((h | h) | h) | h) | h)
    · exact Or.inl (onSegment (P.middle_mem_segment (Or.inl h)))
    · exact Or.inl (onSegment (P.middle_mem_segment (Or.inr h)))
    · apply Or.inl
      rcases P.side_meets _ h hbase with e | e
      · exact onSegment (e.symm ▸ P.middle_mem_segment (Or.inl P.middleLeft.start_mem_support))
      · exact onSegment (e.symm ▸ P.middle_mem_segment (Or.inr P.middleRight.end_mem_support))
    · rcases P.centre_meets _ ((Walk.mem_support_append_iff _ _).mpr (Or.inl h)) hbase with e | e
      · exact Or.inl (onSegment (e.symm ▸ P.middle_mem_segment (Or.inl P.middleLeft.end_mem_support)))
      · exact Or.inr e
    · exact Or.inr (P.link_meets _ h hbase)
  have hTone : T.ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr (fun _ he _ he' => M.branch.injective (he.trans he'.symm))
  have hRcard : R.ncard ≤ 3 := by
    have hU := Set.ncard_le_ncard hR
    have h := Set.ncard_union_le ({P.a,P.b} : Set U) T
    rw [Set.ncard_pair P.edge.ne] at h
    omega
  have hMore : 1 < Rᶜ.ncard := by rw [Set.ncard_compl]; omega
  obtain ⟨u,hu,v,hv,hne⟩ := (Set.one_lt_ncard (s := Rᶜ)).mp hMore
  exact (Set.one_lt_ncard (s := P.far)).mpr
    ⟨M.branch u,⟨Or.inl (Or.inl ⟨u,trivial,rfl⟩),hu⟩,
      M.branch v,⟨Or.inl (Or.inl ⟨v,trivial,rfl⟩),hv⟩,M.branch.injective.ne hne⟩

/-- Minimise the three legs over subdivisions rather than charging the
length of a path used later to change the core. -/
theorem exists_minimum {F : SimpleGraph U} {G : SimpleGraph V}
    (h : ∃ M : Subdivision F G, Nonempty (Tripod M)) :
    ∃ (N : Subdivision F G) (T : Tripod N),
      ∀ (N' : Subdivision F G) (T' : Tripod N'), T.legLength ≤ T'.legLength := by
  classical
  let Feasible (n : ℕ) := ∃ (M : Subdivision F G) (T : Tripod M), T.legLength = n
  have hex : ∃ n, Feasible n := by
    obtain ⟨M,⟨T⟩⟩ := h
    exact ⟨T.legLength,M,T,rfl⟩
  obtain ⟨N,T,hT⟩ := Nat.find_spec hex
  exact ⟨N,T,fun N' T' => hT.symm ▸ Nat.find_min' hex (show Feasible T'.legLength from ⟨N',T',rfl⟩)⟩

/-- Escape the tripod's two centres after removing the three ends of
its legs. The target may be in the last leg as well as in the
remaining subdivision. -/
theorem exists_escape [Finite U] [Finite V] (hG : WeaklyFourConnected G)
    (hsize : 5 ≤ Nat.card U) :
    ∃ (x y : V), x ∈ P.core \ P.cut ∧ y ∈ P.far ∧
      ∃ r : G.Walk x y, r.IsPath ∧
        (∀ z ∈ r.support, z ∉ P.cut) ∧
        (∀ z ∈ r.support, z ∈ P.core → z = x) ∧
        ∀ z ∈ r.support, z ∈ P.far → z = y := by
  have hd : Disjoint P.core P.far := Set.disjoint_left.mpr (fun _ h h' => h'.2 h)
  have hcut : P.cut.ncard ≤ 3 := by
    calc
      P.cut.ncard ≤ ({P.y₁,P.y₃} : Set V).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (({P.y₃} : Set V).ncard + 1) + 1 := Nat.add_le_add_right (Set.ncard_insert_le _ _) _
      _ = 3 := by rw [Set.ncard_singleton]
  exact hG.exists_escape P.cut_subset_core hd hcut (P.far_card hsize) (Or.inr P.centres_card)

theorem append_isPath_of_intersection {a b c : V} (p : G.Walk a b) (q : G.Walk b c)
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ z ∈ p.support, z ∈ q.support → z = b) : (p.append q).IsPath := by
  have hn := hp.support_nodup
  rw [← p.dropLast_support_concat,List.nodup_append'] at hn
  rw [Walk.isPath_def,Walk.support_append_eq_support_dropLast_append,List.nodup_append']
  exact ⟨hn.1,hq.support_nodup,fun z hz hz' =>
    hn.2.2 hz ((h z (List.mem_of_mem_dropLast hz) hz').symm ▸ List.mem_singleton_self b)⟩

end Tripod

end Paper2.Surfaces.HegdeThomas.Subdivision
