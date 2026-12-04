module

public import Paper2.ExtKNTW18Leaps.FrameLinkage
public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts
import Paper2.ExtKNTW18Leaps.LeapRerouting
import GraphMinor.GM09.Section2c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}

/-- The circuit and three oriented spokes of KNTW Hypothesis 4.13. -/
structure Leap.CircuitFrame (L : Leap S k) where
  cycle : Graph V E
  spoke : Fin 3 → Graph V E
  root : Fin 3 → V
  tip : Fin 3 → V
  circuit : IsGraphCircuit S.G cycle
  path : ∀ i, IsFromToPathWithEnds S.G (spoke i) L.ordinaryFrame V(cycle) (root i) (tip i)
  disjoint : Pairwise fun i j => Disjoint V(spoke i) V(spoke j)
  root_zero : root 0 = L.left 0
  root_one : root 1 = L.right 0
  root_two : L.MiddleContact 1 (Fin.last k) (root 2)
  cycle_contact : V(cycle) ∩ L.ordinaryFrame ⊆ range tip

/-- The source set contains the ordinary frame outside the first bump,
with the two prescribed boundary feet of its sections. -/
def Leap.augmentationSources (L : Leap S k) : Set V :=
  (L.ordinaryFrame \ V(L.path 1)) ∪ {L.left 1, L.right 1}

namespace Leap.CircuitFrame

variable (F : L.CircuitFrame)

private theorem first_ordinary_indices (hk : 3 ≤ k) :
    (0 : Fin (k + 1)) < 1 ∧ (1 : Fin (k + 1)) < Fin.last k := by
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one', Fin.val_last]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ordinaryFrame_subset_graph : L.ordinaryFrame ⊆ V(S.G) := by
  rintro z (hz | hz)
  · exact S.bar_subset hz
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (L.bump i).1.1.le.vertexSet_mono hi

private theorem outside_subset_frame (hk : 3 ≤ k) : V(L.path 1) ⊆ L.ordinaryFrame :=
  fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1, (first_ordinary_indices hk).1.ne'⟩, h⟩)

private theorem root_not_on_outside (hk : 3 ≤ k) (i : Fin 3) :
    F.root i ∉ V(L.path 1) := by
  obtain ⟨h₀₁, h₁k⟩ := first_ordinary_indices hk
  fin_cases i
  · change F.root 0 ∉ V(L.path 1)
    rw [F.root_zero]
    exact Set.disjoint_left.mp (L.disjoint h₀₁.ne) (L.bump 0).1.1.left_mem
  · change F.root 1 ∉ V(L.path 1)
    rw [F.root_one]
    exact Set.disjoint_left.mp (L.disjoint h₀₁.ne) (L.bump 0).1.1.right_mem
  · rcases F.root_two with h | ⟨j, h₁j, _, hj⟩
    · exact (L.middle_boundary_not_mem_extremes h₀₁ h₁k h).2.2.1
    · exact Set.disjoint_left.mp (L.disjoint h₁j.ne.symm) hj

theorem spoke_disjoint_outside (hk : 3 ≤ k) (i : Fin 3) :
    Disjoint V(F.spoke i) V(L.path 1) :=
  Set.disjoint_left.mpr fun _ hz h =>
    F.root_not_on_outside hk i ((F.path i).eq_left_of_mem_X hz (outside_subset_frame hk h) ▸ h)

theorem cycle_disjoint_outside (hk : 3 ≤ k) : Disjoint V(F.cycle) V(L.path 1) := by
  refine Set.disjoint_left.mpr fun z hz hp => ?_
  obtain ⟨i, rfl⟩ := F.cycle_contact ⟨hz, outside_subset_frame hk hp⟩
  exact Set.disjoint_left.mp (F.spoke_disjoint_outside hk i) (F.path i).1.right_mem hp

/-- A ray disjoint from the three original spokes, ending on the
outermost ordinary bump. -/
structure Ray (R : Graph V E) (c x : V) : Prop where
  path : IsFromToPathWithEnds S.G R V(F.cycle) L.ordinaryFrame c x
  disjoint : ∀ i, Disjoint V(R) V(F.spoke i)
  outside : x ∈ V(L.path 1)

/-- A pair of rays, indexed by the order of their ends on the outside
bump, and the three sections of that bump. The rays can meet each other. -/
structure RayPair (F : L.CircuitFrame) where
  leftRay : Graph V E
  rightRay : Graph V E
  leftContact : V
  rightContact : V
  leftEnd : V
  rightEnd : V
  left_ray : F.Ray leftRay leftContact leftEnd
  right_ray : F.Ray rightRay rightContact rightEnd
  distinct_ends : leftEnd ≠ rightEnd
  leftSection : Graph V E
  rightSection : Graph V E
  middleSection : Graph V E
  left_path : IsGraphPathWithEnds (L.path 1) leftSection (L.left 1) leftEnd
  right_path : IsGraphPathWithEnds (L.path 1) rightSection (L.right 1) rightEnd
  middle_path : IsGraphPathWithEnds (L.path 1) middleSection leftEnd rightEnd
  sections_disjoint : Disjoint V(leftSection) V(rightSection)
  left_inter : V(middleSection) ∩ V(leftSection) ⊆ {leftEnd}
  right_inter : V(middleSection) ∩ V(rightSection) ⊆ {rightEnd}

/-- Two distinct ray ends determine the two side spokes and the section
between them. The indexing follows the order along the outside bump. -/
theorem rayPair_of_rays {P Q : Graph V E} {a b x y : V}
    (hP : F.Ray P a x) (hQ : F.Ray Q b y) (hxy : x ≠ y) :
    Nonempty F.RayPair := by
  obtain ⟨X, Y, M, u, v, h, hX, hY, hM, hXY, hMX, hMY⟩ :=
    path_sections_at_distinct_vertices (L.bump 1).1.1 hP.outside hQ.outside hxy
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨P, Q, a, b, x, y, hP, hQ, hxy, X, Y, M,
      hX.symm, hY.symm, hM, hXY, hMX, hMY⟩⟩
  · exact ⟨⟨Q, P, b, a, y, x, hQ, hP, hxy.symm, Y, X, M,
      hY.symm, hX.symm, hM.symm, hXY.symm, hMY, hMX⟩⟩

namespace RayPair

variable {F} (R : F.RayPair)

def targets : Set V :=
  V(F.cycle) ∪ V(R.leftRay) ∪ V(R.rightRay) ∪ V(R.middleSection)

def paths : Fin 5 → Graph V E :=
  ![F.spoke 0, F.spoke 1, F.spoke 2, R.leftSection, R.rightSection]

def roots (_ : F.RayPair) : Fin 5 → V :=
  ![F.root 0, F.root 1, F.root 2, L.left 1, L.right 1]

def tips : Fin 5 → V :=
  ![F.tip 0, F.tip 1, F.tip 2, R.leftEnd, R.rightEnd]

private theorem source_subset : L.augmentationSources ⊆ V(S.G) := by
  rintro z (h | rfl | rfl)
  · exact ordinaryFrame_subset_graph h.1
  · exact S.bar_subset (L.bump 1).1.2.2.1
  · exact S.bar_subset (L.bump 1).1.2.2.2

private theorem target_subset : R.targets ⊆ V(S.G) :=
  union_subset (union_subset (union_subset F.circuit.1.vertexSet_mono
    R.left_ray.path.1.le.vertexSet_mono) R.right_ray.path.1.le.vertexSet_mono)
    (R.middle_path.le.trans (L.bump 1).1.1.le).vertexSet_mono

private theorem contains_boundary : S.Ω.bar ⊆ L.augmentationSources := by
  intro v hv
  by_cases h : v ∈ V(L.path 1)
  · exact Or.inr ((L.bump 1).2 ⟨h, hv⟩)
  · exact Or.inl ⟨Or.inl hv, h⟩

private theorem target_card_bound (hk : 3 ≤ k) (hC : 4 ≤ V(F.cycle).ncard) :
    5 < R.targets.ncard := by
  have hf := S.finite_V.subset F.circuit.1.vertexSet_mono
  have hₗ := Set.disjoint_left.mp (F.cycle_disjoint_outside hk).symm R.left_ray.outside
  have hᵣ := Set.disjoint_left.mp (F.cycle_disjoint_outside hk).symm R.right_ray.outside
  have hsub : insert R.leftEnd (insert R.rightEnd V(F.cycle)) ⊆ R.targets := by
    rintro v (rfl | rfl | hv)
    · exact Or.inr R.middle_path.left_mem
    · exact Or.inr R.middle_path.right_mem
    · exact Or.inl (Or.inl (Or.inl hv))
  have hle := ncard_le_ncard hsub (S.finite_V.subset R.target_subset)
  rw [ncard_insert_of_notMem
    (by simpa only [mem_insert_iff, not_or] using And.intro R.distinct_ends hₗ)
    (hf.insert _), ncard_insert_of_notMem hᵣ hf] at hle
  omega

private theorem first_paths (hk : 3 ≤ k) (i : Fin 3) :
    IsFromToPathWithEnds S.G (F.spoke i) L.augmentationSources R.targets (F.root i) (F.tip i) := by
  refine ⟨(F.path i).1, subset_antisymm ?_ ?_, subset_antisymm ?_ ?_⟩
  · exact fun _ hv => (F.path i).eq_left_of_mem_X hv.1
      (hv.2.elim (fun h => h.1) (fun h => (h.elim (fun e => Or.inl (e.symm ▸ (L.bump 1).1.2.2.1))
        (fun e => Or.inl (e.symm ▸ (L.bump 1).1.2.2.2)))))
  · exact singleton_subset_iff.mpr ⟨(F.path i).1.left_mem,
      Or.inl ⟨(F.path i).left_mem_X, F.root_not_on_outside hk i⟩⟩
  · rintro z ⟨hz, (((h | h) | h) | h)⟩
    · exact (F.path i).eq_right_of_mem_Y hz h
    · exact (Set.disjoint_left.mp (R.left_ray.disjoint i) h hz).elim
    · exact (Set.disjoint_left.mp (R.right_ray.disjoint i) h hz).elim
    · exact (Set.disjoint_left.mp (F.spoke_disjoint_outside hk i) hz
        (R.middle_path.le.vertexSet_mono h)).elim
  · exact singleton_subset_iff.mpr ⟨(F.path i).1.right_mem,
      Or.inl (Or.inl (Or.inl (F.path i).right_mem_Y))⟩

private theorem section_path (hk : 3 ≤ k) {P Q : Graph V E} {u v x y : V}
    (hp : IsGraphPathWithEnds (L.path 1) P u x)
    (hq : IsGraphPathWithEnds (L.path 1) Q v y)
    (huv : (u = L.left 1 ∧ v = L.right 1) ∨ (u = L.right 1 ∧ v = L.left 1))
    (hd : Disjoint V(P) V(Q))
    (hm : V(R.middleSection) ∩ V(P) ⊆ {x})
    (hxy : (x = R.leftEnd ∧ y = R.rightEnd) ∨ (x = R.rightEnd ∧ y = R.leftEnd)) :
    IsFromToPathWithEnds S.G P L.augmentationSources R.targets u x := by
  have hu : u ∈ ({L.left 1, L.right 1} : Set V) :=
    huv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hx : x ∈ V(R.middleSection) :=
    hxy.elim (fun h => h.1.symm ▸ R.middle_path.left_mem) (fun h => h.1.symm ▸ R.middle_path.right_mem)
  refine ⟨hp.mono (L.bump 1).1.1.le, subset_antisymm ?_
    (singleton_subset_iff.mpr ⟨hp.left_mem, Or.inr hu⟩), subset_antisymm ?_
    (singleton_subset_iff.mpr ⟨hp.right_mem, Or.inr hx⟩)⟩
  · rintro z ⟨hz, hf | hf⟩
    · exact (hf.2 (hp.le.vertexSet_mono hz)).elim
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf.elim id (fun e => (Set.disjoint_left.mp hd hz (e.symm ▸ hq.left_mem)).elim)
      · exact hf.elim (fun e => (Set.disjoint_left.mp hd hz (e.symm ▸ hq.left_mem)).elim) id
  · rintro z ⟨hz, (((h | h) | h) | h)⟩
    · exact (Set.disjoint_left.mp (F.cycle_disjoint_outside hk) h (hp.le.vertexSet_mono hz)).elim
    · have e := R.left_ray.path.eq_right_of_mem_Y h (outside_subset_frame hk (hp.le.vertexSet_mono hz))
      exact hm ⟨e.symm ▸ R.middle_path.left_mem, hz⟩
    · have e := R.right_ray.path.eq_right_of_mem_Y h (outside_subset_frame hk (hp.le.vertexSet_mono hz))
      exact hm ⟨e.symm ▸ R.middle_path.right_mem, hz⟩
    · exact hm ⟨h, hz⟩

theorem fromTo (hk : 3 ≤ k) (i : Fin 5) :
    IsFromToPathWithEnds S.G (R.paths i) L.augmentationSources R.targets (R.roots i) (R.tips i) := by
  fin_cases i
  · exact R.first_paths hk 0
  · exact R.first_paths hk 1
  · exact R.first_paths hk 2
  · exact R.section_path hk R.left_path R.right_path (Or.inl ⟨rfl, rfl⟩)
      R.sections_disjoint R.left_inter (Or.inl ⟨rfl, rfl⟩)
  · exact R.section_path hk R.right_path R.left_path (Or.inr ⟨rfl, rfl⟩)
      R.sections_disjoint.symm R.right_inter (Or.inr ⟨rfl, rfl⟩)

theorem disjoint (hk : 3 ≤ k) : Pairwise fun i j => Disjoint V(R.paths i) V(R.paths j) := by
  have left (i : Fin 3) := (F.spoke_disjoint_outside hk i).mono_right R.left_path.le.vertexSet_mono
  have right (i : Fin 3) := (F.spoke_disjoint_outside hk i).mono_right R.right_path.le.vertexSet_mono
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | apply F.disjoint; decide
    | exact left 0 | exact left 1 | exact left 2
    | exact right 0 | exact right 1 | exact right 2
    | exact (left 0).symm | exact (left 1).symm | exact (left 2).symm
    | exact (right 0).symm | exact (right 1).symm | exact (right 2).symm
    | exact R.sections_disjoint | exact R.sections_disjoint.symm

/-- A diverse circuit and two rays ending at distinct vertices yield
an augmenting chain in a 6-connected society. The ends of that middle
section already supply the two target vertices outside the circuit. -/
theorem exists_augmentation (hk : 3 ≤ k) (hc : S.IsKConnected 6) (hC : 4 ≤ V(F.cycle).ncard) :
    ∃ Λ : OrderedLinkage S.G L.augmentationSources R.targets 5,
      (∀ i, range (Λ.vertex i) = V(R.paths i)) ∧
      (∀ i, ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        W.IsSimple ∧ List.ofFn (Λ.vertex i) = W.support) ∧
      Function.Injective (fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2) ∧
      ∃ x ∈ L.ordinaryFrame \ V(L.path 1), ∃ y ∈ R.targets,
        (∀ i j, Λ.vertex i j ≠ x) ∧ (∀ i j, Λ.vertex i j ≠ y) ∧
        ∃ z, Relation.ReflTransGen Λ.BridgeBack x z ∧ Λ.Bridge z y := by
  rcases bridge_augmentation_or_separation (R.fromTo hk) (R.disjoint hk) source_subset
      R.target_subset with ⟨Λ, hΛ, hwalk, hinj, x, hx, y, hy, hfx, hfy, z, hchain, hlast⟩ |
        ⟨A, B, hsep, hA, hB, hcard⟩
  · refine ⟨Λ, hΛ, hwalk, hinj, x, ?_, y, hy, hfx, hfy, z, hchain, hlast⟩
    rcases hx with hx | hl | hr
    · exact hx
    · have hmem : x ∈ range (Λ.vertex 3) := (hΛ 3).symm ▸ (hl.symm ▸ R.left_path.left_mem)
      obtain ⟨j, hj⟩ := hmem
      exact (hfx 3 j hj).elim
    · have hmem : x ∈ range (Λ.vertex 4) := (hΛ 4).symm ▸ (hr.symm ▸ R.right_path.left_mem)
      obtain ⟨j, hj⟩ := hmem
      exact (hfx 4 j hj).elim
  · have hp : V(A) ≠ V(S.G) := by
      intro he
      have hf : (V(A) ∩ V(B)).Finite :=
        S.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono)
      have hle := ncard_le_ncard (subset_inter (he.symm ▸ R.target_subset) hB) hf
      have hb := R.target_card_bound hk hC
      omega
    exact (hc ((V(A) ∩ V(B)).ncard) (by omega) B A
      ⟨⟨IsGraphSeparation.symm hsep, contains_boundary.trans hA⟩, by rw [inter_comm], hp⟩).elim

end RayPair

private theorem exists_extended_spokes {n : ℕ} (hn : 3 ≤ n) (hnc : n ≤ 6)
    (hc : S.IsKConnected 6) (hC : n ≤ V(F.cycle).ncard) :
    ∃ (F' : L.CircuitFrame) (P : Fin n → Graph V E) (a b : Fin n → V) (idx : Fin 3 → Fin n),
      F'.cycle = F.cycle ∧ F'.root = F.root ∧ Function.Injective idx ∧
      (∀ i, F'.spoke i = P (idx i)) ∧
      (∀ i, IsFromToPathWithEnds S.G (P i) V(F'.cycle) L.ordinaryFrame (a i) (b i)) ∧
      Pairwise fun i j => Disjoint V(P i) V(P j) := by
  classical
  have ⟨_, hroot, ht, _, hR⟩ :=
    redirectsTo_of_disjoint_fromToPaths F.disjoint (fun i => (F.path i).symm)
  obtain ⟨X, Y, _, hY, hcard, _, hR'⟩ :=
    extend_linkage_to_frame F.circuit.1.vertexSet_mono ordinaryFrame_subset_graph
      subset_union_left hC hnc hc (ht.trans_le hn) hR
  have hXfin : X.Finite := S.finite_V.subset (hR'.1.trans F.circuit.1.vertexSet_mono)
  have hYfin : Y.Finite := S.finite_V.subset (hR'.2.1.trans ordinaryFrame_subset_graph)
  obtain ⟨P, a, b, hd, hP, _, hb⟩ := exists_indexed_of_redirectsTo hXfin hYfin hR' hcard
  have hmem (i : Fin 3) : ∃ j, b j = F.root i :=
    show F.root i ∈ range b from hb.symm ▸ hY (mem_range_self i)
  choose idx hidx using hmem
  have hi : Function.Injective idx := fun i j h => hroot ((hidx i).symm.trans
    ((congrArg b h).trans (hidx j)))
  let F' : L.CircuitFrame :=
    { cycle := F.cycle
      spoke := P ∘ idx
      root := F.root
      tip := a ∘ idx
      circuit := F.circuit
      path := fun i => hidx i ▸ (hP (idx i)).symm
      disjoint := fun _ _ h => hd (hi.ne h)
      root_zero := F.root_zero
      root_one := F.root_one
      root_two := F.root_two
      cycle_contact := by
        intro z hz
        obtain ⟨i, rfl⟩ := F.cycle_contact hz
        have e := (F.path i).eq_left_of_mem_X (F.path i).1.right_mem hz.2
        have hzP : F.tip i ∈ V(P (idx i)) := (e.trans (hidx i).symm).symm ▸ (hP (idx i)).1.right_mem
        exact ⟨i, ((hP (idx i)).eq_left_of_mem_X hzP hz.1).symm⟩ }
  exact ⟨F', P, a, b, idx, rfl, rfl, hi, fun _ => rfl, hP, hd⟩

/-- A circuit with at least four vertices admits four disjoint paths to
the ordinary frame. The three prescribed roots are retained. The
terminal-preserving extension may change their tips on the circuit. -/
theorem exists_fourth_spoke (hc : S.IsKConnected 6) (hC : 4 ≤ V(F.cycle).ncard) :
    ∃ (F' : L.CircuitFrame) (P : Graph V E) (a x : V),
      F'.cycle = F.cycle ∧ F'.root = F.root ∧
      IsFromToPathWithEnds S.G P V(F'.cycle) L.ordinaryFrame a x ∧
      ∀ i, Disjoint V(P) V(F'.spoke i) := by
  obtain ⟨F', P, a, b, idx, hCeq, hroot, hi, hspoke, hP, hd⟩ :=
    F.exists_extended_spokes (by decide : 3 ≤ 4) (by decide) hc hC
  have huntaken : ¬ (Set.univ : Set (Fin 4)) ⊆ range idx := by
    intro hs
    have h := ncard_le_ncard hs (finite_range idx)
    rw [ncard_univ, Nat.card_fin, ncard_range_of_injective hi, Nat.card_fin] at h
    omega
  obtain ⟨j, _, hj⟩ := not_subset.mp huntaken
  exact ⟨F', P j, a j, b j, hCeq, hroot, hP j, fun i =>
    hspoke i ▸ hd (fun e => hj ⟨i, e.symm⟩)⟩

/-- The three sections of the circuit between consecutive spoke tips. -/
structure Arcs (F : L.CircuitFrame) where
  crossing : Graph V E
  left : Graph V E
  right : Graph V E
  crossing_path : IsGraphPathWithEnds F.cycle crossing (F.tip 0) (F.tip 1)
  left_path : IsGraphPathWithEnds F.cycle left (F.tip 0) (F.tip 2)
  right_path : IsGraphPathWithEnds F.cycle right (F.tip 1) (F.tip 2)
  crossing_left : V(crossing) ∩ V(left) ⊆ {F.tip 0}
  crossing_right : V(crossing) ∩ V(right) ⊆ {F.tip 1}
  left_right : V(left) ∩ V(right) ⊆ {F.tip 2}
  cover : V(F.cycle) = V(crossing) ∪ (V(left) ∪ V(right))

theorem tip_injective : Function.Injective F.tip := by
  intro i j he
  by_contra hn
  exact Set.disjoint_left.mp (F.disjoint hn) (F.path i).1.right_mem
    (he.symm ▸ (F.path j).1.right_mem)

theorem exists_arcs : Nonempty F.Arcs := by
  have hne {i j : Fin 3} (h : i ≠ j) := F.tip_injective.ne h
  have hc : IsGraphCircuit F.cycle F.cycle :=
    ⟨le_rfl, F.circuit.2⟩
  obtain ⟨A, B, _, _, hA, hB, _, _, hi, _, hAB⟩ := hc.exists_two_paths
    (F.path 0).right_mem_Y (F.path 1).right_mem_Y (hne (by decide : (0 : Fin 3) ≠ 1))
  have hv : V(F.cycle) = V(A) ∪ V(B) := hAB ▸ vertexSet_subgraphUnion F.cycle A B
  have h2 : F.tip 2 ∈ V(A) ∪ V(B) := hv ▸ (F.path 2).right_mem_Y
  have avoid {z : V} (hz : z ∈ V(A) ∩ V(B)) : z = F.tip 0 ∨ z = F.tip 1 :=
    show z ∈ ({F.tip 0, F.tip 1} : Set V) from hi ▸ hz
  suffices make : ∀ {X Y : Graph V E}
      (hX : IsGraphPathWithEnds F.cycle X (F.tip 0) (F.tip 1))
      (hY : IsGraphPathWithEnds F.cycle Y (F.tip 0) (F.tip 1))
      (hcover : V(F.cycle) = V(X) ∪ V(Y))
      (hXY : V(X) ∩ V(Y) ⊆ {F.tip 0, F.tip 1})
      (hcY : F.tip 2 ∈ V(Y)), Nonempty F.Arcs by
    rcases h2 with h2A | h2B
    · exact make hB hA (hv.trans (union_comm _ _)) (fun _ h => avoid ⟨h.2, h.1⟩) h2A
    · exact make hA hB hv (fun _ => avoid) h2B
  intro X Y hX hY hcover hXY hcY
  obtain ⟨U, W, hU, hW, hU', hW', hYW, hUW, _⟩ := hY.exists_split_at hcY
  refine ⟨⟨X, U, W, hX, hU'.mono hY.le, hW'.symm.mono hY.le, ?_, ?_, hUW.subset, ?_⟩⟩
  · rintro z ⟨hzX, hzU⟩
    rcases hXY ⟨hzX, hU.vertexSet_mono hzU⟩ with h | e
    · exact h
    · have e' : z ∈ ({F.tip 2} : Set V) := hUW ▸ (show z ∈ V(U) ∩ V(W) from ⟨hzU, e.symm ▸ hW'.right_mem⟩)
      exact (hne (by decide : (1 : Fin 3) ≠ 2) (e.symm.trans e')).elim
  · rintro z ⟨hzX, hzW⟩
    rcases hXY ⟨hzX, hW.vertexSet_mono hzW⟩ with e | h
    · have e' : z ∈ ({F.tip 2} : Set V) := hUW ▸ (show z ∈ V(U) ∩ V(W) from ⟨e.symm ▸ hU'.left_mem, hzW⟩)
      exact (hne (by decide : (0 : Fin 3) ≠ 2) (e.symm.trans e')).elim
    · exact h
  · rw [hcover, ← vertexSet_subgraphUnion Y U W, hYW]


namespace Arcs

variable {F} (A : F.Arcs)

theorem third_tip_not_mem_crossing : F.tip 2 ∉ V(A.crossing) :=
  fun h => (F.tip_injective.ne (by decide : (2 : Fin 3) ≠ 0))
    (A.crossing_left ⟨h, A.left_path.right_mem⟩)

theorem first_tip_not_mem_right : F.tip 0 ∉ V(A.right) :=
  fun h => (F.tip_injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (A.crossing_right ⟨A.crossing_path.left_mem, h⟩)

theorem second_tip_not_mem_left : F.tip 1 ∉ V(A.left) :=
  fun h => (F.tip_injective.ne (by decide : (1 : Fin 3) ≠ 0))
    (A.crossing_left ⟨A.crossing_path.right_mem, h⟩)

def crossingBump : Graph V E :=
  subgraphUnion S.G (subgraphUnion S.G (F.spoke 0) A.crossing) (F.spoke 1)

theorem crossingBump_vertices : V(A.crossingBump) = (V(F.spoke 0) ∪ V(A.crossing)) ∪ V(F.spoke 1) := rfl

theorem crossingBump_path : IsGraphPathWithEnds S.G A.crossingBump (L.left 0) (L.right 0) := by
  have hX := (F.path 0).1
  have hY := (F.path 1).1
  have hZ := A.crossing_path.mono F.circuit.1
  have hXc : V(F.spoke 0) ∩ V(A.crossing) = {F.tip 0} :=
    subset_antisymm (fun _ h => (F.path 0).eq_right_of_mem_Y h.1
      (A.crossing_path.le.vertexSet_mono h.2))
      (singleton_subset_iff.mpr ⟨hX.right_mem, hZ.left_mem⟩)
  have hYc : V(subgraphUnion S.G (F.spoke 0) A.crossing) ∩ V(F.spoke 1) = {F.tip 1} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr hZ.right_mem, hY.right_mem⟩)
    rintro z ⟨h | h, hz⟩
    · exact (Set.disjoint_left.mp (F.disjoint (by decide : (0 : Fin 3) ≠ 1)) h hz).elim
    · exact (F.path 1).eq_right_of_mem_Y hz (A.crossing_path.le.vertexSet_mono h)
  rw [← F.root_zero, ← F.root_one]
  exact (hX.subgraphUnion hZ hXc).subgraphUnion hY.symm hYc

theorem crossingBump_contact : V(A.crossingBump) ∩ L.ordinaryFrame ⊆ {L.left 0, L.right 0} := by
  rw [← F.root_zero, ← F.root_one, A.crossingBump_vertices]
  rintro z ⟨(h | h) | h, hz⟩
  · exact Or.inl ((F.path 0).eq_left_of_mem_X h hz)
  · obtain ⟨i, rfl⟩ := F.cycle_contact ⟨A.crossing_path.le.vertexSet_mono h, hz⟩
    fin_cases i
    · exact Or.inl ((F.path 0).eq_left_of_mem_X (F.path 0).1.right_mem hz)
    · exact Or.inr ((F.path 1).eq_left_of_mem_X (F.path 1).1.right_mem hz)
    · exact (A.third_tip_not_mem_crossing h).elim
  · exact Or.inr ((F.path 1).eq_left_of_mem_X h hz)

/-- Replace the crossing bump by the two rooted spokes and the circuit
section that avoids the third spoke. The ordinary bumps and all feet
are kept. -/
theorem exists_crossing_reroute :
    ∃ L' : Leap S k, L'.feet = L.feet ∧ L'.path 0 = A.crossingBump ∧
      ∀ i, i ≠ 0 → L'.path i = L.path i := by
  classical
  let paths := Function.update L.path 0 A.crossingBump
  have hP : IsBump S A.crossingBump (L.left 0) (L.right 0) :=
    ⟨⟨A.crossingBump_path, (L.bump 0).1.2⟩,
      fun _ h => A.crossingBump_contact ⟨h.1, Or.inl h.2⟩⟩
  have hdis {i : Fin (k + 1)} (hi : i ≠ 0) : Disjoint V(A.crossingBump) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hx hy => ?_
    rcases A.crossingBump_contact ⟨hx, Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩)⟩ with e | e
    · rw [show z = L.left 0 from e] at hy
      exact Set.disjoint_left.mp (L.disjoint hi.symm) (L.bump 0).1.1.left_mem hy
    · rw [show z = L.right 0 from e] at hy
      exact Set.disjoint_left.mp (L.disjoint hi.symm) (L.bump 0).1.1.right_mem hy
  refine ⟨⟨L.feet, paths, L.clockwise, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      simpa [paths] using hP
    · simpa [paths, Function.update_of_ne hi] using L.bump i
  · intro i j hij
    rcases eq_or_ne i 0 with rfl | hi
    · simpa only [paths, Function.update_self, Function.update_of_ne hij.symm] using hdis hij.symm
    rcases eq_or_ne j 0 with rfl | hj
    · simpa only [paths, Function.update_self, Function.update_of_ne hi] using (hdis hi).symm
    simpa only [paths, Function.update_of_ne hi, Function.update_of_ne hj] using L.disjoint hij
  · change paths 0 = _
    simp [paths]
  · intro i hi
    change paths i = _
    simp [paths, hi]

end Arcs


theorem Arcs.leftAttachment {F : L.CircuitFrame} (A : F.Arcs) :
    ∃ H, IsGraphPathWithEnds S.G H (F.tip 0) (F.root 2) ∧
      V(H) ⊆ V(A.left) ∪ V(F.spoke 2) ∧
      V(H) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {F.tip 0, F.root 2} := by
  obtain ⟨H, hH, hsub⟩ := Society.exists_path_subset_union_of_paths (A.left_path.mono F.circuit.1)
    (F.path 2).1.symm
  refine ⟨H, hH, hsub, ?_⟩
  rintro z ⟨hz, hf | hf⟩
  · rcases hsub hz with hz | hz
    · obtain ⟨i, rfl⟩ := F.cycle_contact ⟨A.left_path.le.vertexSet_mono hz, hf⟩
      fin_cases i
      · exact Or.inl rfl
      · exact (A.second_tip_not_mem_left hz).elim
      · exact Or.inr ((F.path 2).eq_left_of_mem_X (F.path 2).1.right_mem hf)
    · exact Or.inr ((F.path 2).eq_left_of_mem_X hz hf)
  · rcases hsub hz with hz | hz
    · rcases hf with (hf | hf) | hf
      · exact Or.inl ((F.path 0).eq_right_of_mem_Y hf (A.left_path.le.vertexSet_mono hz))
      · exact Or.inl (A.crossing_left ⟨hf, hz⟩)
      · exact (A.second_tip_not_mem_left
          (((F.path 1).eq_right_of_mem_Y hf (A.left_path.le.vertexSet_mono hz)) ▸ hz)).elim
    · rcases hf with (hf | hf) | hf
      · exact (Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 0)) hz hf).elim
      · exact (A.third_tip_not_mem_crossing
          ((F.path 2).eq_right_of_mem_Y hz (A.crossing_path.le.vertexSet_mono hf) ▸ hf)).elim
      · exact (Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 1)) hz hf).elim


theorem Arcs.rightAttachment {F : L.CircuitFrame} (A : F.Arcs) :
    ∃ H, IsGraphPathWithEnds S.G H (F.tip 1) (F.root 2) ∧
      V(H) ⊆ V(A.right) ∪ V(F.spoke 2) ∧
      V(H) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {F.tip 1, F.root 2} := by
  obtain ⟨H, hH, hsub⟩ := Society.exists_path_subset_union_of_paths (A.right_path.mono F.circuit.1)
    (F.path 2).1.symm
  refine ⟨H, hH, hsub, ?_⟩
  rintro z ⟨hz, hf | hf⟩
  · rcases hsub hz with hz | hz
    · obtain ⟨i, rfl⟩ := F.cycle_contact ⟨A.right_path.le.vertexSet_mono hz, hf⟩
      fin_cases i
      · exact (A.first_tip_not_mem_right hz).elim
      · exact Or.inl rfl
      · exact Or.inr ((F.path 2).eq_left_of_mem_X (F.path 2).1.right_mem hf)
    · exact Or.inr ((F.path 2).eq_left_of_mem_X hz hf)
  · rcases hsub hz with hz | hz
    · rcases hf with (hf | hf) | hf
      · exact (A.first_tip_not_mem_right
          (((F.path 0).eq_right_of_mem_Y hf (A.right_path.le.vertexSet_mono hz)) ▸ hz)).elim
      · exact Or.inl (A.crossing_right ⟨hf, hz⟩)
      · exact Or.inl ((F.path 1).eq_right_of_mem_Y hf (A.right_path.le.vertexSet_mono hz))
    · rcases hf with (hf | hf) | hf
      · exact (Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 0)) hz hf).elim
      · exact (A.third_tip_not_mem_crossing
          ((F.path 2).eq_right_of_mem_Y hz (A.crossing_path.le.vertexSet_mono hf) ▸ hf)).elim
      · exact (Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 1)) hz hf).elim

private theorem Arcs.rightContact {F : L.CircuitFrame} (A : F.Arcs) {a : V}
    (ha : a ∈ V(F.cycle)) (hal : a ∉ V(A.left)) :
    ∃ (X T : Graph V E) (p : V),
      IsGraphPathWithEnds A.crossingBump X (L.right 0) p ∧
      Disjoint V(X) V(F.spoke 0) ∧
      IsGraphPathWithEnds F.cycle T p a ∧
      Disjoint V(T) (V(A.left) ∪ V(F.spoke 2)) ∧
      V(T) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {p} := by
  have hS₁ := (F.path 1).1
  have h₁B : F.spoke 1 ≤ A.crossingBump :=
    le_subgraphUnion_right (subgraphUnion_le (F.path 0).1.le (A.crossing_path.mono F.circuit.1).le) hS₁.le
  have hAB : A.crossing ≤ A.crossingBump :=
    (le_subgraphUnion_right (F.path 0).1.le (A.crossing_path.mono F.circuit.1).le).trans
      (le_subgraphUnion_left (subgraphUnion_le (F.path 0).1.le (A.crossing_path.mono F.circuit.1).le) hS₁.le)
  have ha' : a ∈ V(A.crossing) ∪ (V(A.left) ∪ V(A.right)) := A.cover ▸ ha
  rcases ha' with hac | hal' | har
  · obtain ⟨U, W, hU, hW, hU', hW', _, hu, _⟩ := A.crossing_path.exists_split_at hac
    have hc : IsGraphPathWithEnds A.crossingBump W (F.tip 1) a := hW'.symm.mono hAB
    have hroot : IsGraphPathWithEnds A.crossingBump (F.spoke 1) (L.right 0) (F.tip 1) := by
      rw [← F.root_one]
      obtain ⟨_, P, hp, hv, he⟩ := hS₁
      exact ⟨h₁B, P, hp, hv, he⟩
    obtain ⟨X, hX, hx⟩ := Society.exists_path_subset_union_of_paths hroot hc
    let W₀ : GraphWalk F.cycle a a := .nil ha
    have hV : V(walkSubgraph W₀) = {a} := by rw [vertexSet_walkSubgraph]; exact Set.ext (by simp [W₀])
    refine ⟨X, walkSubgraph W₀, a, hX, ?_,
      isGraphPathWithEnds_walkSubgraph (List.nodup_singleton a), ?_, ?_⟩
    · apply (Set.disjoint_left.mpr ?_ : Disjoint (V(F.spoke 1) ∪ V(W)) V(F.spoke 0)).mono_left hx
      rintro z (hz | hz) hf
      · exact Set.disjoint_left.mp (F.disjoint (by decide : (1 : Fin 3) ≠ 0)) hz hf
      · have e := (F.path 0).eq_right_of_mem_Y hf (A.crossing_path.le.vertexSet_mono (hW.vertexSet_mono hz))
        have ee : z ∈ ({a} : Set V) := hu ▸ (show z ∈ V(U) ∩ V(W) from ⟨e.symm ▸ hU'.left_mem, hz⟩)
        exact hal (ee ▸ (e.symm ▸ A.left_path.left_mem))
    · rw [hV, disjoint_singleton_left]
      exact fun h => h.elim hal (fun h => A.third_tip_not_mem_crossing
        ((F.path 2).eq_right_of_mem_Y h ha ▸ hac))
    · rw [hV]
      exact inter_subset_left
  · exact (hal hal').elim
  · obtain ⟨T, U, hT, _, hT', hU', _, hTU, _⟩ := A.right_path.exists_split_at har
    have ht2 : F.tip 2 ∉ V(T) := fun h =>
      hal ((show F.tip 2 ∈ ({a} : Set V) from hTU ▸ ⟨h, hU'.right_mem⟩) ▸ A.left_path.right_mem)
    have hT₂ {z : V} (hz : z ∈ V(T)) : z ≠ F.tip 0 ∧ z ≠ F.tip 2 :=
      ⟨fun e => A.first_tip_not_mem_right (e ▸ hT.vertexSet_mono hz), fun e => ht2 (e ▸ hz)⟩
    refine ⟨F.spoke 1, T, F.tip 1, ?_, F.disjoint (by decide), hT'.mono A.right_path.le,
      ?_, ?_⟩
    · obtain ⟨_, P, hp, hv, he⟩ := hS₁
      rw [← F.root_one]
      exact ⟨h₁B, P, hp, hv, he⟩
    · refine Set.disjoint_left.mpr fun _ hz h => ?_
      rcases h with hl | hs
      · exact (hT₂ hz).2 (A.left_right ⟨hl, hT.vertexSet_mono hz⟩)
      · exact (hT₂ hz).2 ((F.path 2).eq_right_of_mem_Y hs
          (A.right_path.le.vertexSet_mono (hT.vertexSet_mono hz)))
    · rintro z ⟨hz, hf⟩
      rcases hf with hf | hf
      · obtain ⟨i, rfl⟩ := F.cycle_contact ⟨A.right_path.le.vertexSet_mono (hT.vertexSet_mono hz), hf⟩
        fin_cases i
        · exact ((hT₂ hz).1 rfl).elim
        · rfl
        · exact ((hT₂ hz).2 rfl).elim
      · rcases hf with (hf | hf) | hf
        · exact ((hT₂ hz).1 ((F.path 0).eq_right_of_mem_Y hf
            (A.right_path.le.vertexSet_mono (hT.vertexSet_mono hz)))).elim
        · exact A.crossing_right ⟨hf, hT.vertexSet_mono hz⟩
        · exact (F.path 1).eq_right_of_mem_Y hf (A.right_path.le.vertexSet_mono (hT.vertexSet_mono hz))

private theorem Arcs.right_ordered_attachments {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k)
    {P : Graph V E} {a x : V} (hP : IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(P) V(F.spoke i)) (hal : a ∉ V(A.left)) :
    ∃ (M : Leap S k) (X Q H : Graph V E) (p : V),
      M.feet = L.feet ∧ M.path 0 = A.crossingBump ∧
      (∀ i, i ≠ 0 → M.path i = L.path i) ∧
      IsGraphPathWithEnds (M.path 0) X (M.right 0) p ∧
      IsGraphPathWithEnds (M.path 0) (F.spoke 0) (M.left 0) (F.tip 0) ∧
      Disjoint V(X) V(F.spoke 0) ∧
      IsGraphPathWithEnds S.G Q p x ∧ IsGraphPathWithEnds S.G H (F.tip 0) (F.root 2) ∧
      Disjoint V(Q) V(H) ∧ Disjoint (V(Q) \ {p, x}) M.frame ∧
      Disjoint (V(H) \ {F.tip 0, F.root 2}) M.frame ∧
      ∀ w, L.MiddleContact 1 (Fin.last k) w → M.MiddleContact 1 (Fin.last k) w := by
  obtain ⟨X, T, p, hX, hXs, hT, hTA, hTf⟩ := A.rightContact hP.left_mem_X hal
  obtain ⟨H, hH, hHs, hHf⟩ := A.leftAttachment
  have hR0 : F.spoke 0 ≤ A.crossingBump :=
    (le_subgraphUnion_left (F.path 0).1.le (A.crossing_path.mono F.circuit.1).le).trans
      (le_subgraphUnion_left (subgraphUnion_le (F.path 0).1.le (A.crossing_path.mono F.circuit.1).le)
        (F.path 1).1.le)
  have hY : IsGraphPathWithEnds A.crossingBump (F.spoke 0) (L.left 0) (F.tip 0) := by
    obtain ⟨_, W, hW, hV, hE⟩ := (F.path 0).1
    rw [← F.root_zero]
    exact ⟨hR0, W, hW, hV, hE⟩
  obtain ⟨Q, hQ, hQs⟩ := Society.exists_path_subset_union_of_paths (hT.mono F.circuit.1) hP.1
  have hQH : Disjoint V(Q) V(H) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hQs hz with ht | hp
    · exact Set.disjoint_left.mp hTA ht (hHs hz')
    · rcases hHs hz' with hl | hs
      · exact hal ((hP.eq_left_of_mem_X hp (A.left_path.le.vertexSet_mono hl)) ▸ hl)
      · exact Set.disjoint_left.mp (hdis 2) hp hs
  have hQf : V(Q) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {p, x} := by
    rintro z ⟨hz, hf⟩
    rcases hQs hz with ht | hp
    · exact Or.inl (hTf ⟨ht, hf⟩)
    · rcases hf with hf | (hf | hf) | hf
      · exact Or.inr (hP.eq_right_of_mem_Y hp hf)
      · exact (Set.disjoint_left.mp (hdis 0) hp hf).elim
      · have e := hP.eq_left_of_mem_X hp (A.crossing_path.le.vertexSet_mono hf)
        exact Or.inl (hTf ⟨e.symm ▸ hT.right_mem, Or.inr (Or.inl (Or.inr hf))⟩)
      · exact (Set.disjoint_left.mp (hdis 1) hp hf).elim
  obtain ⟨M, hfeet, hcross, hpaths⟩ := A.exists_crossing_reroute
  have hframe : M.frame ⊆ L.ordinaryFrame ∪ V(A.crossingBump) := by
    rintro z (hz | hz)
    · exact Or.inl (Or.inl hz)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      rcases eq_or_ne i 0 with rfl | hn
      · exact Or.inr (hcross ▸ hi)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hn⟩, hpaths i hn ▸ hi⟩))
  have m_clean {K : Graph V E} {u v : V}
      (h : V(K) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {u, v}) :
      Disjoint (V(K) \ {u, v}) M.frame :=
    Set.disjoint_left.mpr fun _ hz hf => hz.2 (h ⟨hz.1, hframe hf⟩)
  have hleft (i : Fin (k + 1)) : M.left i = L.left i := congrFun hfeet _
  have hright (i : Fin (k + 1)) : M.right i = L.right i := congrFun hfeet _
  have hXM : IsGraphPathWithEnds (M.path 0) X (M.right 0) p := by
    rw [hcross, hright]
    exact hX
  have hYM : IsGraphPathWithEnds (M.path 0) (F.spoke 0) (M.left 0) (F.tip 0) := by
    rw [hcross, hleft]
    exact hY
  refine ⟨M, X, Q, H, p, hfeet, hcross, hpaths, hXM, hYM, hXs, hQ, hH, hQH, m_clean hQf, m_clean hHf, ?_⟩
  intro w hw
  rcases hw with hf | ⟨i, hi, hik, hm⟩
  · left
    simpa only [Leap.middleBoundary, hleft, hright] using hf
  · have h₀₁ := (first_ordinary_indices hk).1
    exact Or.inr ⟨i, hi, hik, (hpaths i (h₀₁.trans hi).ne').symm ▸ hm⟩

/-- An outside ray must meet the circuit between the first and third
spoke tips. The other placements give two ordered attachments to the
rerouted crossing bump, which together give a turtle. -/
theorem Arcs.outside_ray_on_left {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {P : Graph V E} {a x : V} (hP : F.Ray P a x) :
    a ∈ V(A.left) := by
  by_contra hal
  apply hno
  obtain ⟨M, X, Q, H, p, _, _, hpaths, hX, hY, hXY, hQ, hH, hQH, hQf, hHf, hmid⟩ :=
    A.right_ordered_attachments hk hP.path hP.disjoint hal
  obtain ⟨h₀₁, h₁k⟩ := first_ordinary_indices hk
  exact M.obstruction_of_outside_and_middle_attachments h₀₁ h₁k hX hY hXY hQ hH hQH
    ((hpaths 1 h₀₁.ne').symm ▸ hP.outside) (hmid _ F.root_two) hQf hHf


/-- The ray reaches the third tip along a circuit section disjoint
from the new crossing bump's circuit section. -/
theorem Arcs.outside_ray_to_third_tip {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {P : Graph V E} {a x : V} (hP : F.Ray P a x) :
    ∃ T, IsGraphPathWithEnds F.cycle T a (F.tip 2) ∧ Disjoint V(T) V(A.crossing) := by
  obtain ⟨U, T, _, hT, hU, hT', _, hUT, _⟩ :=
    A.left_path.exists_split_at (A.outside_ray_on_left hk hno hP)
  refine ⟨T, hT'.mono A.left_path.le, Set.disjoint_left.mpr fun z hz hzc => ?_⟩
  have e := A.crossing_left ⟨hzc, hT.vertexSet_mono hz⟩
  have he : z ∈ ({a} : Set V) := hUT ▸ (show z ∈ V(U) ∩ V(T) from ⟨e.symm ▸ hU.left_mem, hz⟩)
  exact Set.disjoint_left.mp (hP.disjoint 0) hP.path.1.left_mem
    ((he.symm.trans e).symm ▸ (F.path 0).1.right_mem)

end Leap.CircuitFrame


namespace Leap

def mirror (i : Fin (k + 1)) : Fin (k + 1) := -i

private theorem mirror_zero : mirror (0 : Fin (k + 1)) = 0 := by
  apply Fin.ext
  simp [mirror]

private theorem mirror_ne_zero {i : Fin (k + 1)} (hi : i ≠ 0) : mirror i ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  rw [mirror, Fin.val_neg, ite_eq_right hi] at he
  have hil := i.isLt
  simp only [Fin.val_zero] at he
  omega

private theorem mirror_involution (i : Fin (k + 1)) : mirror (mirror i) = i := by
  by_cases hi : i = 0
  · subst i
    rw [mirror_zero, mirror_zero]
  · apply Fin.ext
    change (-(mirror i)).val = i.val
    rw [Fin.val_neg, ite_eq_right (mirror_ne_zero hi), mirror, Fin.val_neg, ite_eq_right hi]
    have hil := i.isLt
    omega

theorem mirror_injective : Function.Injective (mirror (k := k)) := fun i j h =>
  (mirror_involution i).symm.trans ((congrArg mirror h).trans (mirror_involution j))

private theorem mirror_one (hk : 3 ≤ k) : mirror (1 : Fin (k + 1)) = Fin.last k := by
  apply Fin.ext
  change (-(1 : Fin (k + 1))).val = k
  rw [Fin.val_neg, ite_eq_right (CircuitFrame.first_ordinary_indices hk).1.ne', Fin.val_one',
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mirror_last (hk : 3 ≤ k) : mirror (Fin.last k) = 1 := by
  rw [← mirror_one hk, mirror_involution]

def oppositeFoot (j : Fin (2 * (k + 1))) : Fin (2 * (k + 1)) :=
  ⟨(j.val + (k + 1)) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩

theorem oppositeFoot_left (i : Fin (k + 1)) :
    oppositeFoot (leapLeft i) = leapRight (mirror i) := by
  apply Fin.ext
  have hil := i.isLt
  change (i.val + (k + 1)) % (2 * (k + 1)) = (leapRight (mirror i)).val
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases hi : i = 0
  · subst i
    simp [mirror_zero, Leap.right_zero]
  · rw [Leap.right_val (mirror_ne_zero hi), mirror, Fin.val_neg, ite_eq_right hi]
    omega

theorem oppositeFoot_right (i : Fin (k + 1)) :
    oppositeFoot (leapRight i) = leapLeft (mirror i) := by
  apply Fin.ext
  have hil := i.isLt
  change ((leapRight i).val + (k + 1)) % (2 * (k + 1)) = (mirror i).val
  by_cases hi : i = 0
  · subst i
    rw [Leap.right_zero, mirror_zero, Fin.val_zero, show k + 1 + (k + 1) = 2 * (k + 1) by omega,
      Nat.mod_self]
  · rw [Leap.right_val hi, mirror, Fin.val_neg, ite_eq_right hi,
      show 2 * (k + 1) - i.val + (k + 1) = (k + 1 - i.val) + 2 * (k + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem clockwise_opposite_feet (L : Leap S k) :
    S.Ω.IsClockwiseSeq (List.ofFn (L.feet ∘ oppositeFoot)) := by
  let lo (i : Fin (k + 1)) := L.feet (leapLeft i)
  let hi (i : Fin (k + 1)) := L.feet ⟨k + 1 + i.val, by have := i.isLt; omega⟩
  have he : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
  have h₀ : List.ofFn L.feet = List.ofFn lo ++ List.ofFn hi := by
    rw [List.ofFn_congr he, ← List.ofFn_fin_append]
    congr 1
    funext j
    refine Fin.addCases (m := k + 1) (n := k + 1) ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      exact congrArg L.feet (Fin.ext rfl)
    · intro i
      rw [Fin.append_right]
      exact congrArg L.feet (Fin.ext rfl)
  have h₁ : List.ofFn (L.feet ∘ oppositeFoot) = List.ofFn hi ++ List.ofFn lo := by
    rw [List.ofFn_congr he, ← List.ofFn_fin_append]
    congr 1
    funext j
    refine Fin.addCases (m := k + 1) (n := k + 1) ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      apply congrArg L.feet
      apply Fin.ext
      change (i.val + (k + 1)) % (2 * (k + 1)) = k + 1 + i.val
      have := i.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · intro i
      rw [Fin.append_right]
      apply congrArg L.feet
      apply Fin.ext
      change (k + 1 + i.val + (k + 1)) % (2 * (k + 1)) = i.val
      have := i.isLt
      rw [show k + 1 + i.val + (k + 1) = i.val + 2 * (k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h₁]
  exact (h₀ ▸ L.clockwise : S.Ω.IsClockwiseSeq (List.ofFn lo ++ List.ofFn hi)).append_comm

/-- Reindex a leap starting at the other crossing foot. The cyclic
order is rotated and the ordinary bumps appear in reverse order. -/
def flip (L : Leap S k) : Leap S k where
  feet := L.feet ∘ oppositeFoot
  path := L.path ∘ mirror
  clockwise := clockwise_opposite_feet L
  bump i := by
    simp only [Function.comp_apply, oppositeFoot_left, oppositeFoot_right]
    exact ⟨Society.IsOmegaPathWithEnds.symm S (L.bump (mirror i)).1,
      (L.bump (mirror i)).2.trans (pair_comm _ _).subset⟩
  disjoint := fun _ _ h => L.disjoint (mirror_injective.ne h)

theorem flip_crossing (L : Leap S k) :
    L.flip.path 0 = L.path 0 ∧ L.flip.left 0 = L.right 0 ∧ L.flip.right 0 = L.left 0 := by
  simp only [flip, left, right, Function.comp_apply, oppositeFoot_left, oppositeFoot_right, mirror_zero,
    and_self]

theorem flip_outside (L : Leap S k) (hk : 3 ≤ k) :
    L.flip.path 1 = L.path (Fin.last k) ∧
      L.flip.left 1 = L.right (Fin.last k) ∧ L.flip.right 1 = L.left (Fin.last k) := by
  simp only [flip, left, right, Function.comp_apply, oppositeFoot_left, oppositeFoot_right, mirror_one hk,
    and_self]

theorem flip_inside (L : Leap S k) (hk : 3 ≤ k) :
    L.flip.path (Fin.last k) = L.path 1 ∧
      L.flip.left (Fin.last k) = L.right 1 ∧ L.flip.right (Fin.last k) = L.left 1 := by
  simp only [flip, left, right, Function.comp_apply, oppositeFoot_left, oppositeFoot_right, mirror_last hk,
    and_self]

theorem flip_ordinaryFrame (L : Leap S k) : L.flip.ordinaryFrame = L.ordinaryFrame := by
  unfold ordinaryFrame
  congr 1
  apply subset_antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨mirror i.val, mirror_ne_zero i.property⟩, hi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨⟨mirror i.val, mirror_ne_zero i.property⟩, ?_⟩
    change x ∈ V(L.path (mirror (mirror i.val)))
    rwa [mirror_involution]

theorem flip_middleContact (L : Leap S k) (hk : 3 ≤ k) {w : V}
    (h : L.MiddleContact 1 (Fin.last k) w) :
    L.flip.MiddleContact 1 (Fin.last k) w := by
  rcases h with hb | ⟨j, h₁j, hjk, hj⟩
  · left
    have hleft (i : Fin (k + 1)) : L.flip.left i = L.right (mirror i) := congrArg L.feet (oppositeFoot_left i)
    have hright (i : Fin (k + 1)) : L.flip.right i = L.left (mirror i) := congrArg L.feet (oppositeFoot_right i)
    unfold middleBoundary
    rw [hleft, hleft, hright, hright, mirror_one hk, mirror_last hk]
    exact hb.elim Or.inr Or.inl
  · right
    have hj₀ : j ≠ 0 := ((CircuitFrame.first_ordinary_indices hk).1.trans h₁j).ne'
    refine ⟨mirror j, ?_, ?_, ?_⟩
    · simp only [Fin.lt_def, mirror, Fin.val_neg, ite_eq_right hj₀, Fin.val_one', Fin.val_last] at h₁j hjk ⊢
      rw [Nat.mod_eq_of_lt (by omega)] at *
      omega
    · simp only [Fin.lt_def, mirror, Fin.val_neg, ite_eq_right hj₀, Fin.val_one', Fin.val_last] at h₁j hjk ⊢
      rw [Nat.mod_eq_of_lt (by omega)] at h₁j
      omega
    · change w ∈ V(L.path (mirror (mirror j)))
      rwa [mirror_involution]



private theorem outer_bump_order (L : Leap S k)
    {i : Fin (k + 1)} (h₀₁ : (0 : Fin (k + 1)) < 1) (hi : 1 < i) :
    S.Ω.IsClockwiseSeq [L.left 1, L.left i, L.right i, L.right 1] := by
  have h₀i := h₀₁.trans hi
  have hil := i.isLt
  exact clockwise_map_of_increasing L.clockwise
    (I := [leapLeft 1, leapLeft i, leapRight i, leapRight 1])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      simp only [Fin.lt_def, Leap.left_val, Leap.right_val h₀₁.ne', Leap.right_val h₀i.ne'] at hi ⊢
      omega))

private theorem outer_gap_avoids_ordinary (L : Leap S k) (hk : 3 ≤ k)
    {x : V} (hx : x ∈ S.Ω.interval (L.right 1) (L.left 1))
    {i : Fin (k + 1)} (hi : i ≠ 0) : x ∉ V(L.path i) := by
  intro hxP
  have h₀₁ := (CircuitFrame.first_ordinary_indices hk).1
  rcases eq_or_ne i 1 with rfl | hi₁
  · rcases (L.bump 1).2 ⟨hxP, hx.1.1⟩ with e | e
    · exact S.Ω.not_mem_interval_right _ _ (e ▸ hx)
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ hx)
  have h₁i : 1 < i := by
    have hne₁ := Fin.val_ne_of_ne hi₁
    have hne₀ := Fin.val_ne_of_ne hi
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k + 1 by omega)] at *
    omega
  have hclock := L.outer_bump_order h₀₁ h₁i
  apply Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hx
  rcases (L.bump i).2 ⟨hxP, hx.1.1⟩ with e | e
  · rw [show x = L.left i from e]
    exact S.Ω.mem_interval_of_lt hclock (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  · rw [show x = L.right i from e]
    exact S.Ω.mem_interval_of_lt hclock (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)

theorem obstruction_of_outer_boundary_middle_bridge (L : Leap S k) (hk : 3 ≤ k)
    {P : Graph V E} {x w : V} (hp : IsGraphPathWithEnds S.G P x w)
    (hx : x ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hx₀ : x ∉ V(L.path 0)) (hw : L.MiddleContact 1 (Fin.last k) w)
    (hPi : Disjoint (V(P) \ {x, w}) L.frame) :
    HasSocietyObstruction S := by
  obtain ⟨h₀₁, h₁k⟩ := CircuitFrame.first_ordinary_indices hk
  obtain ⟨X, hX, hXV⟩ := L.jump_stub_at_boundary hx.1.1
  have hXm {i : Fin (k + 1)} (hne : x ∉ V(L.path i)) : Disjoint V(X) V(L.path i) := by
    rw [hXV, disjoint_singleton_left]
    exact hne
  suffices use : ∀ {Y : Graph V E} {y : V}, L.JumpStub Y w y →
      Disjoint V(Y) V(L.path 0) → Disjoint V(Y) V(L.path 1) →
      y ∈ S.Ω.interval (L.left 1) (L.right 1) → HasSocietyObstruction S by
    rcases hw with hb | ⟨j, h₁j, _, hwj⟩
    · obtain ⟨hwbar, hw₀, hw₁, _⟩ := L.middle_boundary_not_mem_extremes h₀₁ h₁k hb
      obtain ⟨Y, hY, hYV⟩ := L.jump_stub_at_boundary hwbar
      apply use hY (hYV.symm ▸ disjoint_singleton_left.mpr hw₀) (hYV.symm ▸ disjoint_singleton_left.mpr hw₁)
      have hclk := L.outer_bump_order h₀₁ h₁k
      rcases hb with hb | hb
      · apply S.Ω.interval_subset_interval_left _ hb
        exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3)
          (by decide) (by decide) (by simp)
      · apply S.Ω.interval_subset_interval_right _ hb
        exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 2) (i₃ := 3)
          (by decide) (by decide) (by simp)
    · obtain ⟨Y, y, hY, hYsub, hy⟩ := L.exists_jump_stub hwj
      apply use hY ((L.disjoint (h₀₁.trans h₁j).ne').mono_left hYsub.vertexSet_mono)
        ((L.disjoint h₁j.ne').mono_left hYsub.vertexSet_mono)
      have hclk := L.outer_bump_order h₀₁ h₁j
      rcases hy with rfl | rfl
      · exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3)
          (by decide) (by decide) (by simp)
      · exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 2) (i₃ := 3)
          (by decide) (by decide) (by simp)
  intro Y y hY hY₀ hY₁ hy
  exact L.obstruction_of_frame_bridge (by omega) h₀₁.ne' hp hPi hX hY (hXm hx₀)
    hY₀ (hXm (L.outer_gap_avoids_ordinary hk hx h₀₁.ne')) hY₁
    (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hy, hx⟩))


theorem obstruction_of_outer_gap_attachment {m : ℕ} (L : Leap S (m + 1))
    (hk : 3 ≤ m + 1) {X Y Q H : Graph V E} {p q x w : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.right 0) p)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.left 0) q)
    (hXY : Disjoint V(X) V(Y))
    (hQ : IsGraphPathWithEnds S.G Q p x) (hH : IsGraphPathWithEnds S.G H q w)
    (hQH : Disjoint V(Q) V(H))
    (hQi : Disjoint (V(Q) \ {p, x}) L.frame)
    (hHi : Disjoint (V(H) \ {q, w}) L.frame)
    (hx : x ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hx₀ : x ∉ V(L.path 0))
    (hw : L.MiddleContact 1 (Fin.last (m + 1)) w) :
    HasSocietyObstruction S := by
  obtain ⟨h₀₁, h₁k⟩ := CircuitFrame.first_ordinary_indices hk
  have hw₀ : w ∉ V(L.path 0) := by
    rcases hw with hb | ⟨i, hi, _, hw⟩
    · exact (L.middle_boundary_not_mem_extremes h₀₁ h₁k hb).2.1
    · exact Set.disjoint_left.mp (L.disjoint (h₀₁.trans hi).ne') hw
  have hFr : L.ordinaryFrame ⊆ L.frame := by
    rintro z (h | h)
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i.val, hi⟩)
  have old_contact : V(L.path 0) ∩ L.ordinaryFrame ⊆ {L.left 0, L.right 0} := by
    rintro z ⟨hz, h | h⟩
    · exact (L.bump 0).2 ⟨hz, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact (Set.disjoint_left.mp (L.disjoint i.property) hi hz).elim
  have hXF : V(X) ∩ L.ordinaryFrame ⊆ {L.right 0} := by
    rintro z ⟨hz, hf⟩
    rcases old_contact ⟨hX.le.vertexSet_mono hz, hf⟩ with e | e
    · exact (Set.disjoint_left.mp hXY hz (e.symm ▸ hY.left_mem)).elim
    · exact e
  have hYF : V(Y) ∩ L.ordinaryFrame ⊆ {L.left 0} := by
    rintro z ⟨hz, hf⟩
    rcases old_contact ⟨hY.le.vertexSet_mono hz, hf⟩ with e | e
    · exact e
    · exact (Set.disjoint_left.mp hXY (e.symm ▸ hX.left_mem) hz).elim
  have intersects {P : Graph V E} {r t z : V}
      (h : Disjoint (V(P) \ {r, t}) L.frame) (hz : z ∈ V(P)) (hf : z ∈ L.frame) :
      z ∈ ({r, t} : Set V) := by
    by_contra hn
    exact Set.disjoint_left.mp h ⟨hz, hn⟩ hf
  obtain ⟨B, hB, hBs⟩ := Society.exists_path_subset_union_of_paths (hX.mono (L.bump 0).1.1.le) hQ
  obtain ⟨J, hJ, hJs⟩ := Society.exists_path_subset_union_of_paths (hY.mono (L.bump 0).1.1.le) hH
  have joined_contact {A P Z : Graph V E} {r t s : V}
      (hAr : r ∈ V(A)) (hAF : V(A) ∩ L.ordinaryFrame ⊆ {s})
      (hP : Disjoint (V(P) \ {r, t}) L.frame)
      (hZ : V(Z) ⊆ V(A) ∪ V(P)) : V(Z) ∩ L.ordinaryFrame ⊆ {s, t} := by
    rintro z ⟨hz, hf⟩
    rcases hZ hz with hz | hz
    · exact Or.inl (hAF ⟨hz, hf⟩)
    · rcases intersects hP hz (hFr hf) with (rfl | e)
      · exact Or.inl (hAF ⟨hAr, hf⟩)
      · exact Or.inr e
  have hBF := joined_contact hX.right_mem hXF hQi hBs
  have hJF := joined_contact hY.right_mem hYF hHi hJs
  have disjoint_other {A U P : Graph V E} {r t : V}
      (hr : r ∈ V(A)) (hAU : Disjoint V(A) V(U))
      (hU : V(U) ⊆ V(L.path 0)) (ht : t ∉ V(L.path 0))
      (hP : Disjoint (V(P) \ {r, t}) L.frame) : Disjoint V(P) V(U) := by
    refine Set.disjoint_left.mpr fun z hz hu => ?_
    rcases intersects hP hz (Or.inr (mem_iUnion.mpr ⟨0, hU hu⟩)) with rfl | rfl
    · exact Set.disjoint_left.mp hAU hr hu
    · exact ht (hU hu)
  have hQY := disjoint_other hX.right_mem hXY hY.le.vertexSet_mono hx₀ hQi
  have hHX := disjoint_other hY.right_mem hXY.symm hX.le.vertexSet_mono hw₀ hHi
  have hBJ : Disjoint V(B) V(J) :=
    ((hXY.union_right hHX.symm).union_left (hQY.union_right hQH)).mono hBs hJs
  have hBd (i : Fin (m + 1 + 1)) (hi : i ≠ 0) : Disjoint V(B) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hp => ?_
    rcases hBF ⟨hz, Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩)⟩ with e | e
    · rw [show z = L.right 0 from e] at hp
      exact Set.disjoint_left.mp (L.disjoint hi.symm) (L.bump 0).1.1.right_mem hp
    · exact L.outer_gap_avoids_ordinary hk hx hi (e ▸ hp)
  have hBump : IsBump S B x (L.right 0) :=
    ⟨⟨hB.symm, fun e => hx₀ (e.symm ▸ (L.bump 0).1.1.right_mem), hx.1.1, (L.bump 0).1.2.2.2⟩,
      fun _ h => (pair_comm _ _).subset (hBF ⟨h.1, Or.inl h.2⟩)⟩
  obtain ⟨M, hM, _, _, hrest⟩ := L.slide_first_crossing_foot hx hBump hBd
  have hJf : Disjoint (V(J) \ {L.left 0, w}) M.frame := by
    refine Set.disjoint_left.mpr fun z hz hf => ?_
    rcases hf with hf | hf
    · exact hz.2 (hJF ⟨hz.1, Or.inl hf⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hf
      rcases eq_or_ne i 0 with rfl | hin
      · exact Set.disjoint_left.mp hBJ (hM ▸ hi) hz.1
      · have hi' := (hrest i hin).1 ▸ hi
        exact hz.2 (hJF ⟨hz.1, Or.inr (mem_iUnion.mpr ⟨⟨i, hin⟩, hi'⟩)⟩)
  have hclock : S.Ω.IsClockwiseSeq [L.left 0, L.left 1, L.right 1] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft 1, leapRight 1])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def, Leap.left_val,
          Leap.right_val h₀₁.ne', Fin.val_zero, Fin.val_one]
        omega))
  have houter : L.left 0 ∈ S.Ω.interval (M.right 1) (M.left 1) := by
    rw [(hrest 1 h₀₁.ne').2.1, (hrest 1 h₀₁.ne').2.2]
    exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hclock
      (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
  have hmid : M.MiddleContact 1 (Fin.last (m + 1)) w := by
    rcases hw with hb | ⟨i, hi, hil, hwi⟩
    · left
      unfold middleBoundary at *
      rw [(hrest 1 h₀₁.ne').2.1, (hrest 1 h₀₁.ne').2.2,
        (hrest _ (h₀₁.trans h₁k).ne').2.1, (hrest _ (h₀₁.trans h₁k).ne').2.2]
      exact hb
    · exact Or.inr ⟨i, hi, hil, (hrest i (h₀₁.trans hi).ne').1.symm ▸ hwi⟩
  exact M.obstruction_of_outer_boundary_middle_bridge hk hJ houter
    (fun h => Set.disjoint_left.mp hBJ (hM ▸ h) hJ.left_mem) hmid hJf

namespace CircuitFrame

def flipTipIndex : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

def flipFrame (F : L.CircuitFrame) (hk : 3 ≤ k) : L.flip.CircuitFrame where
  cycle := F.cycle
  spoke := F.spoke ∘ flipTipIndex
  root := F.root ∘ flipTipIndex
  tip := F.tip ∘ flipTipIndex
  circuit := F.circuit
  path i := by
    rw [L.flip_ordinaryFrame]
    exact F.path (flipTipIndex i)
  disjoint := fun _ _ h => F.disjoint (flipTipIndex.injective.ne h)
  root_zero := by
    change F.root 1 = L.flip.left 0
    change F.root 1 = L.feet (oppositeFoot (leapLeft 0))
    rw [oppositeFoot_left, mirror_zero, F.root_one]
  root_one := by
    change F.root 0 = L.flip.right 0
    change F.root 0 = L.feet (oppositeFoot (leapRight 0))
    rw [oppositeFoot_right, mirror_zero, F.root_zero]
  root_two := L.flip_middleContact hk F.root_two
  cycle_contact := by
    rw [L.flip_ordinaryFrame]
    intro z hz
    obtain ⟨i, rfl⟩ := F.cycle_contact hz
    refine ⟨flipTipIndex i, congrArg F.tip ?_⟩
    simp [flipTipIndex]

def Arcs.flipArcs {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k) :
    (F.flipFrame hk).Arcs where
  crossing := A.crossing
  left := A.right
  right := A.left
  crossing_path := A.crossing_path.symm
  left_path := A.right_path
  right_path := A.left_path
  crossing_left := A.crossing_right
  crossing_right := A.crossing_left
  left_right := fun _ h => A.left_right ⟨h.2, h.1⟩
  cover := A.cover.trans (congrArg (V(A.crossing) ∪ ·) (union_comm _ _))

/-- A ray to the innermost ordinary bump meets the arc between the
second and third spoke tips. -/
theorem Arcs.inside_ray_on_right {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {P : Graph V E} {a x : V}
    (hP : IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(P) V(F.spoke i)) (hx : x ∈ V(L.path (Fin.last k))) :
    a ∈ V(A.right) := by
  have hRay : (F.flipFrame hk).Ray P a x := by
    refine ⟨?_, fun i => hdis (flipTipIndex i), ?_⟩
    · rw [L.flip_ordinaryFrame]
      exact hP
    · change x ∈ V(L.path (mirror 1))
      rwa [mirror_one hk]
  exact (A.flipArcs hk).outside_ray_on_left hk hno hRay

/-- The section from an inside ray contact to the third tip avoids
the circuit section used for the new crossing bump. -/
theorem Arcs.inside_ray_to_third_tip {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {P : Graph V E} {a x : V}
    (hP : IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(P) V(F.spoke i)) (hx : x ∈ V(L.path (Fin.last k))) :
    ∃ T, IsGraphPathWithEnds F.cycle T a (F.tip 2) ∧ Disjoint V(T) V(A.crossing) := by
  have hRay : (F.flipFrame hk).Ray P a x := by
    refine ⟨?_, fun i => hdis (flipTipIndex i), ?_⟩
    · rw [L.flip_ordinaryFrame]
      exact hP
    · change x ∈ V(L.path (mirror 1))
      rwa [mirror_one hk]
  exact (A.flipArcs hk).outside_ray_to_third_tip hk hno hRay

/-- A fourth disjoint spoke cannot end in the middle region. The two
middle attachments survive on opposite sides of the crossing bump
after rerouting it through the circuit. -/
theorem Arcs.obstruction_of_middle_ray {F : L.CircuitFrame} (A : F.Arcs) (hk : 4 ≤ k)
    {P : Graph V E} {a x : V}
    (hP : IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(P) V(F.spoke i)) (hx : L.MiddleContact 1 (Fin.last k) x) :
    HasSocietyObstruction S := by
  have hk₃ : 3 ≤ k := by omega
  have use {L' : Leap S k} {F' : L'.CircuitFrame} {A' : F'.Arcs}
      (hP' : IsFromToPathWithEnds S.G P V(F'.cycle) L'.ordinaryFrame a x)
      (hd' : ∀ i, Disjoint V(P) V(F'.spoke i))
      (ha' : a ∉ V(A'.left)) (hx' : L'.MiddleContact 1 (Fin.last k) x) :
      HasSocietyObstruction S := by
    obtain ⟨M, _, Q, H, _, _, _, _, hX, hY, hXY, hQ, hH, hQH, hQf, hHf, hmid⟩ :=
      A'.right_ordered_attachments hk₃ hP' hd' ha'
    exact M.obstruction_of_ordered_central_contacts hk hY hX hXY.symm hH hQ hQH.symm
      hHf hQf (hmid _ F'.root_two) (hmid _ hx')
  by_cases hal : a ∈ V(A.left)
  · have ha' : a ∉ V((A.flipArcs hk₃).left) := by
      intro har
      have e := A.left_right ⟨hal, har⟩
      exact Set.disjoint_left.mp (hdis 2) hP.1.left_mem
        ((show a = F.tip 2 from e).symm ▸ (F.path 2).1.right_mem)
    have hP' : IsFromToPathWithEnds S.G P V((F.flipFrame hk₃).cycle) L.flip.ordinaryFrame a x := by
      rw [L.flip_ordinaryFrame]
      exact hP
    exact use hP' (fun i => hdis (flipTipIndex i)) ha' (L.flip_middleContact hk₃ hx)
  · exact use hP hdis hal hx

/-- At width three the middle-ray obstruction still applies if both
attachments avoid the one retained middle bump. -/
theorem Arcs.obstruction_of_middle_ray_at_width_three {M : Leap S 3}
    {F : M.CircuitFrame} (A : F.Arcs) {P : Graph V E} {a x : V}
    (hP : IsFromToPathWithEnds S.G P V(F.cycle) M.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(P) V(F.spoke i)) (hx : M.MiddleContact 1 (Fin.last 3) x)
    (hroot : F.root 2 ∉ V(M.path 2)) (hx₂ : x ∉ V(M.path 2)) :
    HasSocietyObstruction S := by
  have use {N : Leap S 3} {F' : N.CircuitFrame} {A' : F'.Arcs}
      (hP' : IsFromToPathWithEnds S.G P V(F'.cycle) N.ordinaryFrame a x)
      (hd' : ∀ i, Disjoint V(P) V(F'.spoke i))
      (ha' : a ∉ V(A'.left)) (hx' : N.MiddleContact 1 (Fin.last 3) x)
      (hr' : F'.root 2 ∉ V(N.path 2)) (hx'₂ : x ∉ V(N.path 2)) :
      HasSocietyObstruction S := by
    obtain ⟨T, _, Q, H, _, _, _, hpaths, hX, hY, hXY, hQ, hH, hQH, hQf, hHf, hmid⟩ :=
      A'.right_ordered_attachments (by decide) hP' hd' ha'
    refine T.obstruction_of_ordered_central_contacts_with_retained_bump (by decide) hY hX hXY.symm
      hH hQ hQH.symm hHf hQf (hmid _ F'.root_two) (hmid _ hx') (fun _ => ?_)
    refine ⟨2, by decide, by decide, ?_, ?_⟩
    · rwa [hpaths 2 (by decide)]
    · rwa [hpaths 2 (by decide)]
  by_cases hal : a ∈ V(A.left)
  · have ha' : a ∉ V((A.flipArcs (by decide)).left) := by
      intro har
      have e := A.left_right ⟨hal, har⟩
      exact Set.disjoint_left.mp (hdis 2) hP.1.left_mem
        ((show a = F.tip 2 from e).symm ▸ (F.path 2).1.right_mem)
    have hP' : IsFromToPathWithEnds S.G P V((F.flipFrame (by decide)).cycle) M.flip.ordinaryFrame a x := by
      rw [M.flip_ordinaryFrame]
      exact hP
    have he : M.flip.path 2 = M.path 2 := rfl
    refine use hP' (fun i => hdis (flipTipIndex i)) ha' (M.flip_middleContact (by decide) hx) ?_ ?_
    · change F.root 2 ∉ V(M.flip.path 2)
      rwa [he]
    · rwa [he]
  · exact use hP hdis hal hx hroot hx₂


/-- Equip a diverse leap with its oriented, indexed circuit frame. -/
theorem exists_circuitFrame_of_diverse (h : L.IsDiverse) :
    ∃ F : L.CircuitFrame, 4 ≤ V(F.cycle).ncard := by
  obtain ⟨C, X, Y, R, x, y, w, a, hC, hCcard, hF, hX, hY, hR, ha, hXY, hXR, hYR⟩ := h
  refine ⟨⟨C, ![X, Y, R], ![L.left 0, L.right 0, a], ![x, y, w], hC,
    ?_, ?_, rfl, rfl, ha, ?_⟩, hCcard⟩
  · intro i
    fin_cases i
    · exact hX
    · exact hY
    · exact hR
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hXY | exact hXR | exact hYR
      | exact hXY.symm | exact hXR.symm | exact hYR.symm
  · intro v hv
    rcases hF hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- A path from the circuit to the ordinary frame, disjoint from the
three spokes, either meets an extreme bump or reaches one of the two
boundary intervals beyond the middle region. -/
theorem _root_.Paper2.ExtKNTW18Leaps.Leap.extreme_or_boundary_vertex_of_no_middle
    (L : Leap S k) (hk : 3 ≤ k) {x : V} (hxF : x ∈ L.ordinaryFrame)
    (hmid : ¬ L.MiddleContact 1 (Fin.last k) x) :
    x ∈ V(L.path 1) ∨ x ∈ V(L.path (Fin.last k)) ∨
      x ∈ S.Ω.interval (L.right 1) (L.left 1) ∨
      x ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) := by
  by_cases h₁ : x ∈ V(L.path 1)
  · exact Or.inl h₁
  by_cases hk' : x ∈ V(L.path (Fin.last k))
  · exact Or.inr (Or.inl hk')
  obtain ⟨h₀₁, h₁k⟩ := first_ordinary_indices hk
  have hl₁ : (1 : Fin (k + 1)).val = 1 := Fin.val_one' _ |>.trans (Nat.mod_eq_of_lt (by omega))
  rcases hxF with hx | hx
  · let j := Fin.last k
    have h₀k := h₀₁.trans h₁k
    have clock : S.Ω.IsClockwiseSeq [L.left 1, L.left j, L.right j, L.right 1] :=
      clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1, leapLeft j, leapRight j, leapRight 1])
        (List.isChain_iff_pairwise.mp (by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          simp only [Fin.lt_def, Leap.left_val, Leap.right_val h₀₁.ne', Leap.right_val h₀k.ne',
            hl₁, j, Fin.val_last]
          omega))
    have hx₁ : x ≠ L.left 1 := fun e => h₁ (e.symm ▸ (L.bump 1).1.1.left_mem)
    have hx₂ : x ≠ L.right 1 := fun e => h₁ (e.symm ▸ (L.bump 1).1.1.right_mem)
    have hxl : x ≠ L.left j := fun e => hk' (e.symm ▸ (L.bump j).1.1.left_mem)
    have hxr : x ≠ L.right j := fun e => hk' (e.symm ▸ (L.bump j).1.1.right_mem)
    rcases S.Ω.mem_interval_or_interval_swap (L.bump 1).1.2.2.1 (L.bump 1).1.2.2.2
      hx (L.bump 1).1.2.1 hx₁ hx₂ with hin | hout
    · have hcut : L.left j ∈ S.Ω.interval (L.left 1) (L.right 1) :=
        S.Ω.mem_interval_of_lt clock (i₁ := 0) (i₂ := 1) (i₃ := 3)
        (by decide) (by decide) (by simp)
      rw [S.Ω.interval_eq_union_of_mem hcut] at hin
      rcases hin with (hm | heq) | hin
      · exact (hmid (Or.inl (Or.inl hm))).elim
      · exact (hxl heq).elim
      have hcut' : L.right j ∈ S.Ω.interval (L.left j) (L.right 1) :=
        S.Ω.mem_interval_of_lt clock (i₁ := 1) (i₂ := 2) (i₃ := 3)
        (by decide) (by decide) (by simp)
      rw [S.Ω.interval_eq_union_of_mem hcut'] at hin
      rcases hin with (hin | heq) | hm
      · exact Or.inr (Or.inr (Or.inr hin))
      · exact (hxr heq).elim
      · exact (hmid (Or.inl (Or.inr hm))).elim
    · exact Or.inr (Or.inr (Or.inl hout))
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have h₀i : 0 < i.val.val := Nat.pos_of_ne_zero (fun h => i.property (Fin.ext h))
    have hℓ : i.val.val ≠ 1 := fun e => by
      have he : i.val = 1 := Fin.ext (e.trans hl₁.symm)
      exact h₁ (he ▸ hi)
    have hr : i.val.val ≠ k := fun e => by
      have he : i.val = Fin.last k := Fin.ext e
      exact hk' (he ▸ hi)
    have hb := i.val.isLt
    exact (hmid (Or.inr ⟨i.val, by change (1 : Fin (k + 1)).val < i.val.val; omega,
      by change i.val.val < k; omega, hi⟩)).elim

/-- A circuit path with a nonmiddle contact has one of the two
end placements. -/
theorem extreme_or_boundary_contact_of_no_middle (F : L.CircuitFrame) (hk : 3 ≤ k)
    {Q : Graph V E} {a x : V}
    (hQ : IsFromToPathWithEnds S.G Q V(F.cycle) L.ordinaryFrame a x)
    (hmid : ¬ L.MiddleContact 1 (Fin.last k) x) :
    x ∈ V(L.path 1) ∨ x ∈ V(L.path (Fin.last k)) ∨
      x ∈ S.Ω.interval (L.right 1) (L.left 1) ∨
      x ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) :=
  L.extreme_or_boundary_vertex_of_no_middle hk hQ.right_mem_Y hmid

/-- The fourth spoke of a diverse leap reaches an extreme ordinary bump
or one of the two end intervals. -/
theorem extreme_or_boundary_contact (F : L.CircuitFrame) (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {Q : Graph V E} {a x : V}
    (hQ : IsFromToPathWithEnds S.G Q V(F.cycle) L.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(Q) V(F.spoke i)) :
    x ∈ V(L.path 1) ∨ x ∈ V(L.path (Fin.last k)) ∨
      x ∈ S.Ω.interval (L.right 1) (L.left 1) ∨
      x ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) := by
  obtain ⟨A⟩ := F.exists_arcs
  exact F.extreme_or_boundary_contact_of_no_middle (by omega) hQ
    (fun h => hno (A.obstruction_of_middle_ray hk hQ hdis h))

/-- The fourth spoke of a diverse leap reaches an extreme ordinary bump
or one of the two boundary intervals beyond the middle region. -/
theorem exists_extreme_or_boundary_spoke (hk : 4 ≤ k)
    (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) (h : L.IsDiverse) :
    ∃ (F : L.CircuitFrame) (Q : Graph V E) (a x : V),
      4 ≤ V(F.cycle).ncard ∧ IsFromToPathWithEnds S.G Q V(F.cycle) L.ordinaryFrame a x ∧
      (∀ i, Disjoint V(Q) V(F.spoke i)) ∧
      (x ∈ V(L.path 1) ∨ x ∈ V(L.path (Fin.last k)) ∨
        x ∈ S.Ω.interval (L.right 1) (L.left 1) ∨
        x ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k))) := by
  obtain ⟨F₀, hcard⟩ := exists_circuitFrame_of_diverse h
  obtain ⟨F, Q, a, x, he, _, hQ, hdis⟩ := F₀.exists_fourth_spoke hc hcard
  exact ⟨F, Q, a, x, he.symm ▸ hcard, hQ, hdis, F.extreme_or_boundary_contact hk hno hQ hdis⟩

/-- A fourth disjoint spoke to the outside boundary interval permits
a jump. If its contact is on the crossing section, slide the original
crossing foot to the new contact before constructing the jump. -/
theorem Arcs.obstruction_of_outer_boundary_ray {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k)
    {P : Graph V E} {a x : V}
    (hP : IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(P) V(F.spoke i))
    (hx : x ∈ S.Ω.interval (L.right 1) (L.left 1)) : HasSocietyObstruction S := by
  have hxB : x ∉ V(A.crossingBump) := by
    intro he
    rcases A.crossingBump_contact ⟨he, hP.right_mem_Y⟩ with e | e
    · rw [← F.root_zero] at e
      exact Set.disjoint_left.mp (hdis 0) hP.1.right_mem (e.symm ▸ (F.path 0).1.left_mem)
    · have e' : x = F.root 1 := e.trans F.root_one.symm
      exact Set.disjoint_left.mp (hdis 1) hP.1.right_mem (e'.symm ▸ (F.path 1).1.left_mem)
  by_cases ha : a ∈ V(A.left)
  · obtain ⟨U, T, _, hT, hU, hT', _, hUT, _⟩ := A.left_path.exists_split_at ha
    have ha₀ : a ≠ F.tip 0 := fun e =>
      Set.disjoint_left.mp (hdis 0) hP.1.left_mem (e.symm ▸ (F.path 0).1.right_mem)
    have hTc : Disjoint V(T) V(A.crossing) := by
      refine Set.disjoint_left.mpr fun z hz hc => ?_
      have e := A.crossing_left ⟨hc, hT.vertexSet_mono hz⟩
      have he : z ∈ ({a} : Set V) := hUT ▸ (show z ∈ V(U) ∩ V(T) from ⟨e.symm ▸ hU.left_mem, hz⟩)
      exact ha₀ (he.symm.trans e)
    have hBmeet (i : Fin 2) : F.tip i.castSucc ∈ V(A.crossing) := by
      fin_cases i
      · exact A.crossing_path.left_mem
      · exact A.crossing_path.right_mem
    have hTtip : ∀ z ∈ V(T), z ∈ range F.tip → z = F.tip 2 := by
      intro z hz htip
      obtain ⟨i, rfl⟩ := htip
      fin_cases i
      · exact (Set.disjoint_left.mp hTc hz (hBmeet 0)).elim
      · exact (Set.disjoint_left.mp hTc hz (hBmeet 1)).elim
      · rfl
    have hTB : Disjoint V(T) V(A.crossingBump) := by
      refine Set.disjoint_left.mpr fun z hz hc => ?_
      rcases hc with (hc | hc) | hc
      · have e := (F.path 0).eq_right_of_mem_Y hc (A.left_path.le.vertexSet_mono (hT.vertexSet_mono hz))
        exact Set.disjoint_left.mp hTc hz (e.symm ▸ A.crossing_path.left_mem)
      · exact Set.disjoint_left.mp hTc hz hc
      · have e := (F.path 1).eq_right_of_mem_Y hc (A.left_path.le.vertexSet_mono (hT.vertexSet_mono hz))
        exact Set.disjoint_left.mp hTc hz (e.symm ▸ A.crossing_path.right_mem)
    have hPB : Disjoint V(P) V(A.crossingBump) := by
      refine Set.disjoint_left.mpr fun z hz hc => ?_
      rcases hc with (hc | hc) | hc
      · exact Set.disjoint_left.mp (hdis 0) hz hc
      · have e := hP.eq_left_of_mem_X hz (A.crossing_path.le.vertexSet_mono hc)
        exact Set.disjoint_left.mp hTc hT'.left_mem (e ▸ hc)
      · exact Set.disjoint_left.mp (hdis 1) hz hc
    have hSB : Disjoint V(F.spoke 2) V(A.crossingBump) := by
      refine Set.disjoint_left.mpr fun z hz hc => ?_
      rcases hc with (hc | hc) | hc
      · exact Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 0)) hz hc
      · have e := (F.path 2).eq_right_of_mem_Y hz (A.crossing_path.le.vertexSet_mono hc)
        exact A.third_tip_not_mem_crossing (e ▸ hc)
      · exact Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 1)) hz hc
    obtain ⟨J₀, hJ₀, hJ₀s⟩ := Society.exists_path_subset_union_of_paths hP.1.symm
      (hT'.mono (A.left_path.le.trans F.circuit.1))
    obtain ⟨J, hJ, hJs⟩ := Society.exists_path_subset_union_of_paths hJ₀ (F.path 2).1.symm
    have hsub := hJs.trans (union_subset_union hJ₀s Subset.rfl)
    have hJF : V(J) ∩ L.ordinaryFrame ⊆ {x, F.root 2} := by
      rintro z ⟨hz, hf⟩
      rcases hsub hz with (hz | hz) | hz
      · exact Or.inl (hP.eq_right_of_mem_Y hz hf)
      · have e := hTtip z hz (F.cycle_contact ⟨A.left_path.le.vertexSet_mono (hT.vertexSet_mono hz), hf⟩)
        exact Or.inr ((F.path 2).eq_left_of_mem_X (e.symm ▸ (F.path 2).1.right_mem) hf)
      · exact Or.inr ((F.path 2).eq_left_of_mem_X hz hf)
    obtain ⟨M, hfeet, hM, hpaths⟩ := A.exists_crossing_reroute
    have hleft (i : Fin (k + 1)) : M.left i = L.left i := congrFun hfeet _
    have hright (i : Fin (k + 1)) : M.right i = L.right i := congrFun hfeet _
    have hmid : M.MiddleContact 1 (Fin.last k) (F.root 2) := by
      rcases F.root_two with hb | ⟨i, hi, hil, hwi⟩
      · exact Or.inl (by simpa only [Leap.middleBoundary, hleft, hright] using hb)
      · have h₀₁ := (CircuitFrame.first_ordinary_indices hk).1
        exact Or.inr ⟨i, hi, hil, (hpaths i (h₀₁.trans hi).ne').symm ▸ hwi⟩
    have hJf : Disjoint (V(J) \ {x, F.root 2}) M.frame := by
      refine Set.disjoint_left.mpr fun _ hz hf => ?_
      rcases hf with hf | hf
      · exact hz.2 (hJF ⟨hz.1, Or.inl hf⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hf
        rcases eq_or_ne i 0 with rfl | hin
        · exact Set.disjoint_left.mp (((hPB.union_left hTB).union_left hSB).mono_left hsub)
            hz.1 (hM ▸ hi)
        · exact hz.2 (hJF ⟨hz.1, Or.inr (mem_iUnion.mpr ⟨⟨i, hin⟩, hpaths _ hin ▸ hi⟩)⟩)
    exact M.obstruction_of_outer_boundary_middle_bridge hk hJ (by simpa only [hleft, hright] using hx)
      (fun h => hxB (hM ▸ h)) hmid hJf
  · obtain ⟨M, _, Q, H, _, hfeet, hM, _, hX, hY, hXY, hQ, hH, hQH, hQf, hHf, hmid⟩ :=
      A.right_ordered_attachments hk hP hdis ha
    have hleft (i : Fin (k + 1)) : M.left i = L.left i := congrFun hfeet _
    have hright (i : Fin (k + 1)) : M.right i = L.right i := congrFun hfeet _
    have hx' : x ∈ S.Ω.interval (M.right 1) (M.left 1) := by simpa only [hleft, hright] using hx
    have hx₀ : x ∉ V(M.path 0) := fun h => hxB (hM ▸ h)
    cases k with
    | zero => omega
    | succ _ =>
      exact M.obstruction_of_outer_gap_attachment hk hX hY hXY hQ hH hQH hQf hHf
        hx' hx₀ (hmid _ F.root_two)

/-- The inside boundary interval is handled by starting the leap at
the second crossing foot. -/
theorem Arcs.obstruction_of_inner_boundary_ray {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k)
    {P : Graph V E} {a x : V}
    (hP : IsFromToPathWithEnds S.G P V(F.cycle) L.ordinaryFrame a x)
    (hdis : ∀ i, Disjoint V(P) V(F.spoke i))
    (hx : x ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k))) :
    HasSocietyObstruction S := by
  have hP' : IsFromToPathWithEnds S.G P V((F.flipFrame hk).cycle) L.flip.ordinaryFrame a x := by
    rw [L.flip_ordinaryFrame]
    exact hP
  have hx' : x ∈ S.Ω.interval (L.flip.right 1) (L.flip.left 1) := by
    change x ∈ S.Ω.interval (L.feet (oppositeFoot (leapRight 1))) (L.feet (oppositeFoot (leapLeft 1)))
    rw [oppositeFoot_right, oppositeFoot_left, mirror_one hk]
    exact hx
  exact (A.flipArcs hk).obstruction_of_outer_boundary_ray hk hP' (fun i => hdis (flipTipIndex i)) hx'

/-- The fourth-spoke conclusion of KNTW Lemma 4.11 for a diverse leap
of length at least four in a 6-connected society. -/
theorem exists_extreme_spoke (hk : 4 ≤ k)
    (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) (h : L.IsDiverse) :
    ∃ (F : L.CircuitFrame) (Q : Graph V E) (a x : V),
      4 ≤ V(F.cycle).ncard ∧ IsFromToPathWithEnds S.G Q V(F.cycle) L.ordinaryFrame a x ∧
      (∀ i, Disjoint V(Q) V(F.spoke i)) ∧
      (x ∈ V(L.path 1) ∨ x ∈ V(L.path (Fin.last k))) := by
  obtain ⟨F, Q, a, x, hC, hQ, hdis, h₁ | hk' | ho | hi⟩ := exists_extreme_or_boundary_spoke hk hc hno h
  · exact ⟨F, Q, a, x, hC, hQ, hdis, Or.inl h₁⟩
  · exact ⟨F, Q, a, x, hC, hQ, hdis, Or.inr hk'⟩
  · obtain ⟨A⟩ := F.exists_arcs
    exact (hno (A.obstruction_of_outer_boundary_ray (by omega) hQ hdis ho)).elim
  · obtain ⟨A⟩ := F.exists_arcs
    exact (hno (A.obstruction_of_inner_boundary_ray (by omega) hQ hdis hi)).elim

/-- Orient a diverse leap so that the fourth spoke reaches its
outermost ordinary bump. -/
theorem exists_outside_ray (hk : 4 ≤ k)
    (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) (h : L.IsDiverse) :
    ∃ (M : Leap S k) (F : M.CircuitFrame) (Q : Graph V E) (a x : V),
      4 ≤ V(F.cycle).ncard ∧ F.Ray Q a x := by
  obtain ⟨F, Q, a, x, hC, hQ, hdis, hout | hin⟩ := exists_extreme_spoke hk hc hno h
  · exact ⟨L, F, Q, a, x, hC, hQ, hdis, hout⟩
  · have hk' : 3 ≤ k := by omega
    refine ⟨L.flip, F.flipFrame hk', Q, a, x, hC, ?_, fun i => hdis (flipTipIndex i), ?_⟩
    · rw [L.flip_ordinaryFrame]
      exact hQ
    · change x ∈ V(L.path (mirror 1))
      rwa [mirror_one hk']


private theorem obstruction_of_extreme_connector (N : Leap S 3)
    {P : Graph V E} {x y w : V} (hP : IsGraphPathWithEnds S.G P x y)
    (hx : x ∈ V(N.path 1)) (hy : y ∈ V(N.path 3))
    (h₀ : Disjoint V(P) V(N.path 0))
    (hw₁ : w ∉ V(N.path 1)) (hw₂ : w ∉ V(N.path 2)) (hw₃ : w ∉ V(N.path 3))
    (hPframe : V(P) ∩ N.frame ⊆ {x, y, w}) : HasSocietyObstruction S := by
  by_cases hm : w ∈ V(P) ∧ w ∈ S.Ω.bar
  · obtain ⟨A, B, hA, hB, hA', hB', _, hAB, _⟩ := hP.exists_split_at hm.1
    have hxB : x ∉ V(B) := fun hxB =>
      hw₁ ((show x ∈ ({w} : Set V) from hAB ▸ ⟨hA'.left_mem, hxB⟩) ▸ hx)
    have hyA : y ∉ V(A) := fun hyA =>
      hw₃ ((show y ∈ ({w} : Set V) from hAB ▸ ⟨hyA, hB'.right_mem⟩) ▸ hy)
    have hAi : Disjoint (V(A) \ {x, w}) N.frame := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      rcases hPframe ⟨hA.vertexSet_mono hz.1, hf⟩ with rfl | rfl | rfl
      · exact hz.2 (Or.inl rfl)
      · exact hyA hz.1
      · exact hz.2 (Or.inr rfl)
    have hBi : Disjoint (V(B) \ {w, y}) N.frame := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      rcases hPframe ⟨hB.vertexSet_mono hz.1, hf⟩ with rfl | rfl | rfl
      · exact hxB hz.1
      · exact hz.2 (Or.inr rfl)
      · exact hz.2 (Or.inl rfl)
    obtain ⟨Z, hZ, hZV⟩ := N.jump_stub_at_boundary hm.2
    have hZ₀ : Disjoint V(Z) V(N.path 0) := hZV.symm ▸
      disjoint_singleton_left.mpr (Set.disjoint_left.mp h₀ hm.1)
    have hZ₂ : Disjoint V(Z) V(N.path 2) := hZV.symm ▸ disjoint_singleton_left.mpr hw₂
    have hwn₁ : w ≠ N.left 2 := fun e => hw₂ (e.symm ▸ (N.bump 2).1.1.left_mem)
    have hwn₂ : w ≠ N.right 2 := fun e => hw₂ (e.symm ▸ (N.bump 2).1.1.right_mem)
    rcases S.Ω.mem_interval_or_interval_swap (N.bump 2).1.2.2.1 (N.bump 2).1.2.2.2
      hm.2 (N.bump 2).1.2.1 hwn₁ hwn₂ with hwin | hwout
    · obtain ⟨X, s, hX, hXP, hs⟩ := N.exists_jump_stub hx
      have hso : s ∈ S.Ω.interval (N.right 2) (N.left 2) := by
        rcases hs with rfl | rfl
        · exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt N.clockwise
            (i₁ := 1) (i₂ := 2) (i₃ := 6) (by decide) (by decide) (by simp))
        · exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt N.clockwise
            (i₁ := 2) (i₂ := 6) (i₃ := 7) (by decide) (by decide) (by simp))
      exact N.obstruction_of_frame_bridge (by decide) (by decide) (hA'.mono hP.le) hAi hX hZ
        ((N.disjoint (by decide : (1 : Fin 4) ≠ 0)).mono_left hXP.vertexSet_mono) hZ₀
        ((N.disjoint (by decide : (1 : Fin 4) ≠ 2)).mono_left hXP.vertexSet_mono) hZ₂
        (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hwin, hso⟩))
    · obtain ⟨Y, t, hY, hYP, ht⟩ := N.exists_jump_stub hy
      have hti : t ∈ S.Ω.interval (N.left 2) (N.right 2) := by
        rcases ht with rfl | rfl
        · exact S.Ω.mem_interval_of_lt N.clockwise
            (i₁ := 2) (i₂ := 3) (i₃ := 6) (by decide) (by decide) (by simp)
        · exact S.Ω.mem_interval_of_lt N.clockwise
            (i₁ := 2) (i₂ := 5) (i₃ := 6) (by decide) (by decide) (by simp)
      exact N.obstruction_of_frame_bridge (by decide) (by decide) (hB'.mono hP.le) hBi hZ hY hZ₀
        ((N.disjoint (by decide : (3 : Fin 4) ≠ 0)).mono_left hYP.vertexSet_mono) hZ₂
        ((N.disjoint (by decide : (3 : Fin 4) ≠ 2)).mono_left hYP.vertexSet_mono)
        (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hti, hwout⟩))
  · have hPi : Disjoint (V(P) \ {y, x}) N.frame := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      rcases hPframe ⟨hz.1, hf⟩ with rfl | rfl | rfl
      · exact hz.2 (Or.inr rfl)
      · exact hz.2 (Or.inl rfl)
      · rcases hf with hf | hf
        · exact hm ⟨hz.1, hf⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hf
          fin_cases i
          · exact Set.disjoint_left.mp h₀ hz.1 hi
          · exact hw₁ hi
          · exact hw₂ hi
          · exact hw₃ hi
    exact N.obstruction_of_bridge_between_extreme_bumps (by decide) hy hx hP.symm hPi


/-- Rays to opposite extreme bumps give a jump through the complementary
circuit sections. Retain a middle bump missing the third spoke tip.
If that tip is a boundary contact, use the side of the connector that
crosses the retained bump. -/
theorem Arcs.no_opposite_rays_with_retained_bump {F : L.CircuitFrame} (A : F.Arcs) (hk₃ : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {P Q : Graph V E} {a b x y : V}
    (hP : F.Ray P a x) (hQ : IsFromToPathWithEnds S.G Q V(F.cycle) L.ordinaryFrame b y)
    (hQdis : ∀ i, Disjoint V(Q) V(F.spoke i)) (hy : y ∈ V(L.path (Fin.last k)))
    {j : Fin (k + 1)} (h₁j : 1 < j) (hjk : j < Fin.last k) (hwj : F.tip 2 ∉ V(L.path j)) : False := by
  apply hno
  obtain ⟨U, hU, hUc⟩ := A.outside_ray_to_third_tip hk₃ hno hP
  obtain ⟨W, hW, hWc⟩ := A.inside_ray_to_third_tip hk₃ hno hQ hQdis hy
  have ray_clear {J D : Graph V E} {s t : V}
      (hJ : IsFromToPathWithEnds S.G J V(F.cycle) L.ordinaryFrame s t)
      (hd : ∀ i, Disjoint V(J) V(F.spoke i)) (hDs : s ∈ V(D))
      (hDc : Disjoint V(D) V(A.crossing)) : Disjoint V(J) V(A.crossingBump) := by
    refine Set.disjoint_left.mpr fun z hz hc => ?_
    rcases hc with (hc | hc) | hc
    · exact Set.disjoint_left.mp (hd 0) hz hc
    · have e := hJ.eq_left_of_mem_X hz (A.crossing_path.le.vertexSet_mono hc)
      exact Set.disjoint_left.mp hDc hDs (e ▸ hc)
    · exact Set.disjoint_left.mp (hd 1) hz hc
  have arc_clear {D : Graph V E} (hD : D ≤ F.cycle) (hc : Disjoint V(D) V(A.crossing)) :
      Disjoint V(D) V(A.crossingBump) := by
    refine Set.disjoint_left.mpr fun z hz hb => ?_
    rcases hb with (hb | hb) | hb
    · have e := (F.path 0).eq_right_of_mem_Y hb (hD.vertexSet_mono hz)
      exact Set.disjoint_left.mp hc hz (e.symm ▸ A.crossing_path.left_mem)
    · exact Set.disjoint_left.mp hc hz hb
    · have e := (F.path 1).eq_right_of_mem_Y hb (hD.vertexSet_mono hz)
      exact Set.disjoint_left.mp hc hz (e.symm ▸ A.crossing_path.right_mem)
  have arc_contact {D : Graph V E} (hD : D ≤ F.cycle) (hc : Disjoint V(D) V(A.crossing)) :
      V(D) ∩ L.ordinaryFrame ⊆ {F.tip 2} := by
    rintro z ⟨hz, hf⟩
    obtain ⟨i, rfl⟩ := F.cycle_contact ⟨hD.vertexSet_mono hz, hf⟩
    fin_cases i
    · exact (Set.disjoint_left.mp hc hz A.crossing_path.left_mem).elim
    · exact (Set.disjoint_left.mp hc hz A.crossing_path.right_mem).elim
    · rfl
  obtain ⟨J, hJ, hJs⟩ := Society.exists_path_subset_union_of_paths hP.path.1.symm (hU.mono F.circuit.1)
  obtain ⟨J', hJ', hJ's⟩ := Society.exists_path_subset_union_of_paths hJ (hW.symm.mono F.circuit.1)
  obtain ⟨D, hD, hDs⟩ := Society.exists_path_subset_union_of_paths hJ' hQ.1
  have hsub : V(D) ⊆ ((V(P) ∪ V(U)) ∪ V(W)) ∪ V(Q) :=
    hDs.trans (union_subset_union (hJ's.trans (union_subset_union hJs Subset.rfl)) Subset.rfl)
  have hDB : Disjoint V(D) V(A.crossingBump) :=
    ((((ray_clear hP.path hP.disjoint hU.left_mem hUc).union_left (arc_clear hU.le hUc)).union_left
      (arc_clear hW.le hWc)).union_left (ray_clear hQ hQdis hW.left_mem hWc)).mono_left hsub
  have hDF : V(D) ∩ L.ordinaryFrame ⊆ {x, y, F.tip 2} := by
    rintro z ⟨hz, hf⟩
    rcases hsub hz with (((hz | hz) | hz) | hz)
    · exact Or.inl (hP.path.eq_right_of_mem_Y hz hf)
    · exact Or.inr (Or.inr (arc_contact hU.le hUc ⟨hz, hf⟩))
    · exact Or.inr (Or.inr (arc_contact hW.le hWc ⟨hz, hf⟩))
    · exact Or.inr (Or.inl (hQ.eq_right_of_mem_Y hz hf))
  have h₀₁ := (CircuitFrame.first_ordinary_indices hk₃).1
  have hw₁ := Set.disjoint_left.mp (F.cycle_disjoint_outside hk₃) (F.path 2).right_mem_Y
  have hwk : F.tip 2 ∉ V(L.path (Fin.last k)) := by
    intro h
    have h₁k := h₁j.trans hjk
    have hf : F.tip 2 ∈ L.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨_, (h₀₁.trans h₁k).ne'⟩, h⟩)
    have e := (F.path 2).eq_left_of_mem_X (F.path 2).1.right_mem hf
    rcases F.root_two with hb | ⟨i, _, hil, hwi⟩
    · exact (L.middle_boundary_not_mem_extremes h₀₁ h₁k hb).2.2.2 (e ▸ h)
    · exact Set.disjoint_left.mp (L.disjoint hil.ne) hwi (e ▸ h)
  obtain ⟨M, _, hM0, hMP⟩ := A.exists_crossing_reroute
  let f : Fin 4 → Fin (k + 1) := ![0, 1, j, Fin.last k]
  have hmono : StrictMono f := by
    intro i l hil
    fin_cases i <;> fin_cases l
    all_goals first
      | exact ((by decide : ¬ _ < _) hil).elim
      | exact h₀₁ | exact h₁j | exact hjk | exact h₀₁.trans h₁j
      | exact h₁j.trans hjk | exact h₀₁.trans (h₁j.trans hjk)
  obtain ⟨N, hN⟩ := M.restrict f hmono (by rfl)
  have hN0 : N.path 0 = A.crossingBump := (hN 0).1.trans hM0
  have hNpaths (i : Fin 4) (hi : i ≠ 0) : N.path i = L.path (f i) :=
    (hN i).1.trans (hMP (f i) (hmono.injective.ne hi))
  have hNframe : V(D) ∩ N.frame ⊆ {x, y, F.tip 2} := by
    rintro z ⟨hz, hf | hf⟩
    · exact hDF ⟨hz, Or.inl hf⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hf
      rcases eq_or_ne i 0 with rfl | hi₀
      · exact (Set.disjoint_left.mp hDB hz (hN0 ▸ hi)).elim
      · exact hDF ⟨hz, Or.inr (mem_iUnion.mpr ⟨⟨f i, hmono.injective.ne hi₀⟩,
          hNpaths i hi₀ ▸ hi⟩)⟩
  exact obstruction_of_extreme_connector N hD
    ((hNpaths 1 (by decide)).symm ▸ hP.outside) ((hNpaths 3 (by decide)).symm ▸ hy)
    (hN0.symm ▸ hDB) ((hNpaths 1 (by decide)).symm ▸ hw₁) ((hNpaths 2 (by decide)).symm ▸ hwj)
    ((hNpaths 3 (by decide)).symm ▸ hwk) hNframe

/-- In a leap of width at least four one of the second and third bumps
avoids the third circuit tip. -/
theorem Arcs.no_opposite_rays {F : L.CircuitFrame} (A : F.Arcs) (hk : 4 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {P Q : Graph V E} {a b x y : V}
    (hP : F.Ray P a x) (hQ : IsFromToPathWithEnds S.G Q V(F.cycle) L.ordinaryFrame b y)
    (hQdis : ∀ i, Disjoint V(Q) V(F.spoke i)) (hy : y ∈ V(L.path (Fin.last k))) : False := by
  let j₂ : Fin (k + 1) := ⟨2, by omega⟩
  let j₃ : Fin (k + 1) := ⟨3, by omega⟩
  have hv₁ : (1 : Fin (k + 1)).val = 1 := Fin.val_one' _ |>.trans (Nat.mod_eq_of_lt (by omega))
  have hj₂ : 1 < j₂ ∧ j₂ < Fin.last k := by simp only [Fin.lt_def, j₂, hv₁, Fin.val_last]; omega
  have hj₃ : 1 < j₃ ∧ j₃ < Fin.last k := by simp only [Fin.lt_def, j₃, hv₁, Fin.val_last]; omega
  by_cases hw₂ : F.tip 2 ∈ V(L.path j₂)
  · have hne : j₂ ≠ j₃ := fun e => (by decide : (2 : ℕ) ≠ 3) (congrArg Fin.val e)
    exact A.no_opposite_rays_with_retained_bump (by omega) hno hP hQ hQdis hy
      hj₃.1 hj₃.2 (disjoint_left.mp (L.disjoint hne) hw₂)
  · exact A.no_opposite_rays_with_retained_bump (by omega) hno hP hQ hQdis hy hj₂.1 hj₂.2 hw₂

/-- A circuit of at least five vertices gives two distinct ray ends on
one extreme ordinary bump. Orient the leap so that this bump is the
outermost one. -/
theorem exists_rayPair_of_five_vertices (F : L.CircuitFrame) (hk : 4 ≤ k)
    (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) (hC : 5 ≤ V(F.cycle).ncard) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame), F'.cycle = F.cycle ∧ Nonempty F'.RayPair := by
  obtain ⟨G, P, a, b, idx, hG, _, hi, hspoke, hP, hd⟩ :=
    F.exists_extended_spokes (by decide : 3 ≤ 5) (by decide) hc hC
  have hcard : 1 < (range idx)ᶜ.ncard := by
    rw [ncard_compl, Nat.card_fin, ncard_range_of_injective hi, Nat.card_fin]
    decide
  obtain ⟨j, hj, t, ht, hjt⟩ := (one_lt_ncard (s := (range idx)ᶜ)).mp hcard
  have hne : b j ≠ b t := by
    intro e
    exact Set.disjoint_left.mp (hd hjt) (hP j).1.right_mem (e.symm ▸ (hP t).1.right_mem)
  have disj {z : Fin 5} (hz : z ∉ range idx) (i : Fin 3) : Disjoint V(P z) V(G.spoke i) :=
    hspoke i ▸ hd (fun e => hz ⟨i, e.symm⟩)
  obtain ⟨A⟩ := G.exists_arcs
  have hk' : 3 ≤ k := by omega
  have extreme {z : Fin 5} (hz : z ∉ range idx) :
      b z ∈ V(L.path 1) ∨ b z ∈ V(L.path (Fin.last k)) := by
    rcases G.extreme_or_boundary_contact hk hno (hP z) (disj hz) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno (A.obstruction_of_outer_boundary_ray hk' (hP z) (disj hz) h)).elim
    · exact (hno (A.obstruction_of_inner_boundary_ray hk' (hP z) (disj hz) h)).elim
  rcases extreme hj with h | h <;> rcases extreme ht with h' | h'
  · exact ⟨L, G, hG, G.rayPair_of_rays ⟨hP j, disj hj, h⟩ ⟨hP t, disj ht, h'⟩ hne⟩
  · exact (A.no_opposite_rays hk hno ⟨hP j, disj hj, h⟩ (hP t) (disj ht) h').elim
  · exact (A.no_opposite_rays hk hno ⟨hP t, disj ht, h'⟩ (hP j) (disj hj) h).elim
  · have ray {z : Fin 5} (hz : z ∉ range idx) (hs : b z ∈ V(L.path (Fin.last k))) :
        (G.flipFrame hk').Ray (P z) (a z) (b z) := by
      refine ⟨?_, fun i => disj hz (flipTipIndex i), ?_⟩
      · rw [L.flip_ordinaryFrame]
        exact hP z
      · change b z ∈ V(L.path (mirror 1))
        rwa [mirror_one hk']
    exact ⟨L.flip, G.flipFrame hk', hG, (G.flipFrame hk').rayPair_of_rays (ray hj h) (ray ht h') hne⟩

end CircuitFrame

end Leap

end Paper2.ExtKNTW18Leaps
