module

public import GraphMinor.GM17.Section2
import GraphMinor.Menger.Basic

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface Set

universe u v

/-- Splitting the cells of a cuff into a cyclic interval and its complement
leaves an adhesion of at most twice the warp plus two. The intersection
is contained in the two border bags at the ends of the interval. -/
theorem cuffCyclicInterval_adhesion {V : Type u} {E : Type v} {G : Hypergraph V E}
    (π : Portrayal G) {Θ : Set π.S} {k m j p : ℕ} (C : π.Γ.CuffEnumeration Θ k)
    (hj : j ≤ k) (hwarp : π.warp ≤ p) :
    let L : Set (Set π.S) := {c | ∃ i : Fin k, (m ≤ i.val ∧ i.val < j) ∧ C.cell i = c}
    let R : Set (Set π.S) := {c | ∃ i : Fin k, (i.val < m ∨ j ≤ i.val) ∧ C.cell i = c}
    let hpos : 0 < k := by have := C.two_le; omega
    (π.cellsUnion L ∩ π.cellsUnion R).vertexSet ⊆
      π.borderPlus (C.node ⟨m % k, Nat.mod_lt _ hpos⟩) ∪
        π.borderPlus (C.node ⟨j % k, Nat.mod_lt _ hpos⟩) ∧
      (π.cellsUnion L ∩ π.cellsUnion R).vertexSet.ncard ≤ 2 * p + 2 := by
  intro L R hpos
  let : T2Space π.S := π.isSurface.2.1
  let l : Fin k := ⟨m % k, Nat.mod_lt _ hpos⟩
  let r : Fin k := ⟨j % k, Nat.mod_lt _ hpos⟩
  have hL (i : Fin k) : C.cell i ∈ L ↔ m ≤ i.val ∧ i.val < j :=
    ⟨fun ⟨d, hd, he⟩ => C.injective_cell he ▸ hd, fun h => ⟨i, h, rfl⟩⟩
  have hR (i : Fin k) : C.cell i ∈ R ↔ i.val < m ∨ j ≤ i.val :=
    ⟨fun ⟨d, hd, he⟩ => C.injective_cell he ▸ hd, fun h => ⟨i, h, rfl⟩⟩
  have hcov (i : Fin k) : C.cell i ∈ L ∨ C.cell i ∈ R := by
    rw [hL, hR]
    omega
  have hdis : Disjoint L R := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, hi, rfl⟩ hr
    have := (hR i).mp hr
    omega
  have hbd (i : Fin k) : (C.cell i ∩ bd π.S).Nonempty := by
    have hi : C.cell i ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := C.range_cell ▸ mem_range_self i
    exact (π.Γ.border_cell_subset_cuff hi.1 C.cuff_mem hi.2).2.1 ▸ hi.2
  have hends {d i₁ i₂ : Fin k} (h₁ : C.cell i₁ ∈ L) (h₂ : C.cell i₂ ∈ R)
      (hd : C.node d ∈ tilde (C.cell i₁) ∩ tilde (C.cell i₂)) :
      d = l ∨ d = r := by
    have hi := (hL i₁).mp h₁
    have ho := (hR i₂).mp h₂
    have hmk : m % k = m := Nat.mod_eq_of_lt (hi.1.trans_lt i₁.2)
    have hmod (s : ℕ) (hs : s ≤ k) : s % k = if s = k then 0 else s := by
      split
      · simp_all
      · exact Nat.mod_eq_of_lt (by omega)
    rw [C.cell_tilde i₁, C.cell_tilde i₂] at hd
    have ha : d.val = i₁.val ∨ d.val = (i₁.val + 1) % k := by
      rcases hd.1 with h | h
      · exact Or.inl (congrArg Fin.val (C.injective_node h))
      · exact Or.inr (congrArg Fin.val (C.injective_node h))
    have hb : d.val = i₂.val ∨ d.val = (i₂.val + 1) % k := by
      rcases hd.2 with h | h
      · exact Or.inl (congrArg Fin.val (C.injective_node h))
      · exact Or.inr (congrArg Fin.val (C.injective_node h))
    rw [hmod _ (Nat.succ_le_of_lt i₁.2)] at ha
    rw [hmod _ (Nat.succ_le_of_lt i₂.2)] at hb
    have hval : d.val = m ∨ d.val = j % k := by
      rw [hmod _ hj]
      by_cases hi₁ : i₁.val + 1 = k <;> by_cases hi₂ : i₂.val + 1 = k <;>
        by_cases hjk : j = k <;> simp [hi₁, hi₂, hjk] at ha hb ⊢ <;> omega
    exact hval.imp (fun h => Fin.ext (h.trans hmk.symm)) Fin.ext
  have hcut : (π.cellsUnion L ∩ π.cellsUnion R).vertexSet ⊆
      π.borderPlus (C.node l) ∪ π.borderPlus (C.node r) := by
    rintro x ⟨hx, hy⟩
    rw [Portrayal.cellsUnion, mem_iUnion₂] at hx hy
    obtain ⟨_, ⟨⟨i, hi, rfl⟩, hiC⟩, hxi⟩ := hx
    obtain ⟨_, ⟨⟨d, hd, rfl⟩, hdC⟩, hxd⟩ := hy
    have hil := (hL i).mpr hi
    have hdr := (hR d).mpr hd
    have hne : C.cell i ≠ C.cell d := fun he => Set.disjoint_left.mp hdis hil (he.symm ▸ hdr)
    obtain ⟨a, ha, hxa⟩ := π.p6_borderPlus hiC (hbd i) hxi ⟨_, hdC, hne.symm, hxd⟩
    obtain ⟨b, hb, hxb⟩ := π.p6_borderPlus hdC (hbd d) hxd ⟨_, hiC, hne, hxi⟩
    obtain ⟨s, s', t, t', hs, ht, ⟨i₁, i₂, hi₁, hi₂, hs'⟩, ⟨j₁, j₂, hj₁, hj₂, ht'⟩, hdist⟩ :=
      C.exists_boundary_nodes_of_partition hcov hdis hil hdr ha hb
    rcases π.p7_of_cyclicDist C hdist (hs ▸ hxa) (ht ▸ hxb) with h | h
    · rcases hends hi₁ hi₂ hs' with he | he
      · exact Or.inl (he ▸ h)
      · exact Or.inr (he ▸ h)
    · rcases hends hj₁ hj₂ ht' with he | he
      · exact Or.inl (he ▸ h)
      · exact Or.inr (he ▸ h)
  refine ⟨hcut, ?_⟩
  have hn (i : Fin k) : C.node i ∈ π.Γ.N ∩ bd π.S := by
    have h := C.range_node ▸ mem_range_self i
    obtain ⟨x, _, rfl⟩ := C.cuff_mem
    exact ⟨h.1, connectedComponentIn_subset _ _ h.2⟩
  have hplus (i : Fin k) : (π.borderPlus (C.node i)).ncard ≤ p + 1 :=
    (π.ncard_borderPlus_le (hn i)).trans (Nat.add_le_add_right
      ((π.ncard_borderSet_le_warp (hn i)).trans hwarp) 1)
  have hfin (i : Fin k) := π.borderPlus_finite (hn i)
  exact (Set.ncard_le_ncard hcut ((hfin l).union (hfin r))).trans
    ((Set.ncard_union_le _ _).trans (by have := hplus l; have := hplus r; omega))

/-- The initial-interval instance of the cuff adhesion bound. -/
theorem cuffInterval_adhesion {V : Type u} {E : Type v} {G : Hypergraph V E}
    (π : Portrayal G) {Θ : Set π.S} {k j p : ℕ} (C : π.Γ.CuffEnumeration Θ k)
    (hwarp : π.warp ≤ p) :
    let L : Set (Set π.S) := {c | ∃ i : Fin k, i.val < j ∧ C.cell i = c}
    let R : Set (Set π.S) := {c | ∃ i : Fin k, j ≤ i.val ∧ C.cell i = c}
    let hpos : 0 < k := by have := C.two_le; omega
    (π.cellsUnion L ∩ π.cellsUnion R).vertexSet ⊆
      π.borderPlus (C.node ⟨0, hpos⟩) ∪
        π.borderPlus (C.node ⟨j % k, Nat.mod_lt _ hpos⟩) ∧
      (π.cellsUnion L ∩ π.cellsUnion R).vertexSet.ncard ≤ 2 * p + 2 := by
  intro L R hpos
  by_cases hj : j ≤ k
  · simpa only [zero_le, true_and, Nat.not_lt_zero, false_or, Nat.zero_mod, L, R] using
      cuffCyclicInterval_adhesion (m := 0) π C hj hwarp
  · have hR : R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨i, hi, _⟩
      have := i.2
      omega
    have hV : (π.cellsUnion L ∩ π.cellsUnion R).vertexSet = ∅ := by
      rw [hR]
      simp [inter_vertexSet, Portrayal.cellsUnion]
    rw [hV]
    exact ⟨empty_subset _, by simp⟩

/-- The graph formed by the border cells at a cuff has a separation of
order at most twice the warp plus two for each interval of its boundary
nodes and the complementary interval. -/
theorem cuffCyclicInterval_separation {V : Type u} {E : Type v} {G : Hypergraph V E}
    (π : Portrayal G) {Θ : Set π.S} {k m j p : ℕ} (C : π.Γ.CuffEnumeration Θ k)
    (hj : j ≤ k) (hwarp : π.warp ≤ p) (hdom : π.domγ = π.Γ.N) :
    let K := π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}
    ∃ A B : Hypergraph V E, K.IsSeparation A B ∧ A.separationOrder B ≤ 2 * p + 2 ∧
      (∀ i : Fin k, m ≤ i.val ∧ i.val < j → π.nodeVertex (C.node i) ∈ A.vertexSet) ∧
      (∀ i : Fin k, i.val < m ∨ j ≤ i.val → π.nodeVertex (C.node i) ∈ B.vertexSet) := by
  intro K
  let L : Set (Set π.S) := {c | ∃ i : Fin k, (m ≤ i.val ∧ i.val < j) ∧ C.cell i = c}
  let R : Set (Set π.S) := {c | ∃ i : Fin k, (i.val < m ∨ j ≤ i.val) ∧ C.cell i = c}
  let A := π.cellsUnion L
  let B := π.cellsUnion R
  have hcov : L ∪ R = {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := by
    rw [← C.range_cell]
    ext c
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact mem_range_self i
    · rintro ⟨i, rfl⟩
      by_cases hi : m ≤ i.val ∧ i.val < j
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, by omega, rfl⟩
  have hu : A ∪ B = K := (π.cellsUnion_union L R).symm.trans (congrArg π.cellsUnion hcov)
  have he : (A ∩ B).edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    rw [inter_edgeSet] at he
    obtain ⟨ha, hb⟩ := he
    change e ∈ (π.cellsUnion L).edgeSet at ha
    change e ∈ (π.cellsUnion R).edgeSet at hb
    rw [Portrayal.cellsUnion, mem_iUnion₂] at ha hb
    obtain ⟨_, ⟨⟨i, hi, rfl⟩, hiC⟩, hie⟩ := ha
    obtain ⟨_, ⟨⟨d, hd, rfl⟩, hdC⟩, hde⟩ := hb
    have hne : C.cell i ≠ C.cell d := by
      intro h
      have hv := congrArg Fin.val (C.injective_cell h)
      omega
    exact Set.disjoint_left.mp (π.p1_disjoint _ hiC _ hdC hne) hie hde
  have hn (i : Fin k) : π.nodeVertex (C.node i) ∈ (π.cellGraph (C.cell i)).vertexSet := by
    have hc : C.cell i ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := C.range_cell ▸ mem_range_self i
    have ht : C.node i ∈ tilde (C.cell i) := (C.cell_tilde i).symm ▸ mem_insert _ _
    exact π.p2 _ hc.1 _ ⟨ht, hdom.symm ▸ π.Γ.tilde_subset_N hc.1 ht⟩
  have hh {I : Set (Set π.S)} (i : Fin k) (hi : C.cell i ∈ I) :
      π.nodeVertex (C.node i) ∈ (π.cellsUnion I).vertexSet := by
    have hc : C.cell i ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := C.range_cell ▸ mem_range_self i
    exact (π.cellGraph_le_cellsUnion hi hc.1).vertexSet_subset (hn i)
  have ha : A ≤ K := hu ▸ GM10.le_union_left (π.cellsUnion_le L) (π.cellsUnion_le R)
  have hb : B ≤ K := hu ▸ GM10.le_union_right (π.cellsUnion_le L) (π.cellsUnion_le R)
  exact ⟨A, B, ⟨ha, hb, hu, he⟩,
    (cuffCyclicInterval_adhesion (m := m) π C hj hwarp).2,
    fun i hi => hh i ⟨i, hi, rfl⟩, fun i hi => hh i ⟨i, hi, rfl⟩⟩

/-- The vertex-disjoint path formulation of the vortex bound for the
two parts of a cyclic interval partition of a cuff. -/
theorem cuffCyclicInterval_vortex {V : Type u} {E : Type v} {G : Hypergraph V E}
    (π : Portrayal G) {Θ : Set π.S} {k m j p : ℕ} (C : π.Γ.CuffEnumeration Θ k)
    (hj : j ≤ k) (hwarp : π.warp ≤ p) (hdom : π.domγ = π.Γ.N) :
    let K := π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}
    let X := (π.nodeVertex ∘ C.node) '' {i : Fin k | m ≤ i.val ∧ i.val < j}
    let Y := (π.nodeVertex ∘ C.node) '' {i : Fin k | i.val < m ∨ j ≤ i.val}
    ¬ HasDisjointPaths K.skeleton X Y (2 * p + 3) := by
  intro K X Y hpaths
  obtain ⟨A, B, hsep, hord, hA, hB⟩ :=
    cuffCyclicInterval_separation (m := m) π C hj hwarp hdom
  have hX : X ⊆ A.vertexSet := by
    rintro _ ⟨i, hi, rfl⟩
    exact hA i hi
  have hY : Y ⊆ B.vertexSet := by
    rintro _ ⟨i, hi, rfl⟩
    exact hB i hi
  have hmin := (menger K X Y (hX.trans hsep.left_le.vertexSet_subset)
    (hY.trans hsep.right_le.vertexSet_subset) (2 * p + 3)).mpr hpaths A B hsep hX hY
  omega

end Paper2.ExtDT2014
