module

public import GraphMinor.GM17.Section2

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM17 GraphMinor.Surface Set

universe u v

/-- Splitting the cells of a cuff into an initial and a final interval
leaves an adhesion of at most twice the warp plus two. The intersection
is contained in the two border bags at the ends of the interval. -/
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
  let : T2Space π.S := π.isSurface.2.1
  let l : Fin k := ⟨0, hpos⟩
  let r : Fin k := ⟨j % k, Nat.mod_lt _ hpos⟩
  have hL (i : Fin k) : C.cell i ∈ L ↔ i.val < j :=
    ⟨fun ⟨d, hd, he⟩ => C.injective_cell he ▸ hd, fun h => ⟨i, h, rfl⟩⟩
  have hR (i : Fin k) : C.cell i ∈ R ↔ j ≤ i.val :=
    ⟨fun ⟨d, hd, he⟩ => C.injective_cell he ▸ hd, fun h => ⟨i, h, rfl⟩⟩
  have hcov (i : Fin k) : C.cell i ∈ L ∨ C.cell i ∈ R :=
    (lt_or_ge i.val j).imp (hL i).mpr (hR i).mpr
  have hdis : Disjoint L R := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, hi, rfl⟩ hr
    exact (not_lt_of_ge ((hR i).mp hr)) hi
  have hbd (i : Fin k) : (C.cell i ∩ bd π.S).Nonempty := by
    have hi : C.cell i ∈ {c ∈ π.Γ.C | (c ∩ Θ).Nonempty} := C.range_cell ▸ mem_range_self i
    exact (π.Γ.border_cell_subset_cuff hi.1 C.cuff_mem hi.2).2.1 ▸ hi.2
  have hends {d i₁ i₂ : Fin k} (h₁ : C.cell i₁ ∈ L) (h₂ : C.cell i₂ ∈ R)
      (hd : C.node d ∈ tilde (C.cell i₁) ∩ tilde (C.cell i₂)) :
      d = l ∨ d = r := by
    have hi := (hL i₁).mp h₁
    have hj := (hR i₂).mp h₂
    have hmod₁ : (i₁.val + 1) % k = i₁.val + 1 :=
      Nat.mod_eq_of_lt (by have := i₂.2; omega)
    have hmod₂ : (i₂.val + 1) % k = if i₂.val + 1 = k then 0 else i₂.val + 1 := by
      split
      · simp_all
      · exact Nat.mod_eq_of_lt (by have := i₂.2; omega)
    have hjk : j % k = j := Nat.mod_eq_of_lt (by have := i₂.2; omega)
    rw [C.cell_tilde i₁, C.cell_tilde i₂] at hd
    have ha : d.val = i₁.val ∨ d.val = i₁.val + 1 := by
      rcases hd.1 with h | h
      · exact Or.inl (congrArg Fin.val (C.injective_node h))
      · exact Or.inr ((congrArg Fin.val (C.injective_node h)).trans hmod₁)
    have hb : d.val = i₂.val ∨ d.val = if i₂.val + 1 = k then 0 else i₂.val + 1 := by
      rcases hd.2 with h | h
      · exact Or.inl (congrArg Fin.val (C.injective_node h))
      · exact Or.inr ((congrArg Fin.val (C.injective_node h)).trans hmod₂)
    have hval : d.val = 0 ∨ d.val = j := by
      by_cases hs : i₂.val + 1 = k <;> simp [hs] at hb <;> omega
    exact hval.imp Fin.ext (fun h => Fin.ext (h.trans hjk.symm))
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

end Paper2.ExtDT2014
