module

public import Paper2.ExtNT2016.TripodCores

/-! Initial cores at the three feet of an exterior bridge. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The three fixed tails from the current foot positions to the ends of the arms. -/
def tripodOuterTails {c : V} {ends : Fin 3 → V}
    (P : ∀ i, G.Walk c (ends i)) (p : ∀ i, Fin ((P i).length + 1)) : Set V :=
  ⋃ i, {x | x ∈ ((P i).drop (p i).val).support}

/-- The original centre and the three prefixes before the feet give one core.
A connected exterior set gives the other core. Both avoid all three fixed tails. -/
theorem exists_initial_tripod_cores {c : V} {ends : Fin 3 → V} {region D : Set V}
    (P : ∀ i, G.Walk c (ends i)) (hP : ∀ i, (P i).IsPath)
    (hMeet : ∀ i j, i ≠ j → ∀ x ∈ (P i).support, x ∈ (P j).support → x = c)
    (p : ∀ i, Fin ((P i).length + 1)) (hp : ∀ i, 0 < (p i).val)
    (hRegion : ∀ i, {x | x ∈ (P i).support} ⊆ region)
    (hD : (G.induce D).Connected) (hDRegion : D ⊆ region)
    (hDDisj : ∀ i, Disjoint D {x | x ∈ (P i).support})
    (hDFeet : ∀ i, ∃ x ∈ D, G.Adj x ((P i).getVert (p i).val)) :
    ∃ C : TripodCores G (fun i => (P i).getVert (p i).val) region,
      C.second = D ∧ Disjoint C.first (tripodOuterTails P p) ∧
        Disjoint C.second (tripodOuterTails P p) := by
  let Q (i : Fin 3) := (P i).take (p i).val
  let R (i : Fin 3) := (P i).drop (p i).val
  let A (i : Fin 3) := walkPrefixVerts (Q i)
  have hQR (i : Fin 3) : (Q i).append (R i) = P i := (P i).append_take_drop_eq _
  have hQNon (i : Fin 3) : ¬ (Q i).Nil := by
    intro hn
    have hpos := hp i
    have hle := (p i).isLt
    have hz := hn.length_eq_zero
    change ((P i).take (p i).val).length = 0 at hz
    rw [Walk.take_length] at hz
    omega
  have hS (i : Fin 3) : (P i).support = (Q i).dropLast.support ++ (R i).support := by
    calc
      (P i).support = ((Q i).append (R i)).support := congrArg Walk.support (hQR i).symm
      _ = _ := by rw [Walk.support_append_eq_support_dropLast_append, Walk.support_dropLast (hQNon i)]
  have hLeft (i : Fin 3) : A i ⊆ {x | x ∈ (P i).support} := by
    intro x hx
    change x ∈ (P i).support
    rw [hS i, List.mem_append]
    exact Or.inl hx
  have hRight (i : Fin 3) : {x | x ∈ (R i).support} ⊆ {x | x ∈ (P i).support} := by
    intro x hx
    change x ∈ (P i).support
    rw [hS i, List.mem_append]
    exact Or.inr hx
  have hSeparated (i : Fin 3) : Disjoint (A i) {x | x ∈ (R i).support} := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hn := (hP i).support_nodup
    rw [hS i] at hn
    exact List.disjoint_of_nodup_append hn hx hy
  have hCentre (i : Fin 3) : c ∈ A i := (Q i).dropLast.start_mem_support
  have hTailCentre (i : Fin 3) : c ∉ (R i).support :=
    fun h => Set.disjoint_left.mp (hSeparated i) (hCentre i) h
  have hAvoid : Disjoint (⋃ i, A i) (tripodOuterTails P p) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j, {y | y ∈ (R j).support} from hy)
    by_cases h : i = j
    · subst j
      exact Set.disjoint_left.mp (hSeparated i) hi hj
    · have he := hMeet i j h x (hLeft i hi) (hRight j hj)
      exact hTailCentre j (he ▸ hj)
  have hDisjD : Disjoint D (tripodOuterTails P p) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, {y | y ∈ (R i).support} from hy)
    exact Set.disjoint_left.mp (hDDisj i) hx (hRight i hi)
  have hFirst : (G.induce (⋃ i, A i)).Connected := by
    apply G.induce_connected_of_patches c (Set.mem_iUnion.mpr ⟨0, hCentre 0⟩)
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨A i, subset_iUnion A i, hCentre i, hi,
      (Q i).dropLast.connected_induce_support ⟨c, hCentre i⟩ ⟨x, hi⟩⟩
  have hFootTail (i : Fin 3) : (P i).getVert (p i).val ∈ tripodOuterTails P p :=
    Set.mem_iUnion.mpr ⟨i, (R i).start_mem_support⟩
  refine ⟨⟨⋃ i, A i, D, hFirst, hD, ?_, hDRegion, ?_, ?_, ?_, ?_, hDFeet⟩,
    rfl, hAvoid, hDisjD⟩
  · rintro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hRegion i (hLeft i hi)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hDDisj i) hy (hLeft i hi)
  · intro i j h
    by_contra hij
    change (P i).getVert (p i).val = (P j).getVert (p j).val at h
    have hj := (P j).getVert_mem_support (p j).val
    rw [← h] at hj
    have he := hMeet i j hij _ ((P i).getVert_mem_support _) hj
    have hi : (P i).getVert (p i).val ∈ (R i).support := (R i).start_mem_support
    exact hTailCentre i (Eq.mp (congrArg (fun x : V => x ∈ (R i).support) he) hi)
  · exact fun i => ⟨fun h => Set.disjoint_left.mp hAvoid h (hFootTail i),
      fun h => Set.disjoint_left.mp hDisjD h (hFootTail i)⟩
  · intro i
    exact ⟨(Q i).penultimate, Set.mem_iUnion.mpr ⟨i, (Q i).dropLast.end_mem_support⟩,
      (Q i).adj_penultimate (hQNon i)⟩

end Paper2.ExtNT2016
