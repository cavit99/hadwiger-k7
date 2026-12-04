module

public import Paper2.ExtTW2022.BoundaryOrderTransfer
public import Paper2.ExtTW2022.BoundarySplice
import Mathlib.Data.Fin.VecNotation
import GraphMinor.GM09.Section2d

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- Label a terminal by its path and by which end of that path it is. -/
@[expose] def linkageTerminal {V : Type} {G : SimpleGraph V} {A B : Set V} {m : ℕ}
    (L : TWLinkage G A B m) : Fin m ⊕ Fin m → V := Sum.elim L.first L.last

/-- Splicing preserves the cyclic alternation of any four distinct
terminals, including quadruples which use only part of a cross. -/
theorem exists_rim_linkage_preserving_terminal_order {S V : Type} [TopologicalSpace S]
    [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hVor : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (R.rendition.dec.boundary Δ).ncard)
    {U : Set V} (hU : U ⊆ R.rendition.dec.discVertices Δ) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {A B : Set U} {m : ℕ} (Q : TWLinkage (G.induce U) A B m) (hAB : Disjoint A B)
    (hA : A ⊆ Ψ.bar) (hB : B ⊆ Ψ.bar) :
    ∃ K : TWLinkage G Ω.bar Ω.bar m,
      (∀ i, ((Q.path i).map (⟨Subtype.val, fun h => h⟩ : G.induce U →g G)).IsSubwalk (K.path i) ∧
        twWalkVertices (K.path i) ∩ U = Subtype.val '' twWalkVertices (Q.path i)) ∧
      Function.Injective (linkageTerminal K) ∧ ∀ J : Fin 4 ↪ Fin m ⊕ Fin m,
        Ω.Crosses (linkageTerminal K (J 0)) (linkageTerminal K (J 2))
          (linkageTerminal K (J 1)) (linkageTerminal K (J 3)) ↔
        Ψ.Crosses (linkageTerminal Q (J 0)) (linkageTerminal Q (J 2))
          (linkageTerminal Q (J 1)) (linkageTerminal Q (J 3)) := by
  classical
  obtain ⟨P, hRange, hOutside⟩ := exists_linkage_to_tight_boundary hS R hΔ hSub hVor hBd L
  have hTo {T : Set U} (h : T ⊆ Ψ.bar) : Subtype.val '' T ⊆ R.rendition.dec.boundary Δ := by
    rintro _ ⟨u, hu, rfl⟩
    change u ∈ Subtype.val ⁻¹' R.rendition.dec.boundary Δ
    rw [← hBar]
    exact h hu
  obtain ⟨K, f, g, hK⟩ := exists_spliced_boundary_linkage_with_ends P hRange
    (fun i v hv hu => not_not.mp fun h => hOutside i v hv h (hU hu)) Q hAB (hTo hA) (hTo hB)
  let F : Fin m ⊕ Fin m → Fin (R.rendition.dec.boundary Δ).ncard := Sum.elim f g
  have hFirst : Function.Injective P.first := by
    intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (P.path i).start_mem_support
      (h.symm ▸ (P.path j).start_mem_support)
  have hOuter (i : Fin m ⊕ Fin m) : linkageTerminal K i = P.first (F i) := by
    rcases i with i | i
    · exact (hK i).2.2.1
    · exact (hK i).2.2.2.1
  have hInner (i : Fin m ⊕ Fin m) : (linkageTerminal Q i).val = P.last (F i) := by
    rcases i with i | i
    · exact (hK i).1.symm
    · exact (hK i).2.1.symm
  have hTerm : Function.Injective (linkageTerminal Q) := by
    rintro (i | i) (j | j) h
    · change Q.first i = Q.first j at h
      have hij : i = j := Classical.byContradiction fun hn => Set.disjoint_left.mp (Q.disjoint hn)
        (Q.path i).start_mem_support (h.symm ▸ (Q.path j).start_mem_support)
      exact congrArg Sum.inl hij
    · change Q.first i = Q.last j at h
      exact (Set.disjoint_left.mp hAB (Q.first_mem i) (h.symm ▸ Q.last_mem j)).elim
    · change Q.last i = Q.first j at h
      exact (Set.disjoint_left.mp hAB (Q.first_mem j) (h ▸ Q.last_mem i)).elim
    · change Q.last i = Q.last j at h
      have hij : i = j := Classical.byContradiction fun hn => Set.disjoint_left.mp (Q.disjoint hn)
        (Q.path i).end_mem_support (h.symm ▸ (Q.path j).end_mem_support)
      exact congrArg Sum.inr hij
  have hF : Function.Injective F := fun i j h =>
    hTerm (Subtype.ext ((hInner i).trans (h ▸ (hInner j).symm)))
  have hIn (i : Fin m ⊕ Fin m) : linkageTerminal Q i ∈ Ψ.bar := by
    rcases i with i | i
    · exact hA (Q.first_mem i)
    · exact hB (Q.last_mem i)
  refine ⟨K, fun i => (hK i).2.2.2.2, fun i j h => hF (hFirst ((hOuter i).symm.trans
    (h.trans (hOuter j)))), fun J => ?_⟩
  have h := tight_boundary_linkage_preserves_crosses hS R hClean hΔ hSub hVor hBd P hOutside
    hOrder ⟨F ∘ J, hF.comp J.injective⟩ (linkageTerminal Q ∘ J) (fun i => hInner (J i))
    (fun i => hIn (J i))
  simp only [Function.comp_apply, Function.Embedding.coeFn_mk] at h
  simpa only [← hOuter] using h

/-- Splicing an inner linkage to a clean rim preserves every crossing
between its paths, as well as the entire part in the inner graph. -/
theorem exists_rim_linkage_preserving_crosses {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hVor : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex)
      (R.rendition.dec.boundary Δ).ncard)
    {U : Set V} (hU : U ⊆ R.rendition.dec.discVertices Δ) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {A B : Set U} {m : ℕ} (Q : TWLinkage (G.induce U) A B m) (hAB : Disjoint A B)
    (hA : A ⊆ Ψ.bar) (hB : B ⊆ Ψ.bar) :
    ∃ P : TWLinkage G Ω.bar Ω.bar m,
      (∀ i, ((Q.path i).map (⟨Subtype.val, fun h => h⟩ : G.induce U →g G)).IsSubwalk (P.path i) ∧
        twWalkVertices (P.path i) ∩ U = Subtype.val '' twWalkVertices (Q.path i)) ∧
      ∀ ⦃i j⦄, i ≠ j →
        (Ω.Crosses (P.first i) (P.last i) (P.first j) (P.last j) ↔
          Ψ.Crosses (Q.first i) (Q.last i) (Q.first j) (Q.last j)) := by
  classical
  obtain ⟨P, hRange, hOutside⟩ := exists_linkage_to_tight_boundary hS R hΔ hSub hVor hBd L
  have hTouch (i) (v) (hv : v ∈ twWalkVertices (P.path i)) (hu : v ∈ U) : v = P.last i :=
    not_not.mp fun h => hOutside i v hv h (hU hu)
  have hTo {D : Set U} (h : D ⊆ Ψ.bar) : Subtype.val '' D ⊆ R.rendition.dec.boundary Δ := by
    rintro x ⟨u, hu, rfl⟩
    change u ∈ Subtype.val ⁻¹' R.rendition.dec.boundary Δ
    rw [← hBar]
    exact h hu
  obtain ⟨K, f, g, hK⟩ := exists_spliced_boundary_linkage_with_ends P hRange hTouch Q hAB
    (hTo hA) (hTo hB)
  refine ⟨K, fun i => (hK i).2.2.2.2, fun i j hij => ?_⟩
  let J : Fin 4 → Fin (R.rendition.dec.boundary Δ).ncard := ![f i, f j, g i, g j]
  let E : Fin 4 → U := ![Q.first i, Q.first j, Q.last i, Q.last j]
  have hF : Q.first i ≠ Q.first j := fun h => Set.disjoint_left.mp (Q.disjoint hij)
    (Q.path i).start_mem_support (h.symm ▸ (Q.path j).start_mem_support)
  have hL : Q.last i ≠ Q.last j := fun h => Set.disjoint_left.mp (Q.disjoint hij)
    (Q.path i).end_mem_support (h.symm ▸ (Q.path j).end_mem_support)
  have hFL (x y : Fin m) : Q.first x ≠ Q.last y := fun h =>
    Set.disjoint_left.mp hAB (Q.first_mem x) (h.symm ▸ Q.last_mem y)
  have hE : Function.Injective E := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [E] at h ⊢ <;> first
      | exact (hF h).elim
      | exact (hF h.symm).elim
      | exact (hL h).elim
      | exact (hL h.symm).elim
      | exact (hFL _ _ h).elim
      | exact (hFL _ _ h.symm).elim
  have hEnds (j' : Fin 4) : (E j').val = P.last (J j') := by
    fin_cases j' <;> simp [E, J, (hK i).1, (hK i).2.1, (hK j).1, (hK j).2.1]
  have hJ : Function.Injective J := by
    intro x y he
    apply hE
    exact Subtype.ext ((hEnds x).trans (he ▸ (hEnds y).symm))
  have hIn (j' : Fin 4) : E j' ∈ Ψ.bar := by
    fin_cases j'
    · exact hA (Q.first_mem i)
    · exact hA (Q.first_mem j)
    · exact hB (Q.last_mem i)
    · exact hB (Q.last_mem j)
  have hCross := tight_boundary_linkage_preserves_crosses hS R hClean hΔ hSub hVor hBd P
    hOutside hOrder ⟨J,hJ⟩ E hEnds hIn
  rw [(hK i).2.2.1, (hK j).2.2.1, (hK i).2.2.2.1, (hK j).2.2.2.1]
  exact hCross

/-- Splice a transaction to the rendition rim. The two sets of terminal
vertices remain separated in cyclic order. -/
theorem exists_rim_linkage_preserving_transaction_ends {S V : Type} [TopologicalSpace S]
    [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hVor : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (R.rendition.dec.boundary Δ).ncard)
    {Ψ : CyclicPerm (R.rendition.dec.discVertices Δ)}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {A B : Set (R.rendition.dec.discVertices Δ)} {m : ℕ}
    (Q : TWLinkage (G.induce (R.rendition.dec.discVertices Δ)) A B m)
    (hA : twSegment Ψ A) (hB : B ⊆ Ψ.bar) (hAB : Disjoint A B) :
    ∃ K : TWLinkage G Ω.bar Ω.bar m, Disjoint (range K.first) (range K.last) ∧
      ∀ i j k l, ¬ Ω.Crosses (K.first i) (K.first j) (K.last k) (K.last l) := by
  classical
  obtain ⟨P, hRange, hOutside⟩ := exists_linkage_to_tight_boundary hS R hΔ hSub hVor hBd L
  have hTo {D : Set (R.rendition.dec.discVertices Δ)} (h : D ⊆ Ψ.bar) :
      Subtype.val '' D ⊆ R.rendition.dec.boundary Δ := by
    rintro x ⟨u, hu, rfl⟩
    change u ∈ Subtype.val ⁻¹' R.rendition.dec.boundary Δ
    rw [← hBar]
    exact h hu
  obtain ⟨K, f, g, hK⟩ := exists_spliced_boundary_linkage_with_ends P hRange
    (fun i v hv hin => not_not.mp fun h => hOutside i v hv h hin) Q hAB (hTo hA.1) (hTo hB)
  have hFirst : Function.Injective P.first := by
    intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (P.path i).start_mem_support
      (h.symm ▸ (P.path j).start_mem_support)
  have hDis : Disjoint (range K.first) (range K.last) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    have e := hFirst ((hK j).2.2.2.1.symm.trans (h.trans (hK i).2.2.1))
    have he : Q.first i = Q.last j := Subtype.ext ((hK i).1.symm.trans (e ▸ (hK j).2.1))
    exact Set.disjoint_left.mp hAB (Q.first_mem i) (he.symm ▸ Q.last_mem j)
  refine ⟨K, hDis, fun i j k l hCross => ?_⟩
  let J : Fin 4 → Fin (R.rendition.dec.boundary Δ).ncard := ![f i, g k, f j, g l]
  let E : Fin 4 → R.rendition.dec.discVertices Δ := ![Q.first i, Q.last k, Q.first j, Q.last l]
  let F : Fin 4 → V := ![K.first i, K.last k, K.first j, K.last l]
  have hF (i' : Fin 4) : F i' = P.first (J i') := by
    fin_cases i' <;> simp [F, J, (hK i).2.2.1, (hK j).2.2.1, (hK k).2.2.2.1, (hK l).2.2.2.1]
  have hFInj : Function.Injective F := by
    rcases hCross with h | h
    · intro x y he
      have hn := h.1
      fin_cases x <;> fin_cases y <;> simp [F] at he ⊢ <;> simp_all
    · intro x y he
      have hn := h.1
      fin_cases x <;> fin_cases y <;> simp [F] at he ⊢ <;> simp_all
  have hJ : Function.Injective J := fun x y he => hFInj ((hF x).trans (he ▸ (hF y).symm))
  have hE (i' : Fin 4) : (E i').val = P.last (J i') := by
    fin_cases i' <;> simp [E, J, (hK i).1, (hK j).1, (hK k).2.1, (hK l).2.1]
  have hIn (i' : Fin 4) : E i' ∈ Ψ.bar := by
    fin_cases i'
    · exact hA.1 (Q.first_mem i)
    · exact hB (Q.last_mem k)
    · exact hA.1 (Q.first_mem j)
    · exact hB (Q.last_mem l)
  have h' := (tight_boundary_linkage_preserves_crosses hS R hClean hΔ hSub hVor hBd P
    hOutside hOrder ⟨J, hJ⟩ E hE hIn).mp (by
      change Ω.Crosses (P.first (J 0)) (P.first (J 2)) (P.first (J 1)) (P.first (J 3))
      rw [← hF, ← hF, ← hF, ← hF]
      exact hCross)
  have hNot (i' : Fin m) : Q.last i' ∉ A := fun h => Set.disjoint_left.mp hAB h (Q.last_mem i')
  change Ψ.Crosses (Q.first i) (Q.first j) (Q.last k) (Q.last l) at h'
  rcases h' with h' | h'
  · exact hA.2 (Q.first_mem i) (Q.first_mem j) (hNot k) (hNot l) h'
  · exact hA.2 (Q.first_mem j) (Q.first_mem i) (hNot k) (hNot l) (Ψ.isClockwise4_rotate h')

end Paper2.ExtTW2022
