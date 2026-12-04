module

public import Paper2.ExtTW2022.Lemma28Drawn
public import Paper2.ExtTW2022.CrossSplice
public import Paper2.ExtTW2022.VortexArms
public import Paper2.ExtTW2022.VortexTransaction
import GraphMinor.Compute.Bridge13
import Mathlib.Data.Fin.VecNotation

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem vortex_users_le_depth_add_two {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {n m θ : ℕ} (N : R.Nest n) (hn : 2 ≤ n) (hDepth : R.rendition.dec.VortexDepthAtMost R.vortex θ)
    (K : TWLinkage G Ω.bar Ω.bar m)
    (hNo : ∀ i j k l, ¬ Ω.Crosses (K.first i) (K.first j) (K.last k) (K.last l))
    (hUses : ∀ i, ∃ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∈ (K.path i).edges) : m ≤ θ + 2 := by
  classical
  by_contra! hm
  have hm₂ : 2 ≤ m := by omega
  let D := R.rendition.dec
  obtain ⟨Ψ, hBar, hOrd, H, hH, hΘ⟩ := hDepth
  obtain ⟨P, hFirst, hOut, _, Q, hEnds, _, _, hUnion⟩ :=
    exists_vortex_arms_of_rim_linkage hS R N hn K hUses
  let inner (i : Fin (m + m)) : D.cellVertices R.vortex :=
    ⟨P.last i, discBd_subset R.vortex (P.last_mem i)⟩
  have hInnerBar (i) : inner i ∈ Ψ.bar := by
    rw [hBar]
    exact P.last_mem i
  have hFi : Function.Injective P.first := by
    intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (P.path i).start_mem_support
      (h.symm ▸ (P.path j).start_mem_support)
  have hLi : Function.Injective P.last := by
    intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (P.path i).end_mem_support
      (h.symm ▸ (P.path j).end_mem_support)
  have hInj : Function.Injective inner := fun _ _ h => hLi (congrArg Subtype.val h)
  have hCd (i j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd m j := by
    rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
    exact fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have hInl : Function.Injective (Fin.castAdd m : Fin m → Fin (m + m)) := Fin.castAdd_injective _ _
  have hBd : discBd R.vortex ∩ R.support ⊆ R.point '' D.nodes := by
    rintro p ⟨hp, hs⟩
    obtain ⟨v, rfl⟩ := D.boundary_vertices _ R.vortex_mem ⟨hp, hs⟩
    refine ⟨v, fun C hC hIn => ?_, rfl⟩
    by_cases h : R.vortex = C
    · exact hIn.2 (h ▸ hp)
    · exact D.shared_cell_vertices hS R.vortex_mem hC h ⟨discBd_subset R.vortex hp, hIn.1⟩ C hC hIn
  let A := range fun i : Fin m => inner (Fin.castAdd m i)
  let B := range fun i : Fin m => inner (Fin.natAdd m i)
  have hA : A ⊆ Ψ.bar := by rintro _ ⟨i, rfl⟩; exact hInnerBar _
  have hB : B ⊆ Ψ.bar := by rintro _ ⟨i, rfl⟩; exact hInnerBar _
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    exact hCd i j ((hInj h).symm)
  have hA₂ : ∃ a ∈ A, ∃ c ∈ A, a ≠ c := by
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
    exact ⟨_, mem_range_self i, _, mem_range_self j, hInj.ne (hInl.ne hij)⟩
  have hB₁ : B.Nonempty := ⟨_, mem_range_self (⟨0, by omega⟩ : Fin m)⟩
  have hNo' : ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ B, ∀ d ∈ B, ¬ Ψ.Crosses a c b d := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hCross
    obtain ⟨_, _, _, _, hij, hkl⟩ := Compute.crosses_mem_and_ne hCross
    have hij' : i ≠ j := fun h => hij (congrArg (fun x => inner (Fin.castAdd m x)) h)
    have hkl' : k ≠ l := fun h => hkl (congrArg (fun x => inner (Fin.natAdd m x)) h)
    let F : Fin 4 → Fin (m + m) := ![Fin.castAdd m i, Fin.natAdd m k, Fin.castAdd m j, Fin.natAdd m l]
    have hF : Function.Injective F := by
      intro x y h
      fin_cases x <;> fin_cases y <;> simp [F] at h ⊢ <;> first
      | exact (hij' h).elim
      | exact (hij' h.symm).elim
      | exact (hkl' h).elim
      | exact (hkl' h.symm).elim
      | have hv := congrArg Fin.val h
        simp at hv
        omega
    have h := (tight_boundary_linkage_preserves_crosses hS R hClean (D.closedDisc _ R.vortex_mem)
      (R.rendition.cells_le _ R.vortex_mem) Subset.rfl hBd P hOut hOrd ⟨F, hF⟩ (inner ∘ F)
      (fun _ => rfl) (fun _ => hInnerBar _)).mpr hCross
    change Ω.Crosses (P.first (Fin.castAdd m i)) (P.first (Fin.castAdd m j))
      (P.first (Fin.natAdd m k)) (P.first (Fin.natAdd m l)) at h
    rw [(hFirst i).1, (hFirst j).1, (hFirst k).2, (hFirst l).2] at h
    exact hNo i j k l h
  obtain ⟨a, c, X, ⟨i, rfl⟩, ⟨j, rfl⟩, hne, hSeg, hAX, hBX, hCross, _⟩ :=
    exists_segment_between_separated_terminals hA hB hAB hA₂ hB₁ hNo'
  have hij : i ≠ j := fun h => hne (congrArg (fun z => inner (Fin.castAdd m z)) h)
  let a := inner (Fin.castAdd m i)
  let c := inner (Fin.castAdd m j)
  let Y := Subtype.val '' X
  have hY : Y ⊆ D.boundary R.vortex := by
    rintro _ ⟨z, hz, rfl⟩
    change z ∈ Subtype.val ⁻¹' D.boundary R.vortex
    rw [← hBar]
    exact hSeg.1 hz
  have hXY : Subtype.val ⁻¹' Y = X := by
    ext z
    exact ⟨fun ⟨w, hw, he⟩ => Subtype.val_injective he ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  have hOpp {u v : V} (hu : u ∈ Y) (hv : v ∈ D.boundary R.vortex \ Y)
      (hua : u ≠ a.val) (huc : u ≠ c.val) (_ : v ≠ a.val) (_ : v ≠ c.val) :
      PairsCrossOn (discBd R.vortex) (R.point a.val) (R.point c.val) (R.point u) (R.point v) := by
    obtain ⟨u, hu, rfl⟩ := hu
    let v' : D.cellVertices R.vortex := ⟨v, discBd_subset R.vortex hv.1⟩
    have hv' : v' ∈ Ψ.bar \ X := ⟨hBar.symm ▸ (show v' ∈ Subtype.val ⁻¹' D.boundary R.vortex from hv.1),
      fun h => hv.2 ⟨v', h, rfl⟩⟩
    let point : D.cellVertices R.vortex ↪ S :=
      ⟨R.point ∘ Subtype.val, R.point.injective.comp Subtype.val_injective⟩
    exact (crosses_iff_pairs_cross_on (point := point) hOrd (hInnerBar _) (hInnerBar _) (hSeg.1 hu) hv'.1).mp
      (hCross ⟨hu, fun h => h.elim (fun ha => hua (congrArg Subtype.val ha))
        (fun hc => huc (congrArg Subtype.val hc))⟩ hv')
  let keep : Finset (Fin m) := Finset.univ.erase i |>.erase j
  have hKeep : keep.card + 2 = m := by
    simp [keep, Finset.card_erase_of_mem, hij.symm]
    omega
  let f : Fin keep.card → Fin m := fun k => (keep.equivFin.symm k).val
  have hf : Function.Injective f := Subtype.val_injective.comp keep.equivFin.symm.injective
  have hfNe (k) : f k ≠ i ∧ f k ≠ j := by
    have h := (keep.equivFin.symm k).property
    change f k ∈ keep at h
    simpa [keep, and_comm] using h
  let M : TWLinkage G Y (D.boundary R.vortex \ Y) keep.card := {
    first := Q.first ∘ f
    last := Q.last ∘ f
    path := fun k => Q.path (f k)
    isPath := fun k => Q.isPath (f k)
    first_mem := fun k => by
      change Q.first (f k) ∈ Y
      rw [(hEnds (f k)).1]
      exact ⟨_, hAX (mem_range_self (f k)), rfl⟩
    last_mem := fun k => by
      change Q.last (f k) ∈ D.boundary R.vortex \ Y
      rw [(hEnds (f k)).2]
      exact ⟨P.last_mem _, fun ⟨z, hz, he⟩ => (hBX (mem_range_self (f k))).2
        ((show z = inner (Fin.natAdd m (f k)) from Subtype.ext he) ▸ hz)⟩
    disjoint := fun _ _ h => Q.disjoint (hf.ne h) }
  have hPsub (k : Fin m) : twWalkVertices (P.path (Fin.castAdd m k)) ⊆
      twWalkVertices (K.path k) := fun _ hv => hUnion k ▸ Or.inr (Or.inl hv)
  have hQsub (k : Fin m) : twWalkVertices (Q.path k) ⊆ twWalkVertices (K.path k) :=
    fun _ hv => hUnion k ▸ Or.inl hv
  have hPE (k : Fin (m + m)) {e : G.edgeSet} (he : e ∈ D.cellEdges R.vortex) :
      e.val ∉ (P.path k).edges := by
    obtain ⟨⟨u, v⟩, huv⟩ := Sym2.mk_surjective e.val
    have hu : u ∈ e.val := huv ▸ Sym2.mem_iff.mpr (Or.inl rfl)
    have hv : v ∈ e.val := huv ▸ Sym2.mem_iff.mpr (Or.inr rfl)
    intro h
    have hU : u = P.last k := not_not.mp fun hn => hOut k u (Walk.mem_support_of_mem_edges h hu) hn
      (he ((D.drawing.line_vertices e u).mpr hu))
    have hV : v = P.last k := not_not.mp fun hn => hOut k v (Walk.mem_support_of_mem_edges h hv) hn
      (he ((D.drawing.line_vertices e v).mpr hv))
    have hEdge : s(u, v) ∈ G.edgeSet := by
      rw [show s(u, v) = e.val from huv]
      exact e.property
    have hAdj : G.Adj u v := G.mem_edgeSet.mp hEdge
    exact hAdj.ne (hU.trans hV.symm)
  have hh := interval_crossing_linkage_le_vortex_depth hS R hClean
    (P.path (Fin.castAdd m i)) (P.path (Fin.castAdd m j)) (P.first_mem _) (P.first_mem _)
    (hFi.ne (hInl.ne hij)) (fun e he => ⟨hPE _ he, hPE _ he⟩)
    hY (fun {_ _} => hOpp) hBar hH hΘ (hXY.symm ▸ hSeg) M
    (fun k => (K.disjoint (hfNe k).1.symm).mono (hPsub i) (hQsub (f k)))
    (fun k => (K.disjoint (hfNe k).2.symm).mono (hPsub j) (hQsub (f k)))
  omega

/-- A failure of drawn tightness yields a large exterior transaction on
the rendition rim. Its two sets of ends are separated in cyclic order. -/
theorem isTightDrawn_or_exterior_transaction {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {n θ : ℕ} (N : R.Nest n) (hn : 2 ≤ n) (_hθ : 2 ≤ θ)
    (hDepth : R.rendition.dec.VortexDepthAtMost R.vortex θ) :
    R.IsTightDrawn θ ∨
    ∃ m : ℕ, 2 * θ ≤ m + 1 ∧ ∃ K : TWLinkage G Ω.bar Ω.bar m,
      Disjoint (range K.first) (range K.last) ∧
      (∀ i j k l, ¬ Ω.Crosses (K.first i) (K.first j) (K.last k) (K.last l)) ∧
      ∀ i e, e ∈ R.rendition.dec.cellEdges R.vortex → e.val ∉ (K.path i).edges := by
  classical
  rcases isTightDrawn_or_large_transaction (θ := θ) hS R hClean N hn with h | h
  · exact Or.inl h
  obtain ⟨Δ, hΔ, hV, hSub, hBd, ⟨L⟩, Ψ, hBar, hOrd, A, B, hA, hB, hAB, Q, _⟩ := h
  obtain ⟨K, hEndDis, hNo⟩ := exists_rim_linkage_preserving_transaction_ends hS R hClean
    hΔ hSub hV hBd L hBar hOrd Q hA hB.1 hAB
  let Uses (i : Fin (3 * θ + 1)) : Prop :=
    ∃ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∈ (K.path i).edges
  let U := Finset.univ.filter Uses
  let W := Finset.univ.filter fun i => ¬ Uses i
  let f : Fin U.card → Fin (3 * θ + 1) := fun k => (U.equivFin.symm k).val
  have hf : Function.Injective f := Subtype.val_injective.comp U.equivFin.symm.injective
  have hU (i) : Uses (f i) := (Finset.mem_filter.mp (U.equivFin.symm i).property).2
  let K' : TWLinkage G Ω.bar Ω.bar U.card := {
    first := K.first ∘ f
    last := K.last ∘ f
    path := fun i => K.path (f i)
    isPath := fun i => K.isPath (f i)
    first_mem := fun i => K.first_mem (f i)
    last_mem := fun i => K.last_mem (f i)
    disjoint := fun _ _ h => K.disjoint (hf.ne h) }
  have hCount := vortex_users_le_depth_add_two hS R hClean N hn hDepth K'
    (fun _ _ _ _ => hNo _ _ _ _) hU
  have hCard : U.card + W.card = 3 * θ + 1 := by
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) Uses).trans (by simp)
  let g : Fin W.card → Fin (3 * θ + 1) := fun k => (W.equivFin.symm k).val
  have hg : Function.Injective g := Subtype.val_injective.comp W.equivFin.symm.injective
  have hW (i) : ¬ Uses (g i) := (Finset.mem_filter.mp (W.equivFin.symm i).property).2
  let P : TWLinkage G Ω.bar Ω.bar W.card := {
    first := K.first ∘ g
    last := K.last ∘ g
    path := fun i => K.path (g i)
    isPath := fun i => K.isPath (g i)
    first_mem := fun i => K.first_mem (g i)
    last_mem := fun i => K.last_mem (g i)
    disjoint := fun _ _ h => K.disjoint (hg.ne h) }
  have hFirst : range P.first ⊆ range K.first := fun _ ⟨i, h⟩ => ⟨g i, h⟩
  have hLast : range P.last ⊆ range K.last := fun _ ⟨i, h⟩ => ⟨g i, h⟩
  exact Or.inr ⟨_, by omega, P, hEndDis.mono hFirst hLast,
    fun i j k l => hNo (g i) (g j) (g k) (g l), fun i e he h => hW i ⟨e, he, h⟩⟩

end Paper2.ExtTW2022
