module

public import Paper2.ExtKNTW18.OrderedRegionClassification
import Paper2.ExtKNTW18.PoorRuralWindmills
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section2e
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S T : Society V E}

private theorem exists_mark_between_neighbours {m n : ℕ} (hm : 0 < m)
    (p : Fin (m + 1) ↪o Fin n) (hp₀ : (p 0).val = 0) (hp₁ : (p (Fin.last m)).val + 1 = n)
    (D : Finset (Fin n))
    (hgap : ∀ i : Fin m, ∃ j ∈ D, j ∉ Icc (p i.castSucc) (p i.succ)) :
    ∃ (i : Fin (m + 1)) (j k : Fin n), j ∈ D ∧ k ∈ D ∧ j < p i ∧ p i < k := by
  classical
  obtain ⟨j, hj, _⟩ := hgap ⟨0, hm⟩
  let j₀ := D.min' ⟨j, hj⟩
  have hj₀ : j₀ ∈ D := Finset.min'_mem _ _
  let K := (Finset.univ : Finset (Fin (m + 1))).filter fun i => p i ≤ j₀
  have hK : K.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change (p 0).val ≤ j₀.val
    omega⟩⟩
  let i := K.max' hK
  have hi := (Finset.mem_filter.mp (Finset.max'_mem K hK)).2
  have hi' : i.val < m := by
    by_contra! hn
    have he : i = Fin.last m := Fin.ext (by have := i.isLt; simpa using (show i.val = m by omega))
    have hlast : ∀ k : Fin n, k ≤ p (Fin.last m) := fun k => by
      change k.val ≤ (p (Fin.last m)).val
      have := k.isLt
      omega
    let a : Fin m := ⟨m - 1, by omega⟩
    have ha : a.succ = Fin.last m := Fin.ext (by dsimp [a]; omega)
    obtain ⟨k, hk, hkgap⟩ := hgap a
    exact hkgap ⟨(p.monotone (Fin.le_last _)).trans
      ((he ▸ hi : p (Fin.last m) ≤ j₀).trans (Finset.min'_le _ _ hk)), ha.symm ▸ hlast k⟩
  let a : Fin m := ⟨i.val, hi'⟩
  have hcast : a.castSucc = i := Fin.ext rfl
  have hstep : j₀ < p a.succ := by
    by_contra! h
    have hh : a.succ ≤ i := Finset.le_max' K _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    change i.val + 1 ≤ i.val at hh
    omega
  obtain ⟨k, hk, hkgap⟩ := hgap a
  refine ⟨a.succ, j₀, k, hj₀, hk, hstep, lt_of_not_ge fun h => hkgap ⟨?_, h⟩⟩
  exact (hcast.symm ▸ hi : p a.castSucc ≤ j₀).trans (Finset.min'_le _ _ hk)

/-- When the hub has perimeter neighbours on opposite sides of a marked
interface vertex, they give two possible spokes avoiding that longitude.
Each spoke ends at its first outer root, which is still on the chosen side. -/
theorem two_sided_spokes_of_perimeter_neighbours {A : Graph V E} (hA : A ≤ S.G)
    {x y z : V} (hz : z ∉ V(A)) {W : GraphWalk A x y} (hW : W.IsSimple)
    {m : ℕ} (hm : 0 < m) (p : Fin (m + 1) ↪o Fin W.support.length)
    (hp₀ : (p 0).val = 0) (hp₁ : (p (Fin.last m)).val + 1 = W.support.length)
    (u : Fin (m + 1) → V) (L : Fin (m + 1) → Graph V E)
    (hL : ∀ i, IsGraphPathWithEnds A (L i) (W.support.get (p i)) (u i) ∧ u i ∈ S.Ω.bar ∧
      V(L i) ∩ V(walkSubgraph W) = {W.support.get (p i)} ∧ V(L i) ∩ S.Ω.bar ⊆ {u i})
    (hLd : Pairwise fun i j => Disjoint V(L i) V(L j))
    (hbar : ∀ v ∈ V(walkSubgraph W) ∩ S.Ω.bar, ∃ i, W.support.get (p i) = v ∧ u i = v)
    (hgap : ∀ i : Fin m, ∃ j : Fin W.support.length,
      S.G.Adj z (W.support.get j) ∧ j ∉ Icc (p i.castSucc) (p i.succ)) :
    ∃ k : Fin (m + 1), ∀ right : Bool, ∃ i : Fin (m + 1), (if right then k < i else i < k) ∧
      ∃ Q, u i ≠ z ∧ IsGraphPathWithEnds S.G Q z (u i) ∧
        V(Q) ∩ S.Ω.bar ⊆ {z, u i} ∧ V(Q) \ {z} ⊆ V(A) ∧ Disjoint V(Q) V(L k) := by
  classical
  let D := (Finset.univ : Finset (Fin W.support.length)).filter fun j => S.G.Adj z (W.support.get j)
  have hD {j : Fin W.support.length} : j ∈ D ↔ S.G.Adj z (W.support.get j) := by simp [D]
  obtain ⟨k, a, b, ha, hb, hak, hkb⟩ := exists_mark_between_neighbours hm p hp₀ hp₁ D
    (fun i => by
      obtain ⟨j, hj, h⟩ := hgap i
      exact ⟨j, hD.mpr hj, h⟩)
  refine ⟨k, fun right => ?_⟩
  let i := if right then Fin.last m else 0
  let j := if right then b else a
  let side (r : Fin W.support.length) : Prop := if right then p k < r else r < p k
  have hji : side j := by cases right <;> simpa [j, side] using (show _ from by first | exact hak | exact hkb)
  have hpi : side (p i) := by
    cases right
    · have h : p 0 ≤ a := by change (p 0).val ≤ a.val; omega
      simpa [i, side] using h.trans_lt hak
    · have h : b ≤ p (Fin.last m) := by
        change b.val ≤ (p (Fin.last m)).val
        have := b.isLt
        omega
      simpa [i, side] using hkb.trans_le h
  have hji' : S.G.Adj z (W.support.get j) := by
    cases right
    · exact hD.mp ha
    · exact hD.mp hb
  have hi : i ≠ k := by
    rintro rfl
    cases right <;> simp [side] at hpi
  have piece : ∃ B ≤ walkSubgraph W,
      IsGraphPathWithEnds A B (W.support.get j) (W.support.get (p i)) ∧
      ∀ v ∈ V(B), ∃ r, side r ∧ W.support.get r = v := by
    by_cases h : j ≤ p i
    · obtain ⟨B, hB, hpath, hV⟩ :=
        exists_subpath_of_support_indices hW (show j.val ≤ (p i).val from h) (p i).isLt
      refine ⟨B, hB, hpath, fun v hv => ?_⟩
      obtain ⟨r, hr, hjr, hri, he⟩ := hV ▸ hv
      refine ⟨⟨r, hr⟩, ?_, he⟩
      cases right
      · exact (show (⟨r, hr⟩ : Fin W.support.length) ≤ p i from hri).trans_lt hpi
      · exact hji.trans_le (show j ≤ (⟨r, hr⟩ : Fin W.support.length) from hjr)
    · have h' : p i ≤ j := le_of_not_ge h
      obtain ⟨B, hB, hpath, hV⟩ :=
        exists_subpath_of_support_indices hW (show (p i).val ≤ j.val from h') j.isLt
      refine ⟨B, hB, hpath.symm, fun v hv => ?_⟩
      obtain ⟨r, hr, hir, hrj, he⟩ := hV ▸ hv
      refine ⟨⟨r, hr⟩, ?_, he⟩
      cases right
      · exact (show (⟨r, hr⟩ : Fin W.support.length) ≤ j from hrj).trans_lt hji
      · exact hpi.trans_le (show p i ≤ (⟨r, hr⟩ : Fin W.support.length) from hir)
  obtain ⟨B, hB, hBpath, hBv⟩ := piece
  have hBL : V(B) ∩ V(L i) = {W.support.get (p i)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hBpath.right_mem, (hL i).1.left_mem⟩)
    rintro v ⟨hvB, hvL⟩
    exact (hL i).2.2.1 ▸ ⟨hvL, hB.vertexSet_mono hvB⟩
  let C := subgraphUnion A B (L i)
  have hC : IsGraphPathWithEnds A C (W.support.get j) (u i) :=
    hBpath.subgraphUnion (hL i).1 hBL
  have hCV : V(C) = V(B) ∪ V(L i) := vertexSet_subgraphUnion _ _ _
  obtain ⟨e, he⟩ := hji'
  have hzj : z ≠ W.support.get j := fun h => hz (h.symm ▸ hC.le.vertexSet_mono hC.left_mem)
  let F := singleEdgeSubgraph S.G e
  have hF : IsGraphPathWithEnds S.G F z (W.support.get j) :=
    (isGraphPathWithEnds_singleEdgeSubgraph hzj he).mono (singleEdgeSubgraph_le _ _)
  have hFV : V(F) = {z, W.support.get j} := vertexSet_singleEdgeSubgraph_eq_pair he
  have hFC : V(F) ∩ V(C) = {W.support.get j} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hF.right_mem, hC.left_mem⟩)
    rintro v ⟨hvF, hvC⟩
    rcases (hFV ▸ hvF : v ∈ ({z, W.support.get j} : Set V)) with rfl | rfl
    · exact (hz (hC.le.vertexSet_mono hvC)).elim
    · exact mem_singleton _
  let G := subgraphUnion S.G F C
  have hG := hF.subgraphUnion (hC.mono hA) hFC
  have hGV : V(G) = {z} ∪ V(C) := by
    change V(subgraphUnion S.G F C) = _
    rw [vertexSet_subgraphUnion, hFV, ← singleton_union, union_assoc,
      union_eq_right.mpr (singleton_subset_iff.mpr hC.left_mem)]
  have huiz : u i ≠ z := fun h => hz (h ▸ hC.le.vertexSet_mono hC.right_mem)
  obtain ⟨v, hv, Q, hQG, hQ, hQbar, _⟩ := hG.exists_first_hit
    (show (V(G) ∩ (S.Ω.bar \ {z})).Nonempty from
      ⟨u i, hG.right_mem, (hL i).2.1, huiz⟩)
  have vC : v ∈ V(C) := ((hGV ▸ hv.1) : v ∈ {z} ∪ V(C)).resolve_left hv.2.2
  have foot : ∃ a, side (p a) ∧ u a = v := by
    rcases (hCV ▸ vC : v ∈ V(B) ∪ V(L i)) with hvB | hvL
    · obtain ⟨r, hr, he⟩ := hBv v hvB
      obtain ⟨a, ha, hu⟩ := hbar v ⟨hB.vertexSet_mono hvB, hv.2.1⟩
      have hr' : p a = r := hW.get_inj_iff.mp (ha.trans he.symm)
      exact ⟨a, hr'.symm ▸ hr, hu⟩
    · exact ⟨i, hpi, (mem_singleton_iff.mp ((hL i).2.2.2 ⟨hvL, hv.2.1⟩)).symm⟩
  obtain ⟨a, ha, rfl⟩ := foot
  refine ⟨a, ?_, Q, hv.2.2, hQ.mono hG.le, ?_, ?_, ?_⟩
  · cases right
    · exact p.lt_iff_lt.mp ha
    · exact p.lt_iff_lt.mp ha
  · rintro v ⟨hvQ, hvbar⟩
    by_cases hz' : v = z
    · exact Or.inl hz'
    · exact Or.inr (mem_singleton_iff.mp (hQbar ▸ ⟨hvQ, hvbar, hz'⟩))
  · exact fun v hv => hC.le.vertexSet_mono ((hGV ▸ hQG.vertexSet_mono hv.1 :
      v ∈ {z} ∪ V(C)).resolve_left hv.2)
  · refine Set.disjoint_left.mpr fun v hv hLk => ?_
    rcases (hGV ▸ hQG.vertexSet_mono hv : v ∈ {z} ∪ V(C)) with rfl | hvC
    · exact hz ((hL k).1.le.vertexSet_mono hLk)
    rcases (hCV ▸ hvC : v ∈ V(B) ∪ V(L i)) with hvB | hvL
    · obtain ⟨r, hr, hr'⟩ := hBv v hvB
      have he : v = W.support.get (p k) :=
        mem_singleton_iff.mp ((hL k).2.2.1 ▸ ⟨hLk, hB.vertexSet_mono hvB⟩)
      have he' : r = p k := hW.get_inj_iff.mp (hr'.trans he)
      cases right <;> simp [side, he'] at hr
    · exact Set.disjoint_left.mp (hLd hi) hvL hLk

private theorem OrderedMinimumBumpRegions.roots_nonempty {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) : (R.roots i).Nonempty := by
  obtain ⟨P, a, _, hP, _, hd⟩ := R.interior_bump i
  exact ⟨a, by
    by_contra ha
    exact Set.disjoint_left.mp hd hP.1.1.left_mem (R.complement_right i ⟨hP.1.2.2.1, ha⟩)⟩

theorem OrderedMinimumBumpRegions.disjoint_roots {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) :
    Pairwise fun i j => Disjoint (R.roots i) (R.roots j) := by
  classical
  choose a ha using R.roots_nonempty
  intro i j hij
  refine Set.disjoint_left.mpr fun v hi hj => ?_
  let f := Function.update (Function.update a i v) j v
  have hf (l : Fin r) : f l ∈ R.roots l := by
    by_cases hlj : l = j
    · subst l
      simpa [f] using hj
    by_cases hli : l = i
    · subst l
      simpa [f, Function.update_of_ne hlj] using hi
    · simpa [f, Function.update_of_ne hlj, Function.update_of_ne hli] using ha l
  have he : f i = f j := by simp [f, Function.update_of_ne hij]
  exact hij (List.nodup_ofFn.mp (R.clockwise f hf).1 he)

/-- At most one root interval straddles the cut of the linear enumeration,
and at most one further interval needs to be discarded per deleted
vertex. The resulting root sets are entire intervals of the original
boundary. -/
theorem OrderedMinimumBumpRegions.select_full_boundary_intervals {k r m n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V} (hZ : Z ⊆ V(S.G))
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (hm : m + Z.ncard + 1 ≤ r) :
    ∃ (e : Fin m ↪o Fin r) (l u : Fin m → Fin n),
      (∀ i, l i ≤ u i ∧ R.roots (e i) = t '' Icc (l i) (u i)) ∧
      Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)) := by
  classical
  let Tidx := (Finset.univ : Finset (Fin n)).filter fun j => t j ∈ T.Ω.bar
  have hTidx {j : Fin n} : j ∈ Tidx ↔ t j ∈ T.Ω.bar := by simp [Tidx]
  have hTne : Tidx.Nonempty := by
    obtain ⟨v, hv⟩ := R.roots_nonempty ⟨0, by omega⟩
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hΩ.bar_subset (R.roots_boundary _ hv) : v ∈ range t)
    exact ⟨j, hTidx.mpr (R.roots_boundary _ hv)⟩
  let first := Tidx.min' hTne
  have hfirst : t first ∈ T.Ω.bar := hTidx.mp (Finset.min'_mem _ _)
  let I (i : Fin r) := (Finset.univ : Finset (Fin n)).filter fun j => t j ∈ R.roots i
  have hI {i : Fin r} {j : Fin n} : j ∈ I i ↔ t j ∈ R.roots i := by simp [I]
  have hne (i : Fin r) : (I i).Nonempty := by
    obtain ⟨v, hv⟩ := R.roots_nonempty i
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hΩ.bar_subset (R.roots_boundary i hv) : v ∈ range t)
    exact ⟨j, hI.mpr hv⟩
  let l (i : Fin r) := (I i).min' (hne i)
  let u (i : Fin r) := (I i).max' (hne i)
  have hl (i : Fin r) : t (l i) ∈ R.roots i := hI.mp (Finset.min'_mem _ _)
  have hu (i : Fin r) : t (u i) ∈ R.roots i := hI.mp (Finset.max'_mem _ _)
  have hlu (i : Fin r) : l i ≤ u i := Finset.min'_le _ _ (hI.mpr (hu i))
  have contents (i : Fin r) (hi : t first ∉ R.roots i) {j : Fin n}
      (hj : j ∈ Icc (l i) (u i)) (htj : t j ∈ T.Ω.bar) : t j ∈ R.roots i := by
    rcases hj.1.lt_or_eq with hlj | rfl
    · rcases hj.2.lt_or_eq with hju | rfl
      · by_contra hjX
        have hfl : first < l i := lt_of_le_of_ne
          (Finset.min'_le _ _ (hTidx.mpr (R.roots_boundary i (hl i)))) (fun he => hi (he ▸ hl i))
        let g : Fin 4 → Fin n := ![first, l i, j, u i]
        have hg : StrictMono g := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [g] <;> order
        have hc : S.Ω.IsClockwiseSeq ([t first] ++ [t (l i), t j, t (u i)]) := by
          simpa [Function.comp_def, g, List.ofFn_succ] using clockwise_sublist_of_strictMono ht hg
        have hcr : S.Ω.Crosses (t (l i)) (t (u i)) (t j) (t first) := Or.inl hc.append_comm
        exact (R.roots_fence i).2.2.2.2 _ (hl i) _ (hu i) ((List.nodup_ofFn.mp ht.1).ne (hlj.trans hju).ne)
          _ ⟨htj, hjX⟩ _ ⟨hfirst, hi⟩ ((List.nodup_ofFn.mp ht.1).ne (hfl.trans hlj).ne.symm)
          (hΩ.crosses_iff.mpr ⟨R.roots_boundary i (hl i), R.roots_boundary i (hu i), htj, hfirst, hcr⟩)
      · exact hu i
    · exact hl i
  have separate {i j : Fin r} (hne : i ≠ j) (hi : t first ∉ R.roots i) (hj : t first ∉ R.roots j) :
      Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)) := by
    refine Set.disjoint_left.mpr fun v hv hv' => ?_
    rcases le_total (l i) (l j) with h | h
    · exact Set.disjoint_left.mp (R.disjoint_roots hne)
        (contents i hi ⟨h, hv'.1.trans hv.2⟩ (R.roots_boundary j (hl j))) (hl j)
    · exact Set.disjoint_left.mp (R.disjoint_roots hne) (hl i)
        (contents j hj ⟨h, hv.1.trans hv'.2⟩ (R.roots_boundary i (hl i)))
  let bad := (Finset.univ : Finset (Fin r)).filter fun i =>
    t first ∈ R.roots i ∨ ¬ Disjoint (t '' Icc (l i) (u i)) Z
  let D := Z ∪ {t first}
  have hD : D.Finite := (S.finite_V.subset hZ).union (finite_singleton _)
  have pick (i : bad) : ∃ v ∈ D,
      (v = t first ∧ t first ∈ R.roots i) ∨
      (v ∈ Z ∧ v ∈ t '' Icc (l i) (u i) ∧ t first ∉ R.roots i) := by
    by_cases hi : t first ∈ R.roots i
    · exact ⟨_, Or.inr rfl, Or.inl ⟨rfl, hi⟩⟩
    · obtain ⟨v, hv, hvZ⟩ := Set.not_disjoint_iff.mp ((Finset.mem_filter.mp i.2).2.resolve_left hi)
      exact ⟨v, Or.inl hvZ, Or.inr ⟨hvZ, hv, hi⟩⟩
  choose f hf hloc using pick
  have hfirstZ : t first ∉ Z := (hΩ.1 ▸ hfirst : t first ∈ S.Ω.bar ∩ Zᶜ).2
  have hfi : Function.Injective f := by
    intro i j he
    by_contra hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hj := hloc j
    rw [← he] at hj
    rcases hloc i with ⟨hi, hiX⟩ | ⟨hiZ, hi, hiX⟩ <;>
      rcases hj with ⟨hj, hjX⟩ | ⟨hjZ, hj, hjX⟩
    · exact Set.disjoint_left.mp (R.disjoint_roots hne) hiX hjX
    · exact hfirstZ (hi ▸ hjZ)
    · exact hfirstZ (hj ▸ hiZ)
    · obtain ⟨a, ha, ha'⟩ := hi
      obtain ⟨b, hb, hb'⟩ := hj
      exact Set.disjoint_left.mp (separate hne hiX hjX) ha ((List.nodup_ofFn.mp ht.1
        (ha'.trans hb'.symm)).symm ▸ hb)
  have hbad : bad.card ≤ Z.ncard + 1 := by
    have hcard := ncard_le_ncard (range_subset_iff.mpr hf) hD
    rw [ncard_range_of_injective hfi, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
    exact hcard.trans ((ncard_union_le _ _).trans (by rw [ncard_singleton]))
  let good := (Finset.univ : Finset (Fin r)) \ bad
  have hgood : m ≤ good.card := by
    simp only [good, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let e := good.orderEmbOfCardLe hgood
  have fgood (i : Fin m) : t first ∉ R.roots (e i) ∧ Disjoint (t '' Icc (l (e i)) (u (e i))) Z := by
    have h := (Finset.mem_sdiff.mp (good.orderEmbOfCardLe_mem hgood i)).2
    simpa [bad] using h
  refine ⟨e, l ∘ e, u ∘ e, fun i => ⟨hlu _, ?_⟩,
    fun i j h => separate (e.injective.ne h) (fgood i).1 (fgood j).1⟩
  ext v
  constructor
  · intro hv
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hΩ.bar_subset (R.roots_boundary (e i) hv) : v ∈ range t)
    exact ⟨j, ⟨Finset.min'_le _ _ (hI.mpr hv), Finset.le_max' _ _ (hI.mpr hv)⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hjZ : t j ∉ Z := fun h => Set.disjoint_left.mp (fgood i).2 ⟨j, hj, rfl⟩ h
    exact contents (e i) (fgood i).1 hj (hΩ.1.symm ▸ ⟨hbar ▸ mem_range_self j, hjZ⟩)

/-- A minimum left side meets another left side only in their interfaces. -/
theorem OrderedMinimumBumpRegions.left_vertices_in_other_right {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {i j : Fin r} (hij : i ≠ j) :
    V(R.left i) ⊆ V(R.right j) := by
  let A := R.left i
  let B := R.right i
  let C := R.left j
  let D := R.right j
  let L := subgraphInter T.G A D
  let H := subgraphUnion T.G B C
  let L' := subgraphInter T.G B C
  let H' := subgraphUnion T.G A D
  have h₁ : IsGraphSeparation T.G L H :=
    Society.isGraphSeparation_inter_union (R.separation i) (IsGraphSeparation.symm (R.separation j))
  have h₂ : IsGraphSeparation T.G L' H' :=
    IsGraphSeparation.symm
      (Society.isGraphSeparation_union_inter (R.separation i) (IsGraphSeparation.symm (R.separation j)))
  have hroots {a b : Fin r} (hab : a ≠ b) : R.roots a ⊆ T.Ω.bar \ R.roots b :=
    fun v hv => ⟨R.roots_boundary a hv, fun h => Set.disjoint_left.mp (R.disjoint_roots hab) hv h⟩
  have hL : R.roots i ⊆ V(L) :=
    subset_inter (R.roots_left i) ((hroots hij).trans (R.complement_right j))
  have hH : T.Ω.bar \ R.roots i ⊆ V(H) := (R.complement_right i).trans subset_union_left
  have hL' : R.roots j ⊆ V(L') :=
    subset_inter ((hroots hij.symm).trans (R.complement_right i)) (R.roots_left j)
  have hH' : T.Ω.bar \ R.roots j ⊆ V(H') := (R.complement_right j).trans subset_union_right
  have hle := R.minimum i L H h₁ hL hH
  have hle' := R.minimum j L' H' h₂ hL' hH'
  have hsum := Society.ncard_separator_inter_union_add_le T.finite_V
    (R.separation i) (IsGraphSeparation.symm (R.separation j))
  change (V(L) ∩ V(H)).ncard + (V(H') ∩ V(L')).ncard ≤ (V(A) ∩ V(B)).ncard +
    (V(D) ∩ V(C)).ncard at hsum
  rw [inter_comm V(H'), inter_comm V(D)] at hsum
  change (V(A) ∩ V(B)).ncard ≤ (V(L) ∩ V(H)).ncard at hle
  change (V(C) ∩ V(D)).ncard ≤ (V(L') ∩ V(H')).ncard at hle'
  have hcard : (V(L) ∩ V(H)).ncard = (V(A) ∩ V(B)).ncard := by omega
  have he := R.minimal_left i L H h₁ hL hH hcard
    (subgraphInter_le_left (R.separation i).1 (R.separation j).2.1)
  intro v hv
  have hvL : v ∈ V(L) := he.symm ▸ hv
  exact hvL.2

private theorem path_to_region_interface {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {w a : V} {P : Graph V E}
    (hP : IsFromToPathWithEnds (R.left i) P (R.roots i)
      (V(R.left i) ∩ V(R.right i)) a w) :
    IsGraphPathWithEnds T.G P a w ∧ a ∈ R.roots i ∧
      V(P) \ {w} ⊆ V(R.left i) \ V(R.right i) ∧ V(P) ∩ T.Ω.bar ⊆ {a, w} := by
  refine ⟨hP.1.mono (R.separation i).1, hP.left_mem_X, ?_, ?_⟩
  · rintro v ⟨hv, hne⟩
    refine ⟨hP.1.le.vertexSet_mono hv, fun hvR => hne ?_⟩
    exact hP.eq_right_of_mem_Y hv ⟨hP.1.le.vertexSet_mono hv, hvR⟩
  · rintro v ⟨hv, hvbar⟩
    by_cases hvr : v ∈ R.roots i
    · exact Or.inl (hP.eq_left_of_mem_X hv hvr)
    · exact Or.inr (hP.eq_right_of_mem_Y hv
        ⟨hP.1.le.vertexSet_mono hv, R.complement_right i ⟨hvbar, hvr⟩⟩)

private theorem bump_in_original_society {Z : Set V} (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {P : Graph V E} {a b : V} (hP : IsBump T P a b) :
    IsBump S P a b := by
  refine ⟨⟨hP.1.1.mono (hTG ▸ deleteVertices_le _ _), hP.1.2.1,
    hΩ.bar_subset hP.1.2.2.1, hΩ.bar_subset hP.1.2.2.2⟩, ?_⟩
  rintro v ⟨hv, hvbar⟩
  exact hP.2 ⟨hv, hΩ.1.symm ▸ ⟨hvbar,
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hP.1.1.le.vertexSet_mono hv).2⟩⟩

/-- An exit through a specified longitude can stop on the first other
cap it meets and finish inside that cap. For disjoint caps this leaves
at most one other cap to exclude when choosing the spokes. -/
theorem OrderedMinimumBumpRegions.exiting_bump_with_first_contact {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (J : Set (Fin r))
    (hJ : J.Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (hlink : ∀ j ∈ J, ∀ w ∈ V(R.left j) ∩ V(R.right j), ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    {i : Fin r} (hi : i ∈ J) {a w : V} {P : Graph V E}
    (hP : IsFromToPathWithEnds (R.left i) P (R.roots i) (V(R.left i) ∩ V(R.right i)) a w)
    (hw : w ∉ T.Ω.bar) :
    ∃ b ∉ R.roots i, ∃ Q, IsBump T Q a b ∧ V(Q) ∩ V(R.left i) = V(P) ∧
      ∃ K : Finset (Fin r), K.card ≤ 1 ∧
        ∀ j ∈ J, j ≠ i → j ∉ K → Disjoint V(Q) V(R.left j) := by
  classical
  let Y := T.Ω.bar \ R.roots i
  let U : Society V E := ⟨T.G, T.Ω.restrict Y sdiff_subset, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar sdiff_subset).symm ▸ sdiff_subset.trans T.bar_subset⟩
  have hU : U.Ω.bar = Y := T.Ω.restrict_bar sdiff_subset
  let D := Y ∪ ⋃ j : {j // j ∈ J ∧ j ≠ i}, V(R.left j.val)
  obtain ⟨f, L, hL, _⟩ := exterior_linkage_of_minimum_separation (U := U) (R.separation i)
    (R.roots_left i) (R.complement_right i) hU.symm.subset (R.minimum i)
  have hwK := hP.right_mem_Y
  have hLw := hL w ⟨hwK.1, Or.inl hwK.2⟩
  obtain ⟨b, hb, M, hML, hM, hMD, _⟩ := hLw.2.1.exists_first_hit
    (show (V(L w) ∩ D).Nonempty from ⟨f w, hLw.2.1.right_mem, Or.inl (hU ▸ hLw.1)⟩)
  have hMT := hM.mono hLw.2.1.le
  obtain ⟨hPT, ha, _, hPbar⟩ := path_to_region_interface R i hP
  have meet : V(P) ∩ V(M) = {w} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hPT.right_mem, hMT.left_mem⟩)
    rintro v ⟨hvP, hvM⟩
    exact hLw.2.2 ▸ ⟨hML.vertexSet_mono hvM, hP.1.le.vertexSet_mono hvP⟩
  let C := subgraphUnion T.G P M
  have hC := hPT.subgraphUnion hMT meet
  have hCv : V(C) = V(P) ∪ V(M) := vertexSet_subgraphUnion _ _ _
  have hCleft : V(C) ∩ V(R.left i) = V(P) := by
    rw [hCv, union_inter_distrib_right, inter_eq_left.mpr hP.1.le.vertexSet_mono]
    refine union_eq_left.mpr fun v hv => ?_
    have h : v = w := mem_singleton_iff.mp (hLw.2.2 ▸ ⟨hML.vertexSet_mono hv.1, hv.2⟩)
    exact h.symm ▸ hPT.right_mem
  have first {v : V} (hv : v ∈ V(M)) (hvD : v ∈ D) : v = b :=
    mem_singleton_iff.mp (hMD ▸ ⟨hv, hvD⟩)
  have cb : V(C) ∩ T.Ω.bar ⊆ {a, b} := by
    rw [hCv]
    rintro v ⟨hvP | hvM, hv⟩
    · exact (hPbar ⟨hvP, hv⟩).elim Or.inl (fun he => (hw (he ▸ hv)).elim)
    · by_cases hh : v ∈ R.roots i
      · have he : v = w := mem_singleton_iff.mp
          (hLw.2.2 ▸ ⟨hML.vertexSet_mono hvM, R.roots_left i hh⟩)
        exact (hw (he ▸ hv)).elim
      · exact Or.inr (first hvM (Or.inl ⟨hv, hh⟩))
  have cap {j : Fin r} (hj : j ∈ J) (hne : j ≠ i) :
      V(C) ∩ V(R.left j) ⊆ {b} := by
    rw [hCv]
    rintro v ⟨hvP | hvM, hv⟩
    · exact (Set.disjoint_left.mp (hJ hi hj hne.symm) (hP.1.le.vertexSet_mono hvP) hv).elim
    · exact first hvM (Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hne⟩, hv⟩))
  by_cases hbY : b ∈ Y
  · refine ⟨b, hbY.2, C, ⟨⟨hC, fun he => hbY.2 (he ▸ ha), R.roots_boundary i ha, hbY.1⟩, cb⟩,
      hCleft, ?_⟩
    by_cases h : ∃ j : {j // j ∈ J ∧ j ≠ i}, b ∈ V(R.left j.val)
    · obtain ⟨j, hj⟩ := h
      refine ⟨{j.val}, by simp, fun l hl hli hlj => Set.disjoint_left.mpr fun v hv hvL => ?_⟩
      have he := mem_singleton_iff.mp (cap hl hli ⟨hv, hvL⟩)
      have hne : l ≠ j.val := by simpa using hlj
      exact Set.disjoint_left.mp (hJ j.2.1 hl hne.symm) hj (he ▸ hvL)
    · refine ⟨∅, by simp, fun j hj hji _ => Set.disjoint_left.mpr fun v hv hvJ => ?_⟩
      have he := mem_singleton_iff.mp (cap hj hji ⟨hv, hvJ⟩)
      exact h ⟨⟨j, hj, hji⟩, he ▸ hvJ⟩
  obtain ⟨j, hjb⟩ := mem_iUnion.mp (hb.2.resolve_left hbY)
  have hbK : b ∈ V(R.left j.val) ∩ V(R.right j.val) := by
    obtain ⟨v, hv, hvK⟩ := exists_mem_inter_of_isGraphPathWithEnds (R.separation j.val)
      hMT.symm hjb (R.left_vertices_in_other_right j.2.2.symm hwK.1)
    exact (first hv (Or.inr (mem_iUnion.mpr ⟨j, hvK.1⟩))) ▸ hvK
  obtain ⟨d, hd, F, hF, hFpath, hFbar⟩ := hlink j.val j.2.1 b hbK
  have hmeet : V(C) ∩ V(F) = {b} :=
    subset_antisymm (fun v hv => cap j.2.1 j.2.2 ⟨hv.1, hF.vertexSet_mono hv.2⟩)
      (singleton_subset_iff.mpr ⟨hC.right_mem, hFpath.left_mem⟩)
  have hdout : d ∉ R.roots i := fun h => Set.disjoint_left.mp (R.disjoint_roots j.2.2) hd h
  have hnb : b ∉ T.Ω.bar := fun h =>
    hbY ⟨h, fun hbroot => Set.disjoint_left.mp (hJ hi j.2.1 j.2.2.symm) (R.roots_left i hbroot) hjb⟩
  let Q := subgraphUnion T.G C F
  have hQv : V(Q) = V(C) ∪ V(F) := vertexSet_subgraphUnion _ _ _
  have hFd : Disjoint V(F) V(R.left i) := (hJ j.2.1 hi j.2.2).mono_left hF.vertexSet_mono
  refine ⟨d, hdout, Q, ⟨⟨hC.subgraphUnion hFpath hmeet, fun h => hdout (h ▸ ha),
    R.roots_boundary i ha, R.roots_boundary j.val hd⟩, ?_⟩,
    ?_, {j.val}, by simp, ?_⟩
  · rw [hQv]
    rintro v ⟨hvC | hvF, hv⟩
    · exact (cb ⟨hvC, hv⟩).elim Or.inl (fun h => (hnb (h ▸ hv)).elim)
    · exact (hFbar ⟨hvF, hv⟩).elim (fun h => (hnb (h ▸ hv)).elim) Or.inr
  · rw [hQv, union_inter_distrib_right, hCleft, hFd.inter_eq, union_empty]
  · intro l hl hli hlj
    have hne : l ≠ j.val := by simpa using hlj
    rw [hQv, disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr fun v hvC hvL => ?_,
      (hJ j.2.1 hl hne.symm).mono_left hF.vertexSet_mono⟩
    have he := mem_singleton_iff.mp (cap hl hli ⟨hvC, hvL⟩)
    exact Set.disjoint_left.mp (hJ j.2.1 hl hne.symm) hjb (he ▸ hvL)

private theorem exists_subfamily_avoiding_contacts {ι : Type} [DecidableEq ι]
    (f : ι → ι) (s : Finset ι) :
    ∃ I ⊆ s, s.card ≤ 3 * I.card ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ≠ j := by
  classical
  induction s using Finset.strongInductionOn
  next s ih =>
    by_cases hs : s.Nonempty
    swap
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      exact ⟨∅, Finset.empty_subset _, by simp [he], by simp⟩
    obtain ⟨v, hv, hvcard⟩ := Finset.exists_card_fiber_le_of_card_le_mul (f := f) hs
      (by simp : s.card ≤ s.card * 1)
    let K := (s.filter fun i => f i = v) ∪ {v, f v}
    have hK : K.card ≤ 3 := by
      have hpair := Finset.card_insert_le v ({f v} : Finset ι)
      rw [Finset.card_singleton] at hpair
      exact (Finset.card_union_le _ _).trans (by omega)
    have hvK : v ∈ K := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hss : s \ K ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h =>
      (Finset.mem_sdiff.mp (h.symm ▸ hv)).2 hvK⟩
    obtain ⟨I, hI, hcard, havo⟩ := ih (s \ K) hss
    have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hvK
    refine ⟨insert v I, Finset.insert_subset hv (hI.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvI, Nat.mul_succ]
      have hcover : s ⊆ (s \ K) ∪ K := fun i hi =>
        by_cases (fun h : i ∈ K => Finset.mem_union_right _ h)
          (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩))
      exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (by omega))
    · intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with hiv | hiI
      · subst i
        intro he
        have hjI := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hne)
        exact (Finset.mem_sdiff.mp (hI hjI)).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (he ▸ Finset.mem_singleton_self _)))
      · rcases Finset.mem_insert.mp hj with hjv | hjI
        · subst j
          intro he
          obtain ⟨hiS, hiK⟩ := Finset.mem_sdiff.mp (hI hiI)
          exact hiK (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, he⟩))
        · exact havo i hiI j hjI hne

/-- A longitude whose interior arm can be avoided by a spoke to a root
on either side of its end in the linear enumeration. -/
def OrderedMinimumBumpRegions.HasTwoSidedLongitude {k r n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) (S : Society V E)
    (t : Fin n → V) (z : V) : Prop :=
  ∃ (a : Fin n) (w : V) (L : Graph V E) (c : Bool → Fin n) (Q : Bool → Graph V E),
    IsFromToPathWithEnds (R.left i) L (R.roots i) (V(R.left i) ∩ V(R.right i)) (t a) w ∧
    w ∉ T.Ω.bar ∧ c false < a ∧ a < c true ∧
    ∀ ε, t (c ε) ∈ R.roots i ∧ t (c ε) ≠ z ∧ IsGraphPathWithEnds S.G (Q ε) z (t (c ε)) ∧
      V(Q ε) ∩ S.Ω.bar ⊆ {z, t (c ε)} ∧ V(Q ε) \ {z} ⊆ V(R.left i) ∧ Disjoint V(L) V(Q ε)

/-- A perimeter with its longitudes in boundary order supplies a
two-sided longitude when every gap misses a perimeter neighbour. -/
theorem OrderedMinimumBumpRegions.hasTwoSidedLongitude_of_perimeter {k r n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) {z : V} (hz : z ∈ Z) {t : Fin n → V}
    {x y : V} {W : GraphWalk (R.left i) x y} (hW : W.IsSimple)
    {m : ℕ} (hm : 0 < m) (p : Fin (m + 1) ↪o Fin W.support.length)
    (hp₀ : (p 0).val = 0) (hp₁ : (p (Fin.last m)).val + 1 = W.support.length)
    (a : Fin (m + 1) → Fin n) (ha : StrictMono a) (L : Fin (m + 1) → Graph V E)
    (hL : ∀ j, IsFromToPathWithEnds (R.left i) (L j) (R.roots i) (V(R.left i) ∩ V(R.right i))
      (t (a j)) (W.support.get (p j)))
    (houter : ∀ j, t (a j) ∈ S.Ω.bar)
    (hLbar : ∀ j, V(L j) ∩ S.Ω.bar ⊆ {t (a j)})
    (hLP : ∀ j, V(L j) ∩ V(walkSubgraph W) = {W.support.get (p j)})
    (hLd : Pairwise fun j l => Disjoint V(L j) V(L l))
    (hbar : ∀ v ∈ V(walkSubgraph W) ∩ S.Ω.bar, ∃ j, W.support.get (p j) = v ∧ t (a j) = v)
    (hinner : ∀ j : Fin (m + 1), 0 < j → j < Fin.last m → W.support.get (p j) ∉ T.Ω.bar)
    (hgap : ∀ j : Fin m, ∃ l : Fin W.support.length,
      S.G.Adj z (W.support.get l) ∧ l ∉ Icc (p j.castSucc) (p j.succ)) :
    R.HasTwoSidedLongitude i S t z := by
  classical
  have hA : R.left i ≤ S.G := (R.separation i).1.trans (hTG ▸ deleteVertices_le S.G Z)
  have hzA : z ∉ V(R.left i) := fun h =>
    (show z ∈ V(deleteVertices S.G Z) from hTG ▸ (R.separation i).1.vertexSet_mono h).2 hz
  obtain ⟨j, hspoke⟩ := two_sided_spokes_of_perimeter_neighbours hA hzA hW hm p hp₀ hp₁
    (t ∘ a) L (fun l => ⟨(hL l).1.symm, houter l, hLP l, hLbar l⟩) hLd hbar hgap
  choose l hl Q hzQ hQ hbQ hQi hdQ using hspoke
  have hj₀ : 0 < j := (Fin.zero_le (l false)).trans_lt (hl false)
  have hj₁ : j < Fin.last m := (show j < l true from hl true).trans_le (Fin.le_last _)
  exact ⟨a j, _, L j, a ∘ l, Q, hL j, hinner j hj₀ hj₁, ha (hl false), ha (hl true),
    fun ε => ⟨(hL (l ε)).left_mem_X, hzQ ε, hQ ε, hbQ ε, hQi ε, (hdQ ε).symm⟩⟩

/-- A family with two available spokes per cap yields the classification
when its caps are disjoint and each chosen longitude avoids both spokes.
First contacts are discarded before choosing the spoke that brackets
each exit. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_obstruction_of_two_sided_longitudes
    {k r s n q d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hs : 8 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {z : V} (hz : z ∈ Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q) (hr : 3 * q + Z.ncard + 1 ≤ r)
    (hRdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasTwoSidedLongitude i S t z) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  classical
  obtain ⟨e, l, u, hI, hId⟩ := R.select_full_boundary_intervals hZ hΩ ht.clockwise_t ht.range_t hr
  unfold HasTwoSidedLongitude at hdata
  choose a w L c Q hL hw hla har hQ using hdata
  have exits (i : Fin (3 * q)) := R.exiting_bump_with_first_contact (Set.univ : Set (Fin r))
    (fun _ _ _ _ h => hRdis h) (fun j _ w hw => hlink j w hw) (Set.mem_univ (e i))
    (hL (e i)) (hw (e i))
  choose b hb P hP hPA K hK havoid using exits
  let f (i : Fin (3 * q)) := if h : ∃ j, e j ∈ K i then h.choose else i
  have hf {i j : Fin (3 * q)} (hj : e j ∈ K i) : f i = j := by
    have h : ∃ k, e k ∈ K i := ⟨j, hj⟩
    rw [show f i = h.choose from dite_eq_left h]
    exact e.injective (Finset.card_le_one.mp (hK i) _ h.choose_spec _ hj)
  obtain ⟨I, _, hcard, hsel⟩ := exists_subfamily_avoiding_contacts f Finset.univ
  have hIq : q ≤ I.card := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_le_mul_left_iff (by decide : 0 < 3)] using hcard
  have a_in (i : Fin (3 * q)) : a (e i) ∈ Icc (l i) (u i) := by
    obtain ⟨j, hj, he⟩ := (hI i).2 ▸ (hL (e i)).left_mem_X
    exact ht.injective_t he ▸ hj
  have c_in (i : Fin (3 * q)) (ε : Bool) : c (e i) ε ∈ Icc (l i) (u i) := by
    obtain ⟨j, hj, he⟩ := (hI i).2 ▸ (hQ (e i) ε).1
    exact ht.injective_t he ▸ hj
  have ha_inj : Function.Injective (a ∘ e) := by
    intro i j he
    by_contra h
    change a (e i) = a (e j) at he
    exact Set.disjoint_left.mp (hId h) (a_in i) (he.symm ▸ a_in j)
  let J := I.image (a ∘ e)
  have hJq : q ≤ J.card := by
    rwa [Finset.card_image_of_injective _ ha_inj]
  let rank := J.orderEmbOfCardLe hJq
  have pick (i : Fin q) : ∃ j ∈ I, a (e j) = rank i :=
    Finset.mem_image.mp (J.orderEmbOfCardLe_mem hJq i)
  choose g hg hga using pick
  have hginj : Function.Injective g := fun i j he => rank.injective
    ((hga i).symm.trans ((congrArg (a ∘ e) he).trans (hga j)))
  have before {i j : Fin q} (hij : i < j) : u (g i) < l (g j) := by
    have hlt := rank.strictMono hij
    rw [← hga i, ← hga j] at hlt
    have hdij := Set.disjoint_left.mp (hId (hginj.ne hij.ne))
    by_contra! h
    rcases le_total (l (g i)) (l (g j)) with h' | h'
    · exact hdij ⟨h', h⟩ ⟨le_rfl, (hI _).1⟩
    · exact hdij ⟨le_rfl, (hI _).1⟩ ⟨h', (a_in _).1.trans (hlt.le.trans (a_in _).2)⟩
  have hbs (i : Fin (3 * q)) : b i ∈ S.Ω.bar := hΩ.bar_subset (hP i).1.2.2.2
  have exists_end (i : Fin (3 * q)) : ∃ j, t j = b i :=
    (show b i ∈ range t from ht.range_t.symm ▸ hbs i)
  choose j hj using exists_end
  have exit (i : Fin (3 * q)) : j i < c (e i) false ∨ c (e i) true < j i := by
    have hout : j i ∉ Icc (l i) (u i) := fun h => hb i ((hI i).2.symm ▸ ⟨_, h, hj i⟩)
    by_cases h : j i < l i
    · exact Or.inl (h.trans_le (c_in i false).1)
    · exact Or.inr ((c_in i true).2.trans_lt (lt_of_not_ge fun h' => hout ⟨le_of_not_gt h, h'⟩))
  have clean (i j : Fin q) (ε : Bool) : Disjoint V(P (g i)) V(Q (e (g j)) ε) := by
    refine Set.disjoint_left.mpr fun v hvP hvQ => ?_
    have hvz : v ≠ z := fun he =>
      (show v ∉ Z from (hTG ▸ (hP (g i)).1.1.le.vertexSet_mono hvP :
        v ∈ V(deleteVertices S.G Z)).2) (he.symm ▸ hz)
    have hvA := (hQ (e (g j)) ε).2.2.2.2.1 ⟨hvQ, hvz⟩
    by_cases h : i = j
    · subst j
      exact Set.disjoint_left.mp (hQ (e (g i)) ε).2.2.2.2.2 (hPA (g i) ▸ ⟨hvP, hvA⟩) hvQ
    · have hnot : e (g j) ∉ K (g i) :=
        fun hh => hsel _ (hg i) _ (hg j) (hginj.ne h) (hf hh)
      exact Set.disjoint_left.mp (havoid (g i) _ (Set.mem_univ _)
        (e.injective.ne (hginj.ne (Ne.symm h))) hnot) hvP hvA
  exact nearlyRural_or_obstruction_of_two_sided_exits hs hn ht hd hc hq
    (fun i => a (e (g i))) (j ∘ g) (fun ε i => c (e (g i)) ε) (P ∘ g) (fun ε i => Q (e (g i)) ε)
    (hZ hz) (fun i => ⟨hla _, har _⟩)
    (fun i j hij => (c_in (g i) true).2.trans_lt ((before hij).trans_le (a_in (g j)).1))
    (fun i => exit (g i)) (fun i => hj (g i) ▸ bump_in_original_society hTG hΩ (hP (g i)))
    (fun ε i => ⟨(hQ _ ε).2.1, (hQ _ ε).2.2.1, (hQ _ ε).2.2.2.1⟩)
    (fun ε i j => clean i j ε)
    (fun i j h ε δ => (hRdis (e.injective.ne (hginj.ne h))).mono
      (hQ _ ε).2.2.2.2.1 (hQ _ δ).2.2.2.2.1)

/-- An interface vertex gives an exiting bump disjoint from all
the spokes. At the first other region it reaches, the bump can finish
along that region's interior linkage. -/
theorem OrderedMinimumBumpRegions.exiting_bump_avoiding_spokes {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : z ∈ Z) (J : Set (Fin r)) (Q : Fin r → Graph V E)
    (hQ : ∀ j ∈ J, V(Q j) \ {z} ⊆ V(R.left j) \ V(R.right j))
    (hlink : ∀ j ∈ J, ∀ w ∈ V(R.left j) ∩ V(R.right j),
      ∃ (a : V) (P : Graph V E), IsFromToPathWithEnds (R.left j) P (R.roots j)
          (V(R.left j) ∩ V(R.right j)) a w ∧ Disjoint V(P) V(Q j))
    {i : Fin r} (hi : i ∈ J) {w : V} (hw : w ∈ V(R.left i) ∩ V(R.right i)) :
    ∃ a ∈ R.roots i, ∃ b ∉ R.roots i, ∃ P, IsBump S P a b ∧ P ≤ T.G ∧
      ∀ j ∈ J, Disjoint V(P) V(Q j) := by
  classical
  have hzT : z ∉ V(T.G) := hTG ▸ fun h => h.2 hz
  have disjointOther {l j : Fin r} (hlj : l ≠ j) (hj : j ∈ J)
      {P : Graph V E} (hPT : P ≤ T.G) (hPl : V(P) ⊆ V(R.left l)) :
      Disjoint V(P) V(Q j) := by
    refine Set.disjoint_left.mpr fun v hv hq => ?_
    have hvz : v ≠ z := fun he => hzT (he ▸ hPT.vertexSet_mono hv)
    exact (hQ j hj ⟨hq, hvz⟩).2 (R.left_vertices_in_other_right hlj (hPl hv))
  let Y := T.Ω.bar \ R.roots i
  let U : Society V E := ⟨T.G, T.Ω.restrict Y sdiff_subset, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar sdiff_subset).symm ▸ sdiff_subset.trans T.bar_subset⟩
  have hU : U.Ω.bar = Y := T.Ω.restrict_bar sdiff_subset
  let D := Y ∪ ⋃ j : {j // j ∈ J ∧ j ≠ i}, V(R.left j.val)
  obtain ⟨f, L, hL, _⟩ := exterior_linkage_of_minimum_separation
    (U := U) (R.separation i) (R.roots_left i) (R.complement_right i) hU.symm.subset (R.minimum i)
  have hwD : w ∈ V(R.left i) ∩ (V(R.right i) ∪ U.Ω.bar) := ⟨hw.1, Or.inl hw.2⟩
  let N := L w
  have hN := (hL w hwD).2.1
  have hNA := (hL w hwD).2.2
  obtain ⟨b, ⟨_, hbD⟩, M, hMN, hm, hMD, _⟩ :=
    hN.exists_first_hit (show (V(N) ∩ D).Nonempty from
      ⟨f w, hN.right_mem, Or.inl (hU ▸ (hL w hwD).1)⟩)
  have hM := hm.mono hN.le
  have hfirst {v : V} (hv : v ∈ V(M)) (hvD : v ∈ D) : v = b :=
    mem_singleton_iff.mp (hMD ▸ ⟨hv, hvD⟩)
  have hMleft {v : V} (hv : v ∈ V(M)) (hvA : v ∈ V(R.left i)) : v = w :=
    mem_singleton_iff.mp (hNA ▸ ⟨hMN.vertexSet_mono hv, hvA⟩)
  have start : ∃ a ∈ R.roots i, ∃ P, IsGraphPathWithEnds T.G P a w ∧
      V(P) ⊆ V(R.left i) ∧ V(P) ∩ T.Ω.bar ⊆ {a, w} ∧ Disjoint V(P) V(Q i) ∧
      (w ∈ R.roots i → w = a) := by
    by_cases hwi : w ∈ R.roots i
    · let P := walkSubgraph (GraphWalk.nil (T.bar_subset (R.roots_boundary i hwi)))
      have hPv : V(P) = {w} := by simp [P, vertexSet_walkSubgraph, GraphWalk.support]
      refine ⟨w, hwi, P, isGraphPathWithEnds_walkSubgraph (List.nodup_singleton w), ?_, ?_, ?_,
        fun _ => rfl⟩
      · rw [hPv]
        exact singleton_subset_iff.mpr hw.1
      · rw [hPv]
        exact inter_subset_left.trans (by simp)
      · rw [hPv, disjoint_singleton_left]
        intro h
        have hwz : w ≠ z := fun he => hzT (he ▸ (R.separation i).1.vertexSet_mono hw.1)
        exact (hQ i hi ⟨h, hwz⟩).2 hw.2
    · obtain ⟨a, P, hp, hPQ⟩ := hlink i hi w hw
      obtain ⟨hP, ha, _, hPbar⟩ := path_to_region_interface R i hp
      exact ⟨a, ha, P, hP, hp.1.le.vertexSet_mono, hPbar, hPQ, fun h => (hwi h).elim⟩
  obtain ⟨a, ha, P, hP, hPl, hPbar, hPQ, hwa⟩ := start
  have hPM : V(P) ∩ V(M) = {w} :=
    subset_antisymm (fun v hv => hMleft hv.2 (hPl hv.1))
      (singleton_subset_iff.mpr ⟨hP.right_mem, hM.left_mem⟩)
  let C := subgraphUnion T.G P M
  have hC := hP.subgraphUnion hM hPM
  have hCv : V(C) = V(P) ∪ V(M) := vertexSet_subgraphUnion _ _ _
  have hMb {v : V} (hv : v ∈ V(M)) (hvbar : v ∈ T.Ω.bar) :
      v ∈ ({a, b} : Set V) := by
    by_cases hvi : v ∈ R.roots i
    · have he := hMleft hv (R.roots_left i hvi)
      exact Or.inl (he.trans (hwa (he ▸ hvi)))
    · exact Or.inr (hfirst hv (Or.inl ⟨hvbar, hvi⟩))
  have hCbar : V(C) ∩ T.Ω.bar ⊆ {a, b} := by
    rw [hCv]
    rintro v ⟨hv | hv, hvbar⟩
    · rcases hPbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inl he
      · exact he.symm ▸ hMb hM.left_mem (he ▸ hvbar)
    · exact hMb hv hvbar
  have hCQ (j : Fin r) (hj : j ∈ J) : Disjoint V(C) V(Q j) := by
    rw [hCv, disjoint_union_left]
    refine ⟨?_, ?_⟩
    · by_cases he : i = j
      · exact he ▸ hPQ
      · exact disjointOther he hj hP.le hPl
    · apply Set.disjoint_left.mpr
      intro v hv hq
      have hvz : v ≠ z := fun he => hzT (he ▸ hM.le.vertexSet_mono hv)
      have hstrict := hQ j hj ⟨hq, hvz⟩
      by_cases he : j = i
      · subst j
        exact hstrict.2 ((hMleft hv hstrict.1).symm ▸ hw.2)
      · let j' : {j // j ∈ J ∧ j ≠ i} := ⟨j, hj, he⟩
        have hvb := hfirst hv (Or.inr (mem_iUnion.mpr ⟨j', hstrict.1⟩))
        have hsep : ∃ x, x ∈ V(M) ∧ x ∈ V(R.left j) ∩ V(R.right j) :=
          exists_mem_inter_of_isGraphPathWithEnds (R.separation j) hM.symm
            (hvb ▸ hstrict.1) (R.left_vertices_in_other_right (Ne.symm he) hw.1)
        obtain ⟨x, hx, hxj⟩ := hsep
        have hxb := hfirst hx (Or.inr (mem_iUnion.mpr ⟨j', hxj.1⟩))
        exact hstrict.2 (hvb.symm ▸ hxb ▸ hxj.2)
  by_cases hbY : b ∈ Y
  · exact ⟨a, ha, b, hbY.2, C, bump_in_original_society hTG hΩ
      ⟨⟨hC, fun he => hbY.2 (he ▸ ha), R.roots_boundary i ha, hbY.1⟩, hCbar⟩, hC.le, hCQ⟩
  obtain ⟨j, hbj⟩ := mem_iUnion.mp (hbD.resolve_left hbY)
  have hjb {v : V} (hv : v ∈ V(M)) (hvj : v ∈ V(R.left j.val)) : v = b :=
    hfirst hv (Or.inr (mem_iUnion.mpr ⟨j, hvj⟩))
  obtain ⟨v, hvM, hvj⟩ := exists_mem_inter_of_isGraphPathWithEnds (R.separation j.val) hM.symm hbj
    (R.left_vertices_in_other_right (Ne.symm j.property.2) hw.1)
  have hbK : b ∈ V(R.left j.val) ∩ V(R.right j.val) := hjb hvM hvj.1 ▸ hvj
  obtain ⟨c, F, hf, hFQ⟩ := hlink j.val j.property.1 b hbK
  obtain ⟨hF, hc, hFstrict, hFbar⟩ := path_to_region_interface R j.val hf
  have hCF : V(C) ∩ V(F) = {b} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hC.right_mem, hF.right_mem⟩)
    rw [hCv]
    rintro v ⟨hv | hv, hvF⟩
    · by_contra hne
      exact (hFstrict ⟨hvF, hne⟩).2
        (R.left_vertices_in_other_right (Ne.symm j.property.2) (hPl hv))
    · exact hjb hv (hf.1.le.vertexSet_mono hvF)
  let B := subgraphUnion T.G C F
  have hB := hC.subgraphUnion hF.symm hCF
  have hBc : c ∉ R.roots i :=
    fun hi' => Set.disjoint_left.mp (R.disjoint_roots j.property.2) hc hi'
  have hba (hbbar : b ∈ T.Ω.bar) : b = a := by
    have hbi : b ∈ R.roots i := by_contra fun hn => hbY ⟨hbbar, hn⟩
    have he := hMleft hM.right_mem (R.roots_left i hbi)
    exact he.trans (hwa (he ▸ hbi))
  refine ⟨a, ha, c, hBc, B, bump_in_original_society hTG hΩ
    ⟨⟨hB, fun he => hBc (he ▸ ha), R.roots_boundary i ha, R.roots_boundary j.val hc⟩, ?_⟩, hB.le, ?_⟩
  · rw [vertexSet_subgraphUnion]
    rintro v ⟨hv | hv, hvbar⟩
    · rcases hCbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inl he
      · exact Or.inl (he.trans (hba (he ▸ hvbar)))
    · rcases hFbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inr he
      · exact Or.inl (he.trans (hba (he ▸ hvbar)))
  · intro l hl
    rw [vertexSet_subgraphUnion, disjoint_union_left]
    refine ⟨hCQ l hl, ?_⟩
    by_cases he : j.val = l
    · exact he ▸ hFQ
    · exact disjointOther he hl hF.le hf.1.le.vertexSet_mono

/-- Regions sharing an attachment and having nonempty interfaces give
simultaneous spokes and exiting bumps. Every bump avoids every spoke.
Each spoke, away from its hub, stays in the strict interior of its region. -/
theorem OrderedMinimumBumpRegions.exiting_bumps_and_spokes {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : z ∈ Z) (J : Set (Fin r))
    (hattach : ∀ i ∈ J, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hinterface : ∀ i ∈ J, (V(R.left i) ∩ V(R.right i)).Nonempty) :
    ∃ (a b c : Fin r → V) (P Q : Fin r → Graph V E),
      (∀ i ∈ J, a i ∈ R.roots i ∧ b i ∉ R.roots i ∧ c i ∈ R.roots i ∧
        IsBump S (P i) (a i) (b i) ∧ P i ≤ T.G ∧ IsGraphPathWithEnds S.G (Q i) z (c i) ∧
        V(Q i) ∩ S.Ω.bar ⊆ {z, c i} ∧ V(Q i) \ {z} ⊆ V(R.left i) \ V(R.right i)) ∧
      (∀ i ∈ J, ∀ j ∈ J, Disjoint V(P i) V(Q j)) ∧
      J.Pairwise (fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z})) := by
  classical
  have spokes (i : J) := R.spoke_and_interface_linkage i.val hTG hΩ (hattach i.val i.property)
  choose c Q L hc hQ hQbar hQloc hlink _ using spokes
  let Q' (i : Fin r) := if hi : i ∈ J then Q ⟨i, hi⟩ else T.G
  have hQ' (i : J) : Q' i.val = Q i := dite_eq_left i.property
  have hloc (i : Fin r) (hi : i ∈ J) : V(Q' i) \ {z} ⊆ V(R.left i) \ V(R.right i) :=
    hQ' ⟨i, hi⟩ ▸ hQloc ⟨i, hi⟩
  have hex (i : J) : ∃ a ∈ R.roots i.val, ∃ b ∉ R.roots i.val, ∃ P,
      IsBump S P a b ∧ P ≤ T.G ∧ ∀ j ∈ J, Disjoint V(P) V(Q' j) := by
    obtain ⟨w, hw⟩ := hinterface i.val i.property
    refine R.exiting_bump_avoiding_spokes hTG hΩ hz J Q' hloc ?_ i.property hw
    intro j hj v hv
    obtain ⟨⟨a, hL⟩, hd⟩ := hlink ⟨j, hj⟩ v hv
    exact ⟨a, L ⟨j, hj⟩ v, hL.2, hQ' ⟨j, hj⟩ ▸ hd.symm⟩
  choose a ha b hb P hP hPT hd using hex
  let extend {α : Type} (f : J → α) (x : α) (i : Fin r) :=
    if hi : i ∈ J then f ⟨i, hi⟩ else x
  have ext_apply {α : Type} (f : J → α) (x : α) (i : J) : extend f x i.val = f i :=
    dite_eq_left i.property
  refine ⟨extend a z, extend b z, extend c z, extend P T.G, Q', ?_, ?_, ?_⟩
  · intro i hi
    let j : J := ⟨i, hi⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ V(Q' j.val) \ {z} ⊆ _
    rw [ext_apply a z j, ext_apply b z j, ext_apply c z j, ext_apply P T.G j, hQ' j]
    exact ⟨ha j, hb j, hc j, hP j, hPT j, hQ j, hQbar j, hQloc j⟩
  · intro i hi j hj
    exact ext_apply P T.G ⟨i, hi⟩ ▸ hd ⟨i, hi⟩ j hj
  · intro i hi j hj hne
    exact (R.disjoint_interiors hne).mono (hloc i hi) (hloc j hj)

private theorem OrderedMinimumBumpRegions.clockwise_selected_roots {k r m : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (e : Fin m ↪o Fin r)
    (f : Fin m → V) (hf : ∀ i, f i ∈ R.roots (e i)) :
    T.Ω.IsClockwiseSeq (List.ofFn f) := by
  classical
  choose g hg using R.roots_nonempty
  let a := Function.extend e f g
  have ha (i : Fin m) : a (e i) = f i := e.injective.extend_apply f g i
  have hab (j : Fin r) : a j ∈ R.roots j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ha]
      exact hf i
    · rw [show a j = g j from Function.extend_apply' f g j hj]
      exact hg j
  have hcw := clockwise_sublist_of_strictMono (R.clockwise a hab) e.strictMono
  rwa [show a ∘ e = f from funext ha] at hcw

/-- A shared interface vertex and a shared attachment are the two hubs of
a fan. The arms use only the strict interiors away from their hubs. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_obstruction_of_common_interface
    {k r s : ℕ} (R : OrderedMinimumBumpRegions T k r) (e : Fin 102 ↪o Fin r)
    (hs : 8 ≤ s) (hc : S.IsKConnected 6) (hn : IsNestedSociety S s)
    {Z : Set V} (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z w : V} (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z)
    (hw : ∀ i, w ∈ V(R.left (e i)) ∩ V(R.right (e i)))
    (hwr : ∀ i, w ∉ R.roots (e i)) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  classical
  have hTS : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hzZ := (hz 0).1
  have hT {v : V} (hv : v ∈ V(T.G)) : v ∉ Z :=
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hv).2
  have hzT : z ∉ V(T.G) := fun h => hT h hzZ
  have hzw : z ≠ w := fun h => hzT (h.symm ▸ (R.separation (e 0)).1.vertexSet_mono (hw 0).1)
  have arms (i : Fin 102) :
      ∃ a b P Q, a ∈ R.roots (e i) ∧ b ∈ R.roots (e i) ∧
        IsGraphPathWithEnds S.G P z a ∧ IsGraphPathWithEnds S.G Q w b ∧
        V(P) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i)) ∧
        V(Q) \ {w} ⊆ V(R.left (e i)) \ V(R.right (e i)) ∧
        V(P) ∩ S.Ω.bar ⊆ {z, a} ∧ V(Q) ∩ S.Ω.bar ⊆ {w, b} := by
    obtain ⟨a, P, F, ha, hP, hPbar, hPint, hF, _⟩ := R.spoke_and_interface_linkage
      (e i) hTG hΩ (hz i)
    obtain ⟨⟨b, _, hF⟩, _⟩ := hF w (hw i)
    obtain ⟨hQ, hb, hQint, hQbar⟩ := path_to_region_interface R (e i) hF
    refine ⟨a, b, P, F w, ha, hb, hP, (hQ.mono hTS).symm, hPint, hQint, hPbar, ?_⟩
    rintro v ⟨hv, hvbar⟩
    have hvT : v ∈ T.Ω.bar := hΩ.1.symm ▸ ⟨hvbar, hT (hQ.le.vertexSet_mono hv)⟩
    simpa only [pair_comm] using hQbar ⟨hv, hvT⟩
  choose a b P Q ha hb hP hQ hPint hQint hPbar hQbar using arms
  have hloc (i : Fin 102) : V(R.left (e i)) \ V(R.right (e i)) ⊆ V(S.G) \ ({z, w} : Set V) := by
    rintro v ⟨hv, hvR⟩
    have hvT := (R.separation (e i)).1.vertexSet_mono hv
    refine ⟨hTS.vertexSet_mono hvT, ?_⟩
    rintro (rfl | rfl)
    · exact hzT hvT
    · exact hvR (hw i).2
  have hfeet {i : Fin 102} {v : V} (hv : v ∈ R.roots (e i)) : v ∉ ({z, w} : Set V) := by
    rintro (rfl | rfl)
    · exact hzT (T.bar_subset (R.roots_boundary (e i) hv))
    · exact hwr i hv
  refine nearlyRural_or_obstruction_of_large_nested_fan hs hn hc
    (show IsFan S z w a b P Q from ⟨hzw, ?_, ?_, ?_⟩)
  · intro f hf
    have hf' (i : Fin 102) : f i ∈ R.roots (e i) :=
      (hf i).elim (fun he => he.symm ▸ ha i) (fun he => he.symm ▸ hb i)
    exact (hΩ.isClockwiseSeq_iff.mp (R.clockwise_selected_roots e f hf')).2
  · exact fun i => ⟨hP i, hQ i, (hPint i).trans (hloc i), (hQint i).trans (hloc i),
      hPbar i, hQbar i, hfeet (ha i), hfeet (hb i)⟩
  · have grow (i : Fin 102) : (V(P i) ∪ V(Q i)) \ ({z, w} : Set V) ⊆
        V(R.left (e i)) \ V(R.right (e i)) := by
      rintro v ⟨hv | hv, hne⟩
      · exact hPint i ⟨hv, fun h => hne (Or.inl h)⟩
      · exact hQint i ⟨hv, fun h => hne (Or.inr h)⟩
    exact fun i j hij => (R.disjoint_interiors (e.injective.ne hij)).mono (grow i) (grow j)

/-- With one common attachment, either a shared interface gives a fan or
one can keep a family whose full left sides are disjoint. -/
theorem OrderedMinimumBumpRegions.classification_or_disjoint_caps_of_common_attachment
    {k r s m : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hs : 8 ≤ s) (hc : S.IsKConnected 6) (hn : IsNestedSociety S s)
    {Z : Set V} (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hm : intersectionSelectionBound k (m + 102 * k) ≤ r) :
    (IsNearlyRural S ∨ HasSocietyObstruction S) ∨
      ∃ e : Fin m ↪o Fin r, Pairwise fun i j => Disjoint V(R.left (e i)) V(R.left (e j)) := by
  classical
  let F (i : Fin r) := V(R.left i) ∩ V(R.right i)
  have hfin (i : Fin r) : (F i).Finite :=
    T.finite_V.subset (inter_subset_left.trans (R.separation i).1.vertexSet_mono)
  let C (i : Fin r) := (hfin i).toFinset
  have hsize (i : Fin r) (_ : i ∈ (Finset.univ : Finset (Fin r))) : (C i).card ≤ k := by
    rw [← ncard_coe_finset, Finite.coe_toFinset]
    exact R.order_le i
  obtain ⟨J, _, hJ, W, hW, hcap⟩ := select_with_bounded_intersections Finset.univ C hsize (by simpa using hm)
  let good := J.filter fun i => Disjoint (C i) W
  by_cases hg : m ≤ good.card
  · right
    let e := good.orderEmbOfCardLe hg
    have he (i : Fin m) : e i ∈ good := good.orderEmbOfCardLe_mem hg i
    refine ⟨e, fun i j hij => Set.disjoint_left.mpr fun v hv hv' => ?_⟩
    have hne := e.injective.ne hij
    have hvi : v ∈ C (e i) := (hfin _).mem_toFinset.mpr
      ⟨hv, R.left_vertices_in_other_right hne.symm hv'⟩
    have hvj : v ∈ C (e j) := (hfin _).mem_toFinset.mpr
      ⟨hv', R.left_vertices_in_other_right hne hv⟩
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp (he i)).2 hvi
      (hcap _ (Finset.mem_filter.mp (he i)).1 _ (Finset.mem_filter.mp (he j)).1 hne
        (Finset.mem_inter.mpr ⟨hvi, hvj⟩))
  · left
    let bad := J \ good
    have hbad : W.card * 102 < bad.card := by
      have h := Nat.mul_le_mul_right 102 hW
      rw [mul_comm k] at h
      change _ < (J \ good).card
      rw [Finset.card_sdiff_of_subset (show good ⊆ J from Finset.filter_subset _ _), hJ]
      omega
    have choose_w (i : Fin r) (hi : i ∈ bad) : ∃ w ∈ W, w ∈ C i := by
      obtain ⟨hiJ, hig⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨w, hwC, hwW⟩ := Finset.not_disjoint_iff.mp
        (fun h => hig (Finset.mem_filter.mpr ⟨hiJ, h⟩))
      exact ⟨w, hwW, hwC⟩
    let f (i : Fin r) := if hi : i ∈ bad then (choose_w i hi).choose else z
    have hf (i : Fin r) (hi : i ∈ bad) : f i ∈ W ∧ f i ∈ C i := by
      simpa only [f, dite_eq_left hi] using (choose_w i hi).choose_spec
    obtain ⟨w, _, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i hi => (hf i hi).1) hbad
    let Jw := bad.filter fun i => f i = w
    let remove := Jw.filter fun i => w ∈ R.roots i
    have hone : remove.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hij
      exact Set.disjoint_left.mp (R.disjoint_roots hij)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    let keep := Jw \ remove
    have hk : 102 ≤ keep.card := by
      change 102 ≤ (Jw \ remove).card
      rw [Finset.card_sdiff_of_subset (show remove ⊆ Jw from Finset.filter_subset _ _)]
      change 102 < Jw.card at hfiber
      omega
    let e := keep.orderEmbOfCardLe hk
    apply R.nearlyRural_or_obstruction_of_common_interface e hs hc hn hTG hΩ (fun i => hz (e i))
    · intro i
      have hi := (Finset.mem_sdiff.mp (keep.orderEmbOfCardLe_mem hk i)).1
      obtain ⟨hiB, hiw⟩ := Finset.mem_filter.mp hi
      exact (hfin _).mem_toFinset.mp (hiw ▸ (hf _ hiB).2)
    · intro i h
      obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp (keep.orderEmbOfCardLe_mem hk i)
      exact hn (Finset.mem_filter.mpr ⟨hi, h⟩)

/-- Two-sided longitudes suffice in the common-attachment case. Shared
interfaces and interactions between exiting bumps and other caps are
handled before the windmill packing. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_obstruction_of_many_two_sided_longitudes
    {k r s n q d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hs : 8 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {z : V}
    (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q)
    (hr : intersectionSelectionBound k (3 * q + Z.ncard + 1 + 102 * k) ≤ r)
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasTwoSidedLongitude i S t z) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  rcases R.classification_or_disjoint_caps_of_common_attachment hs hc hn hTG hΩ hz hr with h | ⟨e, he⟩
  · exact h
  · have hpos : 0 < 3 * q + Z.ncard + 1 := Nat.zero_lt_succ _
    exact (R.select e).nearlyRural_or_obstruction_of_two_sided_longitudes hs hn hc hZ hTG hΩ
      (hz (e ⟨0, hpos⟩)).1 ht hd hq le_rfl he (fun j => hlink (e j)) (fun i => hdata (e i))

/-- A large ordered family of the poor rural regions either contains many
regions without an attachment or without an interface, or gives a common
hub with simultaneous spokes and exiting bumps. The two feet chosen in
each source region retain the order of the original boundary blocks. -/
theorem OrderedMinimumBumpRegions.poor_regions_or_exiting_bumps_and_spokes {d r n m : ℕ}
    (R : OrderedMinimumBumpRegions T (4 * d) r) {Z : Set V}
    (hZ : Z ⊆ V(S.G)) (hZcard : Z.ncard ≤ 8 * d)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hm : (m - 1) * (8 * d + 1) < n)
    (hpoor : ∃ e : Fin n ↪o Fin r, ∀ i,
      (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 ∧
      ∃ A : Society V E, A.G = R.left (e i) ∧
        A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ T.Ω.bar) ∧ A.IsRuralSociety) :
    ∃ e : Fin m ↪o Fin r,
      (∀ i, (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z = ∅ ∨
          V(R.left (e i)) ∩ V(R.right (e i)) = ∅) ∧
        ∃ A : Society V E, A.G = R.left (e i) ∧
          A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ T.Ω.bar) ∧ A.IsRuralSociety) ∨
      ∃ z ∈ Z, ∃ (a b c : Fin m → V) (P Q : Fin m → Graph V E),
        (∀ i, a i ∈ R.roots (e i) ∧ b i ∉ R.roots (e i) ∧ c i ∈ R.roots (e i) ∧
          IsBump S (P i) (a i) (b i) ∧ P i ≤ T.G ∧ IsGraphPathWithEnds S.G (Q i) z (c i) ∧
          V(Q i) ∩ S.Ω.bar ⊆ {z, c i} ∧
          V(Q i) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i))) ∧
        (∀ f : Fin m → V, (∀ i, f i = a i ∨ f i = c i) → S.Ω.IsClockwiseSeq (List.ofFn f)) ∧
        (∀ i j, Disjoint V(P i) V(Q j)) ∧
        (Pairwise fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z})) := by
  classical
  obtain ⟨e, he⟩ := hpoor
  let A (i : Fin n) := regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z
  let K (i : Fin n) := V(R.left (e i)) ∩ V(R.right (e i))
  let key (i : Fin n) : Option V :=
    if h : (A i).Nonempty ∧ (K i).Nonempty then some h.1.choose else none
  let hfin := S.finite_V.subset hZ
  let keys := insert none (hfin.toFinset.image some)
  have hkeys (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : key i ∈ keys := by
    unfold key
    split
    · rename_i h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨_, hfin.mem_toFinset.mpr h.1.choose_spec.1, rfl⟩)
    · exact Finset.mem_insert_self _ _
  have hc : keys.card ≤ 8 * d + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ (Option.some_injective V), ← ncard_coe_finset, Finite.coe_toFinset]
    exact Nat.add_le_add_right hZcard 1
  have hcount : keys.card * (m - 1) < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hc).trans_lt (by simpa only [mul_comm] using hm)
  obtain ⟨p, hp, hpcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hkeys hcount
  let I := (Finset.univ : Finset (Fin n)).filter fun i => key i = p
  have hmI : m ≤ I.card := by change m - 1 < I.card at hpcard; omega
  let f := I.orderEmbOfCardLe hmI
  have hf (i : Fin m) : key (f i) = p :=
    (Finset.mem_filter.mp (I.orderEmbOfCardLe_mem hmI i)).2
  refine ⟨f.trans e, ?_⟩
  cases p with
  | none =>
    left
    intro i
    have hnone : ¬ ((A (f i)).Nonempty ∧ (K (f i)).Nonempty) := by
      intro h
      have hh := hf i
      rw [show key (f i) = some h.1.choose from dite_eq_left h] at hh
      cases hh
    refine ⟨?_, (he (f i)).2⟩
    exact (eq_empty_or_nonempty (A (f i))).elim Or.inl (fun ha =>
      Or.inr ((eq_empty_or_nonempty (K (f i))).resolve_right fun hk => hnone ⟨ha, hk⟩))
  | some z =>
    right
    have hz : z ∈ Z := by
      rcases Finset.mem_insert.mp hp with h | h
      · cases h
      · obtain ⟨w, hw, h⟩ := Finset.mem_image.mp h
        exact Option.some.inj h ▸ hfin.mem_toFinset.mp hw
    have hdata (i : Fin m) : z ∈ A (f i) ∧ (K (f i)).Nonempty := by
      have h : (A (f i)).Nonempty ∧ (K (f i)).Nonempty := by
        by_contra hn
        have hh := hf i
        rw [show key (f i) = none from dite_eq_right hn] at hh
        cases hh
      have hh := hf i
      rw [show key (f i) = some h.1.choose from dite_eq_left h] at hh
      exact ⟨Option.some.inj hh ▸ h.1.choose_spec, h.2⟩
    let J := range (e ∘ f)
    have hmem (i : Fin m) : e (f i) ∈ J := mem_range_self i
    obtain ⟨a, b, c, P, Q, hloc, hdis, hd⟩ := R.exiting_bumps_and_spokes hTG hΩ hz J
      (by rintro _ ⟨i, rfl⟩; exact (hdata i).1)
      (by rintro _ ⟨i, rfl⟩; exact (hdata i).2)
    refine ⟨z, hz, a ∘ e ∘ f, b ∘ e ∘ f, c ∘ e ∘ f, P ∘ e ∘ f, Q ∘ e ∘ f,
      fun i => hloc _ (hmem i), ?_, fun i j => hdis _ (hmem i) _ (hmem j), ?_⟩
    · intro g hg
      apply (hΩ.isClockwiseSeq_iff.mp (R.clockwise_selected_roots (f.trans e) g ?_)).2
      intro i
      rcases hg i with hi | hi
      · exact hi.symm ▸ (hloc _ (hmem i)).1
      · exact hi.symm ▸ (hloc _ (hmem i)).2.2.1
    · intro i j hij
      exact hd (hmem i) (hmem j) ((e.injective.comp f.injective).ne hij)

end Paper2.ExtKNTW18
