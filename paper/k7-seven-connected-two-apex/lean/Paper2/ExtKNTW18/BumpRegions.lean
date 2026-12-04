module

public import Paper2.ExtKNTW18.CrossCover
public import Paper2.ExtKNTW18.SetPacking
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Section10e
import GraphMinor.GM16.SeparationLiftDeletion

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S : Society V E} {n : ℕ} {t : Fin n → V} {X : Fin n → Graph V E}

private def bagUnion (S : Society V E) (X : Fin n → Graph V E) (J : Set (Fin n)) : Graph V E :=
  subgraphSUnion S.G (X '' J)

private theorem bagUnion_vertices {J : Set (Fin n)} {v : V} :
    v ∈ V(bagUnion S X J) ↔ ∃ i ∈ J, v ∈ V(X i) := by
  unfold bagUnion
  rw [vertexSet_subgraphSUnion]
  constructor
  · intro hv
    obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := mem_iUnion₂.mp hv
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hv⟩
    exact mem_iUnion₂.mpr ⟨X i, ⟨i, hi, rfl⟩, hv⟩

private theorem bagUnion_edges (h : S.IsLinearDecomposition t X)
    {J : Set (Fin n)} {e : E} :
    e ∈ E(bagUnion S X J) ↔ ∃ i ∈ J, e ∈ E(X i) := by
  unfold bagUnion
  have hle : ∀ P ∈ X '' J, P ≤ S.G := by
    rintro _ ⟨i, _, rfl⟩
    exact h.le_G i
  rw [edgeSet_subgraphSUnion hle]
  constructor
  · intro he
    obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := mem_iUnion₂.mp he
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, he⟩
    exact mem_iUnion₂.mpr ⟨X i, ⟨i, hi, rfl⟩, he⟩

private theorem bagUnion_le (h : S.IsLinearDecomposition t X) (J : Set (Fin n)) :
    bagUnion S X J ≤ S.G :=
  subgraphSUnion_le fun _ ⟨i, _, hi⟩ => hi ▸ h.le_G i

private theorem bagUnion_separation (h : S.IsLinearDecomposition t X) (J : Set (Fin n)) :
    IsGraphSeparation S.G (bagUnion S X J) (bagUnion S X Jᶜ) := by
  classical
  have hUnion := bagUnion_le h J
  have hOther := bagUnion_le h Jᶜ
  refine ⟨hUnion, hOther, ?_, ?_, ?_⟩
  · refine (union_subset hUnion.vertexSet_mono hOther.vertexSet_mono).antisymm ?_
    intro v hv
    rw [← h.union_eq, vertexSet_subgraphSUnion] at hv
    obtain ⟨_, ⟨i, rfl⟩, hv⟩ := mem_iUnion₂.mp hv
    by_cases hi : i ∈ J
    · exact Or.inl (bagUnion_vertices.mpr ⟨i, hi, hv⟩)
    · exact Or.inr (bagUnion_vertices.mpr ⟨i, hi, hv⟩)
  · refine (union_subset hUnion.edgeSet_mono hOther.edgeSet_mono).antisymm ?_
    intro e he
    have hle : ∀ P ∈ range X, P ≤ S.G := by
      rintro _ ⟨i, rfl⟩
      exact h.le_G i
    rw [← h.union_eq, edgeSet_subgraphSUnion hle] at he
    obtain ⟨_, ⟨i, rfl⟩, he⟩ := mem_iUnion₂.mp he
    by_cases hi : i ∈ J
    · exact Or.inl ((bagUnion_edges h).mpr ⟨i, hi, he⟩)
    · exact Or.inr ((bagUnion_edges h).mpr ⟨i, hi, he⟩)
  · apply Set.disjoint_left.mpr
    intro e he₁ he₂
    obtain ⟨i, hi, hei⟩ := (bagUnion_edges h).mp he₁
    obtain ⟨j, hj, hej⟩ := (bagUnion_edges h).mp he₂
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hj (h ▸ hi)) with hij | hji
    · exact Set.disjoint_left.mp (h.edge_disjoint _ _ hij) hei hej
    · exact Set.disjoint_left.mp (h.edge_disjoint _ _ hji) hej hei

private theorem bag_intermediate (h : S.IsLinearDecomposition t X) {a b c : Fin n}
    (hab : a ≤ b) (hbc : b ≤ c) {v : V} (ha : v ∈ V(X a)) (hc : v ∈ V(X c)) :
    v ∈ V(X b) :=
  (h.inter_le a b c hab hbc).vertexSet_mono
    ((vertexSet_subgraphInter _ _ _).symm ▸ And.intro ha hc)

private theorem bagBand_adhesion (h : S.IsLinearDecomposition t X)
    {d : ℕ} (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    {l r : Fin n} :
    (V(bagUnion S X (Icc l r)) ∩ V(bagUnion S X (Icc l r)ᶜ)).ncard ≤ 2 * d := by
  classical
  let cuts (q : ℕ) := ⋃ (i : Fin n) (_ : i.val + 1 = q) (j : Fin n) (_ : j.val = q),
    V(X i) ∩ V(X j)
  have cut_mem {q : ℕ} {v : V} : v ∈ cuts q ↔
      ∃ (i j : Fin n), i.val + 1 = q ∧ j.val = q ∧ v ∈ V(X i) ∩ V(X j) := by
    simp only [cuts, mem_iUnion]
    aesop
  have hcuts (q : ℕ) : (cuts q).ncard ≤ d := by
    rcases (cuts q).eq_empty_or_nonempty with he | ⟨v, hv⟩
    · simp [he]
    obtain ⟨i, j, hi, hj, _⟩ := cut_mem.mp hv
    have hij : i < j := show i.val < j.val by omega
    have hs : cuts q ⊆ V(X i) ∩ V(X j) := by
      intro w hw
      obtain ⟨a, b, ha, hb, hw⟩ := cut_mem.mp hw
      have := Fin.ext (show a.val = i.val by omega)
      have := Fin.ext (show b.val = j.val by omega)
      simpa only [*] using hw
    exact (ncard_le_ncard hs (S.finite_V.subset
      (inter_subset_left.trans (h.le_G i).vertexSet_mono))).trans (hd i j hij)
  have hfin (q : ℕ) : (cuts q).Finite := S.finite_V.subset (by
    intro v hv
    obtain ⟨i, _, _, _, hv⟩ := cut_mem.mp hv
    exact (h.le_G i).vertexSet_mono hv.1)
  have hsub : V(bagUnion S X (Icc l r)) ∩ V(bagUnion S X (Icc l r)ᶜ) ⊆
      cuts l.val ∪ cuts (r.val + 1) := by
    rintro v ⟨hvl, hvr⟩
    obtain ⟨i, ⟨hli, hir⟩, hi⟩ := bagUnion_vertices.mp hvl
    obtain ⟨j, hj, hvj⟩ := bagUnion_vertices.mp hvr
    change ¬ (l ≤ j ∧ j ≤ r) at hj
    by_cases hjl : j < l
    · have hpos : 0 < l.val := Nat.zero_lt_of_lt hjl
      let a : Fin n := ⟨l.val - 1, by omega⟩
      have hja : j ≤ a := show j.val ≤ l.val - 1 by omega
      have hal : a ≤ l := show l.val - 1 ≤ l.val by omega
      exact Or.inl (cut_mem.mpr ⟨a, l, by dsimp [a]; omega, rfl,
        bag_intermediate h hja (hal.trans hli) hvj hi,
        bag_intermediate h hjl.le hli hvj hi⟩)
    · have hrj : r < j := lt_of_not_ge (fun h => hj ⟨le_of_not_gt hjl, h⟩)
      let a : Fin n := ⟨r.val + 1, Nat.lt_of_le_of_lt hrj j.isLt⟩
      have hia : i ≤ a := show i.val ≤ r.val + 1 from Nat.le_succ_of_le hir
      have haj : a ≤ j := hrj
      exact Or.inr (cut_mem.mpr ⟨r, a, rfl, rfl,
        bag_intermediate h hir hrj.le hi hvj, bag_intermediate h hia haj hi hvj⟩)
  exact (ncard_le_ncard hsub ((hfin _).union (hfin _))).trans
    ((ncard_union_le _ _).trans (by have := hcuts l.val; have := hcuts (r.val + 1); omega))

private theorem delete_separation {G A B : Graph V E} (h : IsGraphSeparation G A B) (Z : Set V) :
    IsGraphSeparation (deleteVertices G Z) (deleteVertices A Z) (deleteVertices B Z) := by
  refine ⟨GraphMinor.GM16.deleteVertices_mono h.1 _, GraphMinor.GM16.deleteVertices_mono h.2.1 _,
    ?_, ?_, ?_⟩
  · change (V(A) \ Z) ∪ (V(B) \ Z) = V(G) \ Z
    rw [← union_sdiff_distrib, h.2.2.1]
  · refine (union_subset (GraphMinor.GM16.deleteVertices_mono h.1 Z).edgeSet_mono
      (GraphMinor.GM16.deleteVertices_mono h.2.1 Z).edgeSet_mono).antisymm ?_
    intro e he
    obtain ⟨u, v, huv⟩ := (deleteVertices G Z).exists_isLink_of_mem_edgeSet he
    obtain ⟨hG, hu, hv⟩ := (deleteVertices_isLink _ _).mp huv
    have hcover : e ∈ E(A) ∪ E(B) := h.2.2.2.1.symm ▸ hG.edge_mem
    exact hcover.elim
      (fun ha => Or.inl ((deleteVertices_isLink _ _).mpr ⟨(h.1.isLink_iff ha).mpr hG, hu, hv⟩).edge_mem)
      (fun hb => Or.inr ((deleteVertices_isLink _ _).mpr ⟨(h.2.1.isLink_iff hb).mpr hG, hu, hv⟩).edge_mem)
  · exact h.2.2.2.2.mono (deleteVertices_le _ _).edgeSet_mono (deleteVertices_le _ _).edgeSet_mono

/-- Disjoint intervals of bags give disjoint regions after a bounded
vertex deletion. Reserving one selected interval between consecutive
regions puts all their boundary vertices in the required cyclic order,
including boundary vertices whose own bag lies outside their region. -/
theorem disjoint_ordered_regions_of_bag_intervals {d r N : ℕ}
    (h : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (l u : Fin N → Fin n) (hlu : ∀ i, l i ≤ u i)
    (hbefore : ∀ i j, i < j → u i < l j)
    (hmany : intersectionSelectionBound (2 * d) (2 * r) ≤ N) :
    ∃ Z ⊆ V(S.G), Z.ncard ≤ 2 * d ∧ ∃ (e : Fin r ↪o Fin N) (A B : Fin r → Graph V E),
      (∀ i, IsGraphSeparation (deleteVertices S.G Z) (A i) (B i) ∧
        (V(A i) ∩ V(B i)).ncard ≤ 2 * d) ∧
      (∀ i v, v ∈ V(A i) ↔ v ∉ Z ∧ ∃ j ∈ Icc (l (e i)) (u (e i)), v ∈ V(X j)) ∧
      (∀ i j, j ∉ Icc (l (e i)) (u (e i)) → V(X j) \ Z ⊆ V(B i)) ∧
      Pairwise (fun i j => Disjoint V(A i) V(A j)) ∧
      ∀ f : Fin r → V, (∀ i, f i ∈ S.Ω.bar ∩ V(A i)) → S.Ω.IsClockwiseSeq (List.ofFn f) := by
  classical
  let L (i : Fin N) := bagUnion S X (Icc (l i) (u i))
  let R (i : Fin N) := bagUnion S X (Icc (l i) (u i))ᶜ
  have hsep (i : Fin N) : IsGraphSeparation S.G (L i) (R i) :=
    bagUnion_separation h _
  have hf (i : Fin N) : (V(L i) ∩ V(R i)).Finite :=
    S.finite_V.subset (inter_subset_left.trans (hsep i).1.vertexSet_mono)
  let F (i : Fin N) := (hf i).toFinset
  have hF (i : Fin N) : (F i : Set V) = V(L i) ∩ V(R i) := (hf i).coe_toFinset
  have hcard (i : Fin N) : (F i).card ≤ 2 * d := by
    rw [← ncard_coe_finset, hF]
    exact bagBand_adhesion h hd
  obtain ⟨J, _, hJ, Z₀, hZ₀, hmeet⟩ := select_with_bounded_intersections
    Finset.univ F (fun i _ => hcard i) (by simpa using hmany)
  let Z := (Z₀ : Set V) ∩ V(S.G)
  have hZ : Z.ncard ≤ 2 * d :=
    (ncard_le_ncard (inter_subset_left : Z ⊆ (Z₀ : Set V))).trans (by simpa using hZ₀)
  let e := J.orderEmbOfCardLe hJ.ge
  have he (i : Fin (2 * r)) : e i ∈ J := J.orderEmbOfCardLe_mem hJ.ge i
  let P (i : Fin (2 * r)) := deleteVertices (L (e i)) Z
  let Q (i : Fin (2 * r)) := deleteVertices (R (e i)) Z
  have both {i j : Fin N} (hij : i < j) {v : V} (hvi : v ∈ V(L i)) (hvj : v ∈ V(L j)) :
      v ∈ V(L i) ∩ V(R i) ∧ v ∈ V(L j) ∩ V(R j) := by
    obtain ⟨a, ha, hva⟩ := bagUnion_vertices.mp hvi
    obtain ⟨b, hb, hvb⟩ := bagUnion_vertices.mp hvj
    have hab := hbefore i j hij
    exact ⟨⟨hvi, bagUnion_vertices.mpr ⟨b, fun h => (not_lt_of_ge h.2) (hab.trans_le hb.1), hvb⟩⟩,
      ⟨hvj, bagUnion_vertices.mpr ⟨a, fun h => (not_lt_of_ge h.1) (ha.2.trans_lt hab), hva⟩⟩⟩
  have hdis : Pairwise fun i j => Disjoint V(P i) V(P j) := by
    have aux {i j : Fin (2 * r)} (hij : i < j) : Disjoint V(P i) V(P j) := by
      apply Set.disjoint_left.mpr
      rintro v ⟨hvi, hvZ⟩ ⟨hvj, _⟩
      obtain ⟨hi, hj⟩ := both (e.strictMono hij) hvi hvj
      have inc (k : Fin N) (hv : v ∈ V(L k) ∩ V(R k)) : v ∈ F k := by
        change v ∈ (F k : Set V)
        rwa [hF]
      have hvF : v ∈ F (e i) ∩ F (e j) :=
        Finset.mem_inter.mpr ⟨inc _ hi, inc _ hj⟩
      exact hvZ ⟨hmeet _ (he i) _ (he j) (e.injective.ne hij.ne) hvF,
        (hsep (e i)).1.vertexSet_mono hvi⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact aux hij
    · exact (aux hij).symm
  let pick (i : Fin r) : Fin (2 * r) := ⟨2 * i.val, by omega⟩
  have hpick : StrictMono pick := by
    intro i j hij
    change 2 * i.val < 2 * j.val
    exact Nat.mul_lt_mul_of_pos_left hij (by decide)
  let e' := (OrderEmbedding.ofStrictMono pick hpick).trans e
  refine ⟨Z, inter_subset_right, hZ, e', P ∘ pick, Q ∘ pick, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨delete_separation (hsep (e (pick i))) Z, ?_⟩
    exact (ncard_le_ncard
      (inter_subset_inter (sdiff_subset : V(P (pick i)) ⊆ V(L (e (pick i))))
        (sdiff_subset : V(Q (pick i)) ⊆ V(R (e (pick i))))) (hf _)).trans
      (bagBand_adhesion h hd)
  · intro i v
    change v ∈ V(L (e (pick i))) \ Z ↔ v ∉ Z ∧ _
    exact ⟨fun hv => ⟨hv.2, bagUnion_vertices.mp hv.1⟩,
      fun hv => ⟨bagUnion_vertices.mpr hv.2, hv.1⟩⟩
  · rintro i j hj v hv
    exact ⟨bagUnion_vertices.mpr ⟨j, hj, hv.1⟩, hv.2⟩
  · exact fun i j hij => hdis (hpick.injective.ne hij)
  · intro f hfbar
    have hid (i : Fin r) : ∃ j : Fin n, t j = f i := by
      change f i ∈ range t
      rw [h.range_t]
      exact (hfbar i).1
    choose ix hix using hid
    have hix' : StrictMono ix := by
      intro i j hij
      let s : Fin (2 * r) := ⟨2 * i.val + 1, by omega⟩
      have his : pick i < s := Nat.lt_succ_self _
      have hsj : s < pick j := by
        change 2 * i.val + 1 < 2 * j.val
        have hh : i.val < j.val := hij
        omega
      let k := l (e s)
      have insert_at {w : V} (hk : w ∈ V(X k)) (hwZ : w ∉ Z) : w ∈ V(P s) :=
        ⟨bagUnion_vertices.mpr ⟨k, ⟨le_rfl, hlu _⟩, hk⟩, hwZ⟩
      have hi : ix i < k := by
        by_contra! hki
        have hfi : f i ∈ V(P (pick i)) := (hfbar i).2
        obtain ⟨a, ha, hva⟩ := bagUnion_vertices.mp hfi.1
        have hak : a ≤ k := ha.2.trans (hbefore _ _ (e.strictMono his)).le
        exact Set.disjoint_left.mp (hdis his.ne) hfi (insert_at
          (bag_intermediate h hak hki hva (hix i ▸ h.mem_vertexSet (ix i))) hfi.2)
      have hj : k < ix j := by
        by_contra! hjk
        have hfj : f j ∈ V(P (pick j)) := (hfbar j).2
        obtain ⟨b, hb, hvb⟩ := bagUnion_vertices.mp hfj.1
        have hkb : k ≤ b := (hlu _).trans ((hbefore _ _ (e.strictMono hsj)).le.trans hb.1)
        exact Set.disjoint_left.mp (hdis hsj.ne) (insert_at
          (bag_intermediate h hjk hkb (hix j ▸ h.mem_vertexSet (ix j)) hvb) hfj.2) hfj
      exact hi.trans hj
    apply h.clockwise_t.sublist
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    let q := ((Fin.castOrderIso (List.length_ofFn (f := f))).toOrderEmbedding.trans
      (OrderEmbedding.ofStrictMono ix hix')).trans
        (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding
    exact ⟨q, fun i => by
      simp only [List.get_ofFn]
      exact (hix _).symm⟩

/-- Ordered disjoint regions with a bump in each interior, after deleting
at most `k` vertices. The separating boundary of each region has size
at most `k`. -/
def HasDisjointBumpRegions (S : Society V E) (k r : ℕ) : Prop :=
    ∃ Z ⊆ V(S.G), Z.ncard ≤ k ∧ ∃ A B : Fin r → Graph V E,
      (∀ i, IsGraphSeparation (deleteVertices S.G Z) (A i) (B i) ∧
        (V(A i) ∩ V(B i)).ncard ≤ k ∧
        ∃ P a b, IsBump S P a b ∧ P ≤ A i ∧ Disjoint V(P) V(B i)) ∧
      Pairwise (fun i j => Disjoint V(A i) V(A j)) ∧
      ∀ f : Fin r → V, (∀ i, f i ∈ S.Ω.bar ∩ V(A i)) → S.Ω.IsClockwiseSeq (List.ofFn f)

/-- Ordered disjoint regions with `p` pairwise disjoint strict-interior
bumps in each region. Each region has a designated boundary interval and
contains its surviving roots. -/
def HasDisjointBumpRegionsPacking (S : Society V E) (k r p : ℕ) : Prop :=
    ∃ Z ⊆ V(S.G), Z.ncard ≤ k ∧ ∃ (A B : Fin r → Graph V E) (C : Fin r → Set V),
      (∀ i, IsGraphSeparation (deleteVertices S.G Z) (A i) (B i) ∧
        (V(A i) ∩ V(B i)).ncard ≤ k ∧
        ∃ P : Fin p → Graph V E, (Pairwise fun j l => Disjoint V(P j) V(P l)) ∧
          ∀ j, ∃ a b, IsBump S (P j) a b ∧ P j ≤ A i ∧ Disjoint V(P j) V(B i)) ∧
      (∀ i, S.Ω.IsFence (C i) (S.Ω.bar \ C i) ∧ C i \ Z ⊆ V(A i) ∧
        (S.Ω.bar \ C i) \ Z ⊆ V(B i)) ∧
      Pairwise (fun i j => Disjoint V(A i) V(A j)) ∧
      ∀ f : Fin r → V, (∀ i, f i ∈ S.Ω.bar ∩ V(A i)) → S.Ω.IsClockwiseSeq (List.ofFn f)

theorem HasDisjointBumpRegionsPacking.one {k r : ℕ} (hR : HasDisjointBumpRegionsPacking S k r 1) :
    HasDisjointBumpRegions S k r := by
  obtain ⟨Z, hZ, hcard, A, B, _, hAB, _, hdis, horder⟩ := hR
  refine ⟨Z, hZ, hcard, A, B, fun i => ?_, hdis, horder⟩
  obtain ⟨hs, hk, P, _, hP⟩ := hAB i
  obtain ⟨a, b, hb, hle, hd⟩ := hP 0
  exact ⟨hs, hk, P 0, a, b, hb, hle, hd⟩

private theorem bag_interval_isFence (h : S.IsLinearDecomposition t X)
    {l u : Fin n} (hlu : l ≤ u) :
    S.Ω.IsFence (t '' Icc l u) (S.Ω.bar \ (t '' Icc l u)) := by
  let C := t '' Icc l u
  have hC : C ⊆ S.Ω.bar := h.range_t ▸ image_subset_range _ _
  refine ⟨hC, sdiff_subset, disjoint_sdiff_right, union_sdiff_cancel hC, ?_⟩
  intro a ha b hb hab c hc e he hce hcross
  rcases hlu.lt_or_eq with hlu | rfl
  · have hCu : C = {t l, t u} ∪ S.Ω.interval (t l) (t u) := by
      ext v
      constructor
      · rintro ⟨i, ⟨hli, hiu⟩, rfl⟩
        rcases hli.lt_or_eq with hl | rfl
        · rcases hiu.lt_or_eq with hu | rfl
          · exact Or.inr ((mem_interval_iff_indices h.clockwise_t hlu).mpr ⟨hl, hu⟩)
          · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl rfl)
      · rintro ((rfl | rfl) | hv)
        · exact ⟨l, ⟨le_rfl, hlu.le⟩, rfl⟩
        · exact ⟨u, ⟨hlu.le, le_rfl⟩, rfl⟩
        · obtain ⟨j, rfl⟩ := (h.range_t.symm ▸ hv.1.1 : v ∈ range t)
          have hh := (mem_interval_iff_indices h.clockwise_t hlu).mp hv
          exact ⟨j, ⟨hh.1.le, hh.2.le⟩, rfl⟩
    have hh := S.Ω.isFence_interval_compl
      (hC ⟨l, ⟨le_rfl, hlu.le⟩, rfl⟩) (hC ⟨u, ⟨hlu.le, le_rfl⟩, rfl⟩) (h.injective_t.ne hlu.ne)
    have outside {v : V} (hv : v ∈ S.Ω.bar \ C) : v ∈ S.Ω.interval (t u) (t l) :=
      (show v ∈ ({t l, t u} ∪ S.Ω.interval (t l) (t u)) ∪ S.Ω.interval (t u) (t l)
        from hh.2.2.2.1.symm ▸ hv.1).resolve_left (hCu ▸ hv.2)
    exact hh.2.2.2.2 a (hCu ▸ ha) b (hCu ▸ hb) hab c (outside hc) e (outside he) hce hcross
  · obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, hb⟩ := hb
    exact hab ((congrArg t ((le_antisymm hi.2 hi.1).trans (le_antisymm hj.2 hj.1).symm)).trans hb)

/-- Allow `p` bumps to survive the vertex deletion and the adhesion of
each bag interval. -/
theorem disjoint_ordered_bump_regions_packing_or_small_transversal {d r N q p : ℕ}
    (h : S.HasLinearDecompositionOfDepthLE d) (hq : 4 * d + p ≤ q) (hpos : 0 < q)
    (hN : intersectionSelectionBound (2 * d) (2 * r) ≤ N) :
    HasDisjointBumpRegionsPacking S (2 * d) r p ∨
    ∃ Z ⊆ V(S.G), Z.ncard ≤ (N * q - 1) * (2 * d) ∧
      ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty := by
  classical
  obtain ⟨n, t, X, h, hd⟩ := h
  rcases ordered_bumps_or_small_transversal (m := N * q) h hd with
    ⟨C, horder, hdis⟩ | hhit
  · left
    let idx (i : Fin N) (j : Fin q) := finProdFinEquiv (i, j)
    let first : Fin q := ⟨0, by omega⟩
    let last : Fin q := ⟨q - 1, by omega⟩
    have hidx (i : Fin N) (j : Fin q) : (idx i j).val = j.val + q * i.val := rfl
    have idx_lt (i j : Fin N) (hij : i < j) :
        idx i last < idx j first := by
      show (idx i last).val < (idx j first).val
      rw [hidx, hidx]
      have hmul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at hmul
      dsimp [first, last]
      omega
    have span (i : Fin (N * q)) := exists_support_span h (C i).bump.1.1.le.vertexSet_mono
      (show V((C i).path).Nonempty from ⟨_, (C i).bump.1.1.left_mem⟩)
    choose lo hi hle hlo hhi hspan using span
    have belongs (i : Fin N) (j : Fin q) {k : Fin n}
        (hk : (V((C (idx i j)).path) ∩ V(X k)).Nonempty) :
        k ∈ Icc (lo (idx i first)) (hi (idx i last)) := by
      refine ⟨?_, ?_⟩
      · have hin : idx i first ≤ idx i j := Nat.add_le_add_right (Nat.zero_le _) _
        rcases hin.lt_or_eq with hin | hin
        · exact (horder _ _ hin _ _ (hlo _) hk).le
        · rw [hin]
          exact (hspan _ _ hk).1
      · have hin : idx i j ≤ idx i last :=
          Nat.add_le_add_right (by have := j.isLt; dsimp [last]; omega) _
        rcases hin.lt_or_eq with hin | hin
        · exact (horder _ _ hin _ _ hk (hhi _)).le
        · rw [← hin]
          exact (hspan _ _ hk).2
    let l (i : Fin N) := lo (idx i first)
    let u (i : Fin N) := hi (idx i last)
    have hlu (i : Fin N) : l i ≤ u i := (belongs i first (hlo _)).2
    have hbefore (i j : Fin N) (hij : i < j) : u i < l j :=
      horder _ _ (idx_lt i j hij) _ _ (hhi _) (hlo _)
    obtain ⟨Z, hZ, hZcard, e, A, B, hsep, hVA, hVB, hAB, hclock⟩ :=
      disjoint_ordered_regions_of_bag_intervals h hd l u hlu hbefore hN
    let D (i : Fin r) := t '' Icc (l (e i)) (u (e i))
    have hfence (i : Fin r) : S.Ω.IsFence (D i) (S.Ω.bar \ D i) := bag_interval_isFence h (hlu _)
    have hleft (i : Fin r) : D i \ Z ⊆ V(A i) := by
      rintro _ ⟨⟨j, hj, rfl⟩, hv⟩
      exact (hVA i _).mpr ⟨hv, j, hj, h.mem_vertexSet j⟩
    have hright (i : Fin r) : (S.Ω.bar \ D i) \ Z ⊆ V(B i) := by
      rintro v ⟨⟨hv, hD⟩, hvZ⟩
      obtain ⟨j, rfl⟩ := (h.range_t.symm ▸ hv : v ∈ range t)
      exact hVB i j (fun hj => hD ⟨j, hj, rfl⟩) ⟨h.mem_vertexSet j, hvZ⟩
    refine ⟨Z, hZ, hZcard, A, B, D, ?_, fun i => ⟨hfence i, hleft i, hright i⟩, hAB, hclock⟩
    intro i
    obtain ⟨hsep, hcard⟩ := hsep i
    refine ⟨hsep, hcard, ?_⟩
    let W := Z ∪ (V(A i) ∩ V(B i))
    have hWf : W.Finite := S.finite_V.subset
      (union_subset hZ (inter_subset_left.trans
        (hsep.1.trans (deleteVertices_le S.G Z)).vertexSet_mono))
    have hW : W.ncard ≤ 4 * d := (ncard_union_le _ _).trans (by omega)
    let K := Finset.univ.filter fun j : Fin q => ¬ Disjoint V((C (idx (e i) j)).path) W
    have hK : K.card ≤ 4 * d := by
      have pick (j : K) : ∃ w, w ∈ V((C (idx (e i) j.val)).path) ∧ w ∈ W :=
        Set.not_disjoint_iff.mp (Finset.mem_filter.mp j.property).2
      choose f hf hWf' using pick
      have hf_inj : Function.Injective f := by
        intro j k he
        by_contra hne
        have hi_ne : idx (e i) j.val ≠ idx (e i) k.val := fun he =>
          hne (Subtype.ext (congrArg Prod.snd (finProdFinEquiv.injective he)))
        exact Set.disjoint_left.mp (hdis hi_ne) (hf j) (he.symm ▸ hf k)
      have hle := ncard_le_ncard (range_subset_iff.mpr hWf') hWf
      rw [ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
      omega
    let good := Finset.univ \ K
    have hgood : p ≤ good.card := by
      simp only [good, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    let f := good.orderEmbOfCardLe hgood
    refine ⟨fun j => (C (idx (e i) (f j))).path, ?_, ?_⟩
    · intro j l hne
      exact hdis (fun he => hne (f.injective (congrArg Prod.snd (finProdFinEquiv.injective he))))
    intro l
    let j := f l
    have hj : Disjoint V((C (idx (e i) j)).path) W := by
      by_contra hn
      exact (Finset.mem_sdiff.mp (good.orderEmbOfCardLe_mem hgood l)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    let P := C (idx (e i) j)
    have hPA : V(P.path) ⊆ V(A i) := by
      intro v hv
      obtain ⟨k, hk⟩ := some_bag_contains h (P.bump.1.1.le.vertexSet_mono hv)
      exact (hVA i v).mpr ⟨fun hvZ => Set.disjoint_left.mp hj hv (Or.inl hvZ),
        k, belongs (e i) j ⟨v, hv, hk⟩, hk⟩
    have hPB : Disjoint V(P.path) V(B i) := Set.disjoint_left.mpr fun v hv hvB =>
      Set.disjoint_left.mp hj hv (Or.inr ⟨hPA hv, hvB⟩)
    refine ⟨t P.left, t P.right, P.bump, ⟨hPA, ?_⟩, hPB⟩
    intro f a b hf
    have ha := (hsep.1.vertexSet_mono (hPA hf.left_mem)).2
    have hb := (hsep.1.vertexSet_mono (hPA hf.right_mem)).2
    have hlink : (deleteVertices S.G Z).IsLink f a b :=
      (deleteVertices_isLink _ _).mpr ⟨hf.mono P.bump.1.1.le, ha, hb⟩
    have he : f ∈ E(A i) ∪ E(B i) := hsep.2.2.2.1.symm ▸ hlink.edge_mem
    exact (hsep.1.isLink_iff (he.resolve_right (fun he' =>
      Set.disjoint_left.mp hPB hf.left_mem ((hsep.2.1.isLink_iff he').mpr hlink).left_mem))).mpr hlink
  · exact Or.inr hhit

/-- Bump packing gives a small bump transversal or disjoint ordered
regions with one strict-interior bump each. -/
theorem disjoint_ordered_bump_regions_or_small_transversal {d r N q : ℕ}
    (h : S.HasLinearDecompositionOfDepthLE d) (hq : 4 * d < q)
    (hN : intersectionSelectionBound (2 * d) (2 * r) ≤ N) :
    HasDisjointBumpRegions S (2 * d) r ∨
    ∃ Z ⊆ V(S.G), Z.ncard ≤ (N * q - 1) * (2 * d) ∧
      ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty := by
  rcases disjoint_ordered_bump_regions_packing_or_small_transversal (q := q) (p := 1) h
      (by omega) (by omega) hN with hR | hZ
  · exact Or.inl hR.one
  · exact Or.inr hZ

end Paper2.ExtKNTW18
