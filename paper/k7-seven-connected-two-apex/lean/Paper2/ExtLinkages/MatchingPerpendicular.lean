module

public import Paper2.ExtLinkages.ExcursionWidth
public import Paper2.ExtLinkages.NestRestriction
import Paper2.ExtLinkages.CapCombing
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.NestCut
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM01.SimplificationConnected
import GraphMinor.GM09.Section10g
import GraphMinor.HP25.Gap43

/-! The bounded-treewidth perpendicular construction for a matching
of crossed boundary paths. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface Topology

/-- Agreement on crossings among any four labelled matching ends. -/
def SameMatchingEndCrossings {V : Type} {r : ℕ} (Ω Ω' : CyclicPerm V)
    (a b x y : Fin r → V) : Prop :=
  ∀ i j k l : Fin r ⊕ Fin r, [i, j, k, l].Nodup →
    (Ω'.Crosses (Sum.elim x y i) (Sum.elim x y j) (Sum.elim x y k) (Sum.elim x y l) ↔
      Ω.Crosses (Sum.elim a b i) (Sum.elim a b j) (Sum.elim a b k) (Sum.elim a b l))

def HasCrossingPartner {V : Type} {r : ℕ} (Ω : CyclicPerm V)
    (a b : Fin r → V) (i : Fin r) : Prop :=
  ∃ j ≠ i, Ω.Crosses (a j) (b j) (a i) (b i)

/-- Each pair is crossed, or separates two initial ends of crossed pairs. -/
def MatchingEntersCore {V : Type} {r : ℕ} (Ω : CyclicPerm V) (a b : Fin r → V) : Prop :=
  ∀ i, HasCrossingPartner Ω a b i ∨
    ∃ j ≠ i, ∃ k ≠ i, HasCrossingPartner Ω a b j ∧ HasCrossingPartner Ω a b k ∧
      Ω.Crosses (a i) (b i) (a j) (a k)

private theorem not_le_of_matching_enters_core {V E : Type} {r : ℕ}
    {S S₀ : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N)
    (hrural : N.IsRural) {a b : Fin r → V} (hc : MatchingEntersCore S.Ω a b)
    {P : Fin r → Graph V E} (hP : ∀ i, S.IsOmegaPathWithEnds (P i) (a i) (b i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j)) (i : Fin r) : ¬ P i ≤ N.G := by
  have hout (j : Fin r) (h : HasCrossingPartner S.Ω a b j) : ¬ P j ≤ N.G := by
    obtain ⟨k, hkj, hcr⟩ := h
    intro hle
    exact (isSeparatingOmegaPath_of_isRural hcomp hrural hle ⟨_, _, hP j⟩).2
      ⟨P k, hd hkj, _, _, _, _, hP k, hP j, hcr⟩
  rcases hc i with h | ⟨j, hji, k, hki, hj, hk, hcr⟩
  · exact hout i h
  · intro hle
    exact not_both_not_le_right_of_crosses_in_rural hcomp hrural hle (hP i)
      (hP j).1 (hP j).2.1 (hP j).2.2.1 (hP k).1 (hP k).2.1 (hP k).2.2.1
      (hd hji.symm) (hd hki.symm) hcr (hout j hj) (hout k hk)

/-- A crossed matching retained as a cap on a three-ring nest, with
radial paths reaching every marked foot and meeting each ring in a path. -/
def HasPerpendicularCrossedMatching {V : Type} (S : Society V (Sym2 V))
    (N : Neighborhood V (Sym2 V)) {r : ℕ} (a b : Fin r → V) : Prop :=
  ∃ (M : Fin r → Graph V (Sym2 V)) (x y : Fin r → V)
    (N' : Neighborhood V (Sym2 V)) (D' : Presentation N')
    (C' : Fin 3 → Graph V (Sym2 V)) (L' : Fin (2 * r) → Graph V (Sym2 V))
    (a' b' : Fin (2 * r) → V),
    N'.G ≤ N.G ∧ N'.IsNest D' C' ∧
    (∀ i, IsGraphPathWithEnds S.G (M i) (x i) (y i) ∧ x i ≠ y i) ∧
    Pairwise (fun i j => Disjoint V(M i) V(M j)) ∧
    (∀ i j, i ≠ j → (N'.Ω₀.Crosses (x i) (y i) (x j) (y j) ↔
      N.Ω.Crosses (a i) (b i) (a j) (b j))) ∧
    SameMatchingEndCrossings N.Ω N'.Ω₀ a b x y ∧
    range a' = range a ∪ range b ∧ range b' = range x ∪ range y ∧
    (∀ j, Disjoint V(C' j) (⋃ i, V(M i))) ∧
    (∀ i, IsFromToPathWithEnds N'.G (L' i) N'.Ω.bar N'.Ω₀.bar (a' i) (b' i) ∧
      V(L' i) ∩ (⋃ j, V(M j)) = {b' i}) ∧
    Pairwise (fun i j => Disjoint V(L' i) V(L' j)) ∧
    ∀ i j, ∃ I, IsGraphPath N'.G I ∧ I ≤ L' i ∧ I ≤ C' j ∧
      V(I) = V(L' i) ∩ V(C' j)

/-- In a bounded-treewidth host, a crossed matching can retain its
pairing in a cap while its radial legs are made perpendicular to three
rings. The cap paths have the same pairwise crossings on the inner rim
as the prescribed matching had on the outer rim. -/
theorem bounded_width_perpendicular_crossed_matching
    {V : Type} [Finite V] {G : SimpleGraph V} {S S₀ : Society V (Sym2 V)}
    {N : Neighborhood V (Sym2 V)} (hSG : S.G ≤ Graph.ofSimpleGraph G)
    (hcomp : S.IsComposition S₀ N) {D : Presentation N}
    (hclean : IsCleanPresentation D)
    {s r w : ℕ} (hs : 2 * w + 5 ≤ s) {C : Fin s → Graph V (Sym2 V)}
    (hC : N.IsNest D C) (K : Fin s → Set EuclideanPlane)
    (hK : ∀ j, IsClosedDisc (K j))
    (hbd : ∀ j, discBd (K j) = graphDrawingSubgraphU D.Γ (C j))
    (hinner : ∀ j, D.Δ₀ ⊆ interior (K j))
    (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hnest : ∀ j k : Fin s, j < k → K j ⊆ interior (K k))
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w)
    (a b : Fin r → V) (ha : ∀ i, a i ∈ N.Ω.bar) (hb : ∀ i, b i ∈ N.Ω.bar)
    (hne : ∀ i, a i ≠ b i)
    (hcross : MatchingEntersCore N.Ω a b)
    (hex : ∃ F : Fin r → Graph V (Sym2 V),
      (∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i) ∧ V(F i) ∩ N.Ω.bar = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j))) :
    HasPerpendicularCrossedMatching S N a b := by
  classical
  obtain ⟨F, hF, hFd, hNo⟩ := bounded_width_clean_returns hSG hcomp hclean hC
    K hK hbd hinner hCo hnest hwidth a b ha hb hex
  have hrural : N.IsRural := ⟨D.Γ, D.Δ, D.Δ₀, D.isClosedDisc_Δ, D.Δ₀_subset_Δ,
    D.U_subset, D.mem_bd_Δ_iff, D.mem_bd_Δ₀_iff, D.agrees_Δ, D.agrees_Δ₀⟩
  have hsepR := disjoint_bar_bar₀_of_isNest hC (by omega)
  have homega (i) : S.IsOmegaPathWithEnds (F i) (a i) (b i) :=
    ⟨(hF i).1, hne i, hcomp.2.1 ▸ ha i, hcomp.2.1 ▸ hb i⟩
  have hsplit (i) := path_radial_decomposition_of_not_le hcomp hsepR (homega i)
    (hcomp.2.1 ▸ (hF i).2)
    (not_le_of_matching_enters_core hcomp hrural (hcomp.2.1 ▸ hcross) homega hFd i)
  choose L M R x y hxy hL hR hM hLF hMF hRF hLR hLM hRM _ using hsplit
  have hx (i) : x i ∈ N.Ω₀.bar :=
    ((hL i).2.2 ▸ mem_singleton (x i) : x i ∈ V(L i) ∩ N.Ω₀.bar).2
  have hy (i) : y i ∈ N.Ω₀.bar :=
    ((hR i).2.2 ▸ mem_singleton (y i) : y i ∈ V(R i) ∩ N.Ω₀.bar).2
  have hCi (k : Fin s) : Disjoint V(C k) N.Ω₀.bar := by
    refine disjoint_left.mpr fun v hv hv₀ => ?_
    have hi := hinner k (Surface.discBd_subset _ (hclean.vertexPt_mem_discBd hv₀))
    rw [interior_eq_discInt_plane (hK k)] at hi
    exact hi.2 (hbd k ▸ vertexPt_mem_subgraphU D.Γ hv (hC.1 k).1)
  let k (i : Fin 5) : Fin s := ⟨2 * w + i.val, by have := i.isLt; omega⟩
  have hk : Function.Injective k := by
    intro i j h
    have he := congrArg (fun z : Fin s => z.val) h
    apply Fin.ext
    dsimp [k] at he
    omega
  have hKC : N.IsNest D (C ∘ k) := by
    obtain ⟨hc, hdis, discs, hds, hb, hm⟩ := hC
    exact ⟨fun i => hc (k i), fun i j h => hdis (hk.ne h), discs ∘ k,
      fun i => hds (k i), fun i => hb (k i),
      fun i j h => hm _ _ (Nat.add_le_add_left h _)⟩
  let cap := ⋃ i, V(M i)
  have hCcap (j : Fin 5) : Disjoint V(C (k j)) cap := by
    rw [disjoint_left]
    intro v hv hc
    obtain ⟨i, hvi⟩ := mem_iUnion.mp hc
    exact disjoint_left.mp (middle_path_avoids_retained_ring hcomp hclean
      (hC.1 (k j)).1 (hCi (k j)) (fun T => hNo T (k j) (Nat.le_add_right _ _))
      (hM i) (hMF i) (hx i) (hy i)) hvi hv
  have hML {i j : Fin r} (h : i ≠ j) : Disjoint V(F i) V(F j) := hFd h
  let A₀ := Sum.elim a b
  let B₀ := Sum.elim x y
  let P₀ := Sum.elim L R
  have hP₀ (i : Fin r ⊕ Fin r) :
      IsFromToPathWithEnds N.G (P₀ i) N.Ω.bar N.Ω₀.bar (A₀ i) (B₀ i) := by
    rcases i with i | i
    · exact hL i
    · exact hR i
  have hPd : Pairwise fun i j => Disjoint V(P₀ i) V(P₀ j) := by
    rintro (i | i) (j | j) h
    · exact (hML (fun e => h (congrArg Sum.inl e))).mono (hLF i).vertexSet_mono (hLF j).vertexSet_mono
    · by_cases e : i = j
      · subst j
        exact hLR i
      · exact (hML e).mono (hLF i).vertexSet_mono (hRF j).vertexSet_mono
    · by_cases e : i = j
      · subst j
        exact (hLR i).symm
      · exact (hML e).mono (hRF i).vertexSet_mono (hLF j).vertexSet_mono
    · exact (hML (fun e => h (congrArg Sum.inr e))).mono (hRF i).vertexSet_mono (hRF j).vertexSet_mono
  have hCapContact {P : Graph V (Sym2 V)} {i : Fin r} {v : V} (hPF : P ≤ F i)
      (hPM : V(P) ∩ V(M i) = {v}) : V(P) ∩ cap = {v} := by
    refine subset_antisymm ?_ (hPM ▸ inter_subset_inter_right _ (subset_iUnion (fun i => V(M i)) i))
    rintro z ⟨hzP, hzcap⟩
    obtain ⟨j, hzM⟩ := mem_iUnion.mp hzcap
    by_cases h : i = j
    · subst j
      exact hPM ▸ ⟨hzP, hzM⟩
    · exact (disjoint_left.mp (hML h) (hPF.vertexSet_mono hzP) ((hMF j).vertexSet_mono hzM)).elim
  let e : Fin (2 * r) ≃ Fin r ⊕ Fin r :=
    (finCongr (by omega : 2 * r = r + r)).trans finSumFinEquiv.symm
  have hContacts (i) : V(P₀ i) ∩ cap = {B₀ i} := by
    rcases i with i | i
    · exact hCapContact (hLF i) (hLM i)
    · exact hCapContact (hRF i) (hRM i)
  obtain ⟨N', D', C', L', a', b', hN', hNC, _, _, ha', hb', _, hΩ₀', hC', hL', hd', hMeet, _⟩ :=
    combing_avoiding_cap (p := 0) (L := P₀ ∘ e) (a := A₀ ∘ e) (b := B₀ ∘ e)
      D hKC (fun i => hCo (k i)) (fun i => hCi (k i))
      (fun i => hP₀ (e i)) (fun _ _ h => hPd (e.injective.ne h)) cap hCcap
      (fun i => hContacts (e i))
  have ranges {f g : Fin r → V} :
      range (Sum.elim f g ∘ e) = range f ∪ range g := by
    rw [range_comp, e.surjective.range_eq, image_univ]
    ext z
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl (mem_range_self i)
      · exact Or.inr (mem_range_self i)
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have horder : SameMatchingEndCrossings N.Ω N'.Ω₀ a b x y := by
    intro i j k l hnd
    have hne : (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) := by
      simpa [List.nodup_cons, and_assoc] using hnd
    obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hne
    have ha₀ (t) : A₀ t ∈ N.Ω.bar :=
      ((hP₀ t).2.1 ▸ mem_singleton (A₀ t) : A₀ t ∈ V(P₀ t) ∩ N.Ω.bar).2
    have hb₀ (t) : B₀ t ∈ N.Ω₀.bar :=
      ((hP₀ t).2.2 ▸ mem_singleton (B₀ t) : B₀ t ∈ V(P₀ t) ∩ N.Ω₀.bar).2
    have hmem (t) : B₀ t ∈ range (B₀ ∘ e) := ⟨e.symm t, by simp⟩
    change N'.Ω₀.Crosses (B₀ i) (B₀ j) (B₀ k) (B₀ l) ↔
      N.Ω.Crosses (A₀ i) (A₀ j) (A₀ k) (A₀ l)
    rw [hΩ₀', CyclicPerm.crosses_restrict_iff]
    simp only [hmem, true_and]
    exact (crosses_outer_iff_crosses_inner_of_disjoint_paths hrural
      (hP₀ i).1 (ha₀ i) (hb₀ i) (hP₀ k).1 (ha₀ k) (hb₀ k)
      (hP₀ j).1 (ha₀ j) (hb₀ j) (hP₀ l).1 (ha₀ l) (hb₀ l)
      (hPd hik) (hPd hij) (hPd hil) (hPd hjk.symm) (hPd hkl) (hPd hjl)).symm
  refine ⟨M, x, y, N', D', C', L', a', b', hN', hNC, fun i => ⟨hM i, hxy i⟩,
    fun i j h => (hML h).mono (hMF i).vertexSet_mono (hMF j).vertexSet_mono, ?_, horder,
    ha'.trans ranges, hb'.trans ranges, hC', hL', hd', hMeet⟩
  intro i j hij
  apply horder (Sum.inl i) (Sum.inr i) (Sum.inl j) (Sum.inr j)
  simp [List.nodup_cons, hij]

/-- The bounded-width matching construction starts from an arbitrary
presented nest. A cut at the first ring supplies the clean inner
interface, and two spare rings ensure strict nesting and clear rims. -/
theorem bounded_width_perpendicular_crossed_matching_of_nest
    {V : Type} [Finite V] {G : SimpleGraph V} {S S₀ : Society V (Sym2 V)}
    {N : Neighborhood V (Sym2 V)} (hSG : S.G ≤ Graph.ofSimpleGraph G)
    (hcomp : S.IsComposition S₀ N) {D : Presentation N}
    {s r w : ℕ} (hs : 2 * w + 8 ≤ s) {C : Fin s → Graph V (Sym2 V)} (hC : N.IsNest D C)
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w)
    (a b : Fin r → V) (ha : ∀ i, a i ∈ N.Ω.bar) (hb : ∀ i, b i ∈ N.Ω.bar)
    (hne : ∀ i, a i ≠ b i)
    (hcross : MatchingEntersCore N.Ω a b)
    (hex : ∃ F : Fin r → Graph V (Sym2 V),
      (∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i) ∧ V(F i) ∩ N.Ω.bar = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j))) :
    HasPerpendicularCrossedMatching S N a b := by
  have hNG := hcomp.1.1.2.1.trans hSG
  have hsimple : IsSimpleGraph N.G := by
    constructor
    · intro e _ v h
      have h' := h.mono hNG
      rw [Graph.ofSimpleGraph_isLink] at h'
      obtain ⟨rfl, hAdj⟩ := h'
      change G.Adj v v at hAdj
      exact hAdj.ne rfl
    · intro e _ f _ a b he hf
      have he' := he.mono hNG
      have hf' := hf.mono hNG
      rw [Graph.ofSimpleGraph_isLink] at he' hf'
      exact he'.1.trans hf'.1.symm
  obtain ⟨T, O, P, C', K, hcomp', hO, hΩ, hclean, hC', hK, hbd, hi, ho, hstrict⟩ :=
    exists_clean_strict_exterior hcomp hsimple D hC (d := 2 * w + 5) (by omega)
  have h := bounded_width_perpendicular_crossed_matching hSG hcomp' hclean le_rfl hC'
    K hK hbd hi ho hstrict hwidth a b (hΩ.symm ▸ ha) (hΩ.symm ▸ hb)
    hne (hΩ.symm ▸ hcross) (hΩ.symm ▸ hex)
  obtain ⟨M, x, y, N', D', C', L', a', b', hN', hNC, hM, hMd, hc, horder, ha', hb', hC', hL', hd, hmeet⟩ := h
  exact ⟨M, x, y, N', D', C', L', a', b', hN'.trans hO, hNC, hM, hMd, hΩ ▸ hc,
    hΩ ▸ horder, ha', hb', hC', hL', hd, hmeet⟩

/-- The width bound can be removed when every boundary vertex is a
prescribed matching end. The reduction keeps the full nest and all
matched pairs, and combing is then carried out in the reduced society. -/
theorem perpendicular_crossed_matching_of_marked_nest (r : ℕ) :
    ∃ s₀ : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {D : Presentation N}
      {s : ℕ} {C : Fin s → Graph V (Sym2 V)} (a b : Fin r → V),
      s₀ ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.IsNest D C →
      N.Ω.bar = range a ∪ range b → (∀ i, a i ≠ b i) →
      MatchingEntersCore N.Ω a b →
      PairedLinkage (SimpleGraph.fromEdgeSet E(S.G)) a b →
      HasPerpendicularCrossedMatching S N a b := by
  classical
  obtain ⟨w, hw⟩ := bounded_width_nested_linkage_reduction r
  refine ⟨2 * (w + 1) + 8, ?_⟩
  intro V _ G S S₀ N D s C a b hs hSG hcomp hC hbar hne hcross P
  let emptyPins : Fin 0 ↪ V := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  obtain ⟨J, N', D', hcomp', hC', hJ, hJS, _, hN', hΩ, _, _, hwidth, Q, _⟩ :=
    hw (k := r) (l := 0) (t := 0) hSG hcomp hC (⊥ : (⊤ : SimpleGraph V).Subgraph) emptyPins bot_le
      (show (⊥ : (⊤ : SimpleGraph V).Subgraph).verts.ncard ≤ 0 by simp)
      (by omega) ⟨P, Set.disjoint_left.mpr (by rintro _ _ ⟨i, _⟩; exact Fin.elim0 i)⟩
  let S' := restrictSocietyEdges S J.edgeSet
  have hSG' : S'.G ≤ S.G := restrict_le
  have hΩ' : N'.Ω.bar = range a ∪ range b := hΩ.symm ▸ hbar
  have hpath (i : Fin r) : ∃ T : Graph V (Sym2 V),
      IsGraphPathWithEnds S'.G T (a i) (b i) ∧ V(T) = {v | v ∈ (Q.walk i).support} := by
    obtain ⟨T, hT, hV⟩ := HP25.exists_graphPath (Q.walk i) (Q.isPath i)
    have hlink {e : Sym2 V} {x y : V} (ht : T.IsLink e x y) : S'.G.IsLink e x y := by
      have hl := ht.mono hT.le
      rw [Graph.ofSimpleGraph_isLink] at hl
      obtain ⟨rfl, hxy⟩ := hl
      have he : s(x, y) ∈ E(S.G) ∧ x ≠ y := hJS hxy
      obtain ⟨u, v, huv⟩ := S.G.exists_isLink_of_mem_edgeSet he.1
      have h := huv.mono hSG
      rw [Graph.ofSimpleGraph_isLink] at h
      have hj : s(x, y) ∈ J.edgeSet := J.mem_edgeSet.mpr hxy
      rcases Sym2.eq_iff.mp h.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [← hu, ← hv] at huv
        exact ⟨hj, huv⟩
      · rw [← hu, ← hv] at huv
        exact ⟨hj, huv.symm⟩
    have hle : T ≤ S'.G := by
      refine ⟨?_, fun _ _ _ ht => hlink ht⟩
      intro x hx
      obtain ⟨_, _, y, hxy⟩ := hT.exists_inc_of_mem_of_ne (hne i) hx
      exact (hlink hxy).left_mem
    exact ⟨T, hT.of_le hle, hV⟩
  choose T hT hV using hpath
  have hd : Pairwise fun i j => Disjoint V(T i) V(T j) := by
    intro i j hij
    rw [hV i, hV j]
    exact Q.disjoint hij
  have ha (i : Fin r) : a i ∈ N'.Ω.bar := hΩ'.symm ▸ Or.inl (mem_range_self i)
  have hb (i : Fin r) : b i ∈ N'.Ω.bar := hΩ'.symm ▸ Or.inr (mem_range_self i)
  have hclean (i : Fin r) : V(T i) ∩ N'.Ω.bar = {a i, b i} := by
    refine subset_antisymm ?_ (by
      rintro _ (rfl | rfl)
      · exact ⟨(hT i).left_mem, ha i⟩
      · exact ⟨(hT i).right_mem, hb i⟩)
    intro v hv
    rcases hΩ' ▸ hv.2 with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases h : i = j
      · exact Or.inl (congrArg a h.symm)
      · exact (Set.disjoint_left.mp (hd h) hv.1 (hT j).left_mem).elim
    · by_cases h : i = j
      · exact Or.inr (congrArg b h.symm)
      · exact (Set.disjoint_left.mp (hd h) hv.1 (hT j).right_mem).elim
  obtain ⟨M, x, y, O, E, C', L', a', b', hO, hOC, hM, hMd, hcr, horder, ha', hb', hCcap, hL, hLd, hMeet⟩ :=
    bounded_width_perpendicular_crossed_matching_of_nest hJ hcomp' hs hC'
      (by simpa only [Nat.add_zero] using hwidth) a b ha hb hne
      (hΩ.symm ▸ hcross) ⟨T, fun i => ⟨hT i, hclean i⟩, hd⟩
  exact ⟨M, x, y, O, E, C', L', a', b', hO.trans hN', hOC,
    fun i => ⟨(hM i).1.mono hSG', (hM i).2⟩, hMd, hΩ ▸ hcr, hΩ ▸ horder, ha', hb', hCcap, hL, hLd, hMeet⟩

/-- Combing a matching of crossed boundary paths requires only a fixed
nest depth for that number of paths. Both the ambient width and the number
of unmarked boundary vertices are unrestricted. -/
theorem perpendicular_matching_entering_core_of_deep_nest (r : ℕ) :
    ∃ s₀ : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      (a b : Fin r → V),
      s₀ ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∀ i, a i ∈ N.Ω.bar) → (∀ i, b i ∈ N.Ω.bar) → (∀ i, a i ≠ b i) →
      MatchingEntersCore N.Ω a b →
      (∃ P : Fin r → Graph V (Sym2 V), (∀ i, IsGraphPathWithEnds S.G (P i) (a i) (b i)) ∧
        Pairwise (fun i j => Disjoint V(P i) V(P j))) →
      HasPerpendicularCrossedMatching S N a b := by
  obtain ⟨s₀, hs₀⟩ := perpendicular_crossed_matching_of_marked_nest r
  refine ⟨s₀, ?_⟩
  intro V _ G S S₀ N s a b hs hSG hcomp hC ha hb hne hcross ⟨P, hP, hPd⟩
  let Y := range a ∪ range b
  have hY : Y ⊆ S.Ω.bar :=
    hcomp.2.1 ▸ union_subset (range_subset_iff.mpr ha) (range_subset_iff.mpr hb)
  obtain ⟨N', hcomp', hN', D', C', hC'⟩ := nested_restrictOmega hcomp hC hY
  have hΩ : N'.Ω = S.Ω.restrict Y hY := hcomp'.2.1
  have hbar : N'.Ω.bar = Y := hΩ.symm ▸ S.Ω.restrict_bar hY
  have hcr (x y z t : V) (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y) (ht : t ∈ Y) :
      N'.Ω.Crosses x y z t ↔ N.Ω.Crosses x y z t := by
    have h : (S.Ω.restrict Y hY).Crosses x y z t ↔ S.Ω.Crosses x y z t := by
      rw [CyclicPerm.crosses_restrict_iff]
      simp only [hx, hy, hz, ht, true_and]
    exact (hΩ.symm ▸ h).trans (by rw [hcomp.2.1])
  have ha' (i : Fin r) : a i ∈ Y := Or.inl (mem_range_self i)
  have hb' (i : Fin r) : b i ∈ Y := Or.inr (mem_range_self i)
  have hpartner (i : Fin r) (h : HasCrossingPartner N.Ω a b i) :
      HasCrossingPartner N'.Ω a b i := by
    obtain ⟨j, hji, hj⟩ := h
    exact ⟨j, hji, (hcr _ _ _ _ (ha' j) (hb' j) (ha' i) (hb' i)).mpr hj⟩
  have hcross' : MatchingEntersCore N'.Ω a b := by
    intro i
    rcases hcross i with h | ⟨j, hji, k, hki, hj, hk, h⟩
    · exact Or.inl (hpartner i h)
    · exact Or.inr ⟨j, hji, k, hki, hpartner j hj, hpartner k hk,
        (hcr _ _ _ _ (ha' i) (hb' i) (ha' j) (ha' k)).mpr h⟩
  obtain ⟨Q⟩ := paired_linkage_of_graph_paths hSG hP hPd
  obtain ⟨M, x, y, O, E, C'', L, a', b', hO, hOC, hM, hMd, hCrs, horder, hA, hB, hCcap, hL, hLd, hMeet⟩ :=
    hs₀ (S := S.restrictOmega Y hY) a b hs hSG hcomp' hC' hbar hne hcross' Q
  refine ⟨M, x, y, O, E, C'', L, a', b', hN' ▸ hO, hOC, hM, hMd, ?_, ?_,
    hA, hB, hCcap, hL, hLd, hMeet⟩
  · intro i j hij
    exact (hCrs i j hij).trans (hcr _ _ _ _ (ha' i) (hb' i) (ha' j) (hb' j))
  · intro i j k l hd
    have hY' (t : Fin r ⊕ Fin r) : Sum.elim a b t ∈ Y := by
      rcases t with t | t
      · exact ha' t
      · exact hb' t
    exact (horder i j k l hd).trans (hcr _ _ _ _ (hY' i) (hY' j) (hY' k) (hY' l))

/-- In particular, the prescribed paths may each have a crossing partner. -/
theorem perpendicular_crossed_matching_of_deep_nest (r : ℕ) :
    ∃ s₀ : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      (a b : Fin r → V),
      s₀ ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∀ i, a i ∈ N.Ω.bar) → (∀ i, b i ∈ N.Ω.bar) → (∀ i, a i ≠ b i) →
      (∀ i, ∃ j ≠ i, N.Ω.Crosses (a j) (b j) (a i) (b i)) →
      (∃ P : Fin r → Graph V (Sym2 V), (∀ i, IsGraphPathWithEnds S.G (P i) (a i) (b i)) ∧
        Pairwise (fun i j => Disjoint V(P i) V(P j))) →
      HasPerpendicularCrossedMatching S N a b := by
  obtain ⟨s₀, h⟩ := perpendicular_matching_entering_core_of_deep_nest r
  refine ⟨s₀, ?_⟩
  intro V _ G S S₀ N s a b hs hSG hcomp hC ha hb hne hcross hP
  exact h a b hs hSG hcomp hC ha hb hne (fun i => Or.inl (hcross i)) hP

end Paper2.ExtLinkages
