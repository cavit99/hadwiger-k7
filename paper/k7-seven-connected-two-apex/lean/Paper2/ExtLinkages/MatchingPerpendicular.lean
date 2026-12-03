module

public import Paper2.ExtLinkages.ExcursionWidth
import Paper2.ExtLinkages.CapCombing
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.NestCut
import GraphMinor.GM01.SimplificationConnected
import GraphMinor.GM09.Section10g

/-! The bounded-treewidth perpendicular construction for a matching
of crossed boundary paths. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface Topology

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
    (hcross : ∀ i, ∃ j ≠ i, N.Ω.Crosses (a j) (b j) (a i) (b i))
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
  have hsplit (i) := crossed_path_radial_decomposition hcomp hrural hsepR (homega i)
    (hcomp.2.1 ▸ (hF i).2) (by
      obtain ⟨j, hji, hj⟩ := hcross i
      exact ⟨F j, hFd hji, a j, b j, a i, b i, homega j, homega i, hcomp.2.1 ▸ hj⟩)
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
  refine ⟨M, x, y, N', D', C', L', a', b', hN', hNC, fun i => ⟨hM i, hxy i⟩,
    fun i j h => (hML h).mono (hMF i).vertexSet_mono (hMF j).vertexSet_mono, ?_,
    ha'.trans ranges, hb'.trans ranges, hC', hL', hd', hMeet⟩
  intro i j hij
  have hCrossing := (crosses_outer_iff_crosses_inner_of_disjoint_paths hrural
    (hL i).1 (ha i) (hx i) (hL j).1 (ha j) (hx j)
    (hR i).1 (hb i) (hy i) (hR j).1 (hb j) (hy j)
    ((hML hij).mono (hLF i).vertexSet_mono (hLF j).vertexSet_mono) (hLR i)
    ((hML hij).mono (hLF i).vertexSet_mono (hRF j).vertexSet_mono)
    ((hML hij.symm).mono (hLF j).vertexSet_mono (hRF i).vertexSet_mono) (hLR j)
    ((hML hij).mono (hRF i).vertexSet_mono (hRF j).vertexSet_mono)).symm
  rw [hΩ₀', CyclicPerm.crosses_restrict_iff, show range (B₀ ∘ e) = range x ∪ range y from ranges]
  simp only [mem_union, mem_range_self, true_or, or_true, true_and]
  exact hCrossing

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
    (hcross : ∀ i, ∃ j ≠ i, N.Ω.Crosses (a j) (b j) (a i) (b i))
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
  obtain ⟨M, x, y, N', D', C', L', a', b', hN', hNC, hM, hMd, hc, ha', hb', hC', hL', hd, hmeet⟩ := h
  exact ⟨M, x, y, N', D', C', L', a', b', hN'.trans hO, hNC, hM, hMd, hΩ ▸ hc,
    ha', hb', hC', hL', hd, hmeet⟩

end Paper2.ExtLinkages
