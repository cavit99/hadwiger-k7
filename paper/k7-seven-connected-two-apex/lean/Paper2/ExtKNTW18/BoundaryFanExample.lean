module

public import Paper2.ExtKNTW18.Reduction
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM07.Section8
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section11a
import GraphMinor.GM11.Walks
import GraphMinor.GM14.AnnulusRural
import GraphMinor.Surface.Fan

/-!
# A counterexample to unrestricted bounded-depth classification

Put every vertex on the boundary in the order `a, b, c, d, x, w₁, …, wₙ, y`.
The edges are `ac`, `bd`, and both hub edges at each `wᵢ`. At least `n - 3`
leaves retain both incident edges in every planar truncation. The two
boundary blocks separate the crossing pair on four vertices from the
crosses in the complete bipartite graph. Two rings already exclude this
example, since the innermost ring has a vertex off the society boundary.
-/

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type}

private theorem not_adj_across_inner_contacts {N : Neighborhood V E} (hr : N.IsRural)
    {a b u v : V} (hu : u ∈ N.Ω₀.bar) (hv : v ∈ N.Ω₀.bar)
    (hc : N.Ω.Crosses a b u v) : ¬ N.G.Adj a b := by
  rintro ⟨e, he⟩
  obtain ⟨Γ, D, I, hD, hID, hDdraw, _, hinner, ⟨φ, _, hΩ⟩, hI⟩ := hr
  have hI : IsClosedDisc I := hI.elim (fun h => (show u ∈ (∅ : Set V) from h.2 ▸ hu).elim) And.left
  let P := singleEdgeSubgraph N.G e
  have hne : a ≠ b := by
    rcases hc with hc | hc
    · exact fun h => (List.nodup_cons.mp hc.1).1 (h ▸ (by simp : b ∈ [u, b, v]))
    · have hh : N.Ω.IsClockwiseSeq [b, a] := hc.sublist (by simp)
      exact fun h => (List.nodup_cons.mp hh.1).1 (h ▸ List.mem_cons_self)
  have hP : IsGraphPathWithEnds N.G P a b :=
    (isGraphPathWithEnds_singleEdgeSubgraph hne he).mono (singleEdgeSubgraph_le _ _)
  have hVP : V(P) = {a, b} := vertexSet_singleEdgeSubgraph_eq_pair he
  have hU : graphDrawingSubgraphU Γ P ⊆ D \ interior I :=
    (graphDrawingSubgraphU_subset_U' Γ P).trans hDdraw
  obtain ⟨hcomp, hconn, ⟨pa, hpa, hpaP⟩, ⟨pb, hpb, hpbP⟩⟩ :=
    isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hD hP (hU.trans sdiff_subset)
  obtain ⟨pu, hpu⟩ := graphDrawingVertexSet_nonempty Γ (N.bar₀_subset hu)
  obtain ⟨pv, hpv⟩ := graphDrawingVertexSet_nonempty Γ (N.bar₀_subset hv)
  have hpuI : pu ∈ subBd I := ((hinner u (N.bar₀_subset hu)).mpr hu) hpu
  have hpvI : pv ∈ subBd I := ((hinner v (N.bar₀_subset hv)).mpr hv) hpv
  have hcPoints := pairsCrossOn_of_crosses hΩ hc hpa hpb hpu hpv
  have hpuv : pu ≠ pv := hcPoints.2.2.2.2.2.1
  rw [← discBd_eq_subBd hI] at hpuI hpvI
  obtain ⟨F, hF, hFI, hFbd⟩ := exists_chord hI hpuI hpvI hpuv
  have hcD : PairsCrossOn (discBd D) pa pb pu pv := discBd_eq_subBd hD ▸ hcPoints
  obtain ⟨p, hp, hpF⟩ := disc_crossing D (graphDrawingSubgraphU Γ P) F pa pb pu pv hD
    (hU.trans sdiff_subset) (hFI.trans hID) hcomp hF.isCompact hconn
    (GraphMinor.GM07.IsLineWithEnds.isConnected hF) hpaP hpbP hF.left_mem hF.right_mem hcD
  have hbd : p ∈ discBd I := by
    rw [discBd_eq_subBd hI, subBd_eq_diff_interior_of_isClosed (isClosed_of_isClosedDisc hI)]
    exact ⟨hFI hpF, (hU hp).2⟩
  have hp' : p ∈ ({pu, pv} : Set EuclideanPlane) := hFbd ▸ And.intro hpF hbd
  have collide {w : V} (hw : w ∈ V(N.G))
      {pw : EuclideanPlane} (hpw : pw ∈ graphDrawingVertexSet Γ w)
      (hc : pw ∈ graphDrawingSubgraphU Γ P) : w ∈ V(P) := by
    let Q := Graph.noEdge {w} E
    have hQ : Q ≤ N.G := noEdge_le_iff.mpr (singleton_subset_iff.mpr hw)
    have hqu : pw ∈ graphDrawingSubgraphU Γ Q :=
      graphDrawingVertexSet_subset_subgraphU_of_mem Γ (mem_singleton w) hpw
    obtain ⟨r, hrP, hrQ⟩ := nonempty_inter_vertexSet_of_nonempty_inter_subgraphU'
      Γ hP.le hQ ⟨pw, hc, hqu⟩
    exact (mem_singleton_iff.mp hrQ) ▸ hrP
  have nonend {w : V} (hw : w = u ∨ w = v) : w ∉ V(P) := by
    rw [hVP]
    rcases hw with rfl | rfl <;> rcases hc with hc | hc <;>
      have hn := hc.1 <;> simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn <;>
      intro hw <;> rcases hw with hw | hw <;> simp_all
  rcases hp' with rfl | rfl
  · exact nonend (Or.inl rfl) (collide (N.bar₀_subset hu) hpu hp)
  · exact nonend (Or.inr rfl) (collide (N.bar₀_subset hv) hpv hp)

private def ForwardFanEdge {n : ℕ} (a b : Fin (n + 6)) : Prop :=
  (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 3) ∨
  (a.val = 4 ∧ 4 < b.val ∧ b.val < n + 5) ∨
  (4 < a.val ∧ a.val < n + 5 ∧ b.val = n + 5)

private def boundaryFanGraph (n : ℕ) : Graph (Fin (n + 6)) (Sym2 (Fin (n + 6))) :=
  Graph.ofSimpleGraph {
    Adj := fun a b => ForwardFanEdge a b ∨ ForwardFanEdge b a
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => by simp only [ForwardFanEdge] at h; omega⟩ }

private theorem boundaryFanAdj {n : ℕ} (a b : Fin (n + 6)) :
    (boundaryFanGraph n).Adj a b ↔ ForwardFanEdge a b ∨ ForwardFanEdge b a :=
  Graph.ofSimpleGraph_adj_iff _ _

private noncomputable def boundaryFan (n : ℕ) : Society (Fin (n + 6)) (Sym2 (Fin (n + 6))) :=
  ⟨boundaryFanGraph n,
    CyclicPerm.ofNodupList (List.finRange (n + 6)) (List.nodup_finRange _) (by simp),
    Set.toFinite _, Set.toFinite _, subset_univ _⟩

private theorem boundaryFan_bar (n : ℕ) : (boundaryFan n).Ω.bar = univ := by
  ext w
  simp [boundaryFan, CyclicPerm.ofNodupList_bar]

private theorem boundaryFan_clockwise (n : ℕ) :
    (boundaryFan n).Ω.IsClockwiseSeq (List.ofFn id) := by
  have h : (List.finRange (n + 6)).Nodup := List.nodup_finRange _
  have hne : List.finRange (n + 6) ≠ [] := by simp
  have hc := CyclicPerm.ofNodupList_isClockwiseSeq_prefix (L₂ := []) (by simpa using h) hne
  simpa [boundaryFan, List.finRange] using hc

private theorem boundaryFan_order {n k : ℕ} {t : Fin k → Fin (n + 6)} (ht : StrictMono t) :
    (boundaryFan n).Ω.IsClockwiseSeq (List.ofFn t) :=
  clockwise_sublist_of_strictMono (boundaryFan_clockwise n) ht

private theorem boundaryFan_connected (n k : ℕ) : (boundaryFan n).IsKConnected k := by
  intro j _ G H h
  have he : V(H) = V((boundaryFan n).G) := by
    apply h.1.1.2.1.vertexSet_mono.antisymm
    exact (subset_univ _).trans ((boundaryFan_bar n).symm ▸ h.1.2)
  exact h.2.2 he

private theorem boundaryFan_quad {n : ℕ} {a b c d : Fin (n + 6)} (h₁ : a < b)
    (h₂ : b < c) (h₃ : c < d) : (boundaryFan n).Ω.IsClockwiseSeq [a, b, c, d] := by
  have h₁₃ := h₁.trans h₂
  have h₂₄ := h₂.trans h₃
  have h₁₄ := h₁₃.trans h₃
  let t : Fin 4 → Fin (n + 6) := ![a, b, c, d]
  exact boundaryFan_order (t := t) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t])

private theorem exists_cross_of_adj {S : Society V E} {a b c d : V}
    (hc : S.Ω.IsClockwiseSeq [a, b, c, d]) (h₁ : S.G.Adj a c) (h₂ : S.G.Adj b d) :
    ∃ P Q, S.IsCross P Q ∧ V(P) = {a, c} ∧ V(Q) = {b, d} := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨f, hf⟩ := h₂
  let P := singleEdgeSubgraph S.G e
  let Q := singleEdgeSubgraph S.G f
  have hn := hc.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hn
  have hp : V(P) = {a, c} := vertexSet_singleEdgeSubgraph_eq_pair he
  have hq : V(Q) = {b, d} := vertexSet_singleEdgeSubgraph_eq_pair hf
  refine ⟨P, Q, ⟨?_, a, c, b, d, ?_, ?_, Or.inl hc⟩, hp, hq⟩
  · rw [hp, hq]
    apply Set.disjoint_left.mpr
    rintro w (rfl | rfl) (h | h)
    exacts [hn.1.1 h, hn.1.2.2 h, hn.2.1.1 h.symm, hn.2.2.1 h]
  · exact ⟨(isGraphPathWithEnds_singleEdgeSubgraph hn.1.2.1 he).mono (singleEdgeSubgraph_le _ _),
      hn.1.2.1, hc.2.1 _ (by simp), hc.2.1 _ (by simp)⟩
  · exact ⟨(isGraphPathWithEnds_singleEdgeSubgraph hn.2.1.2 hf).mono (singleEdgeSubgraph_le _ _),
      hn.2.1.2, hc.2.1 _ (by simp), hc.2.1 _ (by simp)⟩

private theorem adj_in_truncation_or_neighborhood {S U : Society V E} {N : Neighborhood V E}
    (h : IsPlanarTruncation S U N) {x y : V} (ha : S.G.Adj x y) :
    U.G.Adj x y ∨ N.G.Adj x y := by
  obtain ⟨e, he⟩ := ha
  have hE := congrArg Graph.edgeSet h.2.2.1
  rw [edgeSet_subgraphUnion h.1 h.2.1] at hE
  exact (show e ∈ E(U.G) ∪ E(N.G) from hE.symm ▸ he.edge_mem).elim
    (fun he' => Or.inl ⟨e, (h.1.isLink_iff he').mpr he⟩)
    (fun he' => Or.inr ⟨e, (h.2.1.isLink_iff he').mpr he⟩)

private theorem boundaryFan_cosmopolitan {n : ℕ} (hn : 3 ≤ n) :
    IsCosmopolitan (boundaryFan n) (n - 3) := by
  classical
  intro U N htr
  let x : Fin (n + 6) := ⟨4, by omega⟩
  let y : Fin (n + 6) := ⟨n + 5, by omega⟩
  let L := {w : Fin (n + 6) | x < w ∧ w < y}
  let C := L ∩ V(U.G)
  have hbarN : N.Ω.bar = univ := (congrArg CyclicPerm.bar htr.2.2.2.1).trans (boundaryFan_bar n)
  have hVN : V(N.G) = univ := Subset.antisymm (subset_univ _) (hbarN ▸ N.bar_subset)
  have hbarU : U.Ω.bar = V(U.G) := by rw [← htr.2.2.2.2.2.1, hVN, inter_univ]
  have hinner : N.Ω₀.bar = V(U.G) := (congrArg CyclicPerm.bar htr.2.2.2.2.1).trans hbarU
  have hr := htr.2.2.2.2.2.2
  have left {w : Fin (n + 6)} (hw : w ∈ L) : (boundaryFan n).G.Adj x w :=
    (boundaryFanAdj x w).mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hw.1, hw.2⟩))))
  have right {w : Fin (n + 6)} (hw : w ∈ L) : (boundaryFan n).G.Adj w y :=
    (boundaryFanAdj w y).mpr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hw.1, hw.2, rfl⟩))))
  have hmissOrdered {u v : Fin (n + 6)} (hu : u ∈ L \ C) (hv : v ∈ L \ C) (huv : u < v) : False := by
    let T : Society (Fin (n + 6)) (Sym2 (Fin (n + 6))) :=
      ⟨N.G, N.Ω, N.finite_V, N.finite_E, N.bar_subset⟩
    have cw : N.Ω.IsClockwiseSeq [x, u, v, y] :=
      htr.2.2.2.1.symm ▸ boundaryFan_quad hu.1.1 huv hv.1.2
    have hxu : N.G.Adj x v := (adj_in_truncation_or_neighborhood htr (left hv.1)).resolve_left
      (fun h => hv.2 ⟨hv.1, h.right_mem⟩)
    have huy : N.G.Adj u y := (adj_in_truncation_or_neighborhood htr (right hu.1)).resolve_left
      (fun h => hu.2 ⟨hu.1, h.left_mem⟩)
    obtain ⟨P, Q, hpq, _, _⟩ := exists_cross_of_adj (S := T) cw hxu huy
    exact not_omegaPathsCross_of_isRural hr hpq
  have hmiss : (L \ C).Subsingleton := by
    intro u hu v hv
    rcases lt_trichotomy u v with h | h | h
    · exact (hmissOrdered hu hv h).elim
    · exact h
    · exact (hmissOrdered hv hu h).elim
  have hL : L.ncard = n := by
    let f (i : Fin n) : Fin (n + 6) := ⟨5 + i.val, by omega⟩
    have hfinj : Function.Injective f := by
      intro i j he
      have h := congrArg Fin.val he
      apply Fin.ext
      change 5 + i.val = 5 + j.val at h
      omega
    have he : range f = L := by
      ext w
      constructor
      · rintro ⟨i, rfl⟩
        have hi := i.isLt
        change 4 < 5 + i.val ∧ 5 + i.val < n + 5
        omega
      · intro hw
        change 4 < w.val ∧ w.val < n + 5 at hw
        refine ⟨⟨w.val - 5, by omega⟩, Fin.ext ?_⟩
        change 5 + (w.val - 5) = w.val
        omega
    rw [← he, ncard_range_of_injective hfinj, Nat.card_fin]
  have hC : n - 1 ≤ C.ncard := by
    have hs := ncard_le_ncard_sdiff_add_ncard L C
    have hle : (L \ C).ncard ≤ 1 := ncard_le_one_iff_subsingleton.mpr hmiss
    rw [hL] at hs
    omega
  let K := (Set.toFinite C).toFinset
  have hK : n - 1 ≤ K.card := by
    rw [← ncard_coe_finset, show (K : Set (Fin (n + 6))) = C from Finite.coe_toFinset _]
    exact hC
  let g := K.orderEmbOfCardLe hK
  have hg (i : Fin (n - 1)) : g i ∈ C :=
    (Finite.mem_toFinset (Set.toFinite C)).mp (K.orderEmbOfCardLe_mem hK i)
  let lo : Fin (n - 1) := ⟨0, by omega⟩
  let hi : Fin (n - 1) := ⟨n - 2, by omega⟩
  let mid (i : Fin (n - 3)) : Fin (n - 1) := ⟨i.val + 1, by omega⟩
  let f := g ∘ mid
  have hit (i : Fin (n - 3)) :
      f i ∈ U.Ω.bar ∧ 2 ≤ {w | U.G.Adj (f i) w}.ncard := by
    have hlow : g lo < f i := g.strictMono (by change 0 < i.val + 1; omega)
    have hhigh : f i < g hi := g.strictMono (by change i.val + 1 < n - 2; omega)
    have hlower : g lo ∈ N.Ω₀.bar := hinner.symm ▸ (hg lo).2
    have hupper : g hi ∈ N.Ω₀.bar := hinner.symm ▸ (hg hi).2
    have hfw : f i ∈ C := hg (mid i)
    have hcw : N.Ω.IsClockwiseSeq [x, g lo, f i, g hi] :=
      htr.2.2.2.1.symm ▸ boundaryFan_quad (hg lo).1.1 hlow hhigh
    have hcw' : N.Ω.IsClockwiseSeq ([g lo, f i, g hi] ++ [y]) :=
      htr.2.2.2.1.symm ▸ boundaryFan_quad hlow hhigh (hg hi).1.2
    have hleft := (adj_in_truncation_or_neighborhood htr (left hfw.1)).resolve_right
      (not_adj_across_inner_contacts hr hlower hupper (Or.inl hcw))
    have hright := (adj_in_truncation_or_neighborhood htr (right hfw.1)).resolve_right
      (not_adj_across_inner_contacts hr hupper hlower
        (Or.inl (show N.Ω.IsClockwiseSeq ([g lo] ++ [f i, g hi, y]) from hcw').append_comm))
    refine ⟨hbarU.symm ▸ hfw.2, ?_⟩
    have hxy : x ≠ y := by intro h; have he := congrArg Fin.val h; change 4 = n + 5 at he; omega
    have hpair : ({x, y} : Set (Fin (n + 6))).ncard = 2 := ncard_pair hxy
    rw [← hpair]
    exact ncard_le_ncard (fun _ h => h.elim (fun he => he.symm ▸ hleft.symm) (fun he => he.symm ▸ hright))
  have hfinj : Function.Injective f := by
    intro i j he
    have hh := congrArg Fin.val (g.injective he)
    apply Fin.ext
    change i.val + 1 = j.val + 1 at hh
    omega
  have hin : range f ⊆
      {v ∈ U.Ω.bar | 2 ≤ {w | U.G.Adj v w}.ncard} := range_subset_iff.mpr hit
  have hcard := ncard_le_ncard hin
  rwa [ncard_range_of_injective hfinj, Nat.card_fin] at hcard

private theorem boundaryFan_depth (n : ℕ) : (boundaryFan n).HasLinearDecompositionOfDepthLE 4 := by
  classical
  let S := boundaryFan n
  let D (i : Fin (n + 6)) := {w : Fin (n + 6) | w = i ∨ w.val = 4 ∨ w.val = n + 5 ∨
    (w.val = 0 ∧ i.val ≤ 2) ∨ (w.val = 1 ∧ 1 ≤ i.val ∧ i.val ≤ 3)}
  let A (i : Fin (n + 6)) := S.G.induce (D i)
  have hA (i : Fin (n + 6)) : A i ≤ S.G := induce_le (subset_univ _)
  have hmem (i : Fin (n + 6)) : i ∈ V(A i) := Or.inl rfl
  have hunique {i : Fin (n + 6)} {u v : Fin (n + 6)} (h : ForwardFanEdge u v)
      (hu : u ∈ D i) (hv : v ∈ D i) :
      i = v ∧ v.val ≠ n + 5 ∨ i = u ∧ v.val = n + 5 := by
    have uval := u.isLt
    have vval := v.isLt
    have ival := i.isLt
    change _ at hu
    simp only [D, mem_ofPred_eq, ← Fin.val_inj] at hu hv ⊢
    unfold ForwardFanEdge at h
    omega
  have hbag {u v : Fin (n + 6)} (h : ForwardFanEdge u v) :
      ∃ i, u ∈ V(A i) ∧ v ∈ V(A i) := by
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, h⟩ | ⟨hu, h, hv⟩
    · exact ⟨v, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, by omega⟩))), hmem v⟩
    · exact ⟨v, Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, by omega, by omega⟩))), hmem v⟩
    · exact ⟨v, Or.inr (Or.inl hu), hmem v⟩
    · exact ⟨u, hmem u, Or.inr (Or.inr (Or.inl hv))⟩
  have bagInj {e : Sym2 (Fin (n + 6))} {i j : Fin (n + 6)} (hi : e ∈ E(A i))
      (hj : e ∈ E(A j)) : i = j := by
    obtain ⟨u, v, hlink⟩ := S.G.exists_isLink_of_mem_edgeSet ((hA i).edgeSet_mono hi)
    have hili := ((hA i).isLink_iff hi).mpr hlink
    have hilj := ((hA j).isLink_iff hj).mpr hlink
    have uniq {u v : Fin (n + 6)} (h : ForwardFanEdge u v) (hiu : u ∈ D i) (hiv : v ∈ D i)
        (hju : u ∈ D j) (hjv : v ∈ D j) : i = j := by
      rcases hunique h hiu hiv with ⟨rfl, hne⟩ | ⟨rfl, hEq⟩ <;>
        rcases hunique h hju hjv with ⟨rfl, hne'⟩ | ⟨rfl, hEq'⟩
      · rfl
      · exact (hne hEq').elim
      · exact (hne' hEq).elim
      · rfl
    rcases (boundaryFanAdj u v).mp ⟨e, hlink⟩ with h | h
    · exact uniq h hili.left_mem hili.right_mem hilj.left_mem hilj.right_mem
    · exact uniq h hili.right_mem hili.left_mem hilj.right_mem hilj.left_mem
  have hcover : subgraphSUnion S.G (range A) = S.G := by
    have hleA : ∀ B ∈ range A, B ≤ S.G := by
      rintro _ ⟨i, rfl⟩
      exact hA i
    have hle := subgraphSUnion_le hleA
    apply (Compatible.of_le_le hle le_rfl).ext
    · rw [vertexSet_subgraphSUnion]
      exact (iUnion₂_subset fun _ h => by obtain ⟨i, rfl⟩ := h; exact (hA i).vertexSet_mono).antisymm
        (fun w _ => mem_iUnion₂.mpr ⟨A w, mem_range_self _, hmem w⟩)
    · apply hle.edgeSet_mono.antisymm
      intro e he
      obtain ⟨u, v, hlink⟩ := S.G.exists_isLink_of_mem_edgeSet he
      have h : ForwardFanEdge u v ∨ ForwardFanEdge v u := (boundaryFanAdj u v).mp ⟨e, hlink⟩
      obtain ⟨i, hui, hvi⟩ : ∃ i, u ∈ V(A i) ∧ v ∈ V(A i) :=
        h.elim hbag (fun h => let ⟨i, hv, hu⟩ := hbag h; ⟨i, hu, hv⟩)
      rw [edgeSet_subgraphSUnion hleA]
      exact mem_iUnion₂.mpr ⟨A i, mem_range_self _, ⟨u, v, hlink, hui, hvi⟩⟩
  have interval (i j k : Fin (n + 6)) (hij : i ≤ j) (hjk : j ≤ k) :
      V(A i) ∩ V(A k) ⊆ V(A j) := by
    rintro w ⟨hwi, hwk⟩
    change w ∈ D i at hwi
    change w ∈ D k at hwk
    change w ∈ D j
    simp only [D, mem_ofPred_eq, ← Fin.val_inj] at hwi hwk ⊢
    omega
  refine ⟨n + 6, id, A, ⟨fun _ _ h => h, (range_id).trans (boundaryFan_bar n).symm,
    boundaryFan_clockwise n, hA, hcover, fun _ _ h => Set.disjoint_left.mpr
      (fun _ hi hj => h.ne (bagInj hi hj)), hmem, ?_⟩, ?_⟩
  · intro i j k hij hjk
    have hs := interval i j k hij hjk
    rcases eq_or_lt_of_le (hij.trans hjk) with rfl | hik
    · have he := le_antisymm hjk hij
      subst j
      exact subgraphInter_le_left (hA i) (hA i)
    · have hN : E(subgraphInter S.G (A i) (A k)) = ∅ := by
        rw [edgeSet_subgraphInter (hA i) (hA k)]
        exact (Set.disjoint_left.mpr (fun _ hi hk => hik.ne (bagInj hi hk))).inter_eq
      rw [(Compatible.of_le_le ((subgraphInter_le_left (hA i) (hA k)).trans (hA i)) (hA j)).le_iff]
      exact ⟨hs, hN.symm ▸ empty_subset _⟩
  · intro i j hij
    let F : Set (Fin (n + 6)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨n + 5, by omega⟩}
    have hF : F.ncard ≤ 4 := by
      let a : Fin (n + 6) := ⟨0, by omega⟩
      let b : Fin (n + 6) := ⟨1, by omega⟩
      let c : Fin (n + 6) := ⟨4, by omega⟩
      let d : Fin (n + 6) := ⟨n + 5, by omega⟩
      have ha := ncard_insert_le a ({b, c, d} : Set _)
      have hb := ncard_insert_le b ({c, d} : Set _)
      have hc := ncard_insert_le c ({d} : Set _)
      rw [ncard_singleton] at hc
      change ({a, b, c, d} : Set _).ncard ≤ 4
      omega
    have hin : V(A i) ∩ V(A j) ⊆ F := by
      rintro w ⟨hwi, hwj⟩
      change w ∈ D i at hwi
      change w ∈ D j at hwj
      simp only [D, F, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ← Fin.val_inj] at *
      omega
    exact (ncard_le_ncard hin).trans hF

private theorem boundaryFan_not_nearlyRural {n : ℕ} (hn : 2 ≤ n) : ¬ IsNearlyRural (boundaryFan n) := by
  let S := boundaryFan n
  let a : Fin (n + 6) := ⟨0, by omega⟩
  let b : Fin (n + 6) := ⟨1, by omega⟩
  let c : Fin (n + 6) := ⟨2, by omega⟩
  let d : Fin (n + 6) := ⟨3, by omega⟩
  let x : Fin (n + 6) := ⟨4, by omega⟩
  let u : Fin (n + 6) := ⟨5, by omega⟩
  let v : Fin (n + 6) := ⟨6, by omega⟩
  let y : Fin (n + 6) := ⟨n + 5, by omega⟩
  intro hr
  obtain ⟨w, _, h⟩ := (nearlyRural_iff_has_cross_transversal (boundaryFan_connected n 5)).mp hr
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := exists_cross_of_adj
    (boundaryFan_quad (n := n) (a := a) (b := b) (c := c) (d := d) (show (0 : ℕ) < 1 by decide) (show (1 : ℕ) < 2 by decide) (show (2 : ℕ) < 3 by decide))
    ((boundaryFanAdj a c).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    ((boundaryFanAdj b d).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  obtain ⟨R, T, hRT, hR, hT⟩ := exists_cross_of_adj
    (boundaryFan_quad (n := n) (a := x) (b := u) (c := v) (d := y) (show (4 : ℕ) < 5 by decide)
      (show (5 : ℕ) < 6 by decide) (show 6 < n + 5 by omega))
    ((boundaryFanAdj x v).mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, show (4 : ℕ) < 6 by decide, show 6 < n + 5 by omega⟩)))))
    ((boundaryFanAdj u y).mpr (Or.inl (Or.inr (Or.inr (Or.inr ⟨show (4 : ℕ) < 5 by decide, show 5 < n + 5 by omega, rfl⟩)))))
  have hs : w ∈ ({a, c} ∪ {b, d} : Set (Fin (n + 6))) := hQ ▸ hP ▸ h P Q hPQ
  have hs' : w ∈ ({x, v} ∪ {u, y} : Set (Fin (n + 6))) := hT ▸ hR ▸ h R T hRT
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, ← Fin.val_inj, a, b, c, d, x, u, v, y] at hs hs'
  omega

private theorem boundaryFan_interval {n : ℕ} {a b c : Fin (n + 6)} :
    b ∈ (boundaryFan n).Ω.interval a c ↔
      a < b ∧ b < c ∨ c < a ∧ (b < c ∨ a < b) := by
  rcases lt_trichotomy a c with h | rfl | h
  · have hmem := mem_interval_iff_indices (j := b) (boundaryFan_clockwise n) h
    change b ∈ (boundaryFan n).Ω.interval a c ↔ a < b ∧ b < c at hmem
    rw [hmem]
    omega
  · have hn : b ∉ (boundaryFan n).Ω.interval a a := fun h =>
      ((boundaryFan n).Ω.isClockwise3_iff.mp h.2).2.1 rfl
    refine ⟨fun he => (hn he).elim, fun hbad => ?_⟩
    omega
  · have hc : a.val < (List.finRange (n + 6)).length := by simp
    have hb : b.val < (List.finRange (n + 6)).length := by simp
    have hn : List.finRange (n + 6) ≠ [] := by simp
    have hs := CyclicPerm.ofNodupList_mem_interval_swap_iff (List.finRange (n + 6))
      (List.nodup_finRange _) hn h hc hb
    have hs' : b ∈ (boundaryFan n).Ω.interval a c ↔ b < c ∨ a < b := by
      simpa [boundaryFan] using hs
    rw [hs']
    omega

private theorem boundaryFan_clockwise3 {n : ℕ} {a b c : Fin (n + 6)}
    (h : (boundaryFan n).Ω.IsClockwise3 a b c) :
    a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b := by
  obtain ⟨hab, _, hbc, _, hb, _, _⟩ := (boundaryFan n).Ω.isClockwise3_iff.mp h
  have hm := boundaryFan_interval.mp (show b ∈ (boundaryFan n).Ω.interval a c from
    ⟨⟨hb, fun he => he.elim hab.symm hbc⟩, h⟩)
  omega

private theorem adjacent_of_short_path {G P : Graph V E} {a b : V}
    (h : IsGraphPathWithEnds G P a b) (hne : a ≠ b) (hv : V(P) ⊆ {a, b}) : G.Adj a b := by
  obtain ⟨hPG, W, hs, _, _⟩ := h
  cases W with
  | nil => exact (hne rfl).elim
  | @cons _ c _ e hlink W =>
    have hc : c ∈ V(P) := hlink.right_mem
    rcases hv hc with hc | hc
    · subst c
      exact ((List.nodup_cons.mp hs).1 W.start_mem_support).elim
    · exact ⟨e, hc ▸ hlink.mono hPG⟩

private theorem edge_of_boundaryFan_bump {n : ℕ} {P : Graph (Fin (n + 6)) (Sym2 (Fin (n + 6)))}
    {a b : Fin (n + 6)} (h : IsBump (boundaryFan n) P a b) :
    V(P) = {a, b} ∧ (ForwardFanEdge a b ∨ ForwardFanEdge b a) := by
  have hV : V(P) ⊆ ({a, b} : Set (Fin (n + 6))) := by
    simpa only [boundaryFan_bar, inter_univ] using h.2
  refine ⟨hV.antisymm (pair_subset h.1.1.left_mem h.1.1.right_mem), ?_⟩
  exact (boundaryFanAdj a b).mp (adjacent_of_short_path h.1.1 h.1.2.1 hV)

private theorem boundaryFan_edge_group {n : ℕ} {a b : Fin (n + 6)}
    (h : ForwardFanEdge a b ∨ ForwardFanEdge b a) : (a.val < 4 ↔ b.val < 4) := by
  unfold ForwardFanEdge at h
  omega

private theorem boundaryFan_cross_group {n : ℕ} {a b c d : Fin (n + 6)}
    (ha : a.val < 4 ↔ c.val < 4) (hb : b.val < 4 ↔ d.val < 4)
    (hc : (boundaryFan n).Ω.Crosses a c b d) : a.val < 4 ↔ b.val < 4 := by
  have hm := (boundaryFan n).Ω.crosses_iff_interval.mp hc
  simp only [boundaryFan_interval] at hm
  omega

private theorem boundaryFan_three_disjoint_edges {n : ℕ} {u v : Fin 3 → Fin (n + 6)}
    (hA : ∀ i, ForwardFanEdge (u i) (v i) ∨ ForwardFanEdge (v i) (u i))
    (hD : Pairwise (fun i j => Disjoint ({u i, v i} : Set _) {u j, v j}))
    (hG : ∀ i, (u 0).val < 4 ↔ (u i).val < 4) : False := by
  classical
  let key (i : Fin 3) : Fin 2 := if (u i).val = 0 ∨ (v i).val = 0 ∨
    (u i).val = 4 ∨ (v i).val = 4 then 0 else 1
  let vertex (j : Fin 2) : Fin (n + 6) :=
    if (u 0).val < 4 then if j = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    else if j = 0 then ⟨4, by omega⟩ else ⟨n + 5, by omega⟩
  have hmem (i : Fin 3) : vertex (key i) ∈ ({u i, v i} : Set _) := by
    have he := hA i
    have hg := hG i
    unfold ForwardFanEdge at he
    simp only [vertex, key, mem_insert_iff, mem_singleton_iff, ← Fin.val_inj]
    split_ifs <;> norm_num <;> omega
  have hinj : Function.Injective key := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hD hn) (hmem i) (he.symm ▸ hmem j)
  have hh := Fintype.card_le_of_injective key hinj
  simp at hh

local macro "fan_sublist" : tactic => `(tactic|
  repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)

private theorem boundaryFan_no_three_crossed {n : ℕ} : ¬ HasThreeCrossedPaths (boundaryFan n) := by
  rintro ⟨u, v, P, hc, hP, hd⟩
  have e (i : Fin 3) := edge_of_boundaryFan_bump (hP i)
  apply boundaryFan_three_disjoint_edges (fun i => (e i).2)
    (fun i j hne => by
      rw [← (e i).1, ← (e j).1]
      exact hd hne)
  intro i
  fin_cases i
  · rfl
  · exact boundaryFan_cross_group (boundaryFan_edge_group (e 0).2) (boundaryFan_edge_group (e 1).2)
      (Or.inl (hc.sublist (by fan_sublist)))
  · exact boundaryFan_cross_group (boundaryFan_edge_group (e 0).2) (boundaryFan_edge_group (e 2).2)
      (Or.inl (hc.sublist (by fan_sublist)))

private theorem boundaryFan_no_gridlet {n : ℕ} : ¬ HasGridlet (boundaryFan n) := by
  rintro ⟨u, v, P, hc, hP, hd⟩
  let e (i : Fin 4) := edge_of_boundaryFan_bump (hP i)
  let ix : Fin 3 → Fin 4 := Fin.castLE (by decide)
  have hpairs : Pairwise (fun i j : Fin 3 => Disjoint V(P (ix i)) V(P (ix j))) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro w hi hj
    have hne' : ix i ≠ ix j := fun h => hne (Fin.castLE_injective _ h)
    obtain ⟨_, _, h⟩ := hd _ _ hne' w ⟨hi, hj⟩
    rcases h with h | h
    · have hj' := congrArg Fin.val h.2
      change j.val = 3 at hj'
      omega
    · have hi' := congrArg Fin.val h.1
      change i.val = 3 at hi'
      omega
  have hc₀ : (boundaryFan n).Ω.Crosses (u 0) (v 0) (u 2) (v 2) := by
    rcases hc with hc | hc | ⟨_, hc⟩ <;> exact Or.inl (hc.sublist (by fan_sublist))
  have hc₁ : (boundaryFan n).Ω.Crosses (u 1) (v 1) (u 2) (v 2) := by
    rcases hc with hc | hc | ⟨_, hc⟩ <;> exact Or.inl (hc.sublist (by fan_sublist))
  apply boundaryFan_three_disjoint_edges (u := u ∘ ix) (v := v ∘ ix) (fun i => (e (ix i)).2)
    (fun i j hne => by
      change Disjoint ({u (ix i), v (ix i)} : Set _) {u (ix j), v (ix j)}
      rw [← (e (ix i)).1, ← (e (ix j)).1]
      exact hpairs hne)
  have h₀ := boundaryFan_cross_group (boundaryFan_edge_group (e 0).2)
    (boundaryFan_edge_group (e 2).2) hc₀
  have h₁ := boundaryFan_cross_group (boundaryFan_edge_group (e 1).2)
    (boundaryFan_edge_group (e 2).2) hc₁
  intro i
  fin_cases i
  · rfl
  · exact h₀.trans h₁.symm
  · exact h₀

private theorem boundaryFan_closed_interval {n : ℕ} {a b c : Fin (n + 6)} (h : a ≤ c) :
    b ∈ closedSocietyInterval (boundaryFan n).Ω a c ↔ a ≤ b ∧ b ≤ c := by
  simp only [closedSocietyInterval, mem_union, mem_insert_iff, mem_singleton_iff, boundaryFan_interval]
  omega

private theorem boundaryFan_no_turtle {n : ℕ} : ¬ HasTurtle (boundaryFan n) := by
  rintro ⟨u, v, P, L, Z, a, b, Q, hc, hP, hR, hneck, hDis, hPL, hRL, hbd, hb, _, _, hbody⟩
  have eP := edge_of_boundaryFan_bump hP
  have eR := edge_of_boundaryFan_bump hR
  have gP := boundaryFan_edge_group eP.2
  have gR := boundaryFan_edge_group eR.2
  have gPR : (u 0).val < 4 ↔ (u 1).val < 4 :=
    boundaryFan_cross_group gP gR (Or.inl (hc.sublist (by fan_sublist)))
  have opp {B : Graph (Fin (n + 6)) (Sym2 (Fin (n + 6)))} {p q : Fin (n + 6)}
      (hB : IsBump (boundaryFan n) B p q) (hdP : Disjoint V(P 0) V(B)) (hdR : Disjoint V(P 1) V(B)) :
      ¬ ((u 0).val < 4 ↔ p.val < 4) := by
    intro he
    have eB := edge_of_boundaryFan_bump hB
    let starts : Fin 3 → Fin (n + 6) := ![u 0, u 1, p]
    let ends : Fin 3 → Fin (n + 6) := ![v 0, v 1, q]
    apply boundaryFan_three_disjoint_edges (u := starts) (v := ends)
    · intro i
      fin_cases i
      exacts [eP.2, eR.2, eB.2]
    · have h01 : Disjoint ({u 0, v 0} : Set _) {u 1, v 1} := by
        rw [← eP.1, ← eR.1]
        exact hDis
      have h02 : Disjoint ({u 0, v 0} : Set _) {p, q} := by
        rw [← eP.1, ← eB.1]
        exact hdP
      have h12 : Disjoint ({u 1, v 1} : Set _) {p, q} := by
        rw [← eR.1, ← eB.1]
        exact hdR
      intro i j hne
      fin_cases i <;> fin_cases j <;>
        first | exact (hne rfl).elim | exact h01 | exact h02 | exact h12 |
          exact h01.symm | exact h02.symm | exact h12.symm
    · intro i
      fin_cases i
      exacts [Iff.rfl, gPR, he]
  have hOpp : ¬ ((u 0).val < 4 ↔ (u 2).val < 4) ∧ ¬ ((u 0).val < 4 ↔ (v 2).val < 4) := by
    rcases hneck with ⟨hL, _⟩ | ⟨p, q, A, B, _, _, hA, hB, _, hL, _⟩
    · have hn1 := opp hL hPL hRL
      exact ⟨hn1, fun h => hn1 (h.trans (boundaryFan_edge_group (edge_of_boundaryFan_bump hL).2).symm)⟩
    · rw [hL] at hPL hRL
      have hVA : V(A) ⊆ V(subgraphUnion (boundaryFan n).G A B) := subset_union_left
      have hVB : V(B) ⊆ V(subgraphUnion (boundaryFan n).G A B) := subset_union_right
      exact ⟨opp hA (hPL.mono_right hVA) (hRL.mono_right hVA),
        opp hB (hPL.mono_right hVB) (hRL.mono_right hVB)⟩
  have huv : u 2 < v 2 := by
    have hh := boundaryFan_clockwise3 (show (boundaryFan n).Ω.IsClockwise3 (u 0) (u 2) (v 2) from
      hc.sublist (by fan_sublist))
    omega
  have body_pos (i : Fin 2) : u 2 < a i ∧ a i < v 2 := by
    have hh := boundaryFan_interval.mp (hbody i).1.1
    omega
  have body_neck (i : Fin 2) : b i ≠ u 2 ∧ b i ≠ v 2 :=
    ⟨fun h => (hb i).2 (Or.inl h), fun h => (hb i).2 (Or.inr h)⟩
  have body_neq (i : Fin 2) : a i ≠ b i := by
    intro he
    have hpos := body_pos i
    have hB := (hb i).1
    rw [eP.1, eR.1, ← he] at hB
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, closedSocietyInterval, boundaryFan_interval] at hB
    rcases hB with (h | h) | h <;> first | omega
  have body_edge (i : Fin 2) :
      ForwardFanEdge (a i) (b i) ∨ ForwardFanEdge (b i) (a i) := by
    have hQV : V(Q i) ⊆ ({a i, b i} : Set _) := by
      intro w hw
      by_contra h
      exact Set.disjoint_left.mp (hbody i).2.2 ⟨hw, h⟩
        (Or.inr (by rw [boundaryFan_bar]; trivial))
    exact (boundaryFanAdj _ _).mp (adjacent_of_short_path (hbody i).2.1 (body_neq i) hQV)
  have pos₀ := body_pos 0
  have pos₁ := body_pos 1
  have hbn₀ := body_neck 0
  have hbn₁ := body_neck 1
  have hbne := fun he : (b 0).val = (b 1).val => hbd (Fin.ext he)
  have e₀ := body_edge 0
  have e₁ := body_edge 1
  unfold ForwardFanEdge at e₀ e₁
  rcases hneck with ⟨hL, _⟩ | ⟨p, q, A, B, hp, hq, hA, hB, _, _, hZ⟩
  · have el := (edge_of_boundaryFan_bump hL).2
    unfold ForwardFanEdge at el
    omega
  · have hp' := (boundaryFan_closed_interval huv.le).mp hp
    have hq' := (boundaryFan_closed_interval huv.le).mp hq
    have ea := (edge_of_boundaryFan_bump hA).2
    have eb := (edge_of_boundaryFan_bump hB).2
    unfold ForwardFanEdge at ea eb
    by_cases hl : (u 2).val < 4
    · have hvlow : (v 2).val < 4 := by omega
      have hnot := (hbody 0).1.2
      apply hnot
      by_cases he : p = q
      · rw [hZ, ite_eq_left he]
        apply mem_singleton_iff.mpr
        apply Fin.ext
        have hev := congrArg Fin.val he
        omega
      rw [hZ, ite_eq_right he]
      by_cases hpq : p < q
      · have hf : (boundaryFan n).Ω.IsClockwise3 (u 2) p q ∨ p = u 2 ∨ q = v 2 := by
          by_cases hpu : p = u 2
          · exact Or.inr (Or.inl hpu)
          have hpu' : u 2 < p := lt_of_le_of_ne hp'.1 (Ne.symm hpu)
          have hm := boundaryFan_interval.mpr (Or.inl ⟨hpu', hpq⟩)
          exact Or.inl hm.2
        rw [ite_eq_left hf, boundaryFan_closed_interval hpq.le]
        omega
      · have hqp : q < p := lt_of_le_of_ne (le_of_not_gt hpq) (Ne.symm he)
        have hf : ¬ ((boundaryFan n).Ω.IsClockwise3 (u 2) p q ∨ p = u 2 ∨ q = v 2) := by
          rintro (hc | hp | hq)
          · have hN := boundaryFan_clockwise3 hc
            omega
          · have hP := congrArg Fin.val hp
            omega
          · have hQ := congrArg Fin.val hq
            omega
        rw [ite_eq_right hf, boundaryFan_closed_interval hqp.le]
        omega
    · have hstar : (u 2).val = 4 ∨ (v 2).val = n + 5 := by omega
      omega

private theorem boundaryFan_same_group_of_path {n : ℕ}
    {P : Graph (Fin (n + 6)) (Sym2 (Fin (n + 6)))} {a b : Fin (n + 6)}
    (h : IsGraphPathWithEnds (boundaryFan n).G P a b) : a.val < 4 ↔ b.val < 4 := by
  obtain ⟨hle, W, hs, hV, hE⟩ := h
  clear hs hV hE
  induction W with
  | nil => rfl
  | @cons a c b e he W ih =>
    exact (boundaryFan_edge_group ((boundaryFanAdj a c).mp ⟨e, he.mono hle⟩)).trans ih

private theorem boundaryFan_ordered_cross_extrema {n : ℕ} {a b c d : Fin (n + 6)}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₁ : ForwardFanEdge a c ∨ ForwardFanEdge c a)
    (h₂ : ForwardFanEdge b d ∨ ForwardFanEdge d b) :
    (a.val = 0 ∧ d.val = 3) ∨ (a.val = 4 ∧ d.val = n + 5) := by
  unfold ForwardFanEdge at h₁ h₂
  omega

private theorem boundaryFan_no_separated_doublecross {n : ℕ} :
    ¬ HasSeparatedDoublecross (boundaryFan n) := by
  rintro ⟨Ω, u, v, P, Q, a, b, hΩ, hc, hP, hd, hQ, ha, hb, _⟩
  let e (i : Fin 4) := edge_of_boundaryFan_bump (hP i)
  have g (i : Fin 4) := boundaryFan_edge_group (e i).2
  have cross {p q r s : Fin (n + 6)} (h : Ω.IsClockwiseSeq [p, r, q, s]) :
      (boundaryFan n).Ω.Crosses p q r s := by
    have hh : Ω.Crosses p q r s := Or.inl h
    rcases hΩ with hΩ | hΩ
    · rwa [hΩ] at hh
    · rw [hΩ] at hh
      exact (GraphMinor.GM14.crosses_reverse_iff _).mp hh
  have gc : (u 0).val < 4 ↔ (u 1).val < 4 :=
    boundaryFan_cross_group (g 0) (g 1) (cross (hc.sublist (by fan_sublist)))
  have gd : (u 2).val < 4 ↔ (u 3).val < 4 :=
    boundaryFan_cross_group (g 2) (g 3) (cross (hc.sublist (by fan_sublist)))
  have opp : ¬ ((u 0).val < 4 ↔ (u 2).val < 4) := by
    intro h
    let i : Fin 3 → Fin 4 := Fin.castLE (by decide)
    apply boundaryFan_three_disjoint_edges (u := u ∘ i) (v := v ∘ i) (fun j => (e (i j)).2)
    · intro j k hne
      change Disjoint ({u (i j), v (i j)} : Set _) {u (i k), v (i k)}
      rw [← (e (i j)).1, ← (e (i k)).1]
      exact hd (Fin.castLE_injective _ |>.ne hne)
    · intro j
      fin_cases j
      exacts [Iff.rfl, gc, h]
  have direction :
      (Ω = (boundaryFan n).Ω ∧
        u 0 < u 1 ∧ u 1 < v 0 ∧ v 0 < v 1 ∧ u 2 < u 3 ∧ u 3 < v 2 ∧ v 2 < v 3) ∨
      (Ω = (boundaryFan n).Ω.reverse ∧
        u 1 < u 0 ∧ v 0 < u 1 ∧ v 1 < v 0 ∧ u 3 < u 2 ∧ v 2 < u 3 ∧ v 3 < v 2) := by
    have head {p q : Fin (n + 6)} (hp : p.val < 4 ↔ (u 0).val < 4)
        (hq : q.val < 4 ↔ (u 0).val < 4)
        (h : Ω.IsClockwise3 p q (u 2)) :
        (Ω = (boundaryFan n).Ω → p < q) ∧ (Ω = (boundaryFan n).Ω.reverse → q < p) := by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · rw [he] at h
        have hr := boundaryFan_clockwise3 h
        omega
      · rw [he] at h
        have hr := boundaryFan_clockwise3 (GraphMinor.GM14.isClockwise3_reverse_iff.mp h)
        omega
    have tail {p q : Fin (n + 6)} (hp : p.val < 4 ↔ (u 2).val < 4)
        (hq : q.val < 4 ↔ (u 2).val < 4)
        (h : Ω.IsClockwise3 (u 0) p q) :
        (Ω = (boundaryFan n).Ω → p < q) ∧ (Ω = (boundaryFan n).Ω.reverse → q < p) := by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · rw [he] at h
        have hr := boundaryFan_clockwise3 h
        omega
      · rw [he] at h
        have hr := boundaryFan_clockwise3 (GraphMinor.GM14.isClockwise3_reverse_iff.mp h)
        omega
    have h₀ := head Iff.rfl gc.symm (hc.sublist (by fan_sublist))
    have h₁ := head gc.symm (g 0).symm (hc.sublist (by fan_sublist))
    have h₂ := head (g 0).symm ((g 1).symm.trans gc.symm) (hc.sublist (by fan_sublist))
    have h₃ := tail Iff.rfl gd.symm (hc.sublist (by fan_sublist))
    have h₄ := tail gd.symm (g 2).symm (hc.sublist (by fan_sublist))
    have h₅ := tail (g 2).symm ((g 3).symm.trans gd.symm) (hc.sublist (by fan_sublist))
    exact hΩ.elim (fun h => Or.inl ⟨h, h₀.1 h, h₁.1 h, h₂.1 h, h₃.1 h, h₄.1 h, h₅.1 h⟩)
      (fun h => Or.inr ⟨h, h₀.2 h, h₁.2 h, h₂.2 h, h₃.2 h, h₄.2 h, h₅.2 h⟩)
  have hConn := boundaryFan_same_group_of_path hQ
  rw [(e 0).1] at ha
  rw [(e 2).1] at hb
  have g₀ := g 0
  have g₂ := g 2
  have hAne : a ≠ v 3 := fun he => ha.2 (Or.inr (Or.inr he))
  have hBne : b ≠ v 1 := fun he => hb.2 (Or.inl he)
  have hA := ha.1
  have hB := hb.1
  obtain ⟨h, h₀, h₁, h₂, h₃, h₄, h₅⟩ | ⟨h, h₀, h₁, h₂, h₃, h₄, h₅⟩ := direction
  · have he₁ := boundaryFan_ordered_cross_extrema h₀ h₁ h₂ (e 0).2 (e 1).2
    have he₂ := boundaryFan_ordered_cross_extrema h₃ h₄ h₅ (e 2).2 (e 3).2
    rw [h] at hA hB
    simp only [closedSocietyInterval, mem_union, mem_insert_iff, mem_singleton_iff,
      boundaryFan_interval] at hA hB
    have hga : a.val < 4 ↔ (u 0).val < 4 := by omega
    have hgb : b.val < 4 ↔ (u 2).val < 4 := by omega
    exact opp (hga.symm.trans (hConn.trans hgb))
  · have he₁ := boundaryFan_ordered_cross_extrema h₂ h₁ h₀ (e 1).2.symm (e 0).2.symm
    have he₂ := boundaryFan_ordered_cross_extrema h₅ h₄ h₃ (e 3).2.symm (e 2).2.symm
    have hrev (p q : Fin (n + 6)) :
        (boundaryFan n).Ω.reverse.interval p q = (boundaryFan n).Ω.interval q p :=
      GraphMinor.GM14.interval_reverse (boundaryFan n).Ω p q
    rw [h] at hA hB
    simp only [closedSocietyInterval, mem_union, mem_insert_iff, mem_singleton_iff,
      hrev, boundaryFan_interval] at hA hB
    have hga : a.val < 4 ↔ (u 0).val < 4 := by omega
    have hgb : b.val < 4 ↔ (u 2).val < 4 := by omega
    exact opp (hga.symm.trans (hConn.trans hgb))

private theorem boundaryFan_no_triangle {n : ℕ}
    {P : Graph (Fin (n + 6)) (Sym2 (Fin (n + 6)))} :
    ¬ IsTriangle (boundaryFan n).G P := by
  rintro ⟨⟨hP, u, W, hw, _, _, hE⟩, hcard⟩
  classical
  have he : {e | e ∈ W.edges} = (↑W.edges.toFinset : Set _) := by ext e; simp
  rw [hE, he, ncard_coe_finset, List.card_toFinset, List.dedup_eq_self.mpr hw.2] at hcard
  have hlen : W.length = 3 := hcard
  clear he hcard hw hE
  have noCycle {u v w : Fin (n + 6)} (huv : (boundaryFan n).G.Adj u v)
      (hvw : (boundaryFan n).G.Adj v w) (hwu : (boundaryFan n).G.Adj w u) : False := by
    have e₁ := (boundaryFanAdj u v).mp huv
    have e₂ := (boundaryFanAdj v w).mp hvw
    have e₃ := (boundaryFanAdj w u).mp hwu
    unfold ForwardFanEdge at e₁ e₂ e₃
    omega
  cases W with
  | nil => simp at hlen
  | cons h₁ W =>
    cases W with
    | nil => simp at hlen
    | cons h₂ W =>
      cases W with
      | nil => simp at hlen
      | cons h₃ W =>
        cases W with
        | nil => exact noCycle ⟨_, h₁.mono hP⟩ ⟨_, h₂.mono hP⟩ ⟨_, h₃.mono hP⟩
        | cons _ W =>
          simp only [GraphWalk.length_cons] at hlen
          omega

/-- A disjoint cross and a complete bipartite graph with two boundary
hubs give arbitrarily cosmopolitan counterexamples at depth four. -/
theorem exists_depth_four_cosmopolitan_counterexample (k : ℕ) :
    ∃ (V E : Type) (S : Society V E), S.IsKConnected 6 ∧ IsCosmopolitan S k ∧
      S.HasLinearDecompositionOfDepthLE 4 ∧ (∀ C, ¬ IsTriangle S.G C) ∧
      ¬ IsNearlyRural S ∧ ¬ HasSocietyObstruction S ∧ ¬ IsNestedSociety S 2 := by
  let n := k + 3
  have hcos : IsCosmopolitan (boundaryFan n) k := by
    have h' := boundaryFan_cosmopolitan (n := n) (by dsimp [n]; omega)
    simpa [n] using h'
  refine ⟨_, _, boundaryFan n, boundaryFan_connected n 6, hcos, boundaryFan_depth n,
    fun _ => boundaryFan_no_triangle, boundaryFan_not_nearlyRural (n := n) (by dsimp [n]; omega), ?_, ?_⟩
  · rintro (ht | h3 | hg | hd)
    · exact boundaryFan_no_turtle ht
    · exact boundaryFan_no_three_crossed h3
    · exact boundaryFan_no_gridlet hg
    · exact boundaryFan_no_separated_doublecross hd
  · intro hn
    obtain ⟨v, _, hv⟩ := hn.exists_vertex_off_boundary le_rfl
    exact hv (by rw [boundaryFan_bar]; trivial)

/-- The unrestricted bounded-depth classification is false
for the society and obstruction definitions used here. -/
theorem not_bounded_depth_classification : ¬ UnnestedBoundedDepthCosmopolitanClassification := by
  intro h
  obtain ⟨k, _, hk⟩ := h 4
  obtain ⟨_, _, S, hc, hcos, hd, _, hnr, hno, _⟩ := exists_depth_four_cosmopolitan_counterexample k
  exact (hk S hc hcos hd).elim hnr hno

end Paper2.ExtKNTW18
