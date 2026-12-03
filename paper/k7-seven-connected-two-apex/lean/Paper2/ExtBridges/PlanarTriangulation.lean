module

public import Paper2.Basic
import GraphMinor.Crossing.PlanarEuler
import GraphMinor.GM11.Section5
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM19.FragmentOuter
import GraphMinor.HP25.EdgeFaces
import GraphMinor.HP25.Rib
import GraphMinor.Surface.ChartCells
import Mathlib.Combinatorics.SimpleGraph.Acyclic

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.HP25 GraphMinor.Crossing GraphMinor.Surface
open Set SimpleGraph Topology

private theorem edgesOn_univ_eq {V : Type} (G : SimpleGraph V) :
    edgesOn G univ = G.edgeSet := by
  ext e
  simp [edgesOn]

private theorem isPreconnected_sdiff_finite_complex {A P : Set ℂ} (hA : IsOpen A)
    (hAc : IsPreconnected A) (hP : P.Finite) : IsPreconnected (A \ P) := by
  let f : ℂ → OnePoint EuclideanPlane := fun z => (complexPlane z : OnePoint EuclideanPlane)
  have hf : IsOpenEmbedding f :=
    OnePoint.isOpenEmbedding_coe.comp complexPlane.toHomeomorph.isOpenEmbedding
  have hS : IsClosedSurface (OnePoint EuclideanPlane) :=
    (GM11.IsSphere.isClosedSurface ⟨Homeomorph.refl _⟩).1
  have hp := GM11.isPreconnected_sdiff_finite hS (hf.isOpenMap _ hA)
    (hAc.image f hf.continuous.continuousOn) (hP.image f)
  rw [← image_sdiff hf.injective] at hp
  exact hf.isEmbedding.isPreconnected_image.mp hp

variable {V : Type} {G : SimpleGraph V}

private theorem frontier_subset_drawing (φ : PlaneEmbedding G univ) {f : Set ℂ}
    (hf : f ∈ φ.faces) : frontier f ⊆ φ.U := by
  intro z hz
  by_contra hnot
  obtain ⟨hg, hzg⟩ := φ.mem_faces_of_notMem hnot
  obtain ⟨w, hwg, hwf⟩ := mem_closure_iff.mp hz.1 _ (φ.isOpen_of_mem_faces hg).1 hzg
  have he := φ.eq_of_mem_faces hf hg hwf hwg
  rw [← he] at hzg
  exact hz.2 ((φ.isOpen_of_mem_faces hf).1.interior_eq.symm ▸ hzg)

private theorem frontier_subset_of_faceEdges (φ : PlaneEmbedding G univ) {f T : Set ℂ}
    (hf : f ∈ φ.faces)
    (hLines : ∀ u v, G.Adj u v → φ.line u v ⊆ frontier f → φ.line u v ⊆ T) :
    frontier f ⊆ T ∪ range φ.pt := by
  intro z hz
  by_cases hpt : z ∈ range φ.pt
  · exact Or.inr hpt
  · apply Or.inl
    have hzU := frontier_subset_drawing φ hf hz
    rcases hzU with hpt' | hline
    · exact (hpt (by simpa using hpt')).elim
    simp only [mem_iUnion] at hline
    obtain ⟨u, hu, v, hv, hadj, hzline⟩ := hline
    obtain ⟨f₁, _, f₂, _, h₁, h₂, honly, -⟩ := φ.edge_faces hu hv hadj
    have hne (x : V) : z ≠ φ.pt x := fun h => hpt ⟨x, h.symm⟩
    have hsub : φ.line u v ⊆ frontier f := by
      rcases honly f hf z hzline (hne _) (hne _) hz.1 with rfl | rfl
      · exact h₁
      · exact h₂
    exact hLines u v hadj hsub hzline

private theorem frontier_subset_of_no_isolated (φ : PlaneEmbedding G univ) {f T : Set ℂ}
    (hf : f ∈ φ.faces) (hT : IsClosed T) (hcover : frontier f ⊆ T ∪ range φ.pt)
    (hno : ∀ u, ∃ v, G.Adj u v) : frontier f ⊆ T := by
  intro z hz
  by_contra hzT
  obtain ⟨u, rfl⟩ := (hcover hz).resolve_left hzT
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT.isOpen_compl (φ.pt u) hzT
  let B := Metric.ball (φ.pt u) ε \ range φ.pt
  have hPts : (range φ.pt).Finite := by
    rw [← image_univ]
    exact φ.finite.image _
  have hB : IsPreconnected B := isPreconnected_sdiff_finite_complex Metric.isOpen_ball
    (convex_ball (φ.pt u) ε).isPreconnected hPts
  have hBcover : B ⊆ f ∪ (closure f)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure f
    · by_cases hi : x ∈ f
      · exact Or.inl hi
      · have hfr : x ∈ frontier f := ⟨h, fun h' => hi (interior_subset h')⟩
        exact ((hcover hfr).elim (fun ht => hball hx.1 ht) hx.2).elim
    · exact Or.inr h
  obtain ⟨w, hwB, hwf⟩ := mem_closure_iff.mp hz.1 _ Metric.isOpen_ball
    (Metric.mem_ball_self hε)
  have hBf : B ⊆ f := hB.subset_left_of_subset_union (φ.isOpen_of_mem_faces hf).1
    isClosed_closure.isOpen_compl (disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)) hBcover
    ⟨w, ⟨hwB, fun ⟨x, hx⟩ => (φ.isOpen_of_mem_faces hf).2.2 hwf
      (hx ▸ φ.pt_mem_U (mem_univ x))⟩, hwf⟩
  obtain ⟨v, huv⟩ := hno u
  have hl := φ.isLine u (mem_univ _) v (mem_univ _) huv
  obtain ⟨p, hpB, hpL⟩ := mem_closure_iff.mp (hl.subset_closure_diff hl.left_mem) _
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hpNotVert : p ∉ range φ.pt := by
    rintro ⟨x, rfl⟩
    rcases φ.avoid u (mem_univ _) v (mem_univ _) huv x (mem_univ _) hpL.1 with rfl | rfl
    · exact hpL.2 (by simp)
    · exact hpL.2 (by simp)
  exact (φ.isOpen_of_mem_faces hf).2.2 (hBf ⟨hpB, hpNotVert⟩)
    (φ.line_subset_U (mem_univ _) (mem_univ _) huv hpL.1)

open scoped BigOperators

private theorem three_edges_per_face (φ : PlaneEmbedding G univ)
    (hEuler : 2 * (edgesOn G univ).ncard = 3 * φ.faces.ncard)
    {C : List V} (hC : IsCycleList G C) :
    ∀ f ∈ φ.faces, (edgesOn (φ.faceGraph f) univ).ncard = 3 := by
  classical
  let F := (φ.faces_finite _ rfl).toFinset
  let E := (finite_edgesOn (G := G) φ.finite).toFinset
  let inc (f : Set ℂ) := E.filter (φ.IsFaceEdge f)
  let adj (e : Sym2 V) := F.filter (fun f => φ.IsFaceEdge f e)
  have hinc (f : Set ℂ) : (inc f).card = (edgesOn (φ.faceGraph f) univ).ncard := by
    rw [φ.edgesOn_faceGraph_eq, ← ncard_coe_finset]
    congr 1
    ext e
    simp [inc, E]
  have hadj (e : Sym2 V) : (adj e).card = {f ∈ φ.faces | φ.IsFaceEdge f e}.ncard := by
    rw [← ncard_coe_finset]
    congr 1
    ext f
    simp [adj, F]
  have hLower (f : Set ℂ) (hf : f ∈ F) : 3 ≤ (inc f).card := by
    obtain ⟨D, hD, hDR⟩ := φ.exists_cycle_faceGraph hC (fun _ _ => mem_univ _)
      ((φ.faces_finite _ rfl).mem_toFinset.mp hf)
    rw [hinc]
    exact hD.1.trans (isCycleList_length_le_edgesOn φ.finite hD hDR)
  have hSum : ∑ f ∈ F, (inc f).card ≤ 3 * F.card := by
    calc
      ∑ f ∈ F, (inc f).card = ∑ e ∈ E, (adj e).card := by
        simp only [inc, adj, Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e he => by
        rw [hadj]
        exact φ.ncard_faces_isFaceEdge_le_two ((finite_edgesOn φ.finite).mem_toFinset.mp he)
      _ = 3 * F.card := by
        simpa [F, E, ← ncard_eq_toFinset_card, Nat.mul_comm] using hEuler
  intro f hf
  have hf' : f ∈ F := (φ.faces_finite _ rfl).mem_toFinset.mpr hf
  rw [← hinc]
  have hs (g : Set ℂ) (hg : g ∈ F.erase f) : 3 ≤ (inc g).card :=
    hLower g (Finset.mem_of_mem_erase hg)
  have hRest := Finset.sum_le_sum hs
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hf'] at hRest
  rw [← Finset.sum_erase_add F _ hf'] at hSum
  have hFpos := Finset.card_pos.mpr ⟨f, hf'⟩
  have hmin := hLower f hf'
  omega

private theorem not_isBridge_of_cycle_head {u v : V} {t : List V}
    (hC : IsCycleList G (u :: v :: t)) : ¬ G.IsBridge s(u, v) := by
  let C := u :: v :: t
  let D := (v :: t) ++ [u]
  let H := G.deleteEdges {s(u, v)}
  have hD : D.IsChain H.Adj := by
    rw [isChain_iff_zip]
    rintro ⟨x, y⟩ hp
    have hpC : (x, y) ∈ C.zip (C.rotate 1) := by
      rw [show C = u :: v :: t from rfl, zip_rotate_one_cons]
      change (x, y) ∈ (u, v) :: D.zip D.tail
      exact List.mem_cons_of_mem _ hp
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hC.2.2 _ hpC, ?_⟩
    obtain ⟨j, hj, hx, hy⟩ := mem_zip_tail_iff.mp hp
    have hlt : j + 1 < C.length := by
      dsimp [D, C] at hj ⊢
      simp at hj ⊢
      omega
    have hne := PlaneEmbedding.closed_edge_ne hC.2.1 hC.1 (List.cons_ne_nil u (v :: t))
      (i := 0) (j := j + 1) (by omega) hlt
    change s(u, v) ≠ s(D[j]'(by omega), D[j + 1]) at hne
    exact fun h => hne ((mem_singleton_iff.mp h).symm.trans (by rw [hx, hy]))
  have hw := Walk.ofSupport D (by simp [D]) hD
  have hreach : H.Reachable v u := ⟨by simpa [D] using hw⟩
  exact fun hb => hb hreach.symm

private theorem connected_euler [Finite V] (G : SimpleGraph V) (φ : PlaneEmbedding G univ)
    (hG : G.Connected) : (edgesOn G univ).ncard + 2 = order V + φ.faces.ncard := by
  classical
  induction hm : (edgesOn G univ).ncard using Nat.strong_induction_on generalizing G with
  | h m ih =>
    have hne : (univ : Set V).Nonempty :=
      let ⟨x⟩ := hG.nonempty
      ⟨x, mem_univ _⟩
    by_cases hCycle : ∃ C : List V, IsCycleList G C
    · obtain ⟨C, hC⟩ := hCycle
      rcases C with _ | ⟨u, _ | ⟨v, t⟩⟩
      · simp [IsCycleList] at hC
      · simp [IsCycleList] at hC
      have hp : (u, v) ∈ (u :: v :: t).zip ((u :: v :: t).rotate 1) := by
        rw [zip_rotate_one_cons]
        exact List.mem_cons_self
      have huv := hC.2.2 (u, v) hp
      have hconn := hG.preconnected.connected_deleteEdges_of_not_isBridge
        (not_isBridge_of_cycle_head hC)
      obtain ⟨heq, hno⟩ := edgesOn_deleteEdges_singleton (mem_univ u) (mem_univ v) huv
      have hdel : (edgesOn (G.deleteEdges {s(u, v)}) univ).ncard + 1 = m := by
        rw [heq, ncard_insert_of_notMem hno (finite_edgesOn φ.finite)] at hm
        exact hm
      obtain ⟨f₁, hf₁, f₂, hf₂, f₀, _, _, _, hsep, hfaces, hnot⟩ :=
        φ.faces_deleteEdge (mem_univ u) (mem_univ v) huv
      have hCR (x : V) (_ : x ∈ u :: v :: t) : x ∈ (univ : Set V) := mem_univ x
      have hne₁₂ := hsep _ (isJordanParts (φ.isOArc_cycleImage hC hCR).some)
        (φ.cycleImage_subset_U hC hCR)
        ((φ.line_subset_cycleImage_iff hC hCR (mem_univ _) (mem_univ _) huv).mpr
          ⟨(u, v), hp, rfl⟩)
      have hfin := φ.faces_finite _ rfl
      have hncard := ncard_sdiff_add_ncard_of_subset (pair_subset hf₁ hf₂) hfin
      rw [ncard_pair hne₁₂] at hncard
      have hnew := ncard_insert_of_notMem hnot (hfin.sdiff (t := {f₁, f₂}))
      rw [← hfaces] at hnew
      have hIH := ih _ (by omega) _ (φ.deleteEdge u v) hconn rfl
      omega
    · have hnone : ¬ ∃ C : List V, IsCycleList G C ∧ ∀ x ∈ C, x ∈ (univ : Set V) :=
        fun ⟨C, hc, _⟩ => hCycle ⟨C, hc⟩
      have hle := acyclic_edgesOn_bound (G := G) (order V) φ.finite (ncard_univ V) hne hnone
      have hge := hG.card_vert_le_card_edgeSet_add_one
      rw [← Nat.card_coe_set_eq, edgesOn_univ_eq] at hle
      have hf := (φ.faces_ncard_of_acyclic hnone).2.2
      rw [edgesOn_univ_eq, ← Nat.card_coe_set_eq] at hm
      simp only [ncard_univ, order] at hle ⊢
      omega

/-- A plane graph attaining the planar edge bound has a triangular frontier at every face. -/
theorem isTriangulation_of_edgeCount_eq [Finite V] (φ : PlaneEmbedding G univ) (hV : 3 ≤ order V)
    (he : edgeCount G = 3 * order V - 6) : IsTriangulation G := by
  classical
  have hR : (univ : Set V).ncard = order V := ncard_univ _
  have he' : (edgesOn G univ).ncard = 3 * order V - 6 := by
    rwa [edgesOn_univ_eq]
  have hne : (univ : Set V).Nonempty := (ncard_pos φ.finite).mp (by omega)
  have hCycle : ∃ C : List V, IsCycleList G C := by
    by_contra hn
    have hb := acyclic_edgesOn_bound (G := G) (order V) φ.finite hR hne
      (fun ⟨C, hC, _⟩ => hn ⟨C, hC⟩)
    omega
  obtain ⟨C, hC⟩ := hCycle
  have hEuler := φ.euler_ineq _ hne rfl
  have hInc := φ.three_mul_faces_le_two_mul_edgesOn hC (fun _ _ => mem_univ _)
  have hFaces := three_edges_per_face φ (by omega) hC
  have hNoIso (u : V) : ∃ v, G.Adj u v := by
    by_contra hn
    push Not at hn
    let R : Set V := univ \ {u}
    have hRcard : R.ncard + 1 = order V := by
      rw [← hR]
      exact ncard_sdiff_singleton_add_one (mem_univ u)
    by_cases hLarge : 3 ≤ R.ncard
    · let ψ : PlaneEmbedding G R := φ.mono (fun _ _ _ _ h => h) (subset_univ _)
      have hb := ψ.edgesOn_ncard_le hLarge
      have heq := edgesOn_diff_singleton_eq_of_isolated (mem_univ u) (fun v _ => hn v)
      change edgesOn G univ = edgesOn G R at heq
      rw [← heq] at hb
      omega
    · have hsub : (C.toFinset : Set V) ⊆ R := by
        intro x hx
        refine ⟨mem_univ _, ?_⟩
        rintro rfl
        have hzip : (C.zip (C.rotate 1)).map Prod.fst = C := by
          exact List.map_fst_zip (by simp)
        have hc : x ∈ C := by simpa using hx
        rw [← hzip] at hc
        obtain ⟨p, hp, hp'⟩ := List.mem_map.mp hc
        exact hn p.2 (hp' ▸ hC.2.2 _ hp)
      have hcard := ncard_le_ncard hsub
      rw [ncard_coe_finset, List.toFinset_card_of_nodup hC.2.1] at hcard
      have hthree := hC.1
      omega
  refine ⟨φ, fun f hf => ?_⟩
  obtain ⟨D, hD, hDR⟩ := φ.exists_cycle_faceGraph hC (fun _ _ => mem_univ _) hf
  have hDcard := isCycleList_length_le_edgesOn φ.finite hD hDR
  have hlen : D.length = 3 := by
    rw [hFaces f hf] at hDcard
    exact le_antisymm hDcard hD.1
  rcases D with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> try simp at hlen
  have hab := hD.2.2 (a, b) (by simp [List.rotate])
  have hbc := hD.2.2 (b, c) (by simp [List.rotate])
  have hca := hD.2.2 (c, a) (by simp [List.rotate])
  have hne₁ : s(a, b) ≠ s(b, c) := by
    simp [hab.2.2.1.ne, hca.2.2.1.ne.symm]
  have hne₂ : s(a, b) ≠ s(c, a) := by
    simp [hca.2.2.1.ne.symm, hbc.2.2.1.ne]
  have hne₃ : s(b, c) ≠ s(c, a) := by
    simp [hbc.2.2.1.ne, hab.2.2.1.ne.symm]
  let E : Set (Sym2 V) := {s(a, b), s(b, c), s(c, a)}
  have hEcard : E.ncard = 3 := by
    rw [show E = insert s(a, b) {s(b, c), s(c, a)} from rfl,
      ncard_insert_of_notMem (by simp [hne₁, hne₂]), ncard_pair hne₃]
  have hEsub : E ⊆ edgesOn (φ.faceGraph f) univ := by
    rintro _ (rfl | rfl | rfl) <;> apply mem_edgesOn_iff.mpr
    · exact ⟨mem_univ _, mem_univ _, hab⟩
    · exact ⟨mem_univ _, mem_univ _, hbc⟩
    · exact ⟨mem_univ _, mem_univ _, hca⟩
  have hE := eq_of_subset_of_ncard_le hEsub (by rw [hEcard, hFaces f hf])
  refine ⟨a, b, c, ⟨mem_univ _, mem_univ _, mem_univ _,
    hab.2.2.1, hbc.2.2.1, hca.2.2.1.symm⟩, ?_⟩
  let T := φ.line a b ∪ φ.line b c ∪ φ.line c a
  have hCycleT : φ.cycleImage [a, b, c] = T := by
    ext z
    simp [PlaneEmbedding.cycleImage, List.rotate, T, or_assoc]
  rw [hCycleT]
  have hTc : IsClosed T :=
    (((φ.isLine _ (mem_univ _) _ (mem_univ _) hab.2.2.1).isCompact.union
      (φ.isLine _ (mem_univ _) _ (mem_univ _) hbc.2.2.1).isCompact).union
      (φ.isLine _ (mem_univ _) _ (mem_univ _) hca.2.2.1).isCompact).isClosed
  have hTsub : T ⊆ frontier f := union_subset (union_subset hab.2.2.2 hbc.2.2.2) hca.2.2.2
  refine Subset.antisymm (frontier_subset_of_no_isolated φ hf hTc ?_ hNoIso) hTsub
  apply frontier_subset_of_faceEdges φ hf
  intro u v huv hLine
  have hmem : s(u, v) ∈ E := hE.symm ▸ mem_edgesOn_iff.mpr
    ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _, huv, hLine⟩
  have hpair (x y : V) (hxy : s(u, v) = s(x, y)) : φ.line u v = φ.line x y := by
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact φ.line_comm _ _
  rcases hmem with h | h | h
  · rw [hpair _ _ h]
    exact subset_union_left.trans subset_union_left
  · rw [hpair _ _ h]
    exact subset_union_right.trans subset_union_left
  · rw [hpair _ _ h]
    exact subset_union_right

private theorem drawing_compl_dense (φ : PlaneEmbedding G univ) : Dense φ.Uᶜ := by
  classical
  let f : ℂ → OnePoint EuclideanPlane := fun z => (complexPlane z : OnePoint EuclideanPlane)
  have hf : IsOpenEmbedding f :=
    OnePoint.isOpenEmbedding_coe.comp complexPlane.toHomeomorph.isOpenEmbedding
  obtain ⟨hS, hConn⟩ := GM11.IsSphere.isClosedSurface ⟨Homeomorph.refl (OnePoint EuclideanPlane)⟩
  let := hConn
  let Good (s : Set ℂ) := IsClosed s ∧ Dense sᶜ
  have hEmpty : Good ∅ := ⟨isClosed_empty, by simp⟩
  have hUnion {A B : Set ℂ} (hA : Good A) (hB : Good B) : Good (A ∪ B) := by
    refine ⟨hA.1.union hB.1, ?_⟩
    rw [compl_union]
    exact hA.2.inter_of_isOpen_left hB.2 hA.1.isOpen_compl
  have hBiUnion {α : Type} {S : Set α} (hS : S.Finite) (L : α → Set ℂ)
      (hL : ∀ x ∈ S, Good (L x)) : Good (⋃ x ∈ S, L x) := by
    refine Set.Finite.induction_on_subset (motive := fun T _ => Good (⋃ x ∈ T, L x))
      S hS (by simpa using hEmpty) ?_
    intro a T ha _ _ ih
    rw [biUnion_insert]
    exact hUnion (hL a ha) ih
  have hLine {u v : V} (hadj : G.Adj u v) : Good (φ.line u v) := by
    have hL := φ.isLine u (mem_univ _) v (mem_univ _) hadj
    have hLF := hL.map_of_embedding hf.isEmbedding
    have hDense : Dense (f '' φ.line u v)ᶜ := fun x => by
      by_cases hx : x ∈ f '' φ.line u v
      · exact GM19.line_subset_closure_compl hS hLF hx
      · exact subset_closure hx
    refine ⟨hL.isCompact.isClosed, interior_eq_empty_iff_dense_compl.mp ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h := hf.isOpenMap.image_interior_subset (φ.line u v) (mem_image_of_mem f hz)
    rwa [interior_eq_empty_iff_dense_compl.mpr hDense] at h
  have hVert : Good (φ.pt '' univ) := ⟨(φ.finite.image _).isClosed,
    (φ.finite.image _).countable.dense_compl (𝕜 := ℝ)⟩
  exact (hUnion hVert (hBiUnion φ.finite _ fun u _ => hBiUnion φ.finite _ fun v _ => by
    by_cases huv : G.Adj u v
    · simpa [huv] using hLine huv
    · simpa [huv] using hEmpty)).2

private theorem triangles_connected (φ : PlaneEmbedding G univ) (hn : Nonempty V)
    (hTriangles : ∀ f ∈ φ.faces, ∃ a b c, IsTriangleOn G univ a b c ∧
      frontier f = φ.cycleImage [a, b, c]) : G.Connected := by
  classical
  refine { preconnected := ?_, nonempty := hn }
  intro u v
  have hCover : ⋃ f ∈ φ.faces, closure f = univ := by
    apply eq_univ_of_univ_subset
    rw [← (drawing_compl_dense φ).closure_eq,
      ← (φ.faces_finite _ rfl).closure_biUnion]
    apply closure_mono
    intro z hz
    obtain ⟨hf, hzf⟩ := φ.mem_faces_of_notMem hz
    exact mem_iUnion₂.mpr ⟨_, hf, hzf⟩
  choose a b c hTri hFr using hTriangles
  let X := ⋃ (f : Set ℂ) (hf : f ∈ φ.faces ∧ ∃ h : f ∈ φ.faces, G.Reachable u (a f h)), closure f
  let Y := ⋃ (f : Set ℂ) (hf : f ∈ φ.faces ∧ ∀ h : f ∈ φ.faces, ¬ G.Reachable u (a f h)), closure f
  have faceReach {x : V} {f : Set ℂ} (hf : f ∈ φ.faces) (hx : φ.pt x ∈ closure f) :
      G.Reachable x (a f hf) := by
    have hxfr : φ.pt x ∈ frontier f := ⟨hx, fun hi => (φ.isOpen_of_mem_faces hf).2.2
      (interior_subset hi) (φ.pt_mem_U (mem_univ _))⟩
    rw [hFr f hf, φ.cycleImage_three] at hxfr
    obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := hTri f hf
    rcases hxfr with (hx | hx) | hx
    · rcases φ.avoid _ ha _ hb hab x (mem_univ _) hx with rfl | rfl
      · exact Reachable.rfl
      · exact hab.symm.reachable
    · rcases φ.avoid _ hb _ hc hbc x (mem_univ _) hx with rfl | rfl
      · exact hab.symm.reachable
      · exact hac.symm.reachable
    · rcases φ.avoid _ hc _ ha hac.symm x (mem_univ _) hx with rfl | rfl
      · exact hac.symm.reachable
      · exact Reachable.rfl
  have hX : IsClosed X := ((φ.faces_finite _ rfl).subset (fun _ h => h.1)).isClosed_biUnion
    fun _ _ => isClosed_closure
  have hY : IsClosed Y := ((φ.faces_finite _ rfl).subset (fun _ h => h.1)).isClosed_biUnion
    fun _ _ => isClosed_closure
  have hXY : univ ⊆ X ∪ Y := by
    rw [← hCover]
    rintro z hz
    obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.mp hz
    by_cases h : G.Reachable u (a f hf)
    · exact Or.inl (mem_iUnion₂.mpr ⟨f, ⟨hf, ⟨hf, h⟩⟩, hzf⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, fun _ => h⟩, hzf⟩)
  have hDisj : Disjoint X Y := by
    apply Set.disjoint_left.mpr
    intro z hzX hzY
    obtain ⟨f, ⟨hf, hfReach⟩, hzf⟩ := mem_iUnion₂.mp hzX
    obtain ⟨g, ⟨hg, hgReach⟩, hzg⟩ := mem_iUnion₂.mp hzY
    have hr : G.Reachable u (a f hf) := hfReach.choose_spec
    have hne : f ≠ g := by
      rintro rfl
      exact hgReach hf hr
    have hOutside {f g : Set ℂ} (hf : f ∈ φ.faces) (hg : g ∈ φ.faces)
        (hne : f ≠ g) (hz : z ∈ closure g) : z ∉ interior f := by
      intro hzI
      obtain ⟨p, hp, hpg⟩ := mem_closure_iff.mp hz _ isOpen_interior hzI
      exact hne (φ.eq_of_mem_faces hf hg (interior_subset hp) hpg)
    have hfFront : z ∈ frontier f := ⟨hzf, hOutside hf hg hne hzg⟩
    have hgFront : z ∈ frontier g := ⟨hzg, hOutside hg hf hne.symm hzf⟩
    rw [hFr f hf, PlaneEmbedding.cycleImage, mem_iUnion₂] at hfFront
    rw [hFr g hg, PlaneEmbedding.cycleImage, mem_iUnion₂] at hgFront
    obtain ⟨p, hp, hzp⟩ := hfFront
    obtain ⟨q, hq, hzq⟩ := hgFront
    have hpAdj := (hTri f hf).isCycleList.2.2 p hp
    have hqAdj := (hTri g hg).isCycleList.2.2 q hq
    have hVertex : ∃ x, φ.pt x ∈ closure f ∧ φ.pt x ∈ closure g := by
      by_cases he : s(p.1, p.2) = s(q.1, q.2)
      · have hp₁ : φ.pt p.1 ∈ φ.line p.1 p.2 :=
          (φ.isLine _ (mem_univ _) _ (mem_univ _) hpAdj).left_mem
        have hLine : φ.line p.1 p.2 = φ.line q.1 q.2 := by
          rcases p with ⟨p₁, p₂⟩
          rcases q with ⟨q₁, q₂⟩
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact φ.line_comm _ _
        refine ⟨p.1, ?_, ?_⟩
        · exact (show φ.pt p.1 ∈ frontier f by
            rw [hFr f hf, PlaneEmbedding.cycleImage]
            exact mem_iUnion₂.mpr ⟨p, hp, hp₁⟩).1
        · exact (show φ.pt p.1 ∈ frontier g by
            rw [hFr g hg, PlaneEmbedding.cycleImage]
            exact mem_iUnion₂.mpr ⟨q, hq, hLine ▸ hp₁⟩).1
      · obtain ⟨x, _, rfl⟩ := φ.inter _ (mem_univ _) _ (mem_univ _)
          _ (mem_univ _) _ (mem_univ _) hpAdj hqAdj he ⟨hzp, hzq⟩
        exact ⟨x, hzf, hzg⟩
    obtain ⟨x, hx, hx'⟩ := hVertex
    exact hgReach hg (hr.trans ((faceReach hf hx).symm.trans (faceReach hg hx')))
  by_contra hv
  have hXu : φ.pt u ∈ X := (hXY (mem_univ (φ.pt u))).resolve_right fun hy => by
    obtain ⟨f, ⟨hf, hn⟩, huf⟩ := mem_iUnion₂.mp hy
    exact hn hf (faceReach hf huf)
  have hYv : φ.pt v ∈ Y := (hXY (mem_univ (φ.pt v))).resolve_left fun hx => by
    obtain ⟨f, ⟨hf, hp⟩, hvf⟩ := mem_iUnion₂.mp hx
    have h := hp.choose_spec
    exact hv (h.trans (faceReach hf hvf).symm)
  obtain ⟨z, _, hzX, hzY⟩ := isPreconnected_closed_iff.mp isPreconnected_univ X Y hX hY hXY
    ⟨φ.pt u, mem_univ _, hXu⟩ ⟨φ.pt v, mem_univ _, hYv⟩
  exact disjoint_left.mp hDisj hzX hzY

private theorem triangles_incidence (φ : PlaneEmbedding G univ)
    (hTriangles : ∀ f ∈ φ.faces, ∃ a b c, IsTriangleOn G univ a b c ∧
      frontier f = φ.cycleImage [a, b, c]) :
    3 * φ.faces.ncard = 2 * (edgesOn G univ).ncard := by
  classical
  let F := (φ.faces_finite _ rfl).toFinset
  let E := (finite_edgesOn (G := G) φ.finite).toFinset
  have hF (f : Set ℂ) (hf : f ∈ F) : (E.filter (φ.IsFaceEdge f)).card = 3 := by
    obtain ⟨a, b, c, ht, heq⟩ := hTriangles f ((φ.faces_finite _ rfl).mem_toFinset.mp hf)
    obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := ht
    have hCycle : IsCycleList G [a, b, c] :=
      IsTriangleOn.isCycleList ⟨ha, hb, hc, hab, hbc, hac⟩
    have hEq : E.filter (φ.IsFaceEdge f) = {s(a, b), s(b, c), s(c, a)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        constructor
        · intro h
          obtain ⟨he, hFe⟩ := Finset.mem_filter.mp h
          obtain ⟨hu, hv, huv⟩ := mem_edgesOn_iff.mp ((finite_edgesOn φ.finite).mem_toFinset.mp he)
          change φ.line u v ⊆ frontier f at hFe
          rw [heq] at hFe
          have h := (φ.line_subset_cycleImage_iff hCycle (fun _ _ => mem_univ _) hu hv huv).mp hFe
          simpa [PlaneEmbedding.IsCycleEdge, List.rotate, or_assoc, and_comm, eq_comm] using h
        · intro h
          have hAdj : G.Adj u v ∧ φ.line u v ⊆ φ.cycleImage [a, b, c] := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rw [φ.cycleImage_three]
            rcases h with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hab, subset_union_left.trans subset_union_left⟩
            · exact ⟨hab.symm, φ.line_comm _ _ ▸ subset_union_left.trans subset_union_left⟩
            · exact ⟨hbc, subset_union_right.trans subset_union_left⟩
            · exact ⟨hbc.symm, φ.line_comm _ _ ▸ subset_union_right.trans subset_union_left⟩
            · exact ⟨hac.symm, subset_union_right⟩
            · exact ⟨hac, φ.line_comm _ _ ▸ subset_union_right⟩
          refine Finset.mem_filter.mpr ⟨(finite_edgesOn φ.finite).mem_toFinset.mpr
            (mem_edgesOn_iff.mpr ⟨mem_univ _, mem_univ _, hAdj.1⟩), ?_⟩
          change φ.line u v ⊆ frontier f
          exact heq.symm ▸ hAdj.2
    rw [hEq, Finset.card_insert_of_notMem (by simp [hab.ne, hbc.ne, hac.ne]),
      Finset.card_pair (by simp [hbc.ne, hab.ne.symm])]
  have hE (e : Sym2 V) (he : e ∈ E) : (F.filter (fun f => φ.IsFaceEdge f e)).card = 2 := by
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, huv⟩ := mem_edgesOn_iff.mp ((finite_edgesOn φ.finite).mem_toFinset.mp he)
      obtain ⟨f₁, hf₁, f₂, hf₂, h₁, h₂, _, hsep⟩ := φ.edge_faces hu hv huv
      obtain ⟨a, b, c, ht, heq⟩ := hTriangles f₁ hf₁
      have hCycle := ht.isCycleList
      have hCR : ∀ x ∈ [a, b, c], x ∈ (univ : Set V) := fun _ _ => mem_univ _
      have hne := hsep _ (isJordanParts (φ.isOArc_cycleImage hCycle hCR).some)
        (φ.cycleImage_subset_U hCycle hCR) (heq ▸ h₁)
      have hsub : {f₁, f₂} ⊆ F.filter (fun f => φ.IsFaceEdge f s(u, v)) := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(φ.faces_finite _ rfl).mem_toFinset.mpr hf₁, h₁⟩
        · exact Finset.mem_filter.mpr ⟨(φ.faces_finite _ rfl).mem_toFinset.mpr hf₂, h₂⟩
      have hlower := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hlower
      have hupper := φ.ncard_faces_isFaceEdge_le_two ((finite_edgesOn φ.finite).mem_toFinset.mp he)
      rw [← ncard_coe_finset] at hlower ⊢
      have hSet : ((F.filter (fun f => φ.IsFaceEdge f s(u, v))) : Set (Set ℂ)) =
          {f ∈ φ.faces | φ.IsFaceEdge f s(u, v)} := by ext; simp [F]
      rw [hSet] at hlower ⊢
      exact le_antisymm hupper hlower
  have hFC : F.card = φ.faces.ncard := (ncard_eq_toFinset_card _ _).symm
  have hEC : E.card = (edgesOn G univ).ncard := (ncard_eq_toFinset_card _ _).symm
  rw [← hEC, ← hFC]
  calc
    3 * F.card = ∑ f ∈ F, (E.filter (φ.IsFaceEdge f)).card := by
      rw [Finset.sum_congr rfl hF]
      simp [Nat.mul_comm]
    _ = ∑ e ∈ E, (F.filter (fun f => φ.IsFaceEdge f e)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = 2 * E.card := by
      rw [Finset.sum_congr rfl hE]
      simp [Nat.mul_comm]

/-- Euler's planar edge bound and its equality case, in the types of `ExternalInputs.Euler`. -/
theorem euler [Finite V] (G : SimpleGraph V) (hV : 3 ≤ order V) (hG : IsPlanar G) :
    edgeCount G ≤ 3 * order V - 6 ∧ (edgeCount G = 3 * order V - 6 ↔ IsTriangulation G) := by
  obtain ⟨φ⟩ := hG
  have hR : 3 ≤ (univ : Set V).ncard := by simpa using hV
  have hBound := φ.edgesOn_ncard_le hR
  have hEdges : (edgesOn G univ).ncard = edgeCount G := by simp [edgesOn_univ_eq, edgeCount]
  rw [hEdges, ncard_univ] at hBound
  refine ⟨hBound, isTriangulation_of_edgeCount_eq φ hV, ?_⟩
  rintro ⟨ψ, hTriangles⟩
  have hNonempty : Nonempty V := Nat.card_pos_iff.mp (by omega : 0 < order V) |>.1
  have hCount := connected_euler G ψ (triangles_connected ψ hNonempty hTriangles)
  have hIncidence := triangles_incidence ψ hTriangles
  omega

end Paper2.ExtBridges
