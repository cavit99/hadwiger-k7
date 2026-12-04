module

public import Paper2.ExtKNTW18.PoorRuralTruncations
public import Paper2.ExtKNTW18.CrossCover
public import Paper2.ExtKNTW18.Fans
import Paper2.ExtKNTW18.BoundaryHubFans
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtKNTW18.FanExterior
import Paper2.ExtKNTW18.FanPlacement
import Paper2.ExtKNTW18.IntervalSelection
import Paper2.ExtKNTW18.RuralLift
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section10e
import GraphMinor.GM09.Section11a
import GraphMinor.GM11.Walks
import GraphMinor.GM13.Section7Induced
import GraphMinor.GM14.AnnulusRural
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

private theorem clockwise_of_increasing_list {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) {L : List (Fin n)} (hL : L.Pairwise (· < ·)) :
    S.Ω.IsClockwiseSeq (L.map t) := by
  have hinj : StrictMono L.get := fun i j hij =>
    List.pairwise_iff_getElem.mp hL i j i.isLt j.isLt hij
  simpa only [← List.map_ofFn, List.ofFn_get] using clockwise_sublist_of_strictMono ht hinj

/-- A specified family of bumps either has a packing with separate bag
supports, or a bounded set meets every member. -/
theorem ordered_exits_or_small_transversal {n q m d : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (a b : Fin q → Fin n) (P : Fin q → Graph V E)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i))) :
    (∃ g : Fin m → Fin q, Function.Injective g ∧
      (∀ i j, i < j → ∀ u v : Fin n, (V(P (g i)) ∩ V(X u)).Nonempty →
        (V(P (g j)) ∩ V(X v)).Nonempty → u < v) ∧
      Pairwise (fun i j => Disjoint V(P (g i)) V(P (g j)))) ∨
    ∃ Z ⊆ V(S.G), Z.ncard ≤ (m - 1) * (2 * d) ∧ ∀ i, (V(P i) ∩ Z).Nonempty := by
  classical
  have span (i : Fin q) :=
    exists_support_span ht (hP i).1.1.le.vertexSet_mono ⟨_, (hP i).1.1.left_mem⟩
  choose lo hi hle hlo hhi hbnd using span
  have hspan (i : Fin q) : lo i < hi i := by
    refine lt_of_le_of_ne (hle i) fun he => (hP i).1.2.1 ?_
    have ha := hbnd i (a i) ⟨_, (hP i).1.1.left_mem, ht.mem_vertexSet _⟩
    have hb := hbnd i (b i) ⟨_, (hP i).1.1.right_mem, ht.mem_vertexSet _⟩
    rw [← he] at ha hb
    rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]
  rcases interval_packing_or_transversal m (fun i => (lo i).val) (fun i => (hi i).val)
      (fun i => hle i) with ⟨g, hg⟩ | ⟨K, hK, hhit⟩
  · left
    have separate (i j : Fin m) (hij : i < j) : hi (g i) < lo (g j) := hg i j hij
    have hginj : Function.Injective g := by
      intro i j he
      by_contra! hn
      rcases lt_or_gt_of_ne hn with hn | hn
      · have hh := separate i j hn
        rw [← he] at hh
        exact (not_lt_of_ge (hle (g i))) hh
      · have hh := separate j i hn
        rw [he] at hh
        exact (not_lt_of_ge (hle (g j))) hh
    have ho (i j : Fin m) (hij : i < j) (u v : Fin n)
        (hu : (V(P (g i)) ∩ V(X u)).Nonempty)
        (hv : (V(P (g j)) ∩ V(X v)).Nonempty) : u < v :=
      (hbnd _ _ hu).2.trans_lt ((separate i j hij).trans_le (hbnd _ _ hv).1)
    refine ⟨g, hginj, ho, ?_⟩
    have hdis {i j : Fin m} (hij : i < j) : Disjoint V(P (g i)) V(P (g j)) := by
      refine Set.disjoint_left.mpr fun w hi hj => ?_
      obtain ⟨u, hu⟩ := some_bag_contains ht ((hP (g i)).1.1.le.vertexSet_mono hi)
      exact (lt_irrefl u) (ho i j hij u u ⟨w, hi, hu⟩ ⟨w, hj, hu⟩)
    exact fun _ _ hij => (lt_or_gt_of_ne hij).elim hdis (fun h => (hdis h).symm)
  · right
    have cuts (k : ℕ) := exists_bag_separation_at_linear_gap ht hd k
    choose A B hs hA hB hcard using cuts
    have hfin (k : ℕ) : (V(A k) ∩ V(B k)).Finite :=
      S.finite_V.subset (inter_subset_left.trans (hs k).1.vertexSet_mono)
    let C (k : ℕ) := (hfin k).toFinset
    let U (j : ℕ) := C j ∪ C (j + 1)
    let Z := K.biUnion U
    have hC (j : ℕ) : (C j).card ≤ d := by
      rw [← ncard_coe_finset, Finite.coe_toFinset]
      exact hcard j
    refine ⟨Z, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_union.mp hj with hj | hj
      · exact (hs j).1.vertexSet_mono ((hfin j).mem_toFinset.mp hj).1
      · exact (hs (j + 1)).1.vertexSet_mono ((hfin (j+1)).mem_toFinset.mp hj).1
    · rw [ncard_coe_finset]
      exact (Finset.card_biUnion_le_card_mul K U (2 * d) (fun j _ =>
        (Finset.card_union_le _ _).trans (by have := hC j; have := hC (j + 1); omega))).trans
        (Nat.mul_le_mul_right _ (by omega))
    · intro i
      obtain ⟨j, hj, hlo', hhi'⟩ := hhit i
      have hit {s : ℕ} (hls : (lo i).val < s) (hsh : s ≤ (hi i).val) :
          (V(P i) ∩ (C s : Set V)).Nonempty := by
        by_contra! hn
        have hor : Disjoint V(P i) (V(A s) ∩ V(B s)) := by
          refine Set.disjoint_left.mpr fun v hv hw => ?_
          have bad : v ∈ V(P i) ∩ (C s : Set V) := ⟨hv, (hfin s).mem_toFinset.mpr hw⟩
          exact (hn ▸ bad : v ∈ (∅ : Set V)).elim
        obtain ⟨u, hu, huX⟩ := hlo i
        obtain ⟨v, hv, hvX⟩ := hhi i
        have huA := (hA s _ hls).vertexSet_mono huX
        have hvB := (hB s _ hsh).vertexSet_mono hvX
        have hp := (hP i).1.1
        exact (Society.connected_subset_right_of_avoids_inter (hs s) hp.le hp.isGraphConnected hor
          ⟨v, hv, hvB⟩ hu).2 huA
      by_cases hl' : (lo i).val < j
      · obtain ⟨v, hv, hV⟩ := hit hl' hhi'
        exact ⟨v, hv, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union.mpr (Or.inl hV)⟩⟩
      · have hh : (lo i).val < (hi i).val := hspan i
        obtain ⟨v, hv, hV⟩ := hit (s := j + 1) (by omega) (by omega)
        exact ⟨v, hv, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union.mpr (Or.inr hV)⟩⟩

/-- Separated bracketed bumps and mutually disjoint spokes form an ordered windmill. -/
theorem windmill_of_separated_spokes_between_bump_ends {n q : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (horder : ∀ i, a i < c i ∧ c i < b i)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)) ∧ x ∉ V(P i))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hsep : ∀ i j, i < j → b i < a j)
    (hPdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x})) :
    IsWindmill S x (t ∘ a) (t ∘ c) (t ∘ b) P Q := by
  refine ⟨hx, ?_, fun i => ⟨(hP i).1, (hP i).2, (hQ i).1,
    (hQ i).2.1, (hQ i).2.2, hdis i i⟩, ?_⟩
  · let L := (List.ofFn fun i => [a i, c i, b i]).flatten
    have hL : L.Pairwise (· < ·) := by
      apply List.pairwise_flatten.mpr
      refine ⟨?_, List.pairwise_ofFn.mpr ?_⟩
      · intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        have hh := horder i
        simp [hh.1, hh.2, hh.1.trans hh.2]
      · intro i j hij u hu v hv
        have hi := horder i
        have hj := horder j
        have hlu : u ≤ b i := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact (hi.1.trans hi.2).le
          · exact hi.2.le
          · exact le_rfl
        have hlv : a j ≤ v := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact le_rfl
          · exact hj.1.le
          · exact (hj.1.trans hj.2).le
        exact hlu.trans_lt ((hsep i j hij).trans_le hlv)
    simpa only [L, List.map_flatten, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def]
      using clockwise_of_increasing_list ht.clockwise_t hL
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨hw | hw, hn⟩ ⟨hw' | hw', hn'⟩
    · exact Set.disjoint_left.mp (hPdis hij) hw hw'
    · exact Set.disjoint_left.mp (hdis i j) hw hw'
    · exact Set.disjoint_left.mp (hdis j i) hw' hw
    · exact Set.disjoint_left.mp (hQdis hij) ⟨hw, hn⟩ ⟨hw', hn'⟩

/-- If each spoke foot lies between its two bump ends in the linear
enumeration, either the pairs contain an ordered windmill or a set of
at most `2*d*(m-1)` vertices meets all their bumps. -/
theorem windmill_or_transversal_of_spokes_between_bump_ends {n q m d : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (horder : ∀ i, a i < c i ∧ c i < b i)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)) ∧ x ∉ V(P i))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x})) :
    (∃ (g : Fin m → Fin q), IsWindmill S x (t ∘ a ∘ g) (t ∘ c ∘ g) (t ∘ b ∘ g) (P ∘ g) (Q ∘ g)) ∨
    ∃ Z ⊆ V(S.G), Z.ncard ≤ (m - 1) * (2 * d) ∧ ∀ i, (V(P i) ∩ Z).Nonempty := by
  rcases ordered_exits_or_small_transversal (m := m) ht hd a b P (fun i => (hP i).1) with
    ⟨g, hginj, ho, hPdis⟩ | h
  · exact Or.inl ⟨g, windmill_of_separated_spokes_between_bump_ends ht
      (a ∘ g) (b ∘ g) (c ∘ g) (P ∘ g) (Q ∘ g) hx
      (fun i => horder (g i)) (fun i => hP (g i)) (fun i => hQ (g i))
      (fun i j hij => ho i j hij _ _ ⟨_, (hP (g i)).1.1.1.right_mem, ht.mem_vertexSet _⟩
        ⟨_, (hP (g j)).1.1.1.left_mem, ht.mem_vertexSet _⟩)
      hPdis (fun i j => hdis (g i) (g j)) (fun _ _ hij => hQdis (hginj.ne hij))⟩
  · exact Or.inr h

/-- With disjoint bumps, more than `34*d` pairs whose feet have the
required linear order give an eighteen-vane windmill. -/
theorem windmill_of_disjoint_spokes_between_bump_ends
    {n q d : ℕ} {x : V} {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 34 * d < q)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (horder : ∀ i, a i < c i ∧ c i < b i)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)) ∧ x ∉ V(P i))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x}))
    (hPdis : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    ∃ g : Fin 18 → Fin q, IsWindmill S x (t ∘ a ∘ g) (t ∘ c ∘ g) (t ∘ b ∘ g) (P ∘ g) (Q ∘ g) := by
  classical
  rcases windmill_or_transversal_of_spokes_between_bump_ends (m := 18) ht hd a b c P Q hx
    horder hP hQ hdis hQdis with ⟨g, hg⟩ | ⟨Z, hZG, hZ, hh⟩
  · exact ⟨g, hg⟩
  · choose v hvP hvZ using hh
    have hinj : Function.Injective v := by
      intro i j he
      by_contra hn
      exact Set.disjoint_left.mp (hPdis hn) (hvP i) (he.symm ▸ hvP j)
    have hle := ncard_le_ncard (range_subset_iff.mpr hvZ) (S.finite_V.subset hZG)
    rw [ncard_range_of_injective hinj, Nat.card_fin] at hle
    have he : (18 - 1) * (2 * d) = 34 * d := by omega
    exact (not_lt_of_ge (hle.trans (he ▸ hZ)) hq).elim

/-- The eighteen-vaned windmill from disjoint, linearly bracketed pairs
gives near-rurality or an obstruction in a 5-connected society. -/
theorem nearlyRural_or_obstruction_of_disjoint_spokes_between_bump_ends
    {n q d : ℕ} {x : V} {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hc : S.IsKConnected 5) (hq : 34 * d < q)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (horder : ∀ i, a i < c i ∧ c i < b i)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)) ∧ x ∉ V(P i))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x}))
    (hPdis : Pairwise fun i j => Disjoint V(P i) V(P j)) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  obtain ⟨_, hw⟩ := windmill_of_disjoint_spokes_between_bump_ends ht hd hq a b c P Q hx horder
    hP hQ hdis hQdis hPdis
  exact nearlyRural_or_obstruction_of_large_windmill hw hc le_rfl

private theorem linearDecomposition_of_same_boundary_subgraph {U : Society V E} {n : ℕ}
    {t : Fin n → V} {X : Fin n → Graph V E} (h : S.IsLinearDecomposition t X)
    (hG : U.G ≤ S.G) (hΩ : U.Ω = S.Ω) :
    U.IsLinearDecomposition t (fun i => subgraphInter S.G (X i) U.G) := by
  let Y (i : Fin n) := subgraphInter S.G (X i) U.G
  have hY (i : Fin n) : Y i ≤ U.G := subgraphInter_le_right (h.le_G i) hG
  have hYX (i : Fin n) : Y i ≤ X i := subgraphInter_le_left (h.le_G i) hG
  have allY : ∀ A ∈ range Y, A ≤ U.G := by rintro _ ⟨i, rfl⟩; exact hY i
  have allX : ∀ A ∈ range X, A ≤ S.G := by rintro _ ⟨i, rfl⟩; exact h.le_G i
  refine ⟨h.injective_t, hΩ.symm ▸ h.range_t, hΩ.symm ▸ h.clockwise_t, hY, ?_,
    fun i j hij => (h.edge_disjoint i j hij).mono (hYX i).edgeSet_mono (hYX j).edgeSet_mono,
    ?_, ?_⟩
  · apply (Compatible.of_le_le (subgraphSUnion_le allY) le_rfl).ext
    · rw [vertexSet_subgraphSUnion]
      ext v
      refine ⟨fun hv => (iUnion₂_subset fun A hA => (allY A hA).vertexSet_mono) hv, fun hv => ?_⟩
      have hvX : v ∈ ⋃ A ∈ range X, V(A) := by
        rw [← vertexSet_subgraphSUnion, h.union_eq]
        exact hG.vertexSet_mono hv
      obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := mem_iUnion₂.mp hvX
      exact mem_iUnion₂.mpr ⟨Y i, mem_range_self i, hvi, hv⟩
    · rw [edgeSet_subgraphSUnion allY]
      ext e
      refine ⟨fun he => (iUnion₂_subset fun A hA => (allY A hA).edgeSet_mono) he, fun he => ?_⟩
      have heX : e ∈ ⋃ A ∈ range X, E(A) := by
        rw [← edgeSet_subgraphSUnion allX, h.union_eq]
        exact hG.edgeSet_mono he
      obtain ⟨_, ⟨i, rfl⟩, hei⟩ := mem_iUnion₂.mp heX
      exact mem_iUnion₂.mpr ⟨Y i, mem_range_self i, (edgeSet_subgraphInter (h.le_G i) hG).symm ▸ ⟨hei, he⟩⟩
  · intro i
    exact ⟨h.mem_vertexSet i, U.bar_subset (hΩ.symm ▸ (h.range_t ▸ mem_range_self i))⟩
  · intro i j k hij hjk
    let A := subgraphInter U.G (Y i) (Y k)
    have hAX : A ≤ subgraphInter S.G (X i) (X k) := le_subgraphInter (h.le_G i) (h.le_G k)
      ((subgraphInter_le_left (hY i) (hY k)).trans (hYX i))
      ((subgraphInter_le_right (hY i) (hY k)).trans (hYX k))
    exact le_subgraphInter (h.le_G j) hG (hAX.trans (h.inter_le i j k hij hjk))
      (subgraphInter_le (hY i))

private theorem path_le_of_edges {H P : Graph V E} {a b : V}
    (hH : H ≤ S.G) (hP : IsGraphPathWithEnds S.G P a b) (hne : a ≠ b)
    (hE : E(P) ⊆ E(H)) : P ≤ H := by
  refine (Compatible.of_le_le hP.le hH).le_iff.mpr ⟨?_, hE⟩
  obtain ⟨W, _, hV, hedges⟩ := hP.2
  have hnonempty : W.edges ≠ [] := by
    cases W with
    | nil => exact fun _ => hne rfl
    | cons he _ => simp [GraphWalk.edges]
  intro v hv
  obtain ⟨e, he, w, hlink⟩ := W.exists_isLink_of_mem_support hnonempty
    (show v ∈ {w | w ∈ W.support} from hV ▸ hv)
  have heP : e ∈ E(P) := hedges.symm ▸ (show e ∈ {f | f ∈ W.edges} from he)
  exact ((hH.isLink_iff (hE heP)).mpr (hlink.mono hP.le)).left_mem

/-- When a small set meets every exiting bump, initial segments of the
bumps either produce new bumps between the ordered source blocks or
give a second hub for a fan. The exit ends need no prescribed order. -/
theorem windmill_or_fan_of_exiting_bump_transversal {n q m d k : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hm : 0 < m) (hq : m * (k + (m - 1) * (2 * d)) < q)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hac : ∀ i, a i < c i) (hca : ∀ i j, i < j → c i < a j)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x}))
    {K : Set V} (hK : K ⊆ V(S.G)) (hk : K.ncard ≤ k) (hhit : ∀ i, (V(P i) ∩ K).Nonempty) :
    (∃ (u z v : Fin m → V) (L J : Fin m → Graph V E), IsWindmill S x u z v L J) ∨ HasFan S m := by
  classical
  have hamono : StrictMono a := fun i j hij => (hac i).trans (hca i j hij)
  have hpfirst (i : Fin q) := (hP i).1.1.exists_first_hit (hhit i)
  choose y hy H hHP hH hHK hb using hpfirst
  let G := subgraphSUnion S.G (range H)
  have hHS (i : Fin q) : H i ≤ S.G := (hHP i).trans (hP i).1.1.le
  have allH : ∀ B ∈ range H, B ≤ S.G := by rintro _ ⟨i, rfl⟩; exact hHS i
  have hGS : G ≤ S.G := subgraphSUnion_le allH
  have hHG (i : Fin q) : H i ≤ G := le_subgraphSUnion allH (mem_range_self i)
  have hGQ (i : Fin q) : Disjoint V(G) V(Q i) := by
    refine Set.disjoint_left.mpr fun v hv hvQ => ?_
    rw [vertexSet_subgraphSUnion] at hv
    obtain ⟨_, ⟨j, rfl⟩, hvH⟩ := mem_iUnion₂.mp hv
    exact Set.disjoint_left.mp (hdis j i) ((hHP j).vertexSet_mono hvH) hvQ
  have horig {v : V} (hv : v ∈ V(G)) (hvb : v ∈ S.Ω.bar) (hvK : v ∉ K) :
      ∃ i, v = t (a i) := by
    rw [vertexSet_subgraphSUnion] at hv
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp hv
    rcases (hP i).2 ⟨(hHP i).vertexSet_mono hi, hvb⟩ with h | h
    · exact ⟨i, h⟩
    · exact (hvK (h.symm ▸ (hb i (h ▸ hi)).symm ▸ (hy i).2)).elim
  let B := deleteVertices G K
  have hBS : B ≤ S.G := (deleteVertices_le _ _).trans hGS
  let F := noEdge S.Ω.bar E
  have hFS : F ≤ S.G := noEdge_le_iff.mpr S.bar_subset
  let G' := subgraphUnion S.G B F
  have hG'S : G' ≤ S.G := subgraphUnion_le hBS hFS
  have hG'B : B ≤ G' := le_subgraphUnion_left hBS hFS
  have hE : E(G') = E(B) := by rw [edgeSet_subgraphUnion hBS hFS]; exact union_empty _
  let U : Society V E := ⟨G', S.Ω, S.finite_V.subset hG'S.vertexSet_mono,
    S.finite_E.subset hG'S.edgeSet_mono, subset_union_right⟩
  let Y (i : Fin n) := subgraphInter S.G (X i) G'
  have htU : U.IsLinearDecomposition t Y := linearDecomposition_of_same_boundary_subgraph ht hG'S rfl
  have hdU (i j : Fin n) (hij : i < j) : (V(Y i) ∩ V(Y j)).ncard ≤ d :=
    (ncard_le_ncard (inter_subset_inter inter_subset_left inter_subset_left)
      (S.finite_V.subset (inter_subset_left.trans (ht.le_G i).vertexSet_mono))).trans (hd i j hij)
  rcases ordered_bumps_or_small_transversal (m := m) htU hdU with ⟨C, ho, hCdis⟩ | ⟨D, hDG, hD, hh⟩
  · left
    have hCB (i : Fin m) : (C i).path ≤ B :=
      path_le_of_edges hBS ((C i).bump.1.1.mono hG'S) (C i).bump.1.2.1
        (fun _ he => hE ▸ (C i).bump.1.1.le.edgeSet_mono he)
    have hends (i : Fin m) : ∃ j l, (C i).left = a j ∧ (C i).right = a l := by
      have hL := (hCB i).vertexSet_mono (C i).bump.1.1.left_mem
      have hR := (hCB i).vertexSet_mono (C i).bump.1.1.right_mem
      obtain ⟨j, hj⟩ := horig hL.1 (C i).bump.1.2.2.1 hL.2
      obtain ⟨l, hl⟩ := horig hR.1 (C i).bump.1.2.2.2 hR.2
      exact ⟨j, l, ht.injective_t hj, ht.injective_t hl⟩
    choose j l hj hl using hends
    have hjl (i : Fin m) : j i < l i := hamono.lt_iff_lt.mp (hj i ▸ hl i ▸ (C i).order)
    have hsep (i j : Fin m) (hij : i < j) : (C i).right < (C j).left :=
      ho i j hij _ _ ⟨_, (C i).bump.1.1.right_mem, htU.mem_vertexSet _⟩
        ⟨_, (C j).bump.1.1.left_mem, htU.mem_vertexSet _⟩
    have hjmono : StrictMono j := by
      intro i p hip
      apply hamono.lt_iff_lt.mp
      rw [← hj i, ← hj p]
      exact (C i).order.trans (hsep i p hip)
    have hblock (i : Fin m) : (C i).left < c (j i) ∧ c (j i) < (C i).right :=
      ⟨hj i ▸ hac (j i), hl i ▸ hca _ _ (hjl i)⟩
    refine ⟨fun i => t (C i).left, fun i => t (c (j i)), fun i => t (C i).right,
      fun i => (C i).path, Q ∘ j, hx, ?_, ?_, ?_⟩
    · let A := (List.ofFn fun i => [(C i).left, c (j i), (C i).right]).flatten
      have hA : A.Pairwise (· < ·) := by
        apply List.pairwise_flatten.mpr
        refine ⟨?_, List.pairwise_ofFn.mpr ?_⟩
        · intro L hL
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hL
          simp [(hblock i).1, (hblock i).2, (hblock i).1.trans (hblock i).2]
        · intro i p hip u hu v hv
          have hu' : u ≤ (C i).right := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact (C i).order.le
            · exact (hblock i).2.le
            · exact le_rfl
          have hv' : (C p).left ≤ v := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact le_rfl
            · exact (hblock p).1.le
            · exact (C p).order.le
          exact hu'.trans_lt ((hsep i p hip).trans_le hv')
      simpa only [A, List.map_flatten, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def]
        using clockwise_of_increasing_list ht.clockwise_t hA
    · intro i
      have hd' := (hGQ (j i)).mono_left ((hCB i).trans (deleteVertices_le _ _)).vertexSet_mono
      exact ⟨⟨⟨(C i).bump.1.1.mono hG'S, (C i).bump.1.2⟩, (C i).bump.2⟩,
        fun hxP => Set.disjoint_left.mp hd' hxP (hQ (j i)).2.1.left_mem,
        (hQ (j i)).1, (hQ (j i)).2.1, (hQ (j i)).2.2, hd'⟩
    · intro i p hne
      refine Set.disjoint_left.mpr ?_
      rintro v ⟨hv | hv, hx⟩ ⟨hv' | hv', hx'⟩
      · exact Set.disjoint_left.mp (hCdis hne) hv hv'
      · exact Set.disjoint_left.mp (hGQ (j p)) ((hCB i).vertexSet_mono hv).1 hv'
      · exact Set.disjoint_left.mp (hGQ (j i)) ((hCB p).vertexSet_mono hv').1 hv
      · exact Set.disjoint_left.mp (hQdis (hjmono.injective.ne hne)) ⟨hv, hx⟩ ⟨hv', hx'⟩
  · right
    let Z := K ∪ D
    have hZ : Z ⊆ V(S.G) := union_subset hK (hDG.trans hG'S.vertexSet_mono)
    have hZcard : Z.ncard ≤ k + (m - 1) * (2 * d) :=
      (ncard_union_le _ _).trans (Nat.add_le_add hk hD)
    have ext (i : Fin q) : ∃ w ∈ Z, ∃ L, L ≤ H i ∧
        IsGraphPathWithEnds S.G L (t (a i)) w ∧ V(L) ∩ Z = {w} := by
      obtain ⟨w, hw, L, hL, hp, hZ', _⟩ := (hH i).exists_first_hit
        (show (V(H i) ∩ Z).Nonempty from ⟨y i, (hH i).right_mem, Or.inl (hy i).2⟩)
      exact ⟨w, hw.2, L, hL, hp.mono (hHS i), hZ'⟩
    choose w hw L hLH hL hLZ using ext
    let I := (Finset.univ : Finset (Fin q)).filter fun i => t (a i) ∉ Z
    have hbad : ((Finset.univ : Finset (Fin q)).filter fun i => t (a i) ∈ Z).card ≤ Z.ncard := by
      let J := (Finset.univ : Finset (Fin q)).filter fun i => t (a i) ∈ Z
      let f (i : Fin q) := t (a i)
      have hsub : (↑(J.image f) : Set V) ⊆ Z := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      have hcount := ncard_le_ncard hsub (S.finite_V.subset hZ)
      rw [ncard_coe_finset, Finset.card_image_of_injective _ (show Function.Injective f from
        ht.injective_t.comp hamono.injective)] at hcount
      exact hcount
    have hI : (m - 1) * Z.ncard < I.card := by
      have hsum : I.card + ((Finset.univ : Finset (Fin q)).filter fun i => t (a i) ∈ Z).card = q := by
        simpa only [I, Finset.card_univ, Fintype.card_fin, add_comm] using
          ((Finset.univ : Finset (Fin q)).card_filter_add_card_filter_not (fun i => t (a i) ∈ Z))
      have hlt : m * Z.ncard < q := (Nat.mul_le_mul_left _ hZcard).trans_lt hq
      rw [show m = (m - 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at hlt
      omega
    let hfin := S.finite_V.subset hZ
    have hmaps (i : Fin q) (_ : i ∈ I) : w i ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (hw i)
    obtain ⟨z, _, hz⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
      (by simpa only [← ncard_coe_finset, Finite.coe_toFinset, mul_comm] using hI)
    let J := I.filter fun i => w i = z
    have hJ : m ≤ J.card := by change m - 1 < J.card at hz; omega
    let f := J.orderEmbOfCardLe hJ
    have hf (i : Fin m) : t (a (f i)) ∉ Z ∧ w (f i) = z := by
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp (J.orderEmbOfCardLe_mem hJ i)
      exact ⟨(Finset.mem_filter.mp hi).2, he⟩
    have hLG (i : Fin q) : L i ≤ G := (hLH i).trans (hHG i)
    have hzG : z ∈ V(G) :=
      (hf ⟨0, hm⟩).2 ▸ (hLG _).vertexSet_mono (hL _).right_mem
    have hzx : z ≠ x := fun he =>
      Set.disjoint_left.mp (hGQ (f ⟨0, hm⟩)) hzG (he.symm ▸ (hQ _).2.1.left_mem)
    have hLbar (i : Fin q) :
        V(L i) ∩ S.Ω.bar ⊆ {w i, t (a i)} := by
      rintro v ⟨hv, hvb⟩
      by_cases hvZ : v ∈ Z
      · exact Or.inl (mem_singleton_iff.mp ((hLZ i) ▸ ⟨hv, hvZ⟩))
      have hvH := (hLH i).vertexSet_mono hv
      rcases (hP i).2 ⟨(hHP i).vertexSet_mono hvH, hvb⟩ with he | he
      · exact Or.inr he
      · exact (hvZ (Or.inl (he.symm ▸ (hb i (he ▸ hvH)).symm ▸ (hy i).2))).elim
    have hdisL : Pairwise fun i j : Fin m => Disjoint (V(L (f i)) \ {z}) (V(L (f j)) \ {z}) := by
      intro i j hne
      refine Set.disjoint_left.mpr fun v ⟨hvi, hvz⟩ ⟨hvj, _⟩ => ?_
      have pre (i : Fin m) (hi : v ∈ V(L (f i))) :
          ∃ F, IsGraphPathWithEnds B F (t (a (f i))) v ∧ Disjoint V(F) Z ∧
            V(F) ∩ S.Ω.bar ⊆ {t (a (f i))} := by
        obtain ⟨F, _, hF, _, hp, hp', _, hmeet, _⟩ := (hL (f i)).exists_split_at hi
        have hz' : z ∉ V(F) := by
          intro hzF
          exact hvz (mem_singleton_iff.mp (hmeet ▸ ⟨hzF, (hf i).2 ▸ hp'.right_mem⟩)).symm
        have hFZ : Disjoint V(F) Z := Set.disjoint_left.mpr fun u hu huZ => by
          have hui : u ∈ V(L (f i)) ∩ Z := ⟨hF.vertexSet_mono hu, huZ⟩
          have he := mem_singleton_iff.mp (hLZ (f i) ▸ hui)
          exact hz' ((he.trans (hf i).2) ▸ hu)
        have hFG : F ≤ G := hF.trans (hLG _)
        have hFB : F ≤ B := by
          refine ⟨fun u hu => ⟨hFG.vertexSet_mono hu, fun h => Set.disjoint_left.mp hFZ hu (Or.inl h)⟩, ?_⟩
          intro e u w he
          exact (deleteVertices_isLink _ _).mpr ⟨he.mono hFG,
            fun h => Set.disjoint_left.mp hFZ he.left_mem (Or.inl h),
            fun h => Set.disjoint_left.mp hFZ he.right_mem (Or.inl h)⟩
        refine ⟨F, ⟨hFB, hp.2⟩, hFZ, ?_⟩
        rintro u ⟨hu, hub⟩
        exact ((hLbar (f i)) ⟨hF.vertexSet_mono hu, hub⟩).resolve_left
          (fun he => hz' ((he.trans (hf i).2) ▸ hu))
      obtain ⟨F, hF, hFZ, hFbar⟩ := pre i hvi
      obtain ⟨H, hH, hHZ, hHbar⟩ := pre j hvj
      obtain ⟨Wi, _, hVi, _⟩ := hF.2
      obtain ⟨Wj, _, hVj, _⟩ := hH.2
      obtain ⟨Wi', hWi', _⟩ := exists_walk_up_of_le hF.le Wi
      obtain ⟨Wj', hWj', _⟩ := exists_walk_up_of_le hH.le Wj
      obtain ⟨A, hA, hAV, _⟩ := exists_isGraphPathWithEnds_of_walk (Wi'.append Wj'.reverse)
      have hAV' : V(A) ⊆ V(F) ∪ V(H) := by
        intro u hu
        have hm : u ∈ (Wi'.append Wj'.reverse).support := hAV hu
        rw [GraphWalk.mem_support_append, hWi', GraphWalk.support_reverse, hWj', List.mem_reverse] at hm
        exact hm.elim (fun h => Or.inl (hVi.symm ▸ (show u ∈ {v | v ∈ Wi.support} from h)))
          (fun h => Or.inr (hVj.symm ▸ (show u ∈ {v | v ∈ Wj.support} from h)))
      have hAb : IsBump U A (t (a (f i))) (t (a (f j))) :=
        ⟨⟨hA.mono hG'B, (ht.injective_t.comp (hamono.injective.comp f.injective)).ne hne,
          ht.range_t ▸ mem_range_self _, ht.range_t ▸ mem_range_self _⟩, by
          rintro u ⟨hu, hub⟩
          exact (hAV' hu).elim (fun hu => Or.inl (hFbar ⟨hu, hub⟩))
            (fun hu => Or.inr (hHbar ⟨hu, hub⟩))⟩
      obtain ⟨u, hu, huD⟩ := hh A _ _ hAb
      exact (hAV' hu).elim (fun h => Set.disjoint_left.mp hFZ h (Or.inr huD))
        (fun h => Set.disjoint_left.mp hHZ h (Or.inr huD))
    refine ⟨x, z, t ∘ c ∘ f, t ∘ a ∘ f, Q ∘ f, L ∘ f, hzx.symm, ?_, ?_, ?_⟩
    · intro u hu
      have ex (i : Fin m) : ∃ b : Fin n, t b = u i ∧ a (f i) ≤ b ∧ b ≤ c (f i) := by
        rcases hu i with h | h
        · exact ⟨c (f i), h.symm, (hac _).le, le_rfl⟩
        · exact ⟨a (f i), h.symm, le_rfl, (hac _).le⟩
      choose b hb hlo hhi using ex
      have hbmono : StrictMono b := fun i j hij =>
        (hhi i).trans_lt ((hca _ _ (f.strictMono hij)).trans_le (hlo j))
      simpa only [Function.comp_def, hb] using clockwise_sublist_of_strictMono ht.clockwise_t hbmono
    · intro i
      have hQz : z ∉ V(Q (f i)) := fun hz => Set.disjoint_left.mp (hGQ _) hzG hz
      have hLx : x ∉ V(L (f i)) := fun h =>
        Set.disjoint_left.mp (hGQ _) ((hLG _).vertexSet_mono h) (hQ (f i)).2.1.left_mem
      refine ⟨(hQ _).2.1, (hf i).2 ▸ (hL _).symm, ?_, ?_, (hQ _).2.2, (hf i).2 ▸ hLbar (f i), ?_, ?_⟩
      · rintro u ⟨hu, hux⟩
        exact ⟨(hQ _).2.1.le.vertexSet_mono hu, fun h => h.elim hux (fun he => hQz (he ▸ hu))⟩
      · rintro u ⟨hu, huz⟩
        exact ⟨(hL _).le.vertexSet_mono hu, fun h => h.elim (fun he => hLx (he ▸ hu)) huz⟩
      · exact fun h => h.elim (hQ _).1 (fun he => hQz (he ▸ (hQ _).2.1.right_mem))
      · intro h
        rcases h with hx' | hz'
        · exact hLx (hx' ▸ (hL (f i)).left_mem)
        · have he : t (a (f i)) = w (f i) := hz'.trans (hf i).2.symm
          exact (hf i).1 (he.symm ▸ hw _)
    · intro i j hne
      refine Set.disjoint_left.mpr ?_
      rintro u ⟨hu | hu, hn⟩ ⟨hu' | hu', hn'⟩
      · exact Set.disjoint_left.mp (hQdis (f.injective.ne hne)) ⟨hu, fun h => hn (Or.inl h)⟩
          ⟨hu', fun h => hn' (Or.inl h)⟩
      · exact Set.disjoint_left.mp (hGQ _) ((hLG _).vertexSet_mono hu') hu
      · exact Set.disjoint_left.mp (hGQ _) ((hLG _).vertexSet_mono hu) hu'
      · exact Set.disjoint_left.mp (hdisL hne) ⟨hu, fun h => hn (Or.inr h)⟩
          ⟨hu', fun h => hn' (Or.inr h)⟩

private theorem clockwise_rev_of_first_hits {Ω Ψ : CyclicPerm V} {L : List V}
    (hbar : Ψ.bar = Ω.bar)
    (hswap : ∀ {Y : Set V} {x y : V}, x ∈ Ω.bar → x ∈ Y →
      Ω.FirstHitIn Y x y → Ψ.FirstHitIn Y y x)
    (h : Ω.IsClockwiseSeq L) : Ψ.IsClockwiseSeq L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, fun w hw => hbar.symm ▸ h.2.1 w (List.mem_reverse.mp hw), ?_⟩
  intro i hi
  have hin : i < L.length := by simpa using hi
  let j := L.length - 1 - i
  let k := L.length - 1 - (i + 1) % L.length
  have hj : j < L.length := by dsimp [j]; omega
  have hk : k < L.length := by
    have := Nat.mod_lt (i + 1) (by omega : 0 < L.length)
    dsimp [k]
    omega
  have he : (k + 1) % L.length = j := by
    by_cases hnext : i + 1 < L.length
    · simp only [k, j, Nat.mod_eq_of_lt hnext]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hi' : i + 1 = L.length := by omega
      rw [show j = 0 by dsimp [j]; omega, show k + 1 = L.length by simp [k, hi']; omega,
        Nat.mod_self]
  have hnext : Ω.FirstHitIn {v | v ∈ L} L[k] L[j] := by simpa only [he] using h.2.2 k hk
  have hr := hswap (h.2.1 _ (List.getElem_mem hk)) (List.getElem_mem hk) hnext
  simpa only [List.length_reverse, List.getElem_reverse, List.mem_reverse, j, k] using hr

private theorem ofFn_fin_rev {α : Type*} {n : ℕ} (a : Fin n → α) :
    List.ofFn (a ∘ Fin.rev) = (List.ofFn a).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_ofFn, List.getElem_reverse, Fin.rev]
    congr 1
    apply Fin.ext
    simp only
    omega

/-- The bump transversal construction also works when the spoke precedes
its local bump foot in each boundary interval. -/
theorem windmill_or_fan_of_leftward_bump_transversal {n q m d k : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hm : 0 < m) (hq : m * (k + (m - 1) * (2 * d)) < q)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hca : ∀ i, c i < a i) (hac : ∀ i j, i < j → a i < c j)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x}))
    {K : Set V} (hK : K ⊆ V(S.G)) (hk : K.ncard ≤ k) (hhit : ∀ i, (V(P i) ∩ K).Nonempty) :
    (∃ (u z v : Fin m → V) (L J : Fin m → Graph V E), IsWindmill S x u z v L J) ∨ HasFan S m := by
  let U : Society V E := { S with Ω := S.Ω.reverse }
  let t' := t ∘ (Fin.rev : Fin n → Fin n)
  let X' := X ∘ (Fin.rev : Fin n → Fin n)
  have ht' : U.IsLinearDecomposition t' X' := by
    refine ⟨ht.injective_t.comp Fin.rev_injective, (Fin.rev_surjective.range_comp t).trans ht.range_t, ?_,
      fun i => ht.le_G i.rev, ?_, ?_, fun i => ht.mem_vertexSet i.rev, ?_⟩
    · rw [show List.ofFn t' = _ from ofFn_fin_rev t]
      exact clockwise_rev_of_first_hits (Ω := S.Ω) (Ψ := U.Ω)
        rfl GraphMinor.GM14.firstHitIn_reverse_of_firstHitIn ht.clockwise_t
    · change subgraphSUnion S.G (range (X ∘ Fin.rev)) = S.G
      rw [Fin.rev_surjective.range_comp, ht.union_eq]
    · intro i j hij
      exact (ht.edge_disjoint _ _ (Fin.rev_lt_rev.mpr hij)).symm
    · intro i j l hij hjl
      change subgraphInter S.G (X i.rev) (X l.rev) ≤ X j.rev
      rw [subgraphInter_comm (ht.le_G i.rev) (ht.le_G l.rev)]
      exact ht.inter_le _ _ _ (Fin.rev_le_rev.mpr hjl) (Fin.rev_le_rev.mpr hij)
  have hd' : ∀ i j : Fin n, i < j → (V(X' i) ∩ V(X' j)).ncard ≤ d := by
    intro i j hij
    change (V(X i.rev) ∩ V(X j.rev)).ncard ≤ d
    rw [inter_comm]
    exact hd _ _ (Fin.rev_lt_rev.mpr hij)
  let a' (i : Fin q) := (a i.rev).rev
  let b' (i : Fin q) := (b i.rev).rev
  let c' (i : Fin q) := (c i.rev).rev
  have ea (i : Fin q) : t' (a' i) = t (a i.rev) := by simp [a', t']
  have eb (i : Fin q) : t' (b' i) = t (b i.rev) := by simp [b', t']
  have ec (i : Fin q) : t' (c' i) = t (c i.rev) := by simp [c', t']
  rcases windmill_or_fan_of_exiting_bump_transversal ht' hd' hm hq a' b' c'
    (P ∘ Fin.rev) (Q ∘ Fin.rev) hx (fun i => Fin.rev_lt_rev.mpr (hca i.rev))
    (fun i j hij => Fin.rev_lt_rev.mpr (hac _ _ (Fin.rev_lt_rev.mpr hij)))
    (fun i => by rw [ea, eb]; exact hP i.rev)
    (fun i => by rw [ec]; exact hQ i.rev) (fun i j => hdis i.rev j.rev)
    (fun _ _ h => hQdis (Fin.rev_injective.ne h)) hK hk (fun i => hhit i.rev) with
    ⟨u, v, w, L, J, hw⟩ | ⟨u, v, a, b, P', Q', hf⟩
  · let e : Fin m → Fin m := Fin.rev
    refine Or.inl ⟨w ∘ e, v ∘ e, u ∘ e, L ∘ e, J ∘ e, hw.1, ?_, ?_, fun _ _ h =>
      hw.2.2.2 (Fin.rev_injective.ne h)⟩
    · have ho := clockwise_rev_of_first_hits (Ω := S.Ω.reverse) (Ψ := S.Ω)
        rfl (fun hv hy h => GraphMinor.GM14.firstHitIn_of_firstHitIn_reverse hv hy h) hw.2.1
      rw [List.reverse_flatten, List.map_ofFn, ← ofFn_fin_rev] at ho
      exact ho
    · intro i
      have hp := hw.2.2.1 (e i)
      have hb : IsBump S (L (e i)) (u (e i)) (w (e i)) := hp.1
      exact ⟨⟨hb.1.symm S, pair_comm _ _ ▸ hb.2⟩, hp.2⟩
  · let e : Fin m → Fin m := Fin.rev
    refine Or.inr ⟨u, v, a ∘ e, b ∘ e, P' ∘ e, Q' ∘ e, hf.1, ?_,
      fun i => hf.2.2.1 (e i), fun _ _ h => hf.2.2.2 (Fin.rev_injective.ne h)⟩
    intro c hc
    have h' (i : Fin m) : (c ∘ e) i = a i ∨ (c ∘ e) i = b i := by
      simpa only [Function.comp_apply, e, Fin.rev_rev] using hc (e i)
    have ho := clockwise_rev_of_first_hits (Ω := S.Ω.reverse) (Ψ := S.Ω)
      rfl (fun hv hy h => GraphMinor.GM14.firstHitIn_of_firstHitIn_reverse hv hy h) (hf.2.1 (c ∘ e) h')
    simpa only [e, ofFn_fin_rev, List.reverse_reverse] using ho

private theorem classify_large_interior_fan {y z : V}
    {u v : Fin 102 → V} {L J : Fin 102 → Graph V E}
    (hc : S.IsKConnected 6) (hf : IsFan S y z u v L J)
    (hy : y ∉ S.Ω.bar) (hz : z ∉ S.Ω.bar) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  by_cases hcross : ∃ A B, ((S.deleteBarVertex y).deleteBarVertex z).IsCross A B
  · exact Or.inr (Or.inl (hasTurtle_of_large_interior_fan_of_cross_avoiding_hubs
      hf (by decide) hy hz hcross))
  have hyG := (hf.2.2.1 0).1.le.vertexSet_mono (hf.2.2.1 0).1.left_mem
  have hzG := (hf.2.2.1 0).2.1.le.vertexSet_mono (hf.2.2.1 0).2.1.left_mem
  have hr := rural_of_no_cross (connected_after_deleting_vertex
    (show z ∈ V((S.deleteBarVertex y).G) from ⟨hzG, hf.1.symm⟩)
    (connected_after_deleting_vertex hyG hc)) hcross
  exact (nearlyRural_or_turtle_of_large_interior_fan hf hc le_rfl hy hz hr).imp id Or.inl

/-- Either hub placement of a large fan gives the classification in a
nested society. -/
theorem nearlyRural_or_obstruction_of_large_nested_fan {s : ℕ} {x y : V}
    {u v : Fin 102 → V} {P Q : Fin 102 → Graph V E} (hs : 8 ≤ s) (hn : IsNestedSociety S s)
    (hc : S.IsKConnected 6) (h : IsFan S x y u v P Q) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  by_cases hx : x ∈ S.Ω.bar
  · exact nearlyRural_or_obstruction_of_large_boundary_hub_fan hs (by decide)
      (fun j hj => hc j (by omega)) hn h (Or.inl hx)
  by_cases hy : y ∈ S.Ω.bar
  · exact nearlyRural_or_obstruction_of_large_boundary_hub_fan hs (by decide)
      (fun j hj => hc j (by omega)) hn h (Or.inr hy)
  exact classify_large_interior_fan hc h hx hy

/-- The transversal construction for a 6-connected society classifies
the windmill and interior-hub fan outcomes. A boundary hub gives the
boundary-fan alternative with the same number of blades. -/
theorem classification_or_boundary_fan_of_exiting_bump_transversal {n q d k : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hc : S.IsKConnected 6) (hq : 102 * (k + 101 * (2 * d)) < q)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hac : ∀ i, a i < c i) (hca : ∀ i j, i < j → c i < a j)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x}))
    {K : Set V} (hK : K ⊆ V(S.G)) (hk : K.ncard ≤ k) (hhit : ∀ i, (V(P i) ∩ K).Nonempty) :
    (IsNearlyRural S ∨ HasSocietyObstruction S) ∨
      ∃ (y z : V) (u v : Fin 102 → V) (L J : Fin 102 → Graph V E),
        IsFan S y z u v L J ∧ (y ∈ S.Ω.bar ∨ z ∈ S.Ω.bar) := by
  rcases windmill_or_fan_of_exiting_bump_transversal ht hd (m := 102) (by decide) hq
      a b c P Q hx hac hca hP hQ hdis hQdis hK hk hhit with hw | hf
  · obtain ⟨u, z, v, L, J, hw⟩ := hw
    exact Or.inl (nearlyRural_or_obstruction_of_large_windmill hw (fun j hj => hc j (by omega)) (by decide))
  obtain ⟨y, z, u, v, L, J, hf⟩ := hf
  by_cases hy : y ∈ S.Ω.bar
  · exact Or.inr ⟨y, z, u, v, L, J, hf, Or.inl hy⟩
  by_cases hz : z ∈ S.Ω.bar
  · exact Or.inr ⟨y, z, u, v, L, J, hf, Or.inr hz⟩
  exact Or.inl (classify_large_interior_fan hc hf hy hz)

/-- For ordered source blocks and cyclic triples, the unresolved output
after both packing arguments is a family of disjoint backwards exits. -/
theorem classification_or_boundary_fan_or_backward_exits {n q p d : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hc : S.IsKConnected 6) (hq : 102 * ((p + 34 * d + 101) * (2 * d)) < q)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hac : ∀ i, a i < c i) (hca : ∀ i j, i < j → c i < a j)
    (hclock : ∀ i, S.Ω.IsClockwise3 (t (a i)) (t (c i)) (t (b i)))
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x})) :
    (IsNearlyRural S ∨ HasSocietyObstruction S) ∨
      (∃ (y z : V) (u v : Fin 102 → V) (L J : Fin 102 → Graph V E),
        IsFan S y z u v L J ∧ (y ∈ S.Ω.bar ∨ z ∈ S.Ω.bar)) ∨
      ∃ g : Fin p ↪o Fin q,
        (∀ i, b (g i) < a (g i)) ∧ Pairwise fun i j => Disjoint V(P (g i)) V(P (g j)) := by
  classical
  let m := p + 34 * d + 1
  rcases ordered_exits_or_small_transversal (m := m) ht hd a b P hP with
    ⟨g, hg, hgo, hPg⟩ | ⟨Z, hZ, hZcard, hhit⟩
  · have hamono : StrictMono a := fun i j hij => (hac i).trans (hca i j hij)
    have gmono : StrictMono g := by
      intro i j hij
      exact hamono.lt_iff_lt.mp (hgo i j hij _ _ ⟨_, (hP (g i)).1.1.left_mem, ht.mem_vertexSet _⟩
        ⟨_, (hP (g j)).1.1.left_mem, ht.mem_vertexSet _⟩)
    let I := (Finset.univ : Finset (Fin m)).filter fun i => c (g i) < b (g i)
    by_cases hI : 34 * d < I.card
    · left
      let f := I.orderEmbOfCardLe (le_rfl : I.card ≤ I.card)
      let e := g ∘ f
      exact nearlyRural_or_obstruction_of_disjoint_spokes_between_bump_ends ht hd
        (fun j hj => hc j (by omega)) hI (a ∘ e) (b ∘ e) (c ∘ e) (P ∘ e) (Q ∘ e) hx
        (fun i => ⟨hac (e i), (Finset.mem_filter.mp (I.orderEmbOfCardLe_mem le_rfl i)).2⟩)
        (fun i => ⟨hP (e i), fun h => Set.disjoint_left.mp (hdis _ _) h (hQ (e i)).2.1.left_mem⟩)
        (fun i => hQ (e i)) (fun i j => hdis (e i) (e j))
        (fun _ _ h => hQdis ((hg.comp f.injective).ne h))
        (fun _ _ h => hPg (f.injective.ne h))
    · right
      right
      let J := (Finset.univ : Finset (Fin m)) \ I
      have hJ : p ≤ J.card := by
        simp only [J, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, m]
        omega
      let f := J.orderEmbOfCardLe hJ
      refine ⟨f.trans (OrderEmbedding.ofStrictMono g gmono), ?_, fun _ _ h => hPg (f.injective.ne h)⟩
      intro i
      let j := g (f i)
      have hcb : ¬ c j < b j := fun h => (Finset.mem_sdiff.mp (J.orderEmbOfCardLe_mem hJ i)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne : a j ≠ b j := fun h => (hP j).1.2.1 (congrArg t h)
      have hr := S.Ω.isClockwise3_iff.mp (hclock j)
      have hmem : t (c j) ∈ S.Ω.interval (t (a j)) (t (b j)) :=
        ⟨⟨hr.2.2.2.2.1, fun h => h.elim hr.1.symm hr.2.2.1⟩, hclock j⟩
      exact (lt_or_gt_of_ne hne).resolve_left (fun h =>
        hcb ((mem_interval_iff_indices ht.clockwise_t h).mp hmem).2)
  · have hq' : 102 * ((m - 1) * (2 * d) + 101 * (2 * d)) < q := by
      rw [← add_mul, show m - 1 + 101 = p + 34 * d + 101 by dsimp [m]]
      exact hq
    exact (classification_or_boundary_fan_of_exiting_bump_transversal ht hd hc hq'
      a b c P Q hx hac hca hP hQ hdis hQdis hZ hZcard hhit).imp id Or.inl

/-- In a nested society the boundary-hub fan outcome also gives the classification. -/
theorem classification_or_backward_exits {s n q p d : ℕ} {x : V}
    (hs : 8 ≤ s) (hn : IsNestedSociety S s)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hc : S.IsKConnected 6) (hq : 102 * ((p + 34 * d + 101) * (2 * d)) < q)
    (a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hac : ∀ i, a i < c i) (hca : ∀ i j, i < j → c i < a j)
    (hclock : ∀ i, S.Ω.IsClockwise3 (t (a i)) (t (c i)) (t (b i)))
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ i, t (c i) ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQdis : Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x})) :
    (IsNearlyRural S ∨ HasSocietyObstruction S) ∨
      ∃ g : Fin p ↪o Fin q,
        (∀ i, b (g i) < a (g i)) ∧ Pairwise fun i j => Disjoint V(P (g i)) V(P (g j)) := by
  rcases classification_or_boundary_fan_or_backward_exits ht hd hc hq
      a b c P Q hx hac hca hclock hP hQ hdis hQdis with h | hf | hb
  · exact Or.inl h
  · obtain ⟨y, z, u, v, L, J, hf, hhub⟩ := hf
    exact Or.inl (nearlyRural_or_obstruction_of_large_boundary_hub_fan hs (by decide)
      (fun j hj => hc j (by omega)) hn hf hhub)
  · exact Or.inr hb

/-- Two inward choices can share the same outer exit. The choice on the
right is used for the bump transversal, and either choice can be used in
the packing, where disjointness must survive the switch. -/
theorem windmill_or_fan_of_ordered_exit_choices {n q d : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q)
    (a c : Bool → Fin q → Fin n) (b : Fin q → Fin n)
    (P Q : Bool → Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hside : ∀ i, c false i < a false i ∧ a true i < c true i)
    (horder : ∀ i j, i < j → c true i < a true j)
    (hexit : ∀ i, b i < c false i ∨ c true i < b i)
    (hP : ∀ ε i, IsBump S (P ε i) (t (a ε i)) (t (b i)))
    (hQ : ∀ ε i, t (c ε i) ≠ x ∧ IsGraphPathWithEnds S.G (Q ε i) x (t (c ε i)) ∧
      V(Q ε i) ∩ S.Ω.bar ⊆ {x, t (c ε i)})
    (hdis : ∀ ε δ i j, Disjoint V(P ε i) V(Q δ j))
    (htransfer : ∀ i j, i ≠ j → Disjoint V(P true i) V(P true j) →
      ∀ ε δ, Disjoint V(P ε i) V(P δ j))
    (hQdis : ∀ i j, i ≠ j → ∀ ε δ, Disjoint (V(Q ε i) \ {x}) (V(Q δ j) \ {x})) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (u z v : Fin m → V) (L J : Fin m → Graph V E),
      IsWindmill S x u z v L J) ∨ HasFan S 102 := by
  let m := 34 * d + 1
  rcases ordered_exits_or_small_transversal (m := m) ht hd (a true) b (P true) (hP true) with
    ⟨g, hg, _, hPg⟩ | ⟨Z, hZ, hZcard, hhit⟩
  · let e (i : Fin q) : Bool := if c true i < b i then true else false
    have aligned (i : Fin q) : min (a (e i) i) (b i) < c (e i) i ∧
        c (e i) i < max (a (e i) i) (b i) := by
      by_cases h : c true i < b i
      · have h' := (hside i).2.trans h
        simpa [e, h, min_eq_left h'.le, max_eq_right h'.le] using And.intro (hside i).2 h
      · have h' := (hexit i).resolve_right h
        have hb := h'.trans (hside i).1
        simpa [e, h, min_eq_right hb.le, max_eq_left hb.le] using And.intro h' (hside i).1
    have bump (i : Fin q) : IsBump S (P (e i) i) (t (min (a (e i) i) (b i))) (t (max (a (e i) i) (b i))) := by
      rcases le_total (a (e i) i) (b i) with h | h
      · simpa only [min_eq_left h, max_eq_right h] using hP (e i) i
      · simpa only [min_eq_right h, max_eq_left h] using
          (show IsBump S (P (e i) i) (t (b i)) (t (a (e i) i)) from
            ⟨(hP (e i) i).1.symm S, by simpa only [pair_comm] using (hP (e i) i).2⟩)
    obtain ⟨_, hw⟩ := windmill_of_disjoint_spokes_between_bump_ends ht hd (Nat.lt_succ_self _)
      (fun i => min (a (e (g i)) (g i)) (b (g i))) (fun i => max (a (e (g i)) (g i)) (b (g i)))
      (fun i => c (e (g i)) (g i)) (fun i => P (e (g i)) (g i)) (fun i => Q (e (g i)) (g i)) hx
      (fun i => aligned (g i)) (fun i => ⟨bump (g i), fun h =>
        Set.disjoint_left.mp (hdis (e (g i)) true (g i) (g i)) h (hQ true (g i)).2.1.left_mem⟩)
      (fun i => hQ (e (g i)) (g i)) (fun i j => hdis (e (g i)) (e (g j)) (g i) (g j))
      (fun i j h => hQdis _ _ (hg.ne h) (e (g i)) (e (g j)))
      (fun i j h => htransfer _ _ (hg.ne h) (hPg h) _ _)
    exact Or.inl ⟨18, le_rfl, _, _, _, _, _, hw⟩
  · have hq' : 102 * ((m - 1) * (2 * d) + 101 * (2 * d)) < q := by
      rw [← add_mul, show m - 1 = 34 * d by simp [m]]
      exact hq
    rcases windmill_or_fan_of_exiting_bump_transversal ht hd (m := 102) (by decide) hq'
        (a true) b (c true) (P true) (Q true) hx (fun i => (hside i).2) horder (hP true) (hQ true)
        (hdis true true) (fun i j h => hQdis i j h true true) hZ hZcard hhit with
      ⟨u, z, v, L, J, hw⟩ | hf
    · exact Or.inl ⟨102, by decide, u, z, v, L, J, hw⟩
    · exact Or.inr hf

/-- Spokes on both sides of each source bracket the exits in either
direction. If the bumps have a small transversal, the right spokes
suffice for the windmill or fan construction. -/
theorem windmill_or_fan_of_two_sided_exits {n q d : ℕ} {x : V}
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q)
    (a b : Fin q → Fin n) (c : Bool → Fin q → Fin n)
    (P : Fin q → Graph V E) (Q : Bool → Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hside : ∀ i, c false i < a i ∧ a i < c true i)
    (horder : ∀ i j, i < j → c true i < a j)
    (hexit : ∀ i, b i < c false i ∨ c true i < b i)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ ε i, t (c ε i) ≠ x ∧ IsGraphPathWithEnds S.G (Q ε i) x (t (c ε i)) ∧
      V(Q ε i) ∩ S.Ω.bar ⊆ {x, t (c ε i)})
    (hdis : ∀ ε i j, Disjoint V(P i) V(Q ε j))
    (hQdis : ∀ i j, i ≠ j → ∀ ε δ, Disjoint (V(Q ε i) \ {x}) (V(Q δ j) \ {x})) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (u z v : Fin m → V) (L J : Fin m → Graph V E),
      IsWindmill S x u z v L J) ∨ HasFan S 102 := by
  exact windmill_or_fan_of_ordered_exit_choices ht hd hq (fun _ => a) c b (fun _ => P) Q hx
    hside horder hexit (fun _ => hP) hQ (fun _ => hdis) (fun _ _ _ h _ _ => h) hQdis

/-- The large configuration from two-sided exits gives near-rurality or
an obstruction in the nested society. -/
theorem nearlyRural_or_obstruction_of_two_sided_exits {s n q d : ℕ} {x : V}
    (hs : 8 ≤ s) (hn : IsNestedSociety S s)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hc : S.IsKConnected 6) (hq : 102 * ((34 * d + 101) * (2 * d)) < q)
    (a b : Fin q → Fin n) (c : Bool → Fin q → Fin n)
    (P : Fin q → Graph V E) (Q : Bool → Fin q → Graph V E) (hx : x ∈ V(S.G))
    (hside : ∀ i, c false i < a i ∧ a i < c true i)
    (horder : ∀ i j, i < j → c true i < a j)
    (hexit : ∀ i, b i < c false i ∨ c true i < b i)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ ε i, t (c ε i) ≠ x ∧ IsGraphPathWithEnds S.G (Q ε i) x (t (c ε i)) ∧
      V(Q ε i) ∩ S.Ω.bar ⊆ {x, t (c ε i)})
    (hdis : ∀ ε i j, Disjoint V(P i) V(Q ε j))
    (hQdis : ∀ i j, i ≠ j → ∀ ε δ, Disjoint (V(Q ε i) \ {x}) (V(Q δ j) \ {x})) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  rcases windmill_or_fan_of_two_sided_exits ht hd hq a b c P Q hx hside horder hexit hP hQ hdis hQdis with
    ⟨_, hm, _, _, _, _, _, hw⟩ | ⟨_, _, _, _, _, _, hf⟩
  · exact nearlyRural_or_obstruction_of_large_windmill hw (fun j hj => hc j (by omega)) hm
  · exact nearlyRural_or_obstruction_of_large_nested_fan hs hn hc hf

private theorem exists_cross_of_society_obstruction (h : HasSocietyObstruction S) :
    ∃ P Q, S.IsCross P Q := by
  rcases h with h | h | h | h
  · obtain ⟨u, v, P, L, Z, a, b, Q, ho, hP, hQ, _, hd, _⟩ := h
    exact ⟨P 0, P 1, hd, u 0, v 0, u 1, v 1, hP.1, hQ.1, Or.inl (ho.sublist (by simp))⟩
  · obtain ⟨u, v, P, ho, hp, hd⟩ := h
    exact ⟨P 0, P 1, hd (by decide), u 0, v 0, u 1, v 1, (hp 0).1, (hp 1).1, Or.inl
      (ho.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))⟩
  · obtain ⟨u, v, P, ho, hp, hd⟩ := h
    have hdis : Disjoint V(P 0) V(P 2) := Set.disjoint_left.mpr fun w hw hw' => by
      have h := (hd 0 2 (by decide) w ⟨hw, hw'⟩).2.2
      have hn : ¬ (((0 : Fin 4) = 1 ∧ (2 : Fin 4) = 3) ∨
          ((0 : Fin 4) = 3 ∧ (2 : Fin 4) = 1)) := by decide
      exact hn h
    refine ⟨P 0, P 2, hdis, u 0, v 0, u 2, v 2, (hp 0).1, (hp 2).1, Or.inl ?_⟩
    rcases ho with h | h | ⟨_, h⟩ <;> exact h.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · obtain ⟨Ω, u, v, P, _, _, _, he, ho, hp, hd, _⟩ := h
    have hcross : Ω.Crosses (u 0) (v 0) (u 1) (v 1) := Or.inl (ho.sublist (by simp))
    refine ⟨P 0, P 1, hd (by decide), u 0, v 0, u 1, v 1, (hp 0).1, (hp 1).1, ?_⟩
    rcases he with rfl | rfl
    · exact hcross
    · exact (GraphMinor.GM14.crosses_reverse_iff S.Ω).mp hcross

private def backwardBumpForward {q : ℕ} : Option (Fin (3 * q)) → Option (Fin (3 * q)) → Prop
  | some a, some b => a.val % 3 = 0 ∧ b.val = a.val + 1
  | some a, none => a.val % 3 = 2
  | none, _ => False

private def backwardBumpGraph (q : ℕ) : Graph (Option (Fin (3 * q))) (Sym2 (Option (Fin (3 * q)))) :=
  Graph.ofSimpleGraph {
    Adj := fun a b => backwardBumpForward a b ∨ backwardBumpForward b a
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => by
      cases a with
      | none => simp [backwardBumpForward] at h
      | some a =>
        obtain h | h := h <;> change _ ∧ a.val = a.val + 1 at h <;> omega⟩ }

private theorem backwardBumpAdj {q : ℕ} {a b : Option (Fin (3 * q))} :
    (backwardBumpGraph q).Adj a b ↔ backwardBumpForward a b ∨ backwardBumpForward b a :=
  Graph.ofSimpleGraph_adj_iff _ _

private noncomputable def backwardBumpSociety (q : ℕ) (hq : 0 < q) :
    Society (Option (Fin (3 * q))) (Sym2 (Option (Fin (3 * q)))) :=
  ⟨backwardBumpGraph q, CyclicPerm.ofNodupList (List.ofFn some)
    (List.nodup_ofFn.mpr (Option.some_injective _)) (by simp; omega), Set.toFinite _, Set.toFinite _,
    subset_univ _⟩

private theorem backwardBump_bar {q : ℕ} {hq : 0 < q} :
    (backwardBumpSociety q hq).Ω.bar = range some := by
  ext a
  simp [backwardBumpSociety, CyclicPerm.ofNodupList_bar, List.mem_ofFn]

private theorem backwardBump_clockwise {q : ℕ} {hq : 0 < q} :
    (backwardBumpSociety q hq).Ω.IsClockwiseSeq (List.ofFn some) := by
  have hd : (List.ofFn (some : Fin (3 * q) → Option _)).Nodup :=
    List.nodup_ofFn.mpr (Option.some_injective _)
  simpa only [List.append_nil, backwardBumpSociety] using
    (CyclicPerm.ofNodupList_isClockwiseSeq_prefix (L₂ := []) (L₁ := List.ofFn (some : Fin (3 * q) → Option _))
      (by simpa using hd) (by simp; omega))

private theorem backwardBump_no_interval {q : ℕ} {hq : 0 < q} {a b : Fin (3 * q)}
    (hab : b.val = a.val + 1) :
    (backwardBumpSociety q hq).Ω.interval (some a) (some b) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨v, rfl⟩ := backwardBump_bar ▸ hw.1.1
  have hab' : a < b := show a.val < b.val by omega
  obtain ⟨h₁, h₂⟩ := (mem_interval_iff_indices backwardBump_clockwise hab').mp hw
  omega

private theorem backwardBump_consecutive_ends {q : ℕ} {hq : 0 < q}
    {a b : Option (Fin (3 * q))} {P : Graph _ (Sym2 (Option (Fin (3 * q))))}
    (hp : IsBump (backwardBumpSociety q hq) P a b) (havoid : none ∉ V(P)) :
    (backwardBumpSociety q hq).Ω.interval a b = ∅ ∨
      (backwardBumpSociety q hq).Ω.interval b a = ∅ := by
  obtain ⟨a, rfl⟩ := backwardBump_bar ▸ hp.1.2.2.1
  obtain ⟨b, rfl⟩ := backwardBump_bar ▸ hp.1.2.2.2
  obtain ⟨hpG, W, _, _, _⟩ := hp.1.1
  cases W with
  | nil => exact (hp.1.2.1 rfl).elim
  | @cons _ v _ e he W =>
    have hv : v ∈ (backwardBumpSociety q hq).Ω.bar := by
      rw [backwardBump_bar]
      cases v with
      | none => exact (havoid he.right_mem).elim
      | some z => exact mem_range_self z
    have hadj : (backwardBumpGraph q).Adj (some a) v := ⟨e, he.mono hpG⟩
    rcases hp.2 ⟨he.right_mem, hv⟩ with heq | heq
    · rw [heq, backwardBumpAdj] at hadj
      simp [backwardBumpForward] at hadj
    · rw [heq, backwardBumpAdj] at hadj
      exact hadj.elim (fun h => Or.inl (backwardBump_no_interval h.2))
        (fun h => Or.inr (backwardBump_no_interval h.2))

private theorem backwardBump_no_cross {q : ℕ} {hq : 0 < q} :
    ¬ ∃ P Q, (backwardBumpSociety q hq).IsCross P Q := by
  let S := backwardBumpSociety q hq
  rintro ⟨P, Q, hd, a, b, c, d, hp, hq', hcross⟩
  obtain ⟨P', _, Q', _, a', b', c', d', hp', hq', hd', hor⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hp hq' hd hcross
  have impossible {a b c d : Option (Fin (3 * q))}
      (ho : S.Ω.Crosses a b c d) (he : S.Ω.interval a b = ∅ ∨ S.Ω.interval b a = ∅) : False := by
    rcases he with he | he <;> rcases S.Ω.crosses_iff_interval.mp ho with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (he ▸ h₁ : c ∈ (∅ : Set _)).elim
    · exact (he ▸ h₁ : d ∈ (∅ : Set _)).elim
    · exact (he ▸ h₂ : d ∈ (∅ : Set _)).elim
    · exact (he ▸ h₂ : c ∈ (∅ : Set _)).elim
  by_cases hP : none ∈ V(P')
  · exact impossible hor.symm (backwardBump_consecutive_ends ⟨hq'.1, hq'.2.subset⟩
      (fun hQ => Set.disjoint_left.mp hd' hP hQ))
  · exact impossible hor (backwardBump_consecutive_ends ⟨hp'.1, hp'.2.subset⟩ hP)

private theorem backwardBump_neighbour_unique {q : ℕ} {a b c : Option (Fin (3 * q))}
    (ha : a ≠ none) (hb : (backwardBumpGraph q).Adj a b)
    (hc : (backwardBumpGraph q).Adj a c) : b = c := by
  cases a with
  | none => exact (ha rfl).elim
  | some a =>
    rw [backwardBumpAdj] at hb hc
    cases b with
    | none =>
      cases c with
      | none => rfl
      | some c =>
        simp only [backwardBumpForward, or_false] at hb
        change (_ ∧ _) ∨ (_ ∧ _) at hc
        rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
    | some b =>
      cases c with
      | none =>
        simp only [backwardBumpForward, or_false] at hc
        change (_ ∧ _) ∨ (_ ∧ _) at hb
        rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
      | some c =>
        apply congrArg some
        apply Fin.ext
        change (_ ∧ _) ∨ (_ ∧ _) at hb hc
        rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          rcases hc with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> omega

private theorem backwardBump_no_fan {q m : ℕ} {hq : 0 < q} (hm : 2 ≤ m) :
    ¬ HasFan (backwardBumpSociety q hq) m := by
  let S := backwardBumpSociety q hq
  rintro ⟨x, y, a, b, P, Q, hf⟩
  have arm {x y a : Option (Fin (3 * q))} {P : Graph _ _}
      (hp : IsGraphPathWithEnds S.G P x a) (ha : a ≠ x)
      (hloc : V(P) \ {x} ⊆ V(S.G) \ {x, y}) :
      ∃ v ∈ V(P) \ {x, y}, S.G.Adj x v := by
    obtain ⟨hle, W, hnodup, _, _⟩ := hp
    cases W with
    | nil => exact (ha rfl).elim
    | @cons _ v _ e he W =>
      have hvx : v ≠ x := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ W.start_mem_support)
      exact ⟨v, ⟨he.right_mem, (hloc ⟨he.right_mem, hvx⟩).2⟩, e, he.mono hle⟩
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  have hx : x = none := by
    by_contra hn
    have first (i : Fin m) : ∃ v ∈ V(P i) \ {x, y}, S.G.Adj x v := by
      obtain ⟨hp, _, hl, _, _, _, ha, _⟩ := hf.2.2.1 i
      exact arm hp (fun he => ha (Or.inl he)) hl
    obtain ⟨v, hv, hve⟩ := first i
    obtain ⟨w, hw, hwe⟩ := first j
    have he := backwardBump_neighbour_unique hn hve hwe
    exact Set.disjoint_left.mp (hf.2.2.2 hij) ⟨Or.inl hv.1, hv.2⟩ (he.symm ▸ ⟨Or.inl hw.1, hw.2⟩)
  have hy : y = none := by
    by_contra hn
    have second (i : Fin m) : ∃ v ∈ V(Q i) \ {y, x}, S.G.Adj y v := by
      obtain ⟨_, hq, _, hr, _, _, _, hb⟩ := hf.2.2.1 i
      exact arm hq (fun he => hb (Or.inr he))
        (fun _ h => ⟨(hr h).1, fun he => (hr h).2 (he.elim Or.inr Or.inl)⟩)
    obtain ⟨v, hv, hve⟩ := second i
    obtain ⟨w, hw, hwe⟩ := second j
    have he := backwardBump_neighbour_unique hn hve hwe
    exact Set.disjoint_left.mp (hf.2.2.2 hij) ⟨Or.inr hv.1, fun h => hv.2 (h.elim Or.inr Or.inl)⟩
      (he.symm ▸ ⟨Or.inr hw.1, fun h => hw.2 (h.elim Or.inr Or.inl)⟩)
  exact hf.1 (hx.trans hy.symm)

private theorem backwardBump_no_windmill {q : ℕ} {hq : 0 < q} {x : Option (Fin (3 * q))}
    {a b c : Fin 18 → Option (Fin (3 * q))} {P Q : Fin 18 → Graph _ (Sym2 (Option (Fin (3 * q))))} :
    ¬ IsWindmill (backwardBumpSociety q hq) x a c b P Q := by
  let S := backwardBumpSociety q hq
  intro h
  have arms (i : Fin 18) : ∃ v ∈ V(Q i) \ {x}, S.G.Adj x v := by
    obtain ⟨hle, W, hnodup, _, _⟩ := (h.2.2.1 i).2.2.2.1
    cases W with
    | nil => exact ((h.2.2.1 i).2.2.1 rfl).elim
    | @cons _ v _ e he W =>
      refine ⟨v, ⟨he.right_mem, ?_⟩, e, he.mono hle⟩
      intro hEq
      exact (List.nodup_cons.mp hnodup).1 (hEq ▸ W.start_mem_support)
  have hx : x = none := by
    by_contra hn
    obtain ⟨v, hv, hve⟩ := arms 0
    obtain ⟨w, hw, hwe⟩ := arms 1
    have he := backwardBump_neighbour_unique hn hve hwe
    exact Set.disjoint_left.mp (h.2.2.2 (show (0 : Fin 18) ≠ 1 by decide))
      ⟨Or.inr hv.1, hv.2⟩ (he.symm ▸ ⟨Or.inr hw.1, hw.2⟩)
  have hseq : S.Ω.IsClockwiseSeq [a 0, c 0, b 0, a 1] := by
    apply h.2.1.sublist
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  obtain ⟨h₁, h₂⟩ := S.Ω.isClockwise4_iff_interval.mp hseq
  rcases backwardBump_consecutive_ends (h.2.2.1 0).1 (hx ▸ (h.2.2.1 0).2.1) with he | he
  · exact (he ▸ h₁ : c 0 ∈ (∅ : Set _)).elim
  · exact (he ▸ h₂ : a 1 ∈ (∅ : Set _)).elim

private theorem backwardBump_depth {q : ℕ} {hq : 0 < q} :
    (backwardBumpSociety q hq).HasLinearDecompositionOfDepthLE 3 := by
  classical
  let S := backwardBumpSociety q hq
  let D (i : Fin (3 * q)) : Set (Option (Fin (3 * q))) :=
    {none, some i} ∪ {w | ∃ j : Fin (3 * q), w = some j ∧ i.val % 3 = 0 ∧ j.val = i.val + 1}
  let X (i : Fin (3 * q)) := S.G.induce (D i)
  have hX (i : Fin (3 * q)) : X i ≤ S.G := induce_le (subset_univ _)
  have hVm (i : Fin (3 * q)) (v : Option (Fin (3 * q))) : v ∈ V(X i) ↔ v ∈ D i := Iff.rfl
  have hsome {i a : Fin (3 * q)} :
      some a ∈ D i ↔ a.val = i.val ∨ i.val % 3 = 0 ∧ a.val = i.val + 1 := by
    simp only [D, mem_union, mem_insert_iff, Option.some_ne_none, false_or, mem_singleton_iff,
      Option.some.injEq, mem_ofPred_eq, Fin.val_inj]
    exact or_congr Iff.rfl ⟨fun ⟨j, he, h⟩ => he.symm ▸ h, fun h => ⟨a, rfl, h⟩⟩
  have hpoint (i : Fin (3 * q)) : some i ∈ V(X i) := (hVm _ _).mpr (hsome.mpr (Or.inl rfl))
  have hctr (i : Fin (3 * q)) : none ∈ V(X i) := (hVm _ _).mpr (Or.inl (Or.inl rfl))
  have hbag {a b : Option (Fin (3 * q))} (he : backwardBumpForward a b) :
      ∃ i, a ∈ V(X i) ∧ b ∈ V(X i) := by
    cases a with
    | none => exact he.elim
    | some a =>
      cases b with
      | none => exact ⟨a, hpoint a, hctr a⟩
      | some b => exact ⟨a, hpoint a, (hVm _ _).mpr (hsome.mpr (Or.inr he))⟩
  have hidx {a b : Option (Fin (3 * q))} (he : backwardBumpForward a b)
      {i j : Fin (3 * q)} (hia : a ∈ V(X i)) (hib : b ∈ V(X i))
      (hja : a ∈ V(X j)) (hjb : b ∈ V(X j)) : i = j := by
    cases a with
    | none => exact he.elim
    | some a =>
      have hi := hsome.mp ((hVm _ _).mp hia)
      have hj := hsome.mp ((hVm _ _).mp hja)
      apply Fin.ext
      cases b with
      | none =>
        change a.val % 3 = 2 at he
        omega
      | some b =>
        change a.val % 3 = 0 ∧ b.val = a.val + 1 at he
        omega
  have hunique {e : Sym2 (Option (Fin (3 * q)))} {i j : Fin (3 * q)}
      (hi : e ∈ E(X i)) (hj : e ∈ E(X j)) : i = j := by
    obtain ⟨a, b, hl⟩ := S.G.exists_isLink_of_mem_edgeSet ((hX i).edgeSet_mono hi)
    have h₁ := ((hX i).isLink_iff hi).mpr hl
    have h₂ := ((hX j).isLink_iff hj).mpr hl
    rcases backwardBumpAdj.mp ⟨e, hl⟩ with he | he
    · exact hidx he h₁.left_mem h₁.right_mem h₂.left_mem h₂.right_mem
    · exact hidx he h₁.right_mem h₁.left_mem h₂.right_mem h₂.left_mem
  have hle (G : Graph _ _) (hG : G ∈ range X) : G ≤ S.G := by
    obtain ⟨i, rfl⟩ := hG
    exact hX i
  refine ⟨3 * q, some, X, ⟨Option.some_injective _, backwardBump_bar.symm, backwardBump_clockwise,
    hX, ?_, ?_, hpoint, ?_⟩, ?_⟩
  · have hl := subgraphSUnion_le hle
    apply (Compatible.of_le_le hl le_rfl).ext
    · apply hl.vertexSet_mono.antisymm
      rw [vertexSet_subgraphSUnion]
      intro v _
      cases v with
      | none =>
        let i : Fin (3 * q) := ⟨0, by omega⟩
        exact mem_iUnion₂.mpr ⟨X i, mem_range_self _, hctr _⟩
      | some j => exact mem_iUnion₂.mpr ⟨X j, mem_range_self _, hpoint _⟩
    · apply hl.edgeSet_mono.antisymm
      intro e he
      obtain ⟨a, b, hl⟩ := S.G.exists_isLink_of_mem_edgeSet he
      have hh : ∃ i, a ∈ V(X i) ∧ b ∈ V(X i) := by
        rcases backwardBumpAdj.mp ⟨e, hl⟩ with h | h
        · exact hbag h
        · obtain ⟨i, hi, hj⟩ := hbag h
          exact ⟨i, hj, hi⟩
      obtain ⟨i, hi, hj⟩ := hh
      rw [edgeSet_subgraphSUnion hle]
      have hXi : (X i).IsLink e a b := ⟨hl, hi, hj⟩
      exact mem_iUnion₂.mpr ⟨X i, mem_range_self _, hXi.edge_mem⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun e he he' => hij.ne (hunique he he')
  · intro i j k hij hjk
    have hsub := subgraphInter_le_left (hX i) (hX k)
    refine ⟨?_, ?_⟩
    · intro v hv
      have hh : v ∈ V(X i) ∩ V(X k) := hv
      cases v with
      | none => exact hctr j
      | some a =>
        have hi := hsome.mp ((hVm _ _).mp hh.1)
        have hk := hsome.mp ((hVm _ _).mp hh.2)
        apply (hVm _ _).mpr
        apply hsome.mpr
        change i.val ≤ j.val at hij
        change j.val ≤ k.val at hjk
        omega
    · intro e a b he
      have hE : e ∈ E(X i) ∩ E(X k) :=
        edgeSet_subgraphInter (hX i) (hX k) ▸ he.edge_mem
      have hik := hunique hE.1 hE.2
      have hij' : i = j := le_antisymm hij (hik.symm ▸ hjk)
      exact hij' ▸ he.mono hsub
  · intro i j _
    let E (i : Fin (3 * q)) := {w : Option (Fin (3 * q)) | ∃ a : Fin (3 * q),
      w = some a ∧ i.val % 3 = 0 ∧ a.val = i.val + 1}
    have hcard : (E i).ncard ≤ 1 := by
      rcases (E i).eq_empty_or_nonempty with he | ⟨w, hw⟩
      · simp [he]
      · obtain ⟨a, rfl, _, hin⟩ := hw
        refine (ncard_le_ncard
          (show E i ⊆ {some a} from ?_)).trans_eq (ncard_singleton _)
        rintro _ ⟨b, rfl, _, hb⟩
        exact mem_singleton_iff.mpr (congrArg some (Fin.ext (hb.trans hin.symm)))
    have hDcard : (D i).ncard ≤ 3 := by
      have he : ({none, some i} : Set (Option (Fin (3 * q)))).ncard = 2 := ncard_pair (by simp)
      exact (ncard_union_le _ _).trans (show _ + (E i).ncard ≤ 3 by rw [he]; omega)
    exact (ncard_le_ncard inter_subset_left).trans hDcard

private theorem backwardBump_connected {q : ℕ} {hq : 0 < q} (hm : 6 ≤ q) :
    (backwardBumpSociety q hq).IsKConnected 6 := by
  let S := backwardBumpSociety q hq
  intro k hk A B hs
  have hbar : range (some : Fin (3 * q) → Option _) ⊆ V(B) :=
    backwardBump_bar ▸ hs.1.2
  have hB : none ∉ V(B) := by
    intro hx
    apply hs.2.2
    refine hs.1.1.2.1.vertexSet_mono.antisymm ?_
    intro v _
    cases v with
    | none => exact hx
    | some v => exact hbar (mem_range_self v)
  let f (i : Fin q) : Option (Fin (3 * q)) := some ⟨3 * i.val + 2, by omega⟩
  have hmaps (i : Fin q) : f i ∈ V(A) ∩ V(B) := by
    have he : S.G.Adj none (f i) := backwardBumpAdj.mpr (Or.inr (show (3 * i.val + 2) % 3 = 2 by omega))
    obtain ⟨e, hl⟩ := he
    rcases (hs.1.1.2.2.2.1.symm ▸ hl.edge_mem : e ∈ E(A) ∪ E(B)) with h | h
    · exact ⟨((hs.1.1.1.isLink_iff h).mpr hl).right_mem, hbar (mem_range_self _)⟩
    · exact (hB ((hs.1.1.2.1.isLink_iff h).mpr hl).left_mem).elim
  have hinj : Function.Injective f := by
    intro i j he
    have hh := congrArg Fin.val (Option.some.inj (show f i = f j from he))
    change 3 * i.val + 2 = 3 * j.val + 2 at hh
    exact Fin.ext (by omega)
  have hle := ncard_le_ncard (range_subset_iff.mpr hmaps)
    (S.finite_V.subset (inter_subset_left.trans hs.1.1.1.vertexSet_mono))
  rw [ncard_range_of_injective hinj, Nat.card_fin] at hle
  exact (not_lt_of_ge (hm.trans (hle.trans hs.2.1))) hk

/-- Short backwards exits can meet the clockwise triple and interleaved
source-foot conditions of KNTW Lemma 8.7. The example has depth three
and has neither an eighteen-vane windmill nor a two-blade fan. -/
theorem exists_interleaved_spokes_and_exits_without_windmill_or_fan {q : ℕ} (hm : 6 ≤ q) :
    ∃ (V E : Type) (S : Society V E) (x : V) (a b c : Fin q → V) (P Q : Fin q → Graph V E),
      S.IsKConnected 6 ∧ S.HasLinearDecompositionOfDepthLE 3 ∧ x ∈ V(S.G) ∧
      (∀ i, IsBump S (P i) (a i) (b i) ∧ x ∉ V(P i) ∧
        c i ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (c i) ∧
        V(Q i) ∩ S.Ω.bar ⊆ {x, c i} ∧ S.Ω.IsClockwiseSeq [a i, c i, b i]) ∧
      (∀ f : Fin q → V, (∀ i, f i = a i ∨ f i = c i) → S.Ω.IsClockwiseSeq (List.ofFn f)) ∧
      S.Ω.IsClockwiseSeq ((List.ofFn fun i => [a i, c i]).flatten) ∧
      (∀ i j, Disjoint V(P i) V(Q j)) ∧
      (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
      (Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x})) ∧
      (¬ ∃ (y : V) (u z v : Fin 18 → V) (R T : Fin 18 → Graph V E), IsWindmill S y u z v R T) ∧
      ¬ HasFan S 2 ∧
      ¬ HasSocietyObstruction S := by
  have hq : 0 < q := by omega
  let S := backwardBumpSociety q hq
  let f (i : Fin q) : Fin (3 * q) := ⟨3 * i.val, by omega⟩
  let g (i : Fin q) : Fin (3 * q) := ⟨3 * i.val + 1, by omega⟩
  let h (i : Fin q) : Fin (3 * q) := ⟨3 * i.val + 2, by omega⟩
  have hlo (i : Fin q) : (f i).val = 3 * i.val := rfl
  have hmid (i : Fin q) : (g i).val = 3 * i.val + 1 := rfl
  have hhi (i : Fin q) : (h i).val = 3 * i.val + 2 := rfl
  have hPg (i : Fin q) : S.G.Adj (some (g i)) (some (f i)) :=
    backwardBumpAdj.mpr (Or.inr ⟨by rw [hlo]; omega, by rw [hmid, hlo]⟩)
  have hQg (i : Fin q) : S.G.Adj none (some (h i)) :=
    backwardBumpAdj.mpr (Or.inr (show (h i).val % 3 = 2 by rw [hhi]; omega))
  choose e he using hPg
  choose e' he' using hQg
  let P (i : Fin q) := singleEdgeSubgraph S.G (e i)
  let Q (i : Fin q) := singleEdgeSubgraph S.G (e' i)
  have hp (i : Fin q) : IsGraphPathWithEnds S.G (P i) (some (g i)) (some (f i)) :=
    (isGraphPathWithEnds_singleEdgeSubgraph (by
      intro he
      have hh := congrArg Fin.val (Option.some.inj he)
      rw [hmid, hlo] at hh
      omega) (he i)).mono (singleEdgeSubgraph_le _ _)
  have hq' (i : Fin q) : IsGraphPathWithEnds S.G (Q i) none (some (h i)) :=
    (isGraphPathWithEnds_singleEdgeSubgraph (by simp) (he' i)).mono (singleEdgeSubgraph_le _ _)
  have hPV (i : Fin q) : V(P i) = {some (g i), some (f i)} :=
    vertexSet_singleEdgeSubgraph_eq_pair (he i)
  have hQV (i : Fin q) : V(Q i) = {none, some (h i)} :=
    vertexSet_singleEdgeSubgraph_eq_pair (he' i)
  have hpnum {i : Fin q} {w : Option (Fin (3 * q))} (hw : w ∈ V(P i)) :
      ∃ j : Fin (3 * q), w = some j ∧ j.val / 3 = i.val ∧ j.val % 3 < 2 := by
    rcases (hPV i ▸ hw : w ∈ ({some (g i), some (f i)} : Set _)) with rfl | rfl
    · exact ⟨g i, rfl, by rw [hmid]; omega, by rw [hmid]; omega⟩
    · exact ⟨f i, rfl, by rw [hlo]; omega, by rw [hlo]; omega⟩
  have hqnum {i : Fin q} {w : Option (Fin (3 * q))} (hw : w ∈ V(Q i) \ {none}) :
      ∃ j : Fin (3 * q), w = some j ∧ j.val / 3 = i.val ∧ j.val % 3 = 2 := by
    rcases (hQV i ▸ hw.1 : w ∈ ({none, some (h i)} : Set _)) with hw' | rfl
    · exact (hw.2 hw').elim
    · exact ⟨h i, rfl, by rw [hhi]; omega, by rw [hhi]; omega⟩
  have hx : none ∈ V(S.G) := by change none ∈ (univ : Set (Option (Fin (3 * q)))); trivial
  refine ⟨_, _, S, none, some ∘ g, some ∘ f, some ∘ h, P, Q, backwardBump_connected hm,
    backwardBump_depth, hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, backwardBump_no_fan le_rfl, ?_⟩
  · intro i
    have hm : some (g i) ∈ S.Ω.bar := backwardBump_bar.symm ▸ mem_range_self (g i)
    have hl : some (f i) ∈ S.Ω.bar := backwardBump_bar.symm ▸ mem_range_self (f i)
    refine ⟨⟨⟨hp i, ?_, hm, hl⟩, hPV i ▸ inter_subset_left⟩, ?_, by simp, hq' i,
      hQV i ▸ inter_subset_left, ?_⟩
    · intro he
      have hh := congrArg Fin.val (Option.some.inj (show some (g i) = some (f i) from he))
      rw [hmid, hlo] at hh
      omega
    · rw [hPV i]
      simp
    · have hfg : f i < g i := show (f i).val < (g i).val by rw [hlo, hmid]; omega
      have hgh : g i < h i := show (g i).val < (h i).val by rw [hmid, hhi]; omega
      have hs : S.Ω.IsClockwiseSeq ([some (f i)] ++ [some (g i), some (h i)]) := by
        have hlist : [f i, g i, h i].Pairwise (· < ·) := by simp [hfg, hgh, hfg.trans hgh]
        exact clockwise_of_increasing_list backwardBump_clockwise hlist
      exact hs.append_comm
  · intro u hu
    have hex (i : Fin q) : ∃ k : Fin (3 * q), some k = u i ∧ 3 * i.val + 1 ≤ k.val ∧ k.val ≤ 3 * i.val + 2 := by
      rcases hu i with he | he
      · exact ⟨g i, he.symm, by rw [hmid], by rw [hmid]; omega⟩
      · exact ⟨h i, he.symm, by rw [hhi]; omega, by rw [hhi]⟩
    choose k hk hlo' hhi' using hex
    have hmono : StrictMono k := by
      intro i j hij
      change (k i).val < (k j).val
      change i.val < j.val at hij
      have h₁ := hhi' i
      have h₂ := hlo' j
      omega
    simpa only [Function.comp_def, hk] using clockwise_sublist_of_strictMono backwardBump_clockwise hmono
  · let L := (List.ofFn fun i => [g i, h i]).flatten
    have hL : L.Pairwise (· < ·) := by
      apply List.pairwise_flatten.mpr
      refine ⟨?_, List.pairwise_ofFn.mpr ?_⟩
      · intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        have hi : g i < h i := show (g i).val < (h i).val by rw [hmid, hhi]; omega
        simp [hi]
      · intro i j hij u hu v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          apply Fin.lt_def.mpr <;> simp only [hmid, hhi] <;> omega
    simpa only [L, List.map_flatten, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def]
      using clockwise_of_increasing_list backwardBump_clockwise hL
  · intro i j
    refine Set.disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨b, rfl, _, hb⟩ := hpnum hw
    obtain ⟨c, he, _, hc⟩ := hqnum ⟨hw', by simp⟩
    have he' := Option.some.inj he
    exact (by omega : False)
  · intro i j hij
    refine Set.disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨b, rfl, hb, _⟩ := hpnum hw
    obtain ⟨c, he, hc, _⟩ := hpnum hw'
    have he' := Option.some.inj he
    exact hij (Fin.ext (hb.symm.trans (he' ▸ hc)))
  · intro i j hij
    refine Set.disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨b, rfl, hb, _⟩ := hqnum hw
    obtain ⟨c, he, hc, _⟩ := hqnum hw'
    have he' := Option.some.inj he
    exact hij (Fin.ext (hb.symm.trans (he' ▸ hc)))
  · rintro ⟨_, _, _, _, _, _, h⟩
    exact backwardBump_no_windmill h
  · exact fun h => backwardBump_no_cross (exists_cross_of_society_obstruction h)

/-- The same backwards exits also exclude all society obstructions. -/
theorem exists_ordered_spokes_and_bumps_without_windmill_or_obstruction {q : ℕ} (hm : 6 ≤ q) :
    ∃ (V E : Type) (S : Society V E) (x : V) (a b c : Fin q → V) (P Q : Fin q → Graph V E),
      S.IsKConnected 6 ∧ S.HasLinearDecompositionOfDepthLE 3 ∧ x ∈ V(S.G) ∧
      (∀ i, IsBump S (P i) (a i) (b i) ∧ x ∉ V(P i) ∧
        c i ≠ x ∧ IsGraphPathWithEnds S.G (Q i) x (c i) ∧
        V(Q i) ∩ S.Ω.bar ⊆ {x, c i} ∧ S.Ω.IsClockwiseSeq [a i, c i, b i]) ∧
      (∀ f : Fin q → V, (∀ i, f i = a i ∨ f i = c i) → S.Ω.IsClockwiseSeq (List.ofFn f)) ∧
      (∀ i j, Disjoint V(P i) V(Q j)) ∧
      (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
      (Pairwise fun i j => Disjoint (V(Q i) \ {x}) (V(Q j) \ {x})) ∧
      (¬ ∃ (y : V) (u z v : Fin 18 → V) (R T : Fin 18 → Graph V E), IsWindmill S y u z v R T) ∧
      ¬ HasSocietyObstruction S := by
  obtain ⟨V, E, S, x, a, b, c, P, Q, hc, hd, hx, h, ho, _, hd₁, hd₂, hd₃, hW, _, hS⟩ :=
    exists_interleaved_spokes_and_exits_without_windmill_or_fan hm
  exact ⟨V, E, S, x, a, b, c, P, Q, hc, hd, hx, h, ho, hd₁, hd₂, hd₃, hW, hS⟩

end Paper2.ExtKNTW18
