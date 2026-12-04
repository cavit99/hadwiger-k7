module

public import Paper2.ExtKNTW18.PoorRuralTruncations
public import Paper2.ExtKNTW18.CrossCover
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtKNTW18.IntervalSelection
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section10e
import GraphMinor.GM09.Section11a
import GraphMinor.GM11.Walks
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11

variable {V E : Type} {S : Society V E}

private theorem clockwise_of_increasing_list {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) {L : List (Fin n)} (hL : L.Pairwise (· < ·)) :
    S.Ω.IsClockwiseSeq (L.map t) := by
  have hinj : StrictMono L.get := fun i j hij =>
    List.pairwise_iff_getElem.mp hL i j i.isLt j.isLt hij
  simpa only [← List.map_ofFn, List.ofFn_get] using clockwise_sublist_of_strictMono ht hinj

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
  classical
  have span (i : Fin q) :=
    exists_support_span ht (hP i).1.1.1.le.vertexSet_mono ⟨_, (hP i).1.1.1.left_mem⟩
  choose lo hi hle hlo hhi hbnd using span
  have ha (i : Fin q) : lo i ≤ a i :=
    (hbnd i (a i) ⟨_, (hP i).1.1.1.left_mem, ht.mem_vertexSet _⟩).1
  have hb (i : Fin q) : b i ≤ hi i :=
    (hbnd i (b i) ⟨_, (hP i).1.1.1.right_mem, ht.mem_vertexSet _⟩).2
  have hspan (i : Fin q) : lo i < hi i :=
    (ha i).trans_lt ((horder i).1.trans ((horder i).2.trans_le (hb i)))
  rcases interval_packing_or_transversal m (fun i => (lo i).val) (fun i => (hi i).val)
    (fun i => hle i) with ⟨g, hg⟩ | ⟨K, hK, hhit⟩
  · left
    have separate {i j : Fin m} (hij : i < j) : hi (g i) < lo (g j) := hg i j hij
    have hginj : Function.Injective g := by
      intro i j he
      by_contra! hn
      rcases lt_or_gt_of_ne hn with hn | hn
      · have hh := separate hn
        rw [← he] at hh
        exact (not_lt_of_ge (hle (g i))) hh
      · have hh := separate hn
        rw [he] at hh
        exact (not_lt_of_ge (hle (g j))) hh
    have pDis {i j : Fin m} (hij : i < j) : Disjoint V(P (g i)) V(P (g j)) := by
      refine Set.disjoint_left.mpr fun v hv hw => ?_
      obtain ⟨r, hr⟩ := some_bag_contains ht ((hP (g i)).1.1.1.le.vertexSet_mono hv)
      exact (not_lt_of_ge (hbnd (g j) r ⟨v, hw, hr⟩).1)
        ((hbnd (g i) r ⟨v, hv, hr⟩).2.trans_lt (separate hij))
    refine ⟨g, hx, ?_, fun i => ⟨(hP (g i)).1, (hP (g i)).2, (hQ (g i)).1,
      (hQ (g i)).2.1, (hQ (g i)).2.2, hdis _ _⟩, ?_⟩
    · let L := (List.ofFn fun i => [a (g i), c (g i), b (g i)]).flatten
      have hL : L.Pairwise (· < ·) := by
        apply List.pairwise_flatten.mpr
        refine ⟨?_, List.pairwise_ofFn.mpr ?_⟩
        · intro l hl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          have hh := horder (g i)
          simp [hh.1, hh.2, hh.1.trans hh.2]
        · intro i j hij u hu v hv
          have hh₁ := horder (g i)
          have hh₂ := horder (g j)
          have hlu : u ≤ b (g i) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact (hh₁.1.trans hh₁.2).le
            · exact hh₁.2.le
            · exact le_rfl
          have hlv : a (g j) ≤ v := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact le_rfl
            · exact hh₂.1.le
            · exact (hh₂.1.trans hh₂.2).le
          exact hlu.trans_lt ((hb _).trans_lt ((separate hij).trans_le ((ha _).trans hlv)))
      simpa only [L, List.map_flatten, List.map_ofFn, List.map_cons, List.map_nil, Function.comp_def]
        using clockwise_of_increasing_list ht.clockwise_t hL
    · intro i j hij
      have hh : Disjoint V(P (g i)) V(P (g j)) := (lt_or_gt_of_ne hij).elim pDis (fun he => (pDis he).symm)
      refine Set.disjoint_left.mpr ?_
      rintro w ⟨hw | hw, hn⟩ ⟨hw' | hw', hn'⟩
      · exact Set.disjoint_left.mp hh hw hw'
      · exact Set.disjoint_left.mp (hdis _ _) hw hw'
      · exact Set.disjoint_left.mp (hdis _ _) hw' hw
      · exact Set.disjoint_left.mp (hQdis (hginj.ne hij)) ⟨hw, hn⟩ ⟨hw', hn'⟩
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
        have hp := (hP i).1.1.1
        exact (Society.connected_subset_right_of_avoids_inter (hs s) hp.le hp.isGraphConnected hor
          ⟨v, hv, hvB⟩ hu).2 huA
      by_cases hl' : (lo i).val < j
      · obtain ⟨v, hv, hV⟩ := hit hl' hhi'
        exact ⟨v, hv, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union.mpr (Or.inl hV)⟩⟩
      · have hh : (lo i).val < (hi i).val := hspan i
        obtain ⟨v, hv, hV⟩ := hit (s := j + 1) (by omega) (by omega)
        exact ⟨v, hv, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_union.mpr (Or.inr hV)⟩⟩

/-- With disjoint bumps, more than `34*d` pairs whose feet have the
required linear order force eighteen vanes and hence the classification. -/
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
  classical
  rcases windmill_or_transversal_of_spokes_between_bump_ends (m := 18) ht hd a b c P Q hx
    horder hP hQ hdis hQdis with ⟨g, hg⟩ | ⟨Z, hZG, hZ, hh⟩
  · exact nearlyRural_or_obstruction_of_large_windmill hg hc le_rfl
  · choose v hvP hvZ using hh
    have hinj : Function.Injective v := by
      intro i j he
      by_contra hn
      exact Set.disjoint_left.mp (hPdis hn) (hvP i) (he.symm ▸ hvP j)
    have hle := ncard_le_ncard (range_subset_iff.mpr hvZ) (S.finite_V.subset hZG)
    rw [ncard_range_of_injective hinj, Nat.card_fin] at hle
    have he : (18 - 1) * (2 * d) = 34 * d := by omega
    exact (not_lt_of_ge (hle.trans (he ▸ hZ)) hq).elim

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

/-- Cyclic order of each triple and ordered choices of the source feet
do not force a windmill or an obstruction. The clockwise triples in
this family wrap around the short bumps between consecutive vertices,
even with six-connectivity and depth three. -/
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
    backwardBump_depth, hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end Paper2.ExtKNTW18
