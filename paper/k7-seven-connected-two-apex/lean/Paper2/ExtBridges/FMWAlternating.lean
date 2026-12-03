module

public import Paper2.ExtBridges.FMWCycle
public import Paper2.ExtBridges.FMWLinkBags

public section

namespace Paper2.ExtBridges

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem walksAlternate_reverse {a b : V} {S : Set V} (r : G.Walk a b)
    (alt : ∀ k < r.length, r.getVert k ∈ S ↔ r.getVert (k + 1) ∉ S) :
    ∀ k < r.reverse.length, r.reverse.getVert k ∈ S ↔ r.reverse.getVert (k + 1) ∉ S := by
  classical
  intro k hk
  rw [Walk.length_reverse] at hk
  have hh : r.length - (k + 1) + 1 = r.length - k := by omega
  have h := alt (r.length - (k + 1)) (by omega)
  rw [hh] at h
  simp only [Walk.getVert_reverse]
  tauto

private theorem alternating_contact_between {a b : V} {S : Set V} (r : G.Walk a b)
    (hp : r.IsPath) (alt : ∀ k < r.length, r.getVert k ∈ S ↔ r.getVert (k + 1) ∉ S)
    {u v : V} (hu : u ∈ r.support) (hv : v ∈ r.support) (hne : u ≠ v)
    (huS : u ∈ S) (hvS : v ∈ S) :
    ∃ m ∈ r.support, ∃ n ∈ r.support,
      m ∉ S ∧ n ∈ S ∧ n ≠ u ∧ m ≠ a ∧ m ≠ b ∧ G.Adj u m ∧ G.Adj n m := by
  classical
  have forward {a' b' : V} (q : G.Walk a' b') (hq : q.IsPath)
      (hAlt : ∀ k < q.length, q.getVert k ∈ S ↔ q.getVert (k + 1) ∉ S)
      {i j : ℕ} (hij : i < j) (hj : j ≤ q.length) (hiu : q.getVert i = u)
      (hjv : q.getVert j = v) :
      ∃ m ∈ q.support, ∃ n ∈ q.support,
        m ∉ S ∧ n ∈ S ∧ n ≠ u ∧ m ≠ a' ∧ m ≠ b' ∧ G.Adj u m ∧ G.Adj n m := by
    have hm := (hAlt i (hij.trans_le hj)).mp (hiu.symm ▸ huS)
    have gap : i + 2 ≤ j := by
      by_contra! hg
      have h : i + 1 = j := by omega
      apply hm
      rwa [h, hjv]
    have hn : q.getVert (i + 2) ∈ S := by
      by_contra h
      exact hm ((hAlt (i + 1) (by omega)).mpr h)
    refine ⟨q.getVert (i + 1), q.getVert_mem_support _, q.getVert (i + 2),
      q.getVert_mem_support _, hm, hn, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have he := hq.getVert_injOn (show i + 2 ≤ q.length by omega)
        (show i ≤ q.length by omega) (h.trans hiu.symm)
      omega
    · exact fun h => (Nat.succ_ne_zero i) ((hq.getVert_eq_start_iff (by omega)).mp h)
    · exact fun h => (show i + 1 ≠ q.length by omega)
        ((hq.getVert_eq_end_iff (by omega)).mp h)
    · exact hiu ▸ q.adj_getVert_succ (hij.trans_le hj)
    · exact (q.adj_getVert_succ (i := i + 1) (by omega)).symm
  obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hne' : i ≠ j := fun e => hne (hi.symm.trans ((congrArg r.getVert e).trans hj))
  rcases lt_or_gt_of_ne hne' with hij | hji
  · exact forward r hp alt hij hjle hi hj
  · obtain ⟨m, hm, n, hn, hmS, hnS, hnu, hmb, hma, hum, hnm⟩ :=
      forward r.reverse hp.reverse (walksAlternate_reverse r alt)
        (show r.length - i < r.length - j by omega)
        (show r.length - j ≤ r.reverse.length by rw [Walk.length_reverse]; omega)
        (by rw [Walk.getVert_reverse, show r.length - (r.length - i) = i by omega, hi])
        (by rw [Walk.getVert_reverse, show r.length - (r.length - j) = j by omega, hj])
    simpa only [Walk.support_reverse, List.mem_reverse] using
      (show ∃ m ∈ r.reverse.support, ∃ n ∈ r.reverse.support,
          m ∉ S ∧ n ∈ S ∧ n ≠ u ∧ m ≠ a ∧ m ≠ b ∧ G.Adj u m ∧ G.Adj n m from
        ⟨m, hm, n, hn, hmS, hnS, hnu, hma, hmb, hum, hnm⟩)

/-- The terminal configuration in FMW Lemma 7. The links cover the rim and
alternate along it. If the red link is not a single edge, its first interior
vertices lie on arcs omitting their respective end roots. -/
theorem rootedK4_of_alternating_rim {x : Fin 4 ↪ V} (R : FourRootRim G x)
    (P : G.Walk (x 0) (x 2)) (Q : G.Walk (x 1) (x 3))
    (hp : P.IsPath) (hq : Q.IsPath)
    (disj : Disjoint {z | z ∈ P.support} {z | z ∈ Q.support})
    (coverRim : ∀ i z, z ∈ (R.arc i).support → z ∈ P.support ∨ z ∈ Q.support)
    (coverLinks : ∀ z, z ∈ P.support ∨ z ∈ Q.support → ∃ i, z ∈ (R.arc i).support)
    (alt : ∀ i k, k < (R.arc i).length →
      ((R.arc i).getVert k ∈ P.support ↔ (R.arc i).getVert (k + 1) ∉ P.support))
    (farStart : 1 < P.length → ∀ i, P.getVert 1 ∈ (R.arc i).support →
      x 0 ∉ (R.arc i).support)
    (farEnd : 1 < P.length → ∀ i, P.reverse.getVert 1 ∈ (R.arc i).support →
      x 2 ∉ (R.arc i).support) :
    ∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i := by
  classical
  by_cases hlong : 1 < P.length
  · have hPrev : P.reverse.getVert 1 ∈ P.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using P.reverse.getVert_mem_support 1
    obtain ⟨i, hi⟩ := coverLinks _ (Or.inl (P.getVert_mem_support 1))
    obtain ⟨j, hj⟩ := coverLinks _ (Or.inl hPrev)
    have hNotStart := farStart hlong i hi
    have hNotEnd := farEnd hlong j hj
    have hEnd : x 2 ∈ (R.arc i).support := by
      fin_cases i
      · exact (hNotStart (R.arc 0).start_mem_support).elim
      · exact (R.arc 1).end_mem_support
      · exact (R.arc 2).start_mem_support
      · exact (hNotStart (R.arc 3).end_mem_support).elim
    have hStart : x 0 ∈ (R.arc j).support := by
      fin_cases j
      · exact (R.arc 0).start_mem_support
      · exact (hNotEnd (R.arc 1).end_mem_support).elim
      · exact (hNotEnd (R.arc 2).start_mem_support).elim
      · exact (R.arc 3).end_mem_support
    have hnLast : P.getVert 1 ≠ x 2 := by
      intro h
      exact hlong.ne ((hp.getVert_eq_end_iff hlong.le).mp h)
    have hnFirst : x 0 ≠ P.reverse.getVert 1 := by
      intro h
      have hl : 1 ≤ P.reverse.length := by simpa using hlong.le
      have he := (hp.reverse.getVert_eq_end_iff hl).mp h.symm
      rw [Walk.length_reverse] at he
      exact hlong.ne he
    let red : Set V := {z | z ∈ P.support}
    obtain ⟨s, hs, y, hy, hsNonred, hyRed, hyv, hsleft, hsright, hVs, hys⟩ :=
      alternating_contact_between (S := red) (R.arc i) (R.isPath i) (alt i)
        hi hEnd hnLast (P.getVert_mem_support 1) P.end_mem_support
    obtain ⟨t, ht, z, hz, htNonred, hzRed, hza, _, _, hat, hzt⟩ :=
      alternating_contact_between (S := red) (R.arc j) (R.isPath j) (alt j)
        hStart hj hnFirst P.start_mem_support hPrev
    have hsq := (coverRim i s hs).resolve_left hsNonred
    have htq := (coverRim j t ht).resolve_left htNonred
    have hij : i ≠ j := fun h => hNotStart (h.symm ▸ hStart)
    have hst : s ≠ t := by
      intro he
      obtain ⟨k, hk⟩ := R.intersect hij hs (he.symm ▸ ht)
      rcases R.root_mem (show x k ∈ (R.arc i).support from hk.symm ▸ hs) with rfl | rfl
      · exact hsleft hk.symm
      · exact hsright hk.symm
    let A : Set V := {v | v ∈ (P.take 1).support}
    let C : Set V := {v | v ∈ (P.drop 2).support}
    have partition : Disjoint A C ∧ A ∪ C = red := path_take_drop_partition P hp hlong
    have hAP : A ⊆ red := partition.2 ▸ subset_union_left
    have hCP : C ⊆ red := partition.2 ▸ subset_union_right
    have hsmall {v : V} (hv : v ∈ A) : v = x 0 ∨ v = P.getVert 1 := by
      obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rw [Walk.take_length] at hn
      have hle := hn.trans (min_le_left 1 P.length)
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    have hyC : y ∈ C := by
      have hh : y ∈ A ∪ C := partition.2.symm ▸ hyRed
      refine hh.resolve_left (fun ha => ?_)
      rcases hsmall ha with h | h
      · exact hNotStart (h ▸ hy)
      · exact hyv h
    have hzC : z ∈ C := by
      have hh : z ∈ A ∪ C := partition.2.symm ▸ hzRed
      refine hh.resolve_left (fun ha => ?_)
      rcases hsmall ha with h | h
      · exact hza h
      · exact farStart hlong j (h ▸ hz) hStart
    refine rootedK4_of_two_link_contacts x (P.take 1).connected_induce_support
      (P.drop 2).connected_induce_support (P.take 1).start_mem_support (P.drop 2).end_mem_support
      partition.1 ⟨_, (P.take 1).end_mem_support, _, (P.drop 2).start_mem_support,
        P.adj_getVert_succ hlong⟩ Q hq (disj.mono_left hAP) (disj.mono_left hCP) hst hsq htq ?_
    intro b hb
    rcases (show b = s ∨ b = t by simpa using hb) with rfl | rfl
    · exact ⟨⟨_, (P.take 1).end_mem_support, hVs⟩, ⟨y, hyC, hys⟩⟩
    · exact ⟨⟨_, (P.take 1).start_mem_support, hat⟩, ⟨z, hzC, hzt⟩⟩
  · have hpLen : 0 < P.length := Walk.not_nil_iff_lt_length.mp
      (Walk.not_nil_of_ne (x.injective.ne (by decide)))
    have hsLen : P.length = 1 := by omega
    have hRedRoot (z : V) (hz : z ∈ P.support) : z ∈ range x := by
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      rcases (show k = 0 ∨ k = P.length by omega) with rfl | rfl
      · exact ⟨0, P.getVert_zero.symm⟩
      · exact ⟨2, P.getVert_length.symm⟩
    have hpos (i : Fin 4) : 0 < (R.arc i).length := Walk.not_nil_iff_lt_length.mp
      (Walk.not_nil_of_ne (x.injective.ne (by fin_cases i <;> decide)))
    have neighbour {a b : V} (i : Fin 4) (T : G.Walk a b)
        (hT : ∀ v ∈ T.support, v ∈ (R.arc i).support)
        (hAlt : ∀ k < T.length, T.getVert k ∈ P.support ↔ T.getVert (k + 1) ∉ P.support)
        (hEnds : ∀ j, j = i ∨ j = i + 1 → x j = a ∨ x j = b)
        (hLen : 0 < T.length) (ha : a ∉ P.support) : G.Adj a b := by
      have hv : T.getVert 1 ∈ P.support := by
        by_contra h
        exact ha (by simpa only [Walk.getVert_zero] using (hAlt 0 hLen).mpr h)
      obtain ⟨j, hj⟩ := hRedRoot _ hv
      have hEnd : T.getVert 1 = b := by
        have hm := hT _ (T.getVert_mem_support 1)
        rcases hEnds j (R.root_mem (show x j ∈ (R.arc i).support from hj.symm ▸ hm)) with h | h
        · exact (ha ((hj.symm.trans h) ▸ hv)).elim
        · exact hj.symm.trans h
      simpa only [Walk.getVert_zero, hEnd] using T.adj_getVert_succ (i := 0) hLen
    have rootEdge (i : Fin 4) (h : x i ∉ P.support ∨ x (i + 1) ∉ P.support) :
        G.Adj (x i) (x (i + 1)) := by
      rcases h with h | h
      · exact neighbour i (R.arc i) (fun _ h => h) (alt i)
          (fun _ h => h.imp (congrArg x) (congrArg x)) (hpos i) h
      · exact (neighbour i (R.arc i).reverse
          (fun _ h => by simpa only [Walk.support_reverse, List.mem_reverse] using h)
          (walksAlternate_reverse (S := {v | v ∈ P.support}) (R.arc i) (alt i))
          (fun _ h => h.symm.imp (congrArg x) (congrArg x)) (by simpa using hpos i) h).symm
    have hBlue1 : x 1 ∉ P.support := fun h => Set.disjoint_left.mp disj h Q.start_mem_support
    have hBlue3 : x 3 ∉ P.support := fun h => Set.disjoint_left.mp disj h Q.end_mem_support
    have he02 : G.Adj (x 0) (x 2) := by
      simpa only [Walk.getVert_zero, Nat.zero_add, ← hsLen, Walk.getVert_length] using
        P.adj_getVert_succ (i := 0) hpLen
    have singletonConnected (v : V) : (G.induce ({v} : Set V)).Connected := by simp
    refine rootedK4_of_two_link_contacts x (singletonConnected (x 0)) (singletonConnected (x 2))
      (by simp) (by simp) (by simp [x.injective.ne (show (0 : Fin 4) ≠ 2 by decide)])
      ⟨x 0, by simp, x 2, by simp, he02⟩ Q hq
      (disj.mono_left (singleton_subset_iff.mpr P.start_mem_support))
      (disj.mono_left (singleton_subset_iff.mpr P.end_mem_support))
      (x.injective.ne (by decide)) Q.start_mem_support Q.end_mem_support ?_
    intro z hz
    rcases (show z = x 1 ∨ z = x 3 by simpa using hz) with rfl | rfl
    · exact ⟨⟨x 0, by simp, rootEdge 0 (Or.inr hBlue1)⟩,
        ⟨x 2, by simp, (rootEdge 1 (Or.inl hBlue1)).symm⟩⟩
    · exact ⟨⟨x 0, by simp, (rootEdge 3 (Or.inl hBlue3)).symm⟩,
        ⟨x 2, by simp, rootEdge 2 (Or.inr hBlue3)⟩⟩

end Paper2.ExtBridges
