module

public import Paper2.HighTangle.RimBlocks

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- Replace the disjoint fan intervals of the working cycle by their bypass
paths. The resulting connected rim blocks contain the marked bypass ports
and leave the bypassed open arcs available for the rungs. -/
theorem spliced_rim_blocks {u : V} (C : G.Walk u u) (hc : C.IsCycle)
    (left right : Fin 104 → ℕ) (hzero : left 0 = 0)
    (hwidth : ∀ i, left i ≤ right i) (hbound : ∀ i, right i < C.length)
    (horder : ∀ i j, i < j → right i < left j)
    (P : ∀ i, G.Walk (C.getVert (left i)) (C.getVert (right i)))
    (hd : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (hint : ∀ i, Disjoint (walkInterior (P i)) (walkVertices C)) :
    ∃ bag : Fin 104 → Set V,
      (∀ i, (G.induce (bag i)).Connected) ∧
      Pairwise (fun i j => Disjoint (bag i) (bag j)) ∧
      (∀ i, ∃ a ∈ bag i, ∃ b ∈ bag (i + 1), G.Adj a b) ∧
      (∀ i, walkVertices (P i) ⊆ bag i) ∧
      (∀ i, bag i ⊆ walkVertices (P i) ∪ walkVertices C) ∧
      (∀ i j, Disjoint (bag i) (C.getVert '' Ioo (left j) (right j))) := by
  let upper (i : Fin 104) := if i.val = 103 then C.length - 1 else left (i + 1) - 1
  let between (i : Fin 104) := cycleInterval C (right i) (upper i)
  let bag (i : Fin 104) := walkVertices (P i) ∪ between i
  have hleft (i) : left i < C.length := (hwidth i).trans_lt (hbound i)
  have hlen (i) : right i ≤ upper i ∧ upper i < C.length := by
    by_cases hi : i.val = 103
    · have := hbound i
      simp only [upper, hi, ite_true]
      omega
    · have hnext : i < i + 1 := by omega
      have hsep := horder i (i + 1) hnext
      have hb := hleft (i + 1)
      simp only [upper, hi, ite_false]
      omega
  have gap {i j : Fin 104} (hij : i < j) : upper i < left j := by
    have hi : i.val ≠ 103 := by omega
    have hn : i + 1 ≤ j := by omega
    have hs := horder i (i + 1) (show i < i + 1 by omega)
    have hl : left (i + 1) ≤ left j := hn.eq_or_lt.elim
      (fun h => by rw [h]) (fun h => ((hwidth _).trans_lt (horder _ _ h)).le)
    simp only [upper, hi, ite_false]
    omega
  have off_interval {i j : Fin 104} (hne : i ≠ j) {k : ℕ} (hk : k = left i ∨ k = right i) :
      k ∉ Icc (right j) (upper j) := by
    intro h
    have hklo : left i ≤ k := hk.elim (fun he => he ▸ le_rfl) (fun he => he ▸ (hwidth i))
    have hkhi : k ≤ right i := hk.elim (fun he => he ▸ (hwidth i)) (fun he => he ▸ le_rfl)
    rcases hne.lt_or_gt with hij | hij
    · exact (not_lt_of_ge (hkhi.trans' h.1)) ((horder i j hij).trans_le (hwidth j))
    · exact (not_lt_of_ge (h.2.trans' hklo)) (gap hij)
  have hbetween (i) : between i ⊆ walkVertices C := by
    rintro _ ⟨k, _, rfl⟩
    exact C.getVert_mem_support k
  have endpoints {i} {z : V} (hz : z ∈ walkVertices (P i)) (hc : z ∈ walkVertices C) :
      z = C.getVert (left i) ∨ z = C.getVert (right i) := by
    by_contra hno
    exact Set.disjoint_left.1 (hint i) ⟨hz, hno⟩ hc
  have noOverlap {i j} (hne : i ≠ j) : Disjoint (walkVertices (P i)) (between j) := by
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨k, hk, rfl⟩
    have hkL := hk.2.trans_lt (hlen j).2
    have he := endpoints hz (C.getVert_mem_support k)
    exact off_interval hne (he.imp (cycle_vertex_inj hc hkL (hleft i))
      (cycle_vertex_inj hc hkL (hbound i))) hk
  have noBetween {i j} (hne : i ≠ j) : Disjoint (between i) (between j) := by
    refine Set.disjoint_left.2 ?_
    rintro z ⟨k, hk, rfl⟩ ⟨n, hn, he⟩
    have he' := cycle_vertex_inj hc (hn.2.trans_lt (hlen j).2) (hk.2.trans_lt (hlen i).2) he
    subst n
    rcases hne.lt_or_gt with hij | hji
    · exact (not_lt_of_ge (hk.2.trans' (hn.1.trans' (hwidth j)))) (gap hij)
    · exact (not_lt_of_ge (hn.2.trans' (hk.1.trans' (hwidth i)))) (gap hji)
  refine ⟨bag, ?_, ?_, ?_, fun _ => subset_union_left, fun i => union_subset_union Subset.rfl (hbetween i), ?_⟩
  · intro i
    obtain ⟨A, _, _, _, hA⟩ := indexed_cycle_arc C hc (hlen i).1 (hlen i).2
    have hconn : (G.induce (between i)).Preconnected := by
      change (G.induce (cycleInterval C (right i) (upper i))).Preconnected
      rw [← hA]
      exact A.connected_induce_support.preconnected
    exact induce_union_connected (P i).connected_induce_support.preconnected hconn
      ⟨C.getVert (right i), (P i).end_mem_support, _, ⟨le_rfl, (hlen i).1⟩, rfl⟩
  · intro i j hne
    exact ((hd hne).union_right (noOverlap hne)).union_left
      ((noOverlap hne.symm).symm.union_right (noBetween hne))
  · intro i
    have hB : C.getVert (upper i) ∈ between i := ⟨upper i, ⟨(hlen i).1, le_rfl⟩, rfl⟩
    refine ⟨_, Or.inr hB, _, Or.inl (P (i + 1)).start_mem_support, ?_⟩
    have he := C.adj_getVert_succ (i := upper i) (hlen i).2
    by_cases hi : i.val = 103
    · have hlast : upper i + 1 = C.length := by simp [upper, hi]; have := hc.three_le_length; omega
      have hnext : i + 1 = 0 := by omega
      simpa only [hlast, hnext, hzero, Walk.getVert_length, Walk.getVert_zero] using he
    · have hpos := horder i (i + 1) (show i < i + 1 by omega)
      have hnext : upper i + 1 = left (i + 1) := by simp only [upper, hi, ite_false]; omega
      rwa [hnext] at he
  · intro i j
    refine Set.disjoint_left.2 ?_
    rintro z (hP' | hB') ⟨k, hk, rfl⟩
    · have hkL := (show k < right j from hk.2).trans (hbound j)
      have he := endpoints hP' (C.getVert_mem_support k)
      have he' := he.imp (cycle_vertex_inj hc hkL (hleft i)) (cycle_vertex_inj hc hkL (hbound i))
      rcases lt_trichotomy i j with h | rfl | h
      · have hlt := horder i j h
        have := hwidth i
        have := hk.1
        omega
      · have := hk.1
        have := hk.2
        omega
      · have hlt := horder j i h
        have := hwidth i
        have := hk.2
        omega
    · obtain ⟨t, ht, he⟩ := hB'
      have hkL := (show k < right j from hk.2).trans (hbound j)
      have he' := cycle_vertex_inj hc (ht.2.trans_lt (hlen i).2) hkL he
      subst t
      rcases lt_trichotomy i j with h | rfl | h
      · exact (not_lt_of_ge (ht.2.trans' hk.1.le)) (gap h)
      · exact (not_lt_of_ge ht.1) hk.2
      · exact (not_lt_of_ge ((hwidth i).trans ht.1)) (hk.2.trans (horder j i h))

/-- In the disjoint-interval alternative of Lemma 4.8, reroute one rim
through the selected bypasses. Rungs may use the discarded open intervals
of that rim, and end at their registered feet on the second working cycle. -/
theorem ladder_of_disjoint_bypasses {u v : V} (C : G.Walk u u) (D : G.Walk v v)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (left right atD : Fin 104 → ℕ) (hzero : left 0 = 0) (hzeroD : atD 0 = 0)
    (hwidth : ∀ i, left i < right i) (hbound : ∀ i, right i < C.length)
    (horder : ∀ i j, i < j → right i < left j) (horderD : StrictMono atD) (hboundD : ∀ i, atD i < D.length)
    (bypass : ∀ i, G.Walk (C.getVert (left i)) (C.getVert (right i)))
    (hbypass : Pairwise fun i j => Disjoint (walkVertices (bypass i)) (walkVertices (bypass j)))
    (hbypassC : ∀ i, Disjoint (walkInterior (bypass i)) (walkVertices C))
    (hbypassD : ∀ i, Disjoint (walkVertices (bypass i)) (walkVertices D))
    (port : Fin 104 → V) (hp : ∀ i, port i ∈ walkVertices (bypass i))
    (rung : ∀ i, G.Walk (port i) (D.getVert (atD i))) (hr : ∀ i, (rung i).IsPath)
    (hrd : Pairwise fun i j => Disjoint (walkVertices (rung i)) (walkVertices (rung j)))
    (hrC : ∀ i, walkInterior (rung i) ∩ walkVertices C ⊆ C.getVert '' Ioo (left i) (right i))
    (hrD : ∀ i, Disjoint (walkInterior (rung i)) (walkVertices D))
    (hrP : ∀ i j, Disjoint (walkInterior (rung i)) (walkVertices (bypass j)))
    (centre : Fin 104 → V) (hcentre : ∀ i, centre i ∈ walkInterior (rung i)) :
    ∃ M : MarkedLadderModel G, (∀ i, M.center i = centre i) ∧
      ((⋃ a, M.bag a) ∪ range M.center) ⊆ (walkVertices C ∪ walkVertices D) ∪
        ((⋃ i, walkVertices (bypass i)) ∪ ⋃ i, walkVertices (rung i)) := by
  obtain ⟨A, ha, haApart, haRim, haP, haSub, haHole⟩ := spliced_rim_blocks C hc left right hzero
    (fun i => (hwidth i).le) hbound horder bypass hbypass hbypassC
  let nil (i : Fin 104) : G.Walk (D.getVert (atD i)) (D.getVert (atD i)) := .nil
  have hnil : Pairwise fun i j => Disjoint (walkVertices (nil i)) (walkVertices (nil j)) := by
    intro i j hne
    refine Set.disjoint_left.2 ?_
    intro z hi hj
    have he := (List.mem_singleton.1 hi).symm.trans (List.mem_singleton.1 hj)
    exact hne (horderD.injective (cycle_vertex_inj hd (hboundD i) (hboundD j) he))
  have hnD (i) : Disjoint (walkInterior (nil i)) (walkVertices D) := by
    simp [walkInterior, walkVertices, nil]
  obtain ⟨B, hb, hbApart, hbRim, hbP, hbSub, _⟩ := spliced_rim_blocks D hd atD atD hzeroD
    (fun _ => le_rfl) hboundD (fun _ _ h => horderD h) nil hnil hnD
  have hbD (i) : B i ⊆ walkVertices D := (hbSub i).trans (union_subset
    (by intro x hx; exact (List.mem_singleton.1 hx).symm ▸ D.getVert_mem_support (atD i)) Subset.rfl)
  let bag (a : LadderVertex) : Set V := Fin.cases (A a.2) (fun _ => B a.2) a.1
  have hbag (a) : (G.induce (bag a)).Connected := by
    obtain ⟨s, i⟩ := a
    fin_cases s
    · exact ha i
    · exact hb i
  have hAB (i j) : Disjoint (A i) (B j) :=
    ((hbypassD i).union_left hCD).mono (haSub i) (hbD j)
  have hbagApart : Pairwise fun a b => Disjoint (bag a) (bag b) := by
    rintro ⟨s, i⟩ ⟨t, j⟩ hne
    fin_cases s <;> fin_cases t
    · exact haApart (fun he => hne (congrArg (Prod.mk 0) he))
    · exact hAB i j
    · exact (hAB j i).symm
    · exact hbApart (fun he => hne (congrArg (Prod.mk 1) he))
  have hbagRim (s i) : ∃ a ∈ bag (s, i), ∃ b ∈ bag (s, i + 1), G.Adj a b := by
    fin_cases s
    · exact haRim i
    · exact hbRim i
  let foot (a : LadderVertex) : V := Fin.cases (port a.2) (fun _ => D.getVert (atD a.2)) a.1
  have hfoot (a) : foot a ∈ bag a := by
    obtain ⟨s, i⟩ := a
    fin_cases s
    · exact haP i (hp i)
    · exact hbP i (nil i).start_mem_support
  have hrbag (i a) : Disjoint (walkInterior (rung i)) (bag a) := by
    obtain ⟨s, j⟩ := a
    fin_cases s
    · refine Set.disjoint_left.2 ?_
      intro z hz hz'
      rcases haSub j hz' with hp' | hc'
      · exact Set.disjoint_left.1 (hrP i j) hz hp'
      · exact Set.disjoint_left.1 (haHole j i) hz' (hrC i ⟨hz, hc'⟩)
    · exact (hrD i).mono_right (hbD j)
  obtain ⟨M, hM, hSub⟩ := marked_ladder_of_rim_blocks bag hbag hbagApart hbagRim foot hfoot
    rung hr hrd hrbag centre hcentre
  refine ⟨M, hM, hSub.trans ?_⟩
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨⟨s, i⟩, hi⟩ := mem_iUnion.1 hz
    fin_cases s
    · exact (haSub i hi).elim (fun h => Or.inr (Or.inl (mem_iUnion.2 ⟨i, h⟩))) (fun h => Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (hbD i hi))
  · exact Or.inr (Or.inr hz)


end Paper2.HighTangle
