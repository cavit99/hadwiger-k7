module

public import Paper2.ExtLinkages.TargetWidth
import Paper2.ExtLinkages.ExcursionReturns
import Paper2.ExtLinkages.BranchRerouting

/-! Edge-minimal realisations of a forest template and rerouting of
its prescribed subdivision paths. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

/-- The edges of a subdivision outside the prescribed rings. -/
def SubdivisionPaths.offRingEdges {V E : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) (rings : Set E) : Set E :=
  (⋃ i, E(P.path i)) \ rings

/-- Choose a subdivision with the fewest off-ring edges among all allowed
placements of its centres. Fixed toes can be specified by `allowed`. -/
theorem exists_minimal_subdivision_paths {V E : Type} {G : Graph V E} {n r : ℕ}
    {a b : Fin r → Fin n} (rings : Set E) (allowed : (Fin n → V) → Prop)
    (hex : ∃ c, allowed c ∧ Nonempty (SubdivisionPaths G c a b)) :
    ∃ c, ∃ P : SubdivisionPaths G c a b, allowed c ∧
      ∀ c', allowed c' → ∀ P' : SubdivisionPaths G c' a b,
        (P.offRingEdges rings).ncard ≤ (P'.offRingEdges rings).ncard := by
  let W := {q : ℕ | ∃ c, allowed c ∧ ∃ P : SubdivisionPaths G c a b, (P.offRingEdges rings).ncard = q}
  obtain ⟨c, hc, ⟨P⟩⟩ := hex
  have hW : W.Nonempty := ⟨(P.offRingEdges rings).ncard, c, hc, P, rfl⟩
  obtain ⟨c', hc', P', hP'⟩ := Nat.sInf_mem hW
  exact ⟨c', P', hc', fun c'' hc'' P'' => hP'.symm ▸ Nat.sInf_le ⟨c'', hc'', P'', rfl⟩⟩

private theorem offRingEdges_finite {V E : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) (rings : Set E)
    (hG : E(G).Finite) : (P.offRingEdges rings).Finite :=
  hG.subset (sdiff_subset.trans (iUnion_subset fun i => (P.ends i).le.edgeSet_mono))

/-- A shortcut replacing part of one template edge would retain every
centre and incidence if its interior missed the target. Minimality
therefore forces an interior target vertex on the shortcut. -/
theorem SubdivisionPaths.ring_shortcut_on_edge_blocked {V E : Type} {G : Graph V E} {n r : ℕ}
    {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b) (rings : Set E)
    (hG : E(G).Finite)
    (hmin : ∀ P' : SubdivisionPaths G c a b,
      (P.offRingEdges rings).ncard ≤ (P'.offRingEdges rings).ncard)
    (hdis : Pairwise fun i j => Disjoint E(P.path i) E(P.path j))
    (i : Fin r) {Q T : Graph V E} {x y : V}
    (hT : IsGraphPathWithEnds G T x y) (hTP : T ≤ P.path i)
    (hQ : IsGraphPathWithEnds G Q x y) (hQr : E(Q) ⊆ rings)
    (hQc : V(Q) ∩ range c ⊆ {x, y}) (hE : (E(T) \ rings).Nonempty) :
    ∃ z ∈ V(Q) \ {x, y}, z ∈ ⋃ j, V(P.path j) := by
  classical
  by_contra hfalse
  obtain ⟨J, hJ, hJV, hJE⟩ := reroute_prescribed_ends (P.ends i) hT hTP hQ
  have hVQ {j : Fin r} : V(Q) ∩ V(P.path j) ⊆ {x, y} := by
    rintro z ⟨hzQ, hz⟩
    by_contra hn
    exact hfalse ⟨z, ⟨hzQ, hn⟩, mem_iUnion.mpr ⟨j, hz⟩⟩
  have hx := hTP.vertexSet_mono hT.left_mem
  have hy := hTP.vertexSet_mono hT.right_mem
  have hJc : V(J) ∩ range c = {c (a i), c (b i)} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, hzc⟩
      rcases hJV hz with hz | hz
      · exact (P.centres i).subset ⟨hz, hzc⟩
      · rcases hQc ⟨hz, hzc⟩ with rfl | rfl
        · exact (P.centres i).subset ⟨hx, hzc⟩
        · exact (P.centres i).subset ⟨hy, hzc⟩
    · rintro z (rfl | rfl)
      · exact ⟨hJ.left_mem, mem_range_self _⟩
      · exact ⟨hJ.right_mem, mem_range_self _⟩
  have hmeet (j : Fin r) (hij : i ≠ j) : V(J) ∩ V(P.path j) ⊆ range c := by
    rintro z ⟨hz, hzj⟩
    rcases hJV hz with hz | hz
    · exact P.meet hij ⟨hz, hzj⟩
    · rcases hVQ ⟨hz, hzj⟩ with rfl | rfl
      · exact P.meet hij ⟨hx, hzj⟩
      · exact P.meet hij ⟨hy, hzj⟩
  let paths := Function.update P.path i J
  let hpaths : SubdivisionPaths G c a b := ⟨paths, by
    intro j
    by_cases h : j = i
    · subst j; simpa [paths] using hJ
    · simpa [paths, Function.update_of_ne h] using P.ends j, by
    intro j
    by_cases h : j = i
    · subst j; simpa [paths] using hJc
    · simpa [paths, Function.update_of_ne h] using P.centres j, by
    intro j k hne
    by_cases hj : j = i
    · subst j
      simpa [paths, Function.update_of_ne hne.symm] using hmeet k hne
    · by_cases hk : k = i
      · subst k
        simpa [paths, Function.update_of_ne hj, inter_comm] using hmeet j hne.symm
      · simpa [paths, Function.update_of_ne hj, Function.update_of_ne hk] using P.meet hne⟩
  obtain ⟨e, heT, heR⟩ := hE
  have hs : hpaths.offRingEdges rings ⊂ P.offRingEdges rings := by
    refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rintro f ⟨hf, hr⟩
      obtain ⟨j, hfj⟩ := mem_iUnion.mp hf
      by_cases h : j = i
      · subst j
        have hfJ : f ∈ E(J) := by simpa [hpaths, paths] using hfj
        rcases hJE hfJ with h | h
        · exact ⟨mem_iUnion.mpr ⟨i, h.1⟩, hr⟩
        · exact (hr (hQr h)).elim
      · exact ⟨mem_iUnion.mpr ⟨j, by simpa [hpaths, paths, Function.update_of_ne h] using hfj⟩, hr⟩
    · intro heq
      have heP := hTP.edgeSet_mono heT
      have he : e ∈ hpaths.offRingEdges rings := heq.symm ▸ ⟨mem_iUnion.mpr ⟨i, heP⟩, heR⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp he.1
      by_cases h : j = i
      · subst j
        have heJ : e ∈ E(J) := by simpa [hpaths, paths] using hj
        exact (hJE heJ).elim (fun h => h.2 heT) (fun h => heR (hQr h))
      · exact disjoint_left.mp (hdis (Ne.symm h)) heP
          (by simpa [hpaths, paths, Function.update_of_ne h] using hj)
  exact (not_lt_of_ge (hmin hpaths)) (ncard_lt_ncard hs (offRingEdges_finite P rings hG))

/-- When a shortcut joins two arms of a trivalent centre, its use can
move just that centre and preserve all the incidences of the template.
An old centre shared with its fixed pendant toe is retained on the
third arm. The off-ring edge omitted from the first arm gives the
strict decrease. -/
theorem SubdivisionPaths.ring_shortcut_across_centre_blocked {V E : Type} {G : Graph V E}
    {n r : ℕ} {c : Fin n → V} {a b : Fin r → Fin n} (P : SubdivisionPaths G c a b)
    (rings : Set E) (hG : E(G).Finite) (w : Fin n) (e : Fin 3 ↪ Fin r) (t : Fin 3 → Fin n)
    (hstar : ∀ j, (a (e j) = w ∧ b (e j) = t j) ∨ (b (e j) = w ∧ a (e j) = t j))
    (ht : ∀ j, t j ≠ w)
    (hout : ∀ j ∉ range e, c w ∉ V(P.path j))
    (hfar : ∀ j, j ≠ w → c j = c w → c w ∈ range (c ∘ t))
    (hint : Pairwise fun j k : Fin 3 => V(P.path (e j)) ∩ V(P.path (e k)) = {c w})
    (hdis : Pairwise fun i j => Disjoint E(P.path i) E(P.path j))
    {x y : V} {Q I : Graph V E}
    (hmin : ∀ P' : SubdivisionPaths G (Function.update c w y) a b,
      (P.offRingEdges rings).ncard ≤ (P'.offRingEdges rings).ncard)
    (hI : IsGraphPathWithEnds (P.path (e 0)) I (c w) x) (hy : y ∈ V(P.path (e 1)))
    (hQ : IsGraphPathWithEnds G Q x y) (hQr : E(Q) ⊆ rings)
    (hQc : Disjoint V(Q) (range c)) (hE : (E(I) \ rings).Nonempty) :
    ∃ z ∈ V(Q) \ {x, y}, z ∈ ⋃ j, V(P.path j) := by
  classical
  by_contra hnone
  let A := P.path ∘ e
  have hA (j : Fin 3) : IsGraphPathWithEnds G (A j) (c w) (c (t j)) := by
    rcases hstar j with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · simpa only [A, Function.comp_apply, ha, hb] using P.ends (e j)
    · simpa only [A, Function.comp_apply, ha, hb] using (P.ends (e j)).symm
  have hx := hI.le.vertexSet_mono hI.right_mem
  have hxc : x ∉ range c := fun h => disjoint_left.mp hQc hQ.left_mem h
  have hyc : y ∉ range c := fun hy => disjoint_left.mp hQc hQ.right_mem hy
  have hqw : V(Q) ∩ (V(A 0) ∪ V(A 1) ∪ V(A 2)) ⊆ {x, y} := by
    rintro u ⟨hu, hA⟩
    by_contra hb
    apply hnone ⟨u, ⟨hu, hb⟩, ?_⟩
    rcases hA with (h | h) | h
    · exact mem_iUnion.mpr ⟨e 0, h⟩
    · exact mem_iUnion.mpr ⟨e 1, h⟩
    · exact mem_iUnion.mpr ⟨e 2, h⟩
  obtain ⟨A₀, A₁, A₂, h₀, h₁, h₂, hi₀₁, hi₀₂, hi₁₂, hV, hE', J, hJ, hdJ⟩ :=
    reroute_trivalent_junction_removes_prefix (hA 0) (hA 1) (hA 2)
      (hint (by decide : (0 : Fin 3) ≠ 1)) (hint (by decide : (0 : Fin 3) ≠ 2))
      (hint (by decide : (1 : Fin 3) ≠ 2)) hx hy
      (fun h => hxc (h.symm ▸ mem_range_self w)) (fun h => hyc (h.symm ▸ mem_range_self w)) hQ hqw
  let c' := Function.update c w y
  let A' : Fin 3 → Graph V E := ![A₀, A₁, A₂]
  let F := Function.extend e A' P.path
  have hc'w : c' w = y := Function.update_self w y c
  have hc't (j : Fin 3) : c' (t j) = c (t j) := Function.update_of_ne (ht j) _ _
  have hF (j : Fin 3) : F (e j) = A' j := e.injective.extend_apply _ _ _
  have hF' {j : Fin r} (hj : j ∉ range e) : F j = P.path j := Function.extend_apply' _ _ _ hj
  have hA' (j : Fin 3) : IsGraphPathWithEnds G (A' j) y (c (t j)) := by
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  have hi' : Pairwise fun j k : Fin 3 => V(A' j) ∩ V(A' k) = {y} := by
    intro j k hne
    fin_cases j <;> fin_cases k <;>
      first | exact (hne rfl).elim | exact hi₀₁ | exact hi₀₂ | exact hi₁₂ |
        exact (inter_comm _ _) ▸ hi₀₁ | exact (inter_comm _ _) ▸ hi₀₂ | exact (inter_comm _ _) ▸ hi₁₂
  have hV' (j : Fin 3) : V(A' j) ⊆ (⋃ k, V(A k)) ∪ V(Q) := by
    intro u hu
    have hu' : u ∈ V(A₀) ∪ V(A₁) ∪ V(A₂) := by
      fin_cases j
      · exact Or.inl (Or.inl hu)
      · exact Or.inl (Or.inr hu)
      · exact Or.inr hu
    rcases hV hu' with ((h | h) | h) | h
    · exact Or.inl (mem_iUnion.mpr ⟨0, h⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨1, h⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨2, h⟩)
    · exact Or.inr h
  have survives {u : V} (hu : u ∈ range c) (hn : u ≠ c w) : u ∈ range c' := by
    obtain ⟨j, hj⟩ := hu
    have h : j ≠ w := fun h => hn (h ▸ hj.symm)
    exact ⟨j, (Function.update_of_ne h _ _).trans hj⟩
  have old_or_new {u : V} (hu : u ∈ range c') : u ∈ range c ∨ u = y := by
    obtain ⟨j, hj⟩ := hu
    by_cases h : j = w
    · exact Or.inr (hj.symm.trans (h.symm ▸ hc'w))
    · exact Or.inl ⟨j, (Function.update_of_ne h _ _).symm.trans hj⟩
  have hA'c (j : Fin 3) : V(A' j) ∩ range c' = {y, c (t j)} := by
    refine subset_antisymm ?_ ?_
    · rintro u ⟨hu, hc'u⟩
      rcases old_or_new hc'u with hcu | rfl
      · have hat : u = c w ∨ u ∈ range (c ∘ t) := by
          rcases hV' j hu with haU | hQu
          · obtain ⟨k, hk⟩ := mem_iUnion.mp haU
            have h := (P.centres (e k)).subset ⟨hk, hcu⟩
            rcases hstar k with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · rw [ha, hb] at h
              exact h.elim Or.inl (fun h => Or.inr ⟨k, h.symm⟩)
            · rw [ha, hb] at h
              exact h.elim (fun h => Or.inr ⟨k, h.symm⟩) Or.inl
          · exact (disjoint_left.mp hQc hQu hcu).elim
        have hfaru : u ∈ range (c ∘ t) := by
          rcases hat with h | h
          · obtain ⟨k, hk⟩ := hc'u
            have hk' : k ≠ w := fun he => hyc ((hc'w.symm.trans (he ▸ hk)).symm ▸ hcu)
            exact h.symm ▸ hfar k hk'
              ((Function.update_of_ne hk' _ _).symm.trans (hk.trans h))
          · exact h
        obtain ⟨k, rfl⟩ := hfaru
        by_cases heq : j = k
        · exact Or.inr (congrArg (c ∘ t) heq.symm)
        · exact Or.inl (mem_singleton_iff.mp
            (hi' heq ▸ (show c (t k) ∈ V(A' j) ∩ V(A' k) from ⟨hu, (hA' k).right_mem⟩)))
      · exact Or.inl rfl
    · rintro u (rfl | rfl)
      · exact ⟨(hA' j).left_mem, ⟨w, hc'w⟩⟩
      · exact ⟨(hA' j).right_mem, ⟨t j, hc't j⟩⟩
  have nonstar {j : Fin r} (hj : j ∉ range e) : a j ≠ w ∧ b j ≠ w :=
    ⟨fun h => hout j hj (h ▸ (P.ends j).left_mem), fun h => hout j hj (h ▸ (P.ends j).right_mem)⟩
  have no_new {j : Fin r} (hj : j ∉ range e) : y ∉ V(P.path j) := by
    intro hyj
    exact hyc (P.meet (show e 1 ≠ j from fun h => hj ⟨1, h⟩) ⟨hy, hyj⟩)
  have hrest {j : Fin r} (hj : j ∉ range e) : V(P.path j) ∩ range c' = V(P.path j) ∩ range c := by
    refine subset_antisymm ?_ ?_
    · rintro u ⟨hu, huc⟩
      exact ⟨hu, (old_or_new huc).resolve_right (fun h => no_new hj (h ▸ hu))⟩
    · rintro u ⟨hu, huc⟩
      exact ⟨hu, survives huc (fun h => hout j hj (h ▸ hu))⟩
  have cross_contact (i : Fin 3) {j : Fin r} (hj : j ∉ range e) :
      V(A' i) ∩ V(P.path j) ⊆ range c' := by
    rintro u ⟨hu, huj⟩
    apply survives ?_ (fun h => hout j hj (h ▸ huj))
    rcases hV' i hu with hu | hQu
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hu
      exact P.meet (fun h => hj ⟨k, h⟩) ⟨hk, huj⟩
    · have hxy : u ∈ ({x, y} : Set V) := by
        by_contra h
        exact hnone ⟨u, ⟨hQu, h⟩, mem_iUnion.mpr ⟨j, huj⟩⟩
      rcases hxy with rfl | rfl
      · exact P.meet (fun h => hj ⟨0, h⟩) ⟨hx, huj⟩
      · exact (no_new hj huj).elim
  let P' : SubdivisionPaths G c' a b := ⟨F, by
    intro j
    by_cases hj : j ∈ range e
    · obtain ⟨k, rfl⟩ := hj
      rw [hF]
      rcases hstar k with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · simpa only [ha, hb, hc'w, hc't] using hA' k
      · simpa only [ha, hb, hc'w, hc't] using (hA' k).symm
    · simpa only [hF' hj, c', Function.update_of_ne (nonstar hj).1,
        Function.update_of_ne (nonstar hj).2] using P.ends j, by
    intro j
    by_cases hj : j ∈ range e
    · obtain ⟨k, rfl⟩ := hj
      rw [hF]
      rcases hstar k with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · simpa only [ha, hb, hc'w, hc't] using hA'c k
      · simpa only [ha, hb, hc'w, hc't, pair_comm] using hA'c k
    · rw [hF' hj, hrest hj]
      simpa only [c', Function.update_of_ne (nonstar hj).1,
        Function.update_of_ne (nonstar hj).2] using P.centres j, by
    intro i j hij
    by_cases hi : i ∈ range e <;> by_cases hj : j ∈ range e
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨l, rfl⟩ := hj
      rw [hF, hF, hi' (fun h => hij (congrArg e h))]
      exact singleton_subset_iff.mpr ⟨w, hc'w⟩
    · obtain ⟨k, rfl⟩ := hi
      rw [hF, hF' hj]
      exact cross_contact k hj
    · obtain ⟨k, rfl⟩ := hj
      rw [hF' hi, hF, inter_comm]
      exact cross_contact k hi
    · rw [hF' hi, hF' hj]
      exact fun u hu => survives (P.meet hij hu) (fun h => hout i hi (h ▸ hu.1))⟩
  have hJ' := eq_of_isGraphPathWithEnds_le (hA 0) (hJ.mono (hA 0).le) hJ.le
    (hI.mono (hA 0).le) hI.le
  obtain ⟨f, hf, hfR⟩ := hE
  have hfA := hI.le.edgeSet_mono hf
  have hsubset : P'.offRingEdges rings ⊂ P.offRingEdges rings := by
    refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rintro z ⟨hz, hzr⟩
      obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
      change z ∈ E(F j) at hzj
      by_cases hj : j ∈ range e
      · obtain ⟨k, rfl⟩ := hj
        rw [hF] at hzj
        have hf' : z ∈ E(A₀) ∪ E(A₁) ∪ E(A₂) := by
          fin_cases k
          · exact Or.inl (Or.inl hzj)
          · exact Or.inl (Or.inr hzj)
          · exact Or.inr hzj
        rcases hE' hf' with ((h | h) | h) | h
        · exact ⟨mem_iUnion.mpr ⟨e 0, h⟩, hzr⟩
        · exact ⟨mem_iUnion.mpr ⟨e 1, h⟩, hzr⟩
        · exact ⟨mem_iUnion.mpr ⟨e 2, h⟩, hzr⟩
        · exact (hzr (hQr h)).elim
      · rw [hF' hj] at hzj
        exact ⟨mem_iUnion.mpr ⟨j, hzj⟩, hzr⟩
    · intro heq
      have hf' : f ∈ P'.offRingEdges rings := heq.symm ▸ ⟨mem_iUnion.mpr ⟨e 0, hfA⟩, hfR⟩
      obtain ⟨j, hfj⟩ := mem_iUnion.mp hf'.1
      change f ∈ E(F j) at hfj
      by_cases hj : j ∈ range e
      · obtain ⟨k, rfl⟩ := hj
        rw [hF] at hfj
        apply disjoint_left.mp hdJ (hJ'.symm ▸ hf)
        fin_cases k
        · exact Or.inl (Or.inl hfj)
        · exact Or.inl (Or.inr hfj)
        · exact Or.inr hfj
      · rw [hF' hj] at hfj
        exact disjoint_left.mp (hdis (fun h => hj ⟨0, h⟩)) hfA hfj
  exact (not_lt_of_ge (hmin P')) (ncard_lt_ncard hsubset (offRingEdges_finite P rings hG))

end Paper2.ExtLinkages
