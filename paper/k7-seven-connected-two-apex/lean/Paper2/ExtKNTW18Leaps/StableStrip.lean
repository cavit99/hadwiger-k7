module

public import Paper2.ExtKNTW18Leaps.RegionLocalization
public import Paper2.ExtKNTW18Leaps.Jump
import GraphMinor.GM09.Section2e
import GraphMinor.GM06.Section3Basic

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type}

/-- Retain the crossing bump and all feet while replacing the ordinary
bumps by a disjoint transaction. -/
def Leap.withOrdinaryBumps {S : Society V E} {n : ℕ} (L : Leap S n)
    (P : Fin n → Graph V E)
    (hp : ∀ i, IsBump S (P i) (L.left i.succ) (L.right i.succ))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hx : ∀ i, Disjoint V(L.path 0) V(P i)) : Leap S n where
  feet := L.feet
  path := Fin.cases (L.path 0) P
  clockwise := L.clockwise
  bump := Fin.cases (L.bump 0) hp
  disjoint := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact hx j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hx i).symm
      | succ j => exact hd (fun e => hij (congrArg Fin.succ e))

/-- Stabilise an orderly transaction while avoiding vertices that can
reach the remaining boundary within the protected set. The traversal
lists of the new bumps are the indexed spokes of the stable linkage. -/
theorem exists_stable_rerouting_of_bumps {S : Society V E} {n : ℕ}
    (hc : S.IsKConnected 3) {P : Fin n → Graph V E} {u v : Fin n → V}
    (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j)) {D : Set V}
    (havoid : ∀ i, Disjoint V(P i) D)
    (hD : ∀ z ∈ D, ∃ a ∈ S.Ω.bar, ∃ W : GraphWalk S.G z a, ∀ w ∈ W.support, w ∈ D) :
    ∃ (R₀ R : OrderedLinkage S.G (S.Ω.bar \ range v) (range v) n)
      (Q : Fin n → Graph V E) (hq : ∀ i, IsBump S (Q i) (u i) (v i)),
      (∀ i, range (R₀.vertex i) = V(P i)) ∧ R₀.IsAdmissibleRerouting R D ∧
      Relation.ReflTransGen OrderedLinkage.IsProperRerouting R₀ R ∧
      (∀ i, (pathWalkTS (hq i).1.1.symm).support = List.ofFn (R.vertex i)) ∧
      Pairwise (fun i j => Disjoint V(Q i) V(Q j)) ∧ (∀ i, Disjoint V(Q i) D) ∧
      R.frame = S.Ω.bar ∪ ⋃ i, V(Q i) ∧
      V(S.G) \ R.frame ⊆ R.StableOutside ∧
      ∀ i (p q : Fin (R.length i + 1)), S.G.Adj (R.vertex i p) (R.vertex i q) →
        p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1 := by
  classical
  let A := S.Ω.bar \ range v
  let B := range v
  have hB : B ⊆ S.Ω.bar := fun _ ⟨i, hi⟩ => hi ▸ (hp i).1.2.2.2
  have hbar : A ∪ B = S.Ω.bar := sdiff_union_of_subset hB
  have hleft (i : Fin n) : u i ∈ A := by
    refine ⟨(hp i).1.2.2.1, ?_⟩
    rintro ⟨j, h⟩
    by_cases hij : i = j
    · subst j
      exact (hp i).1.2.1 h.symm
    · exact Set.disjoint_left.mp (hd hij) (hp i).1.1.left_mem (h ▸ (hp j).1.1.right_mem)
  have hpath (i : Fin n) : IsFromToPathWithEnds S.G (P i) A B (u i) (v i) := by
    refine ⟨(hp i).1.1, ?_, ?_⟩
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(hp i).1.1.left_mem, hleft i⟩)
      rintro x ⟨hx, ha⟩
      rcases (hp i).2 ⟨hx, ha.1⟩ with h | h
      · exact h
      · exact (ha.2 (h.symm ▸ mem_range_self i)).elim
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(hp i).1.1.right_mem, mem_range_self i⟩)
      rintro x ⟨hx, hb⟩
      rcases (hp i).2 ⟨hx, hB hb⟩ with h | h
      · exact ((hleft i).2 (h ▸ hb)).elim
      · exact h
  obtain ⟨R₀, hR₀, hWalk₀, hinj₀⟩ := OrderedLinkage.of_disjoint_paths hpath hd
  have hend₀ (i : Fin n) : R₀.vertex i 0 = u i ∧ R₀.vertex i (Fin.last (R₀.length i)) = v i := by
    exact ⟨(hpath i).eq_left_of_mem_X (hR₀ i ▸ mem_range_self _) ((R₀.mem_source i _).mpr rfl),
      (hpath i).eq_right_of_mem_Y (hR₀ i ▸ mem_range_self _) ((R₀.mem_target i _).mpr rfl)⟩
  have hadm : R₀.IsAdmissibleRerouting R₀ D := by
    refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, hinj₀, fun i j =>
      Set.disjoint_left.mp (havoid i) (hR₀ i ▸ mem_range_self j)⟩
    intro i
    obtain ⟨W, hW, hW'⟩ := hWalk₀ i
    rw [(hend₀ i).1, (hend₀ i).2]
    exact ⟨W.mono (hp i).1.1.le, by simpa [GraphWalk.IsSimple] using hW, by simpa using hW'.symm⟩
  obtain ⟨R, hR, hproper, hstable, hchord⟩ :=
    OrderedLinkage.exists_stable_rerouting hc hbar.symm.subset hadm (fun z hz => by
      simpa only [hbar] using hD z hz)
  have hend (i : Fin n) : R.vertex i 0 = u i ∧ R.vertex i (Fin.last (R.length i)) = v i :=
    ⟨(hR.1 i).1.trans (hend₀ i).1, (hR.1 i).2.trans (hend₀ i).2⟩
  have walks (i : Fin n) : ∃ W : GraphWalk S.G (u i) (v i),
      W.IsSimple ∧ W.support = List.ofFn (R.vertex i) := by
    rw [← (hend i).1, ← (hend i).2]
    exact hR.2.1 i
  choose W hW hW' using walks
  let Q (i : Fin n) := walkSubgraph (W i)
  have hQV (i : Fin n) : V(Q i) = range (R.vertex i) := by
    change V(walkSubgraph (W i)) = range (R.vertex i)
    rw [vertexSet_walkSubgraph, hW' i]
    exact Set.ext fun _ => List.mem_ofFn
  have hq (i : Fin n) : IsBump S (Q i) (u i) (v i) := by
    refine ⟨⟨isGraphPathWithEnds_walkSubgraph (hW i), (hp i).1.2⟩, ?_⟩
    rintro x ⟨hx, hb⟩
    obtain ⟨j, rfl⟩ := (hQV i).subset hx
    rcases show R.vertex i j ∈ A ∪ B from hbar.symm ▸ hb with ha | hb
    · exact Or.inl (((R.mem_source i j).mp ha).symm ▸ (hend i).1)
    · exact Or.inr (((R.mem_target i j).mp hb).symm ▸ (hend i).2)
  refine ⟨R₀, R, Q, hq, hR₀, hR, hproper, ?_, ?_, ?_, ?_, hstable, hchord⟩
  · intro i
    rw [← hW' i]
    let U := pathWalkTS (hq i).1.1.symm
    change U.support = (W i).support
    have hEdges : ∀ e ∈ (W i).edges, e ∈ (U.mono (hq i).1.1.le).edges := by
      intro e he
      rw [GraphWalk.edges_mono]
      have heQ : e ∈ E(Q i) :=
        (edgeSet_walkSubgraph (W i)).symm ▸ (show e ∈ {f | f ∈ (W i).edges} from he)
      have heU : e ∈ ({f | f ∈ U.edges} : Set E) :=
        (edgeSet_eq_edges_pathWalkTS (hq i).1.1.symm) ▸ heQ
      exact heU
    have he := support_eq_of_isSimple_of_subset (U.mono (hq i).1.1.le) (W i)
      (by simpa [GraphWalk.IsSimple] using isSimple_pathWalkTS (hq i).1.1.symm) (hW i) hEdges
    exact (he.trans (GraphWalk.support_mono _ U)).symm
  · intro i j hij
    rw [hQV i, hQV j]
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨p, rfl⟩ ⟨q, hq'⟩
    exact hij (congrArg Sigma.fst (hR.2.2.1 (a₁ := ⟨j,q⟩) (a₂ := ⟨i,p⟩) hq')).symm
  · intro i
    rw [hQV i]
    exact Set.disjoint_left.mpr (fun _ ⟨j, h⟩ hx => hR.2.2.2 i j (h.symm ▸ hx))
  · rw [OrderedLinkage.frame]
    change A ∪ B ∪ ⋃ i, range (R.vertex i) = _
    simp only [hbar, hQV]

/-- On a strip, the ambient transaction frame meets the strip graph
exactly on its rim. -/
theorem strip_frame_inter_eq_rim {S T : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i)) (hn : n ≠ 0)
    {i : Fin (n + 1)} (hRim : T.Ω.IsOrbitList (stripOrbit hp i))
    (hbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (hdis : ∀ j, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(P j)) :
    (S.Ω.bar ∪ ⋃ j, V(P j)) ∩ V(T.G) = T.Ω.bar := by
  have on_forward (j : Fin n) (x : V) :
      x ∈ (pathWalkTS (hp j).1.1.symm).support ↔ x ∈ V(P j) :=
    Iff.of_eq (congrArg (fun A : Set V => x ∈ A) (vertexSet_eq_support_pathWalkTS (hp j).1.1.symm).symm)
  have on_backward (j : Fin n) (x : V) :
      x ∈ (pathWalkTS (hp j).1.1).support ↔ x ∈ V(P j) :=
    Iff.of_eq (congrArg (fun A : Set V => x ∈ A) (vertexSet_eq_support_pathWalkTS (hp j).1.1).symm)
  have on_arc {a b x : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hx : x ∈ S.Ω.intervalList ha hb) :
      x ∈ S.Ω.bar := by
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [S.Ω.getElem_intervalList ha hb hr]
    exact S.Ω.iterate_mem _ ha
  have rim_enter {j : Fin n} {x : V} (h : x ∈ V(P j)) (hj : i = j.castSucc ∨ i = j.succ) :
      x ∈ stripOrbit hp i := by
    by_cases h₀ : i.val = 0
    · have he : j = ⟨0, Nat.pos_of_ne_zero hn⟩ := Fin.ext (by
        rcases hj with e | e
        · exact (congrArg Fin.val e).symm.trans h₀
        · have h := congrArg Fin.val e
          change i.val = j.val + 1 at h
          omega)
      rw [stripOrbit, dite_eq_right hn, dite_eq_left h₀, stripOrbitOuter, ← he]
      exact List.mem_append_left _ ((on_forward j x).mpr h)
    by_cases hₙ : i.val = n
    · have he : j = ⟨n - 1, by omega⟩ := Fin.ext (by
        rcases hj with e | e
        · exact (ne_of_lt j.isLt ((congrArg Fin.val e).symm.trans hₙ)).elim
        · have h := congrArg Fin.val e
          change i.val = j.val + 1 at h
          change j.val = n - 1
          omega)
      rw [stripOrbit, dite_eq_right hn, dite_eq_right h₀, dite_eq_left hₙ, stripOrbitInner, ← he]
      exact List.mem_append_left _ ((on_backward j x).mpr h)
    rw [stripOrbit, dite_eq_right hn, dite_eq_right h₀, dite_eq_right hₙ, stripOrbitBetween]
    rcases hj with e | e
    · have he : (⟨i.val, by have := i.isLt; omega⟩ : Fin n) = j := by
        apply Fin.ext
        exact congrArg (fun a : Fin (n + 1) => a.val) e
      rw [he]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ((on_forward j x).mpr h)))
    · have he : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin n) = j := Fin.ext (by
        have h := congrArg Fin.val e
        change i.val = j.val + 1 at h
        change i.val - 1 = j.val
        omega)
      rw [he]
      exact List.mem_append_left _ (List.mem_append_right _ ((on_backward j x).mpr h))
  apply subset_antisymm
  · rintro x ⟨(hx | hx), hxT⟩
    · exact hbar ⟨hx, hxT⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have he : i = j.castSucc ∨ i = j.succ := by
        by_contra! hh
        exact Set.disjoint_left.mp (hdis j hh.1 hh.2) hxT hj
      exact hRim.2.2.1 ▸ (show x ∈ {a | a ∈ stripOrbit hp i} from rim_enter hj he)
  · intro x hx
    refine ⟨?_, T.bar_subset hx⟩
    have hx' : x ∈ stripOrbit hp i :=
      (show x ∈ {a | a ∈ stripOrbit hp i} from hRim.2.2.1.symm ▸ hx)
    have from_path {j : Fin n} (h : x ∈ V(P j)) : x ∈ S.Ω.bar ∪ ⋃ j, V(P j) :=
      Or.inr (mem_iUnion.mpr ⟨j, h⟩)
    unfold stripOrbit at hx'
    rw [dite_eq_right hn] at hx'
    split at hx'
    · rcases List.mem_append.mp hx' with h | h
      · exact from_path ((on_forward _ x).mp h)
      · exact Or.inl (on_arc _ _ h)
    · split at hx'
      · rcases List.mem_append.mp hx' with h | h
        · exact from_path ((on_backward _ x).mp h)
        · exact Or.inl (on_arc _ _ h)
      · simp only [stripOrbitBetween, List.mem_append] at hx'
        rcases hx' with ((h | h) | h) | h
        · exact from_path ((on_forward _ x).mp h)
        · exact Or.inl (on_arc _ _ h)
        · exact from_path ((on_backward _ x).mp h)
        · exact Or.inl (on_arc _ _ h)

end Paper2.ExtKNTW18Leaps
