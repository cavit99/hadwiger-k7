module

public import Paper2.HighTangle.FanIntervals
public import Paper2.HighTangle.Fans

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- With the three feet in order, the outside arms give the through-path
and the middle rail extends the rung made by the star bypass. -/
theorem fan_ladder_routing_of_arms {x u v : V} (C : G.Walk u u) (D : G.Walk v v)
    (F : Fan G x (walkVertices C) 3) (p q : Fin 3 → ℕ) (hp : StrictMono p)
    (hC : ∀ i, p i < C.length) (hD : ∀ i, q i < D.length)
    (feet : ∀ i, F.last i = C.getVert (p i)) (centre : x ∉ walkVertices C ∪ walkVertices D)
    (touch : ∀ i, walkVertices (F.walk i) ∩ walkVertices C = {F.last i})
    (far : ∀ i, Disjoint (walkVertices (F.walk i)) (walkVertices D))
    (rail : ∀ i, G.Walk (F.last i) (D.getVert (q i)))
    (railPath : ∀ i, (rail i).IsPath)
    (railApart : Pairwise fun i j => Disjoint (walkVertices (rail i)) (walkVertices (rail j)))
    (railRim : ∀ i, Disjoint (walkInterior (rail i)) (walkVertices C ∪ walkVertices D))
    (railFan : ∀ i, walkVertices (rail i) ∩ F.vertices = {F.last i})
    {S : Set V} (starRims : Disjoint S (walkVertices C ∪ walkVertices D))
    (starRail : ∀ i, Disjoint S (walkVertices (rail i)))
    {z : V} (B : G.Walk (F.last 0) (F.last 2)) (P : G.Walk z (F.last 1))
    (hP : P.IsPath) (hxP : x ∈ walkInterior P) (hBP : walkVertices B ∩ walkVertices P = {z})
    (hBM : Disjoint (walkVertices B) (walkVertices (F.walk 1)))
    (hB : walkVertices B ⊆ F.vertices ∪ S) (hPs : walkVertices P ⊆ F.vertices) :
    ∃ R : FanLadderRouting C D, R.left = p 0 ∧ R.right = p 2 ∧ R.middle = q 1 ∧
      R.other 0 = q 0 ∧ R.other 1 = q 2 ∧ R.centre = x ∧
      R.vertices ⊆ (F.vertices ∪ ⋃ i, walkVertices (rail i)) ∪ S := by
  let arm (i : Fin 3) := (F.walk i).cons (F.edge i)
  have hArm (i) : (arm i).IsPath := (F.isPath i).cons (F.center_avoided i)
  have armMem (i) : walkVertices (arm i) ⊆ F.vertices := by
    intro a h
    exact (List.mem_cons.1 h).imp_right (fun ha => mem_iUnion.2 ⟨i, ha⟩)
  have meet {w a : V} {L M : Set V} (h : L ∩ M = {a}) (hl : w ∈ L) (hm : w ∈ M) :
      w = a := by
    have hw : w ∈ L ∩ M := ⟨hl, hm⟩
    rwa [h] at hw
  have fanOnC : ∀ w ∈ F.vertices, w ∈ walkVertices C → ∃ i, w = F.last i := by
    rintro w (rfl | hw) hwC
    · exact (centre (Or.inl hwC)).elim
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact ⟨i, meet (touch i) hi hwC⟩
  have fanOffD : Disjoint F.vertices (walkVertices D) := by
    refine Set.disjoint_left.2 ?_
    rintro w (rfl | hw) wd
    · exact centre (Or.inr wd)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact Set.disjoint_left.1 (far i) hi wd
  have hbz : z ∈ walkVertices B := (hBP.symm ▸ mem_singleton z : z ∈ walkVertices B ∩ walkVertices P).1
  let A := (arm 0).reverse.append (arm 2)
  have hA : A.IsPath := by
    apply append_isPath (hArm 0).reverse (hArm 2)
    intro w h0 h2
    have h0' : w ∈ (arm 0).support := by simpa only [Walk.support_reverse, List.mem_reverse] using h0
    rcases List.mem_cons.1 h0' with hw | h0'
    · exact hw
    · rcases List.mem_cons.1 h2 with hw | h2
      · exact hw
      · exact (Set.disjoint_left.1 (F.disjoint (show (0 : Fin 3) ≠ 2 by decide)) h0' h2).elim
  have hAV : walkVertices A = walkVertices (arm 0) ∪ walkVertices (arm 2) := by
    ext w
    change w ∈ ((arm 0).reverse.append (arm 2)).support ↔ _
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    rfl
  have hAs : walkVertices A ⊆ F.vertices := hAV.symm ▸ union_subset (armMem 0) (armMem 2)
  have hAin : Disjoint (walkInterior A) (walkVertices C ∪ walkVertices D) := by
    refine Set.disjoint_left.2 ?_
    rintro w ⟨hw, hn⟩ (h | h)
    · obtain h0 | h2 := hAV ▸ hw
      · rcases List.mem_cons.1 h0 with rfl | hw'
        · exact centre (Or.inl h)
        · exact hn (Or.inl (meet (touch 0) hw' h))
      · rcases List.mem_cons.1 h2 with rfl | hw'
        · exact centre (Or.inl h)
        · exact hn (Or.inr (meet (touch 2) hw' h))
    · exact Set.disjoint_left.1 fanOffD (hAs hw) h
  have hAR (i : Fin 3) : Disjoint (walkInterior A) (walkVertices (rail i)) := by
    refine Set.disjoint_left.2 fun w h h' => ?_
    have he := meet (railFan i) h' (hAs h.1)
    exact Set.disjoint_left.1 hAin h (Or.inl (he.symm ▸ F.last_mem i))
  have hBC : Disjoint (walkInterior B) (walkVertices C) := by
    refine Set.disjoint_left.2 fun w ⟨hw, hne⟩ hwC => ?_
    rcases hB hw with hf | hs
    · obtain ⟨i, he⟩ := fanOnC w hf hwC
      fin_cases i
      · exact hne (Or.inl he)
      · exact Set.disjoint_left.1 hBM hw (he.symm ▸ (F.walk 1).end_mem_support)
      · exact hne (Or.inr he)
    · exact Set.disjoint_left.1 starRims hs (Or.inl hwC)
  have hBD : Disjoint (walkVertices B) (walkVertices D) := by
    refine Set.disjoint_left.2 fun w hb hd => ?_
    rcases hB hb with hf | hs
    · exact Set.disjoint_left.1 fanOffD hf hd
    · exact Set.disjoint_left.1 starRims hs (Or.inr hd)
  let W := P.append (rail 1)
  have hW : W.IsPath := by
    exact append_isPath hP (railPath 1) fun _ ha hb => meet (railFan 1) hb (hPs ha)
  have hWV : walkVertices W = walkVertices P ∪ walkVertices (rail 1) :=
    Set.ext fun _ => Walk.mem_support_append_iff _ _
  have hWc : walkInterior W ∩ walkVertices C ⊆ C.getVert '' Ioo (p 0) (p 2) := by
    rintro w ⟨⟨hw, hn⟩, hwC⟩
    have hmid : w = F.last 1 := by
      rcases hWV ▸ hw with hw | hw
      · obtain ⟨i, he⟩ := fanOnC w (hPs hw) hwC
        fin_cases i
        · exact (hn (Or.inl (meet hBP (show w ∈ walkVertices B from he.symm ▸ B.start_mem_support) hw))).elim
        · exact he
        · exact (hn (Or.inl (meet hBP (show w ∈ walkVertices B from he.symm ▸ B.end_mem_support) hw))).elim
      · by_contra! h
        exact Set.disjoint_left.1 (railRim 1) ⟨hw, fun k => k.elim h (fun e => hn (Or.inr e))⟩ (Or.inl hwC)
    exact ⟨p 1, ⟨hp (show (0 : Fin 3) < 1 by decide), hp (show (1 : Fin 3) < 2 by decide)⟩,
      (feet 1).symm.trans hmid.symm⟩
  have hWD : Disjoint (walkInterior W) (walkVertices D) := by
    refine Set.disjoint_left.2 fun w ⟨hw, hn⟩ hd => ?_
    rcases hWV ▸ hw with hw | hw
    · exact Set.disjoint_left.1 fanOffD (hPs hw) hd
    · have hk : w ≠ F.last 1 := fun e => Set.disjoint_left.1 fanOffD (e.symm ▸ hPs P.end_mem_support) hd
      exact Set.disjoint_left.1 (railRim 1) ⟨hw, fun h => h.elim hk (fun e => hn (Or.inr e))⟩ (Or.inr hd)
  have hWB : Disjoint (walkInterior W) (walkVertices B) := by
    refine Set.disjoint_left.2 fun w ⟨hw, hn⟩ hb => ?_
    rcases hWV ▸ hw with hw | hw
    · exact hn (Or.inl (meet hBP hb hw))
    · rcases hB hb with hf | hs
      · have eq := meet (railFan 1) hw hf
        exact Set.disjoint_left.1 hBM hb (eq.symm ▸ (F.walk 1).end_mem_support)
      · exact Set.disjoint_left.1 (starRail 1) hs hw
  have hxW : x ∈ walkInterior W :=
    ⟨hWV.symm ▸ Or.inl hxP.1, fun h => h.elim (fun e => hxP.2 (Or.inl e))
      (fun e => centre (Or.inr (e.symm ▸ D.getVert_mem_support _)))⟩
  let i (s : Fin 2) : Fin 3 := if s = 0 then 0 else 2
  have hCut (s : Fin 2) : F.last (i s) = C.getVert (if s = 0 then p 0 else p 2) := by
    fin_cases s <;> simp [i, feet]
  let rails (s : Fin 2) := (rail (i s)).copy (hCut s) rfl
  let R : FanLadderRouting C D := {
    left := p 0
    right := p 2
    other := q ∘ i
    middle := q 1
    width := hp (by decide)
    bound := hC 2
    other_bound := fun s => hD (i s)
    middle_bound := hD 1
    centre := x
    port := z
    across := A.copy (feet 0) (feet 2)
    across_path := (A.isPath_copy _ _).2 hA
    across_off_rims := by simpa [walkInterior, walkVertices, ← feet 0, ← feet 2] using hAin
    centre_across := by
      have hx : x ∈ walkVertices A := by
        rw [hAV]
        exact Or.inl (arm 0).start_mem_support
      have hne (i : Fin 3) : x ≠ F.last i := by
        intro e
        have hm := congrArg (fun w : V => w ∈ (F.walk i).support) e
        exact F.center_avoided i (hm.mpr (F.walk i).end_mem_support)
      simpa only [walkInterior, walkVertices, Walk.support_copy, ← feet 0, ← feet 2] using
        (show x ∈ walkInterior A from ⟨hx, fun h => h.elim (hne 0) (hne 2)⟩)
    rail := rails
    rail_path := fun s => ((rail (i s)).isPath_copy _ _).2 (railPath (i s))
    rail_off_rims := fun s => by simpa [rails, walkInterior, walkVertices, ← hCut s] using railRim (i s)
    rails_disjoint := by
      intro s t h
      have hi : i s ≠ i t := by fin_cases s <;> fin_cases t <;> first | contradiction | decide
      simpa [rails, walkVertices] using railApart hi
    across_off_rail := fun s => by simpa [rails, walkInterior, walkVertices, ← feet 0, ← feet 2] using hAR (i s)
    bypass := B.copy (feet 0) (feet 2)
    bypass_on_rim := by simpa [walkInterior, walkVertices, ← feet 0, ← feet 2] using hBC
    bypass_off_other_rim := by simpa [walkVertices] using hBD
    port_mem := by simpa [walkVertices] using hbz
    rung := W
    rung_path := hW
    rung_on_rim := hWc
    rung_off_other_rim := hWD
    rung_off_bypass := by simpa [walkVertices] using hWB
    centre_rung := hxW }
  refine ⟨R, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have railSub (j : Fin 3) : walkVertices (rail j) ⊆ (F.vertices ∪ ⋃ i, walkVertices (rail i)) ∪ S :=
    (subset_iUnion (fun i => walkVertices (rail i)) j).trans (subset_union_right.trans subset_union_left)
  have fanSub : F.vertices ⊆ (F.vertices ∪ ⋃ i, walkVertices (rail i)) ∪ S :=
    subset_union_left.trans subset_union_left
  apply union_subset (union_subset ?_ ?_) (union_subset ?_ ?_)
  · simpa [R, walkVertices] using hAs.trans fanSub
  · apply iUnion_subset
    intro j
    simpa [R, rails, walkVertices] using railSub (i j)
  · simpa [R, walkVertices] using hB.trans (union_subset fanSub subset_union_right)
  · rw [show walkVertices R.rung = _ from hWV]
    exact union_subset (hPs.trans fanSub) (railSub 1)

end Paper2.HighTangle
