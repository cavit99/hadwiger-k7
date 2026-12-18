import PaperFour.FourRootRimMixedContacts
import PaperFour.BagModel

namespace PaperFour.FourRootAlternatingModel
open C21 C21.Graph Finset
open scoped Classical
theorem alternating_walk_split {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) :
    ∀ u v : V, u ≠ v → u ∈ p.support → v ∈ p.support →
      ∃ x y : V, ∃ q : G.Walk a x, ∃ r : G.Walk y b,
        G.Adj x y ∧ p.support = q.support ++ r.support ∧
          ((u ∈ q.support ∧ v ∈ r.support) ∨
            (v ∈ q.support ∧ u ∈ r.support)) := by
  induction p with
  | @nil x =>
      intro u v huv hu hv
      change u ∈ [x] at hu
      change v ∈ [x] at hv
      have eu : u = x := by simpa using hu
      have ev : v = x := by simpa using hv
      exact (huv (eu.trans ev.symm)).elim
  | @cons x y z e p ih =>
      intro u v huv hu hv
      change u ∈ x :: p.support at hu
      change v ∈ x :: p.support at hv
      rcases List.mem_cons.mp hu with eu | hu'
      · have hv' : v ∈ p.support :=
          (List.mem_cons.mp hv).resolve_left (fun ev => huv (eu.trans ev.symm))
        refine ⟨x, y, SimpleGraph.Walk.nil, p, e, rfl, Or.inl ⟨?_, hv'⟩⟩
        change u ∈ [x]
        simp [eu]
      · rcases List.mem_cons.mp hv with ev | hv'
        · refine ⟨x, y, SimpleGraph.Walk.nil, p, e, rfl, Or.inr ⟨?_, hu'⟩⟩
          change v ∈ [x]
          simp [ev]
        · obtain ⟨s, t, q, r, est, hs, hmarks⟩ := ih u v huv hu' hv'
          refine ⟨s, t, SimpleGraph.Walk.cons e q, r, est, ?_, ?_⟩
          · change x :: p.support = x :: (q.support ++ r.support)
            rw [hs]
          · rcases hmarks with h | h
            · exact Or.inl ⟨List.mem_cons_of_mem x h.1, h.2⟩
            · exact Or.inr ⟨List.mem_cons_of_mem x h.1, h.2⟩

theorem alternating_walk_support_within {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support) :
    C21.Within G (fun w => w ∈ p.support) u v := by
  have fromStart {s t : V} (q : G.Walk s t) :
      ∀ w ∈ q.support, C21.Within G (fun k => k ∈ q.support) s w := by
    induction q with
    | @nil x =>
        intro w hw
        change w ∈ [x] at hw
        have e : w = x := by simpa using hw
        rw [e] at hw ⊢
        exact .refl hw
    | @cons x y z e q ih =>
        intro w hw
        change w ∈ x :: q.support at hw
        have hx : x ∈ (SimpleGraph.Walk.cons e q).support := by
          change x ∈ x :: q.support
          simp
        rcases List.mem_cons.mp hw with ew | hw'
        · rw [ew]
          exact .refl hx
        · have hy : y ∈ q.support := by
            cases q <;> simp [SimpleGraph.Walk.support]
          have liftMem (k : V) (hk : k ∈ q.support) :
              k ∈ (SimpleGraph.Walk.cons e q).support :=
            List.mem_cons_of_mem x hk
          have hxy : C21.Within G (fun k => k ∈ (SimpleGraph.Walk.cons e q).support) x y :=
            .step (.refl hx) e (liftMem y hy)
          exact hxy.trans (C21.Within.mono liftMem (ih w hw'))
  exact (fromStart p u hu).reverse.trans (fromStart p v hv)
private theorem alternating_append_disjoint {V : Type} {l r : List V}
    (h : (l ++ r).Nodup) : Disjoint {w | w ∈ l} {w | w ∈ r} := by
  apply Set.disjoint_left.mpr
  induction l with
  | nil =>
      intro w hw
      change w ∈ ([] : List V) at hw
      simp at hw
  | cons x l ih =>
      change (x :: (l ++ r)).Nodup at h
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
      intro w hw hr
      change w ∈ x :: l at hw
      change w ∈ r at hr
      rcases List.mem_cons.mp hw with e | hw'
      · apply hx
        rw [← e]
        exact List.mem_append.mpr (Or.inr hr)
      · exact ih ht hw' hr

private theorem alternating_walk_ends {V : Type} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) : s ∈ p.support ∧ t ∈ p.support := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | cons e p ih =>
      exact ⟨by simp [SimpleGraph.Walk.support], List.mem_cons_of_mem _ ih.2⟩

theorem four_root_alternating_bags
    (V : Type) (G : SimpleGraph V) (L : List V) (a b c d : V)
    (P : G.Walk a c) (Q : G.Walk b d) :
    let next := fun (i : Fin L.length) =>
      (⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin L.length)
    L.Nodup → List.Sublist [a,b,c,d] L → P.IsPath → Q.IsPath →
      (∀ v ∈ P.support, v ∉ Q.support) →
      (∀ i : Fin L.length, G.Adj (L.get i) (L.get (next i))) →
      (∀ i : Fin L.length, (L.get i ∈ P.support ∧ L.get (next i) ∈ Q.support) ∨
        (L.get i ∈ Q.support ∧ L.get (next i) ∈ P.support)) →
      ∃ F : Fin 4 → Set V,
        (∀ i, [a,b,c,d].get i ∈ F i) ∧
        (∀ i v, v ∈ F i → v ∈ P.support ∨ v ∈ Q.support) ∧
        (∀ i x, x ∈ F i → ∀ y, y ∈ F i → C21.Within G (fun v => v ∈ F i) x y) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        (∀ i j, i ≠ j → ∃ x ∈ F i, ∃ y ∈ F j, G.Adj x y) := by
  dsimp only
  intro hL hsub hP hQ hPQ hAdj halt
  let next : Fin L.length → Fin L.length := fun i =>
    ⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  change (∀ i, G.Adj (L.get i) (L.get (next i))) at hAdj
  change (∀ i, (L.get i ∈ P.support ∧ L.get (next i) ∈ Q.support) ∨
    (L.get i ∈ Q.support ∧ L.get (next i) ∈ P.support)) at halt
  have hPnd : P.support.Nodup := by
    first | exact hP.support_nodup | exact hP | exact?
  have hQnd : Q.support.Nodup := by
    first | exact hQ.support_nodup | exact hQ | exact?
  have hac : a ≠ c := by
    intro e
    have hn : ([a,b,c,d] : List V).Nodup := hsub.nodup hL
    exact (List.nodup_cons.mp hn).1 (by simp [e])
  obtain ⟨s, t, p₀, p₁, ep, hp, _⟩ :=
    alternating_walk_split P a c hac (alternating_walk_ends P).1
      (alternating_walk_ends P).2
  let A : Set V := {w | w ∈ p₀.support}
  let C : Set V := {w | w ∈ p₁.support}
  let Z : Set V := {w | w ∈ Q.support}
  have ha : a ∈ A := (alternating_walk_ends p₀).1
  have hc : c ∈ C := (alternating_walk_ends p₁).2
  have hpUnion (w : V) : w ∈ P.support ↔ w ∈ A ∪ C := by
    change w ∈ P.support ↔ w ∈ p₀.support ∨ w ∈ p₁.support
    rw [hp, List.mem_append]
  have hAC : Disjoint A C :=
    alternating_append_disjoint (by rw [← hp]; exact hPnd)
  have hAZ : Disjoint (A ∪ C) Z := by
    apply Set.disjoint_left.mpr
    intro w hw hz
    exact hPQ w ((hpUnion w).mpr hw) hz
  have halt' : ∀ i : Fin L.length,
      (L.get i ∈ A ∪ C ∧ L.get (next i) ∈ Z) ∨
        (L.get i ∈ Z ∧ L.get (next i) ∈ A ∪ C) := by
    intro i
    rcases halt i with h | h
    · exact Or.inl ⟨(hpUnion _).mp h.1, h.2⟩
    · exact Or.inr ⟨h.1, (hpUnion _).mp h.2⟩
  obtain ⟨u, v, huv, hu, hv, contacts⟩ :=
    PaperFour.FourRootRimMixedContacts.four_root_rim_mixed_contacts V G L A C Z
      hL hAC hAZ ⟨a, hsub.subset (by simp), ha⟩ ⟨c, hsub.subset (by simp), hc⟩ hAdj halt'
  obtain ⟨m, n, q₀, q₁, eq, hq, hmarks⟩ := alternating_walk_split Q u v huv hu hv
  let B : Set V := {w | w ∈ q₀.support}
  let D : Set V := {w | w ∈ q₁.support}
  have hb : b ∈ B := (alternating_walk_ends q₀).1
  have hd : d ∈ D := (alternating_walk_ends q₁).2
  have hBD : Disjoint B D :=
    alternating_append_disjoint (by rw [← hq]; exact hQnd)
  have hA : A ⊆ A ∪ C := fun _ h => Or.inl h
  have hC : C ⊆ A ∪ C := fun _ h => Or.inr h
  have hB : B ⊆ Z := by
    intro w hw
    change w ∈ Q.support
    rw [hq]
    exact List.mem_append.mpr (Or.inl hw)
  have hD : D ⊆ Z := by
    intro w hw
    change w ∈ Q.support
    rw [hq]
    exact List.mem_append.mpr (Or.inr hw)
  have sep {S T : Set V} (hs : S ⊆ A ∪ C) (ht : T ⊆ Z) : Disjoint S T :=
    Set.disjoint_left.mpr (fun _ hw hw' => Set.disjoint_left.mp hAZ (hs hw) (ht hw'))
  let Touch (S T : Set V) : Prop := ∃ x ∈ S, ∃ y ∈ T, G.Adj x y
  have swap {S T : Set V} (h : Touch S T) : Touch T S := by
    obtain ⟨x, hx, y, hy, e⟩ := h
    exact ⟨y, hy, x, hx, e.symm⟩
  have mix (S : Set V) (h : u ∈ S ∨ v ∈ S) : Touch A S ∧ Touch C S := by
    have hw : ∃ w ∈ S, w = u ∨ w = v := by
      rcases h with hu' | hv'
      · exact ⟨u, hu', Or.inl rfl⟩
      · exact ⟨v, hv', Or.inr rfl⟩
    obtain ⟨w, hw, he⟩ := hw
    obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := contacts w he
    exact ⟨⟨x, hx, w, hw, ex⟩, ⟨y, hy, w, hw, ey⟩⟩
  have picks : (u ∈ B ∨ v ∈ B) ∧ (u ∈ D ∨ v ∈ D) := by
    rcases hmarks with h | h
    · exact ⟨Or.inl h.1, Or.inr h.2⟩
    · exact ⟨Or.inr h.1, Or.inl h.2⟩
  obtain ⟨eAB, eCB⟩ := mix B picks.1
  obtain ⟨eAD, eCD⟩ := mix D picks.2
  have eAC : Touch A C :=
    ⟨s, (alternating_walk_ends p₀).2, t, (alternating_walk_ends p₁).1, ep⟩
  have eBD : Touch B D :=
    ⟨m, (alternating_walk_ends q₀).2, n, (alternating_walk_ends q₁).1, eq⟩
  let F : Fin 4 → Set V := Fin.cases A (Fin.cases B (Fin.cases C (fun _ => D)))
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · intro i
    fin_cases i <;> intro w hw
    · exact Or.inl ((hpUnion w).mpr (hA hw))
    · exact Or.inr (hB hw)
    · exact Or.inl ((hpUnion w).mpr (hC hw))
    · exact Or.inr (hD hw)
  · intro i
    fin_cases i <;> intro x hx y hy
    · exact alternating_walk_support_within p₀ hx hy
    · exact alternating_walk_support_within q₀ hx hy
    · exact alternating_walk_support_within p₁ hx hy
    · exact alternating_walk_support_within q₁ hx hy
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact hAC
      | exact hAC.symm
      | exact hBD
      | exact hBD.symm
      | exact sep hA hB
      | exact (sep hA hB).symm
      | exact sep hA hD
      | exact (sep hA hD).symm
      | exact sep hC hB
      | exact (sep hC hB).symm
      | exact sep hC hD
      | exact (sep hC hD).symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact eAC
      | exact swap eAC
      | exact eBD
      | exact swap eBD
      | exact eAB
      | exact swap eAB
      | exact eAD
      | exact swap eAD
      | exact eCB
      | exact swap eCB
      | exact eCD
      | exact swap eCD
theorem four_root_alternating_model : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (L : List V) (a b c d : V) (P : G.Walk a c) (Q : G.Walk b d), let next := fun (i : Fin L.length) => (⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin L.length); L.Nodup → List.Sublist [a,b,c,d] L → P.IsPath → Q.IsPath → (∀ v ∈ P.support, v ∉ Q.support) → (∀ i : Fin L.length, G.Adj (L.get i) (L.get (next i))) → (∀ i : Fin L.length, (L.get i ∈ P.support ∧ L.get (next i) ∈ Q.support) ∨ (L.get i ∈ Q.support ∧ L.get (next i) ∈ P.support)) → ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G, (∀ i : Fin 4, M.bag i ([a,b,c,d].get i)) ∧ (∀ i v, M.bag i v → v ∈ P.support ∨ v ∈ Q.support) := by
  intro V _ G L a b c d P Q
  dsimp only
  intro hL hsub hP hQ hPQ hAdj halt
  obtain ⟨F, hroot, hout, hconn, hdisj, hedge⟩ :=
    four_root_alternating_bags V G L a b c d P Q hL hsub hP hQ hPQ hAdj halt
  have hne (i : Fin 4) : (F i).Nonempty := ⟨_, hroot i⟩
  have hsep (i j : Fin 4) (hij : i ≠ j) (v : V) (hi : v ∈ F i) :
      v ∉ F j :=
    Set.disjoint_left.mp (hdisj i j hij) hi
  have huniq (i j : Fin 4) (v : V) (hi : v ∈ F i) (hj : v ∈ F j) : i = j := by
    by_contra hij
    exact hsep i j hij v hi hj
  have ht (i j : Fin 4) (hij : (⊤ : SimpleGraph (Fin 4)).Adj i j) :
      ∃ x ∈ F i, ∃ y ∈ F j, G.Adj x y := by
    apply hedge i j
    first
    | exact hij.ne
    | intro e
      subst j
      simpa using hij
  let M : C21.Model (⊤ : SimpleGraph (Fin 4)) G := by
    first
    | refine ⟨F, ?_, ?_, ?_, ?_⟩
    | refine { bag := F, .. }
    all_goals
      first
      | exact hne
      | exact hconn
      | exact hdisj
      | exact hsep
      | exact huniq
      | exact ht
      | intros
        solve_by_elim
      | intro i j hij
        obtain ⟨x, hx, y, hy, hxy⟩ := ht i j hij
        first
        | exact ⟨x, hx, y, hy, hxy⟩
        | exact ⟨x, y, hx, hy, hxy⟩
        | exact ⟨x, y, hxy, hx, hy⟩
        | exact ⟨x, y, hx, hxy, hy⟩
  exact ⟨M, hroot, hout⟩

end PaperFour.FourRootAlternatingModel

#print axioms PaperFour.FourRootAlternatingModel.four_root_alternating_model
