import PaperFour.IntervalComponentPathTrace
import PaperFour.IntervalContact

namespace PaperFour.IntervalProtectedContactBound
open C21 C21.Graph Finset
open scoped Classical
theorem interval_protected_contact_bound : ∀ (G : Graph) (D Q F : Finset (Fin G.n)) (S : Fin 3 → Finset (Fin G.n)) (u : Fin 3 → Fin G.n) (s t q : Fin G.n) (l : G.graph.Walk s q) (r : G.graph.Walk t q), let H := D \ (Q ∪ (univ : Finset (Fin 3)).biUnion S); let X := l.support.toFinset; let Y := r.support.toFinset; (∀ i, u i ∈ S i ∧ S i ⊆ D \ Q ∧ ∀ a ∈ S i, Within G.graph (fun w => w ∈ S i) (u i) a) → l.IsPath → r.IsPath → X ⊆ H → Y ⊆ H → X ∩ Y = F → (∀ v ∈ F, ¬ Within G.graph (fun w => w ∈ H.erase v) s q ∧ ¬ Within G.graph (fun w => w ∈ H.erase v) t q) → (∀ P ∈ [X,Y], ∀ i j : Fin 3, i ≠ j → ¬ Within G.graph (fun w => w ∈ D \ (Q ∪ P)) (u i) (u j)) → ∀ K ⊆ H \ F, (∀ a ∈ K, ∀ b ∈ K, Within G.graph (fun w => w ∈ K) a b) → (∀ a ∈ K, ∀ b ∈ H \ F, G.graph.Adj a b → b ∈ K) → ((univ : Finset (Fin 3)).filter (fun i => ∃ a ∈ S i, ∃ b ∈ K, G.graph.Adj a b)).card ≤ 2 := by
  classical
  intro G D Q F S u s t q l r H X Y hS hl hr hX hY hF hmandatory hsep
  intro K hKsub hK hclosed
  have hFH : F ⊆ H := by
    rw [← hF]
    intro w hw
    exact hX (Finset.mem_inter.mp hw).1
  have htraceX : ∀ a ∈ K ∩ X, ∀ b ∈ K ∩ X,
      Within G.graph (fun w => w ∈ K ∩ X) a b :=
    PaperFour.IntervalComponentPathTrace.interval_component_path_trace
      G H F K s q l hl hX hFH (fun v hv => (hmandatory v hv).1) hKsub hK hclosed
  have htraceY : ∀ a ∈ K ∩ Y, ∀ b ∈ K ∩ Y,
      Within G.graph (fun w => w ∈ K ∩ Y) a b :=
    PaperFour.IntervalComponentPathTrace.interval_component_path_trace
      G H F K t q r hr hY hFH (fun v hv => (hmandatory v hv).2) hKsub hK hclosed
  have hdisj : Disjoint (K ∩ X) (K ∩ Y) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hwX hwY
    have hwF : w ∈ F := by
      rw [← hF]
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hwX).2, (Finset.mem_inter.mp hwY).2⟩
    exact (Finset.mem_sdiff.mp (hKsub (Finset.mem_inter.mp hwX).1)).2 hwF
  have hprotected (P : Finset (Fin G.n)) (hPH : P ⊆ H)
      (i : Fin 3) (a : Fin G.n) (ha : a ∈ S i) :
      a ∈ D \ (Q ∪ P) := by
    obtain ⟨haD, haQ⟩ := Finset.mem_sdiff.mp ((hS i).2.1 ha)
    refine Finset.mem_sdiff.mpr ⟨haD, ?_⟩
    intro haQP
    rcases Finset.mem_union.mp haQP with haQ' | haP
    · exact haQ haQ'
    · have haH : a ∈ H := hPH haP
      change a ∈ D \ (Q ∪ (univ : Finset (Fin 3)).biUnion S) at haH
      have haS : a ∈ (univ : Finset (Fin 3)).biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
      exact (Finset.mem_sdiff.mp haH).2 (Finset.mem_union.mpr (Or.inr haS))
  have hlink (P : Finset (Fin G.n)) (hP : P ∈ [X, Y]) :
      ∀ i j : Fin 3, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
        (∃ a ∈ S i, G.graph.Adj a x) →
        (∃ b ∈ S j, G.graph.Adj b y) →
        ¬ Within G.graph (fun w => w ∈ K ∧ w ∉ K ∩ P) x y := by
    intro i j hij x hx y hy hix hjy p
    have hPH : P ⊆ H := by
      have hcases : P = X ∨ P = Y := by simpa using hP
      rcases hcases with he | he
      · rw [he]
        exact hX
      · rw [he]
        exact hY
    obtain ⟨a, ha, hax⟩ := hix
    obtain ⟨b, hb, hby⟩ := hjy
    have hp : Within G.graph (fun w => w ∈ D \ (Q ∪ P)) x y := by
      apply p.mono
      intro w hw
      have hwH : w ∈ H := (Finset.mem_sdiff.mp (hKsub hw.1)).1
      change w ∈ D \ (Q ∪ (univ : Finset (Fin 3)).biUnion S) at hwH
      obtain ⟨hwD, hwout⟩ := Finset.mem_sdiff.mp hwH
      refine Finset.mem_sdiff.mpr ⟨hwD, ?_⟩
      intro hwQP
      rcases Finset.mem_union.mp hwQP with hwQ | hwP
      · exact hwout (Finset.mem_union.mpr (Or.inl hwQ))
      · exact hw.2 (Finset.mem_inter.mpr ⟨hw.1, hwP⟩)
    have hleft : Within G.graph (fun w => w ∈ D \ (Q ∪ P)) (u i) a :=
      ((hS i).2.2 a ha).mono (hprotected P hPH i)
    have hright : Within G.graph (fun w => w ∈ D \ (Q ∪ P)) (u j) b :=
      ((hS j).2.2 b hb).mono (hprotected P hPH j)
    exact hsep P hP i j hij
      ((hleft.step hax hp.start).trans (hp.trans (hright.step hby hp.finish).reverse))
  obtain ⟨i, hi⟩ := PaperFour.IntervalContact.two_contacts
    G K (K ∩ X) (K ∩ Y) S hdisj hK
    (by
      intro A hA
      have hcases : A = K ∩ X ∨ A = K ∩ Y := by simpa using hA
      rcases hcases with he | he
      · rw [he]
        exact htraceX
      · rw [he]
        exact htraceY)
    (by
      intro A hA
      have hcases : A = K ∩ X ∨ A = K ∩ Y := by simpa using hA
      rcases hcases with he | he
      · rw [he]
        exact hlink X (by simp)
      · rw [he]
        exact hlink Y (by simp))
    (by
      intro w hw
      exact (Finset.mem_inter.mp hw).1)
    (by
      intro w hw
      exact (Finset.mem_inter.mp hw).1)
  calc
    _ ≤ ((univ : Finset (Fin 3)).erase i).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨_, a, ha, b, hb, hab⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
      intro he
      subst j
      exact hi b hb a ha hab
    _ = 2 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

end PaperFour.IntervalProtectedContactBound

#print axioms PaperFour.IntervalProtectedContactBound.interval_protected_contact_bound
