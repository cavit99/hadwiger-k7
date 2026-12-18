import PaperFour.TwoCompletions
import PaperFour.FinishWithOppositeAbsorptions

namespace PaperFour.TransportedFinishWithIndependentAbsorptionLabels
open C21 C21.Graph Finset
open scoped Classical
private theorem transported_union_within (G : Graph) (U V : Finset (Fin G.n))
    (hU : ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y)
    (hV : ∀ x ∈ V, ∀ y ∈ V, Within G.graph (fun z => z ∈ V) x y)
    (hUV : ∃ a ∈ U, ∃ b ∈ V, G.graph.Adj a b) :
    ∀ x ∈ U ∪ V, ∀ y ∈ U ∪ V, Within G.graph (fun z => z ∈ U ∪ V) x y := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hUV
  have liftU (x : Fin G.n) (hx : x ∈ U) (y : Fin G.n) (hy : y ∈ U) :
      Within G.graph (fun z => z ∈ U ∪ V) x y :=
    Within.mono (fun _ hz => Finset.mem_union.mpr (Or.inl hz)) (hU x hx y hy)
  have liftV (x : Fin G.n) (hx : x ∈ V) (y : Fin G.n) (hy : y ∈ V) :
      Within G.graph (fun z => z ∈ U ∪ V) x y :=
    Within.mono (fun _ hz => Finset.mem_union.mpr (Or.inr hz)) (hV x hx y hy)
  have bridge : Within G.graph (fun z => z ∈ U ∪ V) a b :=
    Within.step (liftU a ha a ha) hab (Finset.mem_union.mpr (Or.inr hb))
  intro x hx y hy
  rcases Finset.mem_union.mp hx with hxU | hxV
  · rcases Finset.mem_union.mp hy with hyU | hyV
    · exact liftU x hxU y hyU
    · exact (liftU x hxU a ha).trans (bridge.trans (liftV b hb y hyV))
  · rcases Finset.mem_union.mp hy with hyU | hyV
    · exact (liftV x hxV b hb).trans (bridge.reverse.trans (liftU a ha y hyU))
    · exact liftV x hxV y hyV

theorem transported_finish_with_independent_absorption_labels : ∀ (G : Graph) (A B H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (q : Finset (Fin 7)) (u v : Fin 7) (X P : Fin 7 → Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → u ≠ v → (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A ∧ t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (P i) (P j)) → (∀ i, (∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y)) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ W ∈ [H,L], ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y) → let touch := fun (U V : Finset (Fin G.n)) => ∃ x ∈ U, ∃ y ∈ V, G.graph.Adj x y; touch (P u) H → touch (P v) L → touch H L → (∀ i j, i ≠ j → i ∉ q → j ∉ q → ¬ G.graph.Adj (t i) (t j) → touch (X i) (X j)) → (∀ i j, i ≠ j → (i ∈ q ∨ j ∈ q) → ¬ G.graph.Adj (t i) (t j) → (i = u ∧ touch H (P j)) ∨ (j = u ∧ touch H (P i)) ∨ (i = v ∧ touch L (P j)) ∨ (j = v ∧ touch L (P i)) ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G A B H L t q u v X P ht hAB htAB huv hbags hdisj hconn
  intro hHB hLB hHL hPHL hconnHL touch hPuH hPvL hHLtouch hX hqY
  have hvu : v ≠ u := fun h => huv h.symm
  let Y (i : Fin 7) : Finset (Fin G.n) :=
    if i = u then P i ∪ H else if i = v then P i ∪ L else P i
  have hYu : Y u = P u ∪ H := by simp [Y]
  have hYv : Y v = P v ∪ L := by simp [Y, hvu]
  have hmem (i : Fin 7) (x : Fin G.n) :
      x ∈ Y i ↔ x ∈ P i ∨ (i = u ∧ x ∈ H) ∨ (i = v ∧ x ∈ L) := by
    by_cases hi : i = u
    · simp [Y, hi, huv, Finset.mem_union]
    · by_cases hj : i = v
      · simp [Y, hj, hvu, Finset.mem_union]
      · simp [Y, hi, hj]
  have hP (i : Fin 7) : P i ⊆ Y i := by
    intro x hx
    exact (hmem i x).mpr (Or.inl hx)
  have hH : H ⊆ Y u := by
    intro x hx
    exact (hmem u x).mpr (Or.inr (Or.inl ⟨rfl, hx⟩))
  have hL : L ⊆ Y v := by
    intro x hx
    exact (hmem v x).mpr (Or.inr (Or.inr ⟨rfl, hx⟩))
  have touch_mono {U V U' V' : Finset (Fin G.n)}
      (hU : U ⊆ U') (hV : V ⊆ V') (h : touch U V) : touch U' V' := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨x, hU hx, y, hV hy, hxy⟩
  have touch_symm {U V : Finset (Fin G.n)} (h : touch U V) : touch V U := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨y, hy, x, hx, hxy.symm⟩
  refine PaperFour.TwoCompletions.two_completions G t X Y ht A B hAB htAB
    ?_ ?_ ?_ ?_ ?_
  · intro i
    refine ⟨(hbags i).2.1, ?_⟩
    intro x hx
    rcases (hmem i x).mp hx with hp | ⟨_, hh⟩ | ⟨_, hl⟩
    · exact (hbags i).2.2.2 hp
    · exact Finset.mem_insert.mpr (Or.inr (hHB hh))
    · exact Finset.mem_insert.mpr (Or.inr (hLB hl))
  · intro i
    exact ⟨(hbags i).1, hP i (hbags i).2.2.1⟩
  · intro i j hij
    refine ⟨(hdisj i j hij).1, Finset.disjoint_left.mpr ?_⟩
    intro x hx hy
    rcases (hmem i x).mp hx with hp | ⟨hiu, hh⟩ | ⟨hiv, hl⟩
    · rcases (hmem j x).mp hy with hp' | ⟨_, hh'⟩ | ⟨_, hl'⟩
      · exact (Finset.disjoint_left.mp (hdisj i j hij).2) hp hp'
      · exact (Finset.disjoint_left.mp (hPHL i).1) hp hh'
      · exact (Finset.disjoint_left.mp (hPHL i).2) hp hl'
    · rcases (hmem j x).mp hy with hp' | ⟨hju, _⟩ | ⟨_, hl'⟩
      · exact (Finset.disjoint_left.mp (hPHL j).1) hp' hh
      · exact hij (hiu.trans hju.symm)
      · exact (Finset.disjoint_left.mp hHL) hh hl'
    · rcases (hmem j x).mp hy with hp' | ⟨_, hh'⟩ | ⟨hjv, _⟩
      · exact (Finset.disjoint_left.mp (hPHL j).2) hp' hl
      · exact (Finset.disjoint_left.mp hHL) hh' hl
      · exact hij (hiv.trans hjv.symm)
  · intro i
    refine ⟨(hconn i).1, ?_⟩
    by_cases hi : i = u
    · rw [hi, hYu]
      exact transported_union_within G (P u) H (hconn u).2
        (hconnHL H (by simp)) hPuH
    · by_cases hj : i = v
      · rw [hj, hYv]
        exact transported_union_within G (P v) L (hconn v).2
          (hconnHL L (by simp)) hPvL
      · simpa only [Y, if_neg hi, if_neg hj] using (hconn i).2
  · intro i j hij
    by_cases hadj : G.graph.Adj (t i) (t j)
    · exact Or.inl ⟨t i, (hbags i).1, t j, (hbags j).1, hadj⟩
    by_cases hq : i ∈ q ∨ j ∈ q
    · right
      change touch (Y i) (Y j)
      rcases hqY i j hij hq hadj with
        ⟨hi, h⟩ | ⟨hj, h⟩ | ⟨hi, h⟩ | ⟨hj, h⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi]
        exact touch_mono hH (hP j) h
      · rw [hj]
        exact touch_symm (touch_mono hH (hP i) h)
      · rw [hi]
        exact touch_mono hL (hP j) h
      · rw [hj]
        exact touch_symm (touch_mono hL (hP i) h)
      · rw [hi, hj]
        exact touch_mono hH hL hHLtouch
      · rw [hi, hj]
        exact touch_symm (touch_mono hH hL hHLtouch)
    · exact Or.inl (hX i j hij (fun hi => hq (Or.inl hi))
        (fun hj => hq (Or.inr hj)) hadj)

end PaperFour.TransportedFinishWithIndependentAbsorptionLabels

#print axioms PaperFour.TransportedFinishWithIndependentAbsorptionLabels.transported_finish_with_independent_absorption_labels
