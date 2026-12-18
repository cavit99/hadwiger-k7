import PaperFour.IntersectingTwoHubProfiles
import PaperFour.TripleDominate

namespace PaperFour.IntersectingRootedUseProfiles
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_rooted_use_profiles : ∀ (G : Graph) (A B T D H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)), let conn := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun x => x ∈ X) a b; let hit := fun (X Y : Finset (Fin G.n)) => ∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b; let stable := fun (X : Finset (Fin G.n)) => G.graph.IsIndepSet (↑X : Set (Fin G.n)); let owns := fun (N : Finset (Finset (Fin G.n))) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ ∃ S ∈ N, x ∈ S ∧ y ∈ S)); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → D ⊆ T → H.Nonempty → L.Nonempty → H ⊆ B → L ⊆ B → Disjoint H L → conn H → conn L → hit H L → (∀ x ∈ T, x ∈ M x ∧ M x ⊆ insert x B ∧ conn (M x) ∧ Disjoint (M x) H ∧ Disjoint (M x) L ∧ (hit (M x) H ∨ hit (M x) L)) → (∀ x ∈ D, hit (M x) H ∧ hit (M x) L) → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (M x) (M y)) → (∀ X ⊆ T, stable X → X.card ≤ 3) → (∀ X ⊆ T, ∀ Y ⊆ T, X.card = 3 → Y.card = 3 → stable X → stable Y → ¬ Disjoint X Y) → ∃ tag : Fin G.n → Bool, ∀ (U P Q : Finset (Fin G.n)), T = U ∪ P ∪ Q → U.card = 3 → P.card = 2 → Q.card = 2 → Disjoint U (P ∪ Q) → Disjoint P Q → stable U → stable P → (∃ e : Bool, (∀ x ∈ U \ D, tag x = e) ∧ (∀ x ∈ P \ D, tag x = !e)) → owns {U,P} ∨ (stable Q ∧ owns {U,P,Q}) := by
  classical
  intro G A B T D H L M
  dsimp only
  intro hcrit hsep hT hD hH hL hHB hLB hHL hcH hcL hhit hM hboth hdisj hcap hinter
  obtain ⟨tag, htag⟩ :=
    PaperFour.IntersectingTwoHubProfiles.intersecting_two_hub_profiles G A B T D H L M
      hcrit hsep hT hD hH hL hHB hLB hHL hcH hcL hhit hM hboth hdisj
  refine ⟨tag, ?_⟩
  intro U P Q hcover hcU hcP hcQ hUPQ hPQ hsU hsP hmatch
  have hUT : U ⊆ T := by
    intro x hx
    rw [hcover]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
  have hPT : P ⊆ T := by
    intro x hx
    rw [hcover]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have hQT : Q ⊆ T := by
    intro x hx
    rw [hcover]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hUP : Disjoint U P := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hp
    exact Finset.disjoint_left.mp hUPQ hx (Finset.mem_union.mpr (Or.inl hp))
  obtain ⟨f, hf, hfU, hfP, _⟩ := htag U P hUT hPT hcU hcP hUP hsU hsP hmatch
  have hproper (x y : Fin G.n) (hx : x ∈ T) (hy : y ∈ T) (hxy : G.graph.Adj x y) :
      f x ≠ f y :=
    hf x (Finset.mem_union.mpr (Or.inr hx)) y (Finset.mem_union.mpr (Or.inr hy)) hxy
  have hUout (x y : Fin G.n) (hx : x ∈ U) (hy : y ∈ T) (hyU : y ∉ U) :
      f x ≠ f y := by
    obtain ⟨z, hz, hyz⟩ :=
      PaperFour.TripleDominate.triple_dominates G T hcap U hUT hcU hsU y
        (Finset.mem_sdiff.mpr ⟨hy, hyU⟩)
    intro hxy
    exact hproper y z hy (hUT hz) hyz (hxy.symm.trans (hfU x hx z hz))
  have hPout (x y : Fin G.n) (hx : x ∈ P) (hy : y ∈ Q) : f x ≠ f y := by
    intro hxy
    have hyP : y ∉ P := fun hp => Finset.disjoint_left.mp hPQ hp hy
    have hcR : (insert y P).card = 3 := by
      rw [Finset.card_insert_of_notMem hyP, hcP]
    have hRT : insert y P ⊆ T := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzy | hzP
      · rw [hzy]
        exact hQT hy
      · exact hPT hzP
    have hfR (z : Fin G.n) (hz : z ∈ insert y P) : f z = f x := by
      rcases Finset.mem_insert.mp hz with hzy | hzP
      · rw [hzy]
        exact hxy.symm
      · exact hfP z hzP x hx
    have hsR : G.graph.IsIndepSet (↑(insert y P) : Set (Fin G.n)) := by
      intro a ha b hb _ hab
      exact hproper a b (hRT ha) (hRT hb) hab ((hfR a ha).trans (hfR b hb).symm)
    refine hinter U hUT (insert y P) hRT hcU hcR hsU hsR (Finset.disjoint_left.mpr ?_)
    intro z hzU hz
    apply Finset.disjoint_left.mp hUPQ hzU
    rcases Finset.mem_insert.mp hz with hzy | hzP
    · rw [hzy]
      exact Finset.mem_union.mpr (Or.inr hy)
    · exact Finset.mem_union.mpr (Or.inl hzP)
  have hrest (x : Fin G.n) (hx : x ∈ T) (hxU : x ∉ U) : x ∈ P ∨ x ∈ Q := by
    rw [hcover] at hx
    rcases Finset.mem_union.mp hx with hxUP | hxQ
    · exact Or.inl ((Finset.mem_union.mp hxUP).resolve_left hxU)
    · exact Or.inr hxQ
  have hclass (x y : Fin G.n) (hx : x ∈ T) (hy : y ∈ T) (hxy : f x = f y) :
      (x ∈ U ∧ y ∈ U) ∨ (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q) := by
    by_cases hxU : x ∈ U
    · refine Or.inl ⟨hxU, ?_⟩
      by_contra hyU
      exact hUout x y hxU hy hyU hxy
    by_cases hyU : y ∈ U
    · exact (hUout y x hyU hx hxU hxy.symm).elim
    rcases hrest x hx hxU with hxP | hxQ
    · rcases hrest y hy hyU with hyP | hyQ
      · exact Or.inr (Or.inl ⟨hxP, hyP⟩)
      · exact (hPout x y hxP hyQ hxy).elim
    · rcases hrest y hy hyU with hyP | hyQ
      · exact (hPout y x hyP hxQ hxy.symm).elim
      · exact Or.inr (Or.inr ⟨hxQ, hyQ⟩)
  by_cases hfQ : ∀ x ∈ Q, ∀ y ∈ Q, f x = f y
  · right
    refine ⟨?_, ⟨f, hf, ?_⟩⟩
    · intro x hx y hy _ hxy
      exact hproper x y (hQT hx) (hQT hy) hxy (hfQ x hx y hy)
    · intro x hx y hy _
      constructor
      · intro hxy
        rcases hclass x y hx hy hxy with hU | hP | hQ
        · exact ⟨U, by simp, hU.1, hU.2⟩
        · exact ⟨P, by simp, hP.1, hP.2⟩
        · exact ⟨Q, by simp, hQ.1, hQ.2⟩
      · rintro ⟨S, hS, hxS, hyS⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with hSU | hSP | hSQ
        · rw [hSU] at hxS hyS
          exact hfU x hxS y hyS
        · rw [hSP] at hxS hyS
          exact hfP x hxS y hyS
        · rw [hSQ] at hxS hyS
          exact hfQ x hxS y hyS
  · left
    refine ⟨f, hf, ?_⟩
    intro x hx y hy hne
    constructor
    · intro hxy
      rcases hclass x y hx hy hxy with hU | hP | hQ
      · exact ⟨U, by simp, hU.1, hU.2⟩
      · exact ⟨P, by simp, hP.1, hP.2⟩
      · exfalso
        apply hfQ
        have hpair : ({x,y} : Finset (Fin G.n)) = Q := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzx | hzy
            · simpa only [hzx] using hQ.1
            · simpa only [hzy] using hQ.2
          · have hxny : x ∉ ({y} : Finset (Fin G.n)) := by simpa using hne
            rw [hcQ, Finset.card_insert_of_notMem hxny, Finset.card_singleton]
        have heq (z : Fin G.n) (hz : z ∈ Q) : f z = f x := by
          rw [← hpair] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzx | hzy
          · rw [hzx]
          · simpa only [hzy] using hxy.symm
        intro a ha b hb
        exact (heq a ha).trans (heq b hb).symm
    · rintro ⟨S, hS, hxS, hyS⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with hSU | hSP
      · rw [hSU] at hxS hyS
        exact hfU x hxS y hyS
      · rw [hSP] at hxS hyS
        exact hfP x hxS y hyS

end PaperFour.IntersectingRootedUseProfiles

#print axioms PaperFour.IntersectingRootedUseProfiles.intersecting_rooted_use_profiles
