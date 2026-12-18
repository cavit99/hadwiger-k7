import PaperFour

namespace PaperFour.IntersectingMarkedOwnership
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_marked_ownership : ∀ (G : Graph) (A T U : Finset (Fin G.n)), T.card = 7 → U ⊆ T → U.card = 3 → let W := T \ U; let paint := fun f : Fin G.n → Fin 6 => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ u ∈ U, f x = f u ↔ x ∈ U); let rainbow := ∃ f : Fin G.n → Fin 6, paint f ∧ Set.InjOn f (↑W : Set (Fin G.n)); let own := fun P : Finset (Fin G.n) => ∃ f : Fin G.n → Fin 6, paint f ∧ ∀ x ∈ W, ∀ y ∈ W, f x = f y ↔ x = y ∨ (x ∈ P ∧ y ∈ P); (∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → (∃ f : Fin G.n → Fin 6, paint f) → (∀ P ⊆ W, P.card = 2 → ∀ f : Fin G.n → Fin 6, paint f → (∀ x ∈ P, ∀ y ∈ P, f x = f y) → (∀ x ∈ W \ P, ∀ y ∈ W \ P, f x = f y) → rainbow) → (∀ (P : Finset (Fin G.n)) (z t : Fin G.n), P ⊆ W → P.card = 2 → W \ P = {z,t} → own P → G.graph.Adj z t → rainbow) → ¬ rainbow → (∃ P ⊆ W, P.card = 2 ∧ own P) ∧ (∀ P ⊆ W, P.card = 2 → ∀ f : Fin G.n → Fin 6, paint f → (∀ x ∈ P, ∀ y ∈ P, f x = f y) → own P) ∧ (∀ (P : Finset (Fin G.n)) (z t : Fin G.n), P ⊆ W → P.card = 2 → W \ P = {z,t} → own P → ¬ G.graph.Adj z t) := by
  classical
  intro G A T U hT hUT hU W paint rainbow own hNoThree hPaint hDouble hAdjacent hNoRainbow
  have diffCard {S R : Finset (Fin G.n)} (hRS : R ⊆ S) :
      (S \ R).card = S.card - R.card := by
    have hInter : R ∩ S = R := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hRS hx⟩⟩
    rw [Finset.card_sdiff, hInter]
  have hW : W.card = 4 := by
    change (T \ U).card = 4
    rw [diffCard hUT, hT, hU]
  have pairCard {x y : Fin G.n} (hne : x ≠ y) :
      ({x,y} : Finset (Fin G.n)).card = 2 := Finset.card_pair hne
  have pairSub {S : Finset (Fin G.n)} {x y : Fin G.n} (hx : x ∈ S) (hy : y ∈ S) :
      ({x,y} : Finset (Fin G.n)) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    · rwa [hv]
    · rwa [hv]
  have pairMono (f : Fin G.n → Fin 6) {x y : Fin G.n} (hxy : f x = f y) :
      ∀ a ∈ ({x,y} : Finset (Fin G.n)), ∀ b ∈ ({x,y} : Finset (Fin G.n)), f a = f b := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rw [ha, hb] <;> first | exact hxy | exact hxy.symm
  have noTriple (f : Fin G.n → Fin 6) (hf : paint f) {x y z : Fin G.n}
      (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (exy : f x = f y) (exz : f x = f z) : False := by
    let I : Finset (Fin G.n) := {x,y,z}
    have hmem {v : Fin G.n} (hv : v ∈ I) : v = x ∨ v = y ∨ v = z := by
      simpa only [I, Finset.mem_insert, Finset.mem_singleton] using hv
    have hsub : I ⊆ W := by
      intro v hv
      rcases hmem hv with e | e | e
      · rwa [e]
      · rwa [e]
      · rwa [e]
    have hcard : I.card = 3 := by
      have hn : x ∉ ({y,z} : Finset (Fin G.n)) := by
        simp [hxy, hxz]
      change (insert x ({y,z} : Finset (Fin G.n))).card = 3
      rw [Finset.card_insert_of_notMem hn, pairCard hyz]
    have hcolour {v : Fin G.n} (hv : v ∈ I) : f v = f x := by
      rcases hmem hv with e | e | e
      · rw [e]
      · rw [e]
        exact exy.symm
      · rw [e]
        exact exz.symm
    have hside {v : Fin G.n} (hv : v ∈ I) : v ∈ A ∪ T := by
      have hw : v ∈ T \ U := hsub hv
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hw).1)
    apply hNoThree I hsub hcard
    intro a ha b hb _ hab
    exact hf.1 a (hside ha) b (hside hb) hab ((hcolour ha).trans (hcolour hb).symm)
  have hOwn : ∀ P ⊆ W, P.card = 2 → ∀ f : Fin G.n → Fin 6, paint f →
      (∀ x ∈ P, ∀ y ∈ P, f x = f y) → own P := by
    intro P hPW hP f hf hMono
    obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp hP
    have hp : p ∈ P := by rw [hpair]; simp
    have hq : q ∈ P := by rw [hpair]; simp
    have hclosed {x y : Fin G.n} (hx : x ∈ P) (hy : y ∈ W)
        (he : f x = f y) : y ∈ P := by
      by_contra hn
      have hpy : p ≠ y := by
        intro e
        apply hn
        rwa [← e]
      have hqy : q ≠ y := by
        intro e
        apply hn
        rwa [← e]
      exact noTriple f hf (hPW hp) (hPW hq) hy hpq hpy hqy
        (hMono p hp q hq) ((hMono p hp x hx).trans he)
    refine ⟨f, hf, ?_⟩
    intro x hx y hy
    constructor
    · intro he
      by_cases hxy : x = y
      · exact Or.inl hxy
      by_cases hxP : x ∈ P
      · exact Or.inr ⟨hxP, hclosed hxP hy he⟩
      by_cases hyP : y ∈ P
      · exact False.elim (hxP (hclosed hyP hx he.symm))
      have hx' : x ∈ W \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
      have hy' : y ∈ W \ P := Finset.mem_sdiff.mpr ⟨hy, hyP⟩
      have hc : (W \ P).card = 2 := by
        rw [diffCard hPW, hW, hP]
      have hEq : ({x,y} : Finset (Fin G.n)) = W \ P :=
        Finset.eq_of_subset_of_card_le (pairSub hx' hy') ((hc.trans (pairCard hxy).symm).le)
      have hRest : ∀ a ∈ W \ P, ∀ b ∈ W \ P, f a = f b := by
        rw [← hEq]
        exact pairMono f he
      exact False.elim (hNoRainbow (hDouble P hPW hP f hf hMono hRest))
    · rintro (e | ⟨hxP, hyP⟩)
      · exact congrArg f e
      · exact hMono x hxP y hyP
  refine ⟨?_, hOwn, ?_⟩
  · obtain ⟨f, hf⟩ := hPaint
    have hRepeat : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ f x = f y := by
      by_contra hn
      apply hNoRainbow
      refine ⟨f, hf, ?_⟩
      intro x hx y hy he
      by_contra hxy
      exact hn ⟨x, hx, y, hy, hxy, he⟩
    obtain ⟨x, hx, y, hy, hxy, he⟩ := hRepeat
    exact ⟨{x,y}, pairSub hx hy, pairCard hxy,
      hOwn {x,y} (pairSub hx hy) (pairCard hxy) f hf (pairMono f he)⟩
  · intro P z t hPW hP hzt hUse hadj
    exact hNoRainbow (hAdjacent P z t hPW hP hzt hUse hadj)

end PaperFour.IntersectingMarkedOwnership

#print axioms PaperFour.IntersectingMarkedOwnership.intersecting_marked_ownership
