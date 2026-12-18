import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.Glue
import PaperFour.TripleDominate
import PaperFour.IntervalSwap
import PaperFour.WalkNodup

namespace PaperFour.SeparatorTwoBlockLinkedMinorClose
open C21 C21.Graph Finset
open scoped Classical
private theorem linked_independent_colour (G : Graph) (H S : Finset (Fin G.n))
    (f : Fin G.n → Fin 6) (i : Fin 6)
    (hf : ∀ a ∈ H, ∀ b ∈ H, G.graph.Adj a b → f a ≠ f b)
    (hS : S ⊆ H) (hi : ∀ a ∈ S, f a = i) :
    G.graph.IsIndepSet (↑S : Set (Fin G.n)) := by
  intro a ha b hb hab
  have ha' : a ∈ S := ha
  have hb' : b ∈ S := hb
  have hn : ¬ G.graph.Adj a b :=
    fun e => hf a (hS ha') b (hS hb') e ((hi a ha').trans (hi b hb').symm)
  first
  | exact hn
  | exact ⟨hab, hn⟩
  | exact ⟨hn, hab⟩

private theorem linked_owner_colours (G : Graph) (A B T : Finset (Fin G.n))
    (hc : SevenColour.CriticalAt 6 G) (ha : A.Nonempty)
    (haB : Disjoint A (B ∪ T)) (hbT : Disjoint B T)
    {ι : Type} (M : ι → Finset (Fin G.n)) (k : ι → Fin 6)
    (f : Fin G.n → Fin 6)
    (hf : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → f a ≠ f b)
    (hM : ∀ i, M i ⊆ A ∪ T ∧ (∃ x ∈ T, x ∈ M i) ∧
      (∀ a ∈ M i, ∀ b ∈ M i, Within G.graph (fun v => v ∈ M i) a b) ∧
      ∀ x ∈ M i, x ∈ T → f x = k i)
    (hd : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hcover : ∀ x ∈ T, ∃ i, x ∈ M i) :
    ∃ (c : ι → Fin 6) (g : Fin G.n → Fin 6),
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ i, ∀ x ∈ M i, x ∈ T → g x = c i) ∧
      ∀ i j, i ≠ j → (∃ a ∈ M i, ∃ b ∈ M j, G.graph.Adj a b) → c i ≠ c j := by
  classical
  have hroots : ∀ i, ∃ x ∈ T, x ∈ M i := fun i => (hM i).2.1
  choose a haT haM using hroots
  have hai : Function.Injective a := by
    intro i j h
    by_contra hn
    exact Finset.disjoint_left.mp (hd i j hn) (haM i) (h.symm ▸ haM j)
  let r (x : Fin G.n) := if hx : x ∈ T then a (Classical.choose (hcover x hx)) else x
  let P := T.filter (fun x => ∃ i, a i = x)
  let N (x : Fin G.n) := if hx : ∃ i, a i = x then M (Classical.choose hx) else ∅
  have haP (i : ι) : a i ∈ P := Finset.mem_filter.mpr ⟨haT i, i, rfl⟩
  have hN (i : ι) : N (a i) = M i := by
    have hi : ∃ j, a j = a i := ⟨i, rfl⟩
    simp only [N, dif_pos hi]
    rw [hai (Classical.choose_spec hi)]
  have hr (x : Fin G.n) (hx : x ∈ T) (i : ι) : r x = a i ↔ x ∈ M i := by
    simp only [r, dif_pos hx]
    have hs := Classical.choose_spec (hcover x hx)
    constructor
    · intro he
      rwa [hai he] at hs
    · intro hm
      by_contra he
      exact Finset.disjoint_left.mp (hd _ i (fun hj => he (congrArg a hj))) hs hm
  have hP : P ⊆ T := fun _ hx => (Finset.mem_filter.mp hx).1
  have hrP (x : Fin G.n) (hx : x ∈ T) : r x ∈ P := by
    simpa only [r, dif_pos hx] using haP (Classical.choose (hcover x hx))
  have hfix (x : Fin G.n) (hx : x ∈ P) : r x = x := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    rw [← hi]
    exact (hr _ (haT i) i).2 (haM i)
  have hblocks : ∀ v ∈ P, N v ⊆ A ∪ T ∧
      (∀ x ∈ T, x ∈ N v ↔ r x = v) ∧
      (∀ x ∈ N v, ∀ y ∈ N v, Within G.graph (fun w => w ∈ N v) x y) ∧
      G.graph.IsIndepSet (↑(N v ∩ T) : Set (Fin G.n)) := by
    intro v hv
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
    rw [← hi, hN]
    refine ⟨(hM i).1, fun x hx => (hr x hx i).symm, (hM i).2.2.1, ?_⟩
    apply linked_independent_colour G (A ∪ T) (M i ∩ T) f (k i) hf
    · intro x hx
      exact (hM i).1 (Finset.mem_inter.mp hx).1
    · intro x hx
      exact (hM i).2.2.2 x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  have hdisj : ∀ v ∈ P, ∀ w ∈ P, v ≠ w → Disjoint (N v) (N w) := by
    intro v hv w hw hn
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hw).2
    rw [← hi, ← hj, hN, hN]
    exact hd i j (fun h => hn (hi.symm.trans ((congrArg a h).trans hj)))
  obtain ⟨g, hg, heq, hne⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T P r N hc haB hbT ha hP hrP hfix hblocks hdisj
  refine ⟨fun i => g (a i), g, hg, ?_, ?_⟩
  · intro i x hx hxt
    exact heq x hxt (a i) (haT i) (((hr x hxt i).2 hx).trans (hfix _ (haP i)).symm)
  · intro i j hij ht
    apply hne (a i) (haT i) (a j) (haT j)
    · rw [hfix _ (haP i), hfix _ (haP j)]
      exact fun h => hij (hai h)
    · rwa [hfix _ (haP i), hfix _ (haP j), hN, hN]

private theorem linked_split_at_end (G : Graph) (X : Finset (Fin G.n))
    (z t : Fin G.n) (hz : z ∈ X) (ht : z ≠ t)
    (hp : Within G.graph (fun w => w ∈ X) z t) :
    ∃ S : Finset (Fin G.n), S ⊆ X ∧ z ∈ S ∧ t ∉ S ∧
      (∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b) ∧
      ∃ a ∈ S, G.graph.Adj a t := by
  classical
  let C : Fin G.n → Prop := fun w => w ∈ X ∧ w ≠ t
  let S := X.filter (fun w => Within G.graph C z w)
  have hs (w : Fin G.n) (p : Within G.graph C z w) : w ∈ S :=
    Finset.mem_filter.mpr ⟨p.finish.1, p⟩
  have extend (a b : Fin G.n) (p : Within G.graph C z a)
      (e : G.graph.Adj a b) (hb : b ∈ X) :
      Within G.graph C z b ∨ ∃ w ∈ S, G.graph.Adj w t := by
    by_cases he : b = t
    · exact Or.inr ⟨a, hs a p, he ▸ e⟩
    · exact Or.inl (.step p e ⟨hb, he⟩)
  have reach {b : Fin G.n} (p : Within G.graph (fun w => w ∈ X) z b) :
      Within G.graph C z b ∨ ∃ w ∈ S, G.graph.Adj w t := by
    induction p with
    | refl => exact Or.inl (.refl ⟨hz, ht⟩)
    | step q adj hb ih =>
      rcases ih with h | h
      · exact extend _ _ h adj hb
      · exact Or.inr h
  have htn : t ∉ S := fun h => (Finset.mem_filter.mp h).2.finish.2 rfl
  refine ⟨S, fun _ h => (Finset.mem_filter.mp h).1, hs z (.refl ⟨hz, ht⟩), htn, ?_, ?_⟩
  · intro a ha b hb
    have lift {v : Fin G.n} (p : Within G.graph C z v) :
        Within G.graph (fun w => w ∈ S) z v := by
      induction p with
      | refl => exact .refl (hs z (.refl ⟨hz, ht⟩))
      | step q adj hw ih => exact .step ih adj (hs _ (.step q adj hw))
    exact (lift (Finset.mem_filter.mp ha).2).reverse.trans
      (lift (Finset.mem_filter.mp hb).2)
  · rcases reach hp with h | h
    · exact (htn (hs t h)).elim
    · exact h

theorem separator_two_block_linked_minor_close : ∀ (G : Graph) (T A B U R L D E X Y : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let H := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun (S S' : Finset (Fin G.n)) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (G.graph.Adj z p ∨ G.graph.Adj z q) → (G.graph.Adj t p ∨ G.graph.Adj t q) → R ⊆ H → L ⊆ H \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → U ⊆ D ∪ E → (D ∩ U).Nonempty → (E ∩ U).Nonempty → D ∪ E ⊆ H \ (R ∪ L) → G.Separated D E → conn D → conn E → touch D {t} → touch E {z} → (∀ S ∈ [D,E], ∀ a ∈ S, ∀ b ∈ H, b ∉ S → G.graph.Adj a b → b ∈ R ∪ L) → (∀ a ∈ H, ∀ b ∈ H, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ L, f w = 2 ∨ f w = 3) → X ∪ Y ⊆ H \ R → Disjoint X Y → conn X → conn Y → ((z ∈ X ∧ t ∈ X ∧ D ∪ E ⊆ Y) ∨ (z ∈ X ∧ t ∈ Y ∧ Disjoint (X ∪ Y) (D ∪ E) ∧ touch X Y ∧ touch X D ∧ touch Y E)) → False := by
  classical
  intro G T A B U R L D E X Y p q z t f H W conn touch
    hc hab hpart ha hnod hT hUW hcard halpha hzR htR hRH hLH hRT hLT
    hRc hUDE hDU hEU hDE hsep hDc hEc hDt hEz hclosed hf hU hp hq hz ht
    hfR hfL hXY hdis hXc hYc hout
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hc.1
    | exact hc.not_colorable
    | exact hc.notColorable
    | exact hc.2
    | unfold SevenColour.CriticalAt at hc
      tauto
  have haB : Disjoint A (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp hab.1 hx hy
    · exact ((hpart x).mp hy).1 hx
  have hbT : Disjoint B T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ((hpart x).mp hy).2 hx
  have hUT : U ⊆ T := by
    intro x hx
    rw [hT]
    exact Finset.mem_union_left _ hx
  have hWT : W ⊆ T := by
    intro x hx
    rw [hT]
    exact Finset.mem_union_right _ hx
  have hpt : p ∈ T := hWT (by simp [W])
  have hzt : z ∈ T := hWT (by simp [W])
  have htt : t ∈ T := hWT (by simp [W])
  have hpR : p ∈ R := (Finset.mem_inter.mp (show p ∈ R ∩ T by rw [hRT]; simp)).1
  have hqR : q ∈ R := (Finset.mem_inter.mp (show q ∈ R ∩ T by rw [hRT]; simp)).1
  have hzL : z ∈ L := (Finset.mem_inter.mp (show z ∈ L ∩ T by rw [hLT]; simp)).1
  have htL : t ∈ L := (Finset.mem_inter.mp (show t ∈ L ∩ T by rw [hLT]; simp)).1
  have hztne : z ≠ t := by
    intro e
    have he := congrArg f e
    rw [hz, ht] at he
    exact (by decide : (2 : Fin 6) ≠ 3) he
  have term (x : Fin G.n) (hx : x ∈ T) : x ∈ U ∨ x ∈ R ∨ x = z ∨ x = t := by
    rw [hT] at hx
    rcases Finset.mem_union.mp hx with hu | hw
    · exact Or.inl hu
    · rcases (show x = p ∨ x = q ∨ x = z ∨ x = t by
        simpa [W] using hw) with he | he | he | he
      · exact Or.inr (Or.inl (he.symm ▸ hpR))
      · exact Or.inr (Or.inl (he.symm ▸ hqR))
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr he))
  have colR (x : Fin G.n) (hx : x ∈ R) (hxt : x ∈ T) : f x = 1 := by
    have h : x ∈ R ∩ T := Finset.mem_inter.mpr ⟨hx, hxt⟩
    rw [hRT] at h
    rcases (show x = p ∨ x = q by simpa using h) with e | e
    · simpa only [e] using hp
    · simpa only [e] using hq
  have xsub : X ⊆ H \ R := fun _ hx => hXY (Finset.mem_union_left _ hx)
  have ysub : Y ⊆ H \ R := fun _ hx => hXY (Finset.mem_union_right _ hx)
  have xH : X ⊆ H := fun _ hx => (Finset.mem_sdiff.mp (xsub hx)).1
  have yH : Y ⊆ H := fun _ hx => (Finset.mem_sdiff.mp (ysub hx)).1
  have xR : Disjoint X R := by
    apply Finset.disjoint_left.mpr
    intro x hx
    exact (Finset.mem_sdiff.mp (xsub hx)).2
  have yR : Disjoint Y R := by
    apply Finset.disjoint_left.mpr
    intro x hx
    exact (Finset.mem_sdiff.mp (ysub hx)).2
  have rx (S : Finset (Fin G.n)) (h : z ∈ S) : touch R S := by
    rcases hzR with e | e
    · exact ⟨p, hpR, z, h, e.symm⟩
    · exact ⟨q, hqR, z, h, e.symm⟩
  have rt (S : Finset (Fin G.n)) (h : t ∈ S) : touch R S := by
    rcases htR with e | e
    · exact ⟨p, hpR, t, h, e.symm⟩
    · exact ⟨q, hqR, t, h, e.symm⟩
  have extend {S Q : Finset (Fin G.n)} {v : Fin G.n}
      (h : touch S {v}) (hv : v ∈ Q) : touch S Q := by
    obtain ⟨a, ha', b, hb, e⟩ := h
    have he : b = v := by simpa using hb
    exact ⟨a, ha', v, hv, he ▸ e⟩
  have rev {S Q : Finset (Fin G.n)} (h : touch S Q) : touch Q S := by
    obtain ⟨a, ha', b, hb, e⟩ := h
    exact ⟨b, hb, a, ha', e.symm⟩
  have close {ι : Type} (M : ι → Finset (Fin G.n)) (k c : ι → Fin 6)
      (d g : Fin G.n → Fin 6)
      (hd : ∀ a ∈ H, ∀ b ∈ H, G.graph.Adj a b → d a ≠ d b)
      (hg : ∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b)
      (hdM : ∀ i, ∀ x ∈ M i, x ∈ T → d x = k i)
      (hgM : ∀ i, ∀ x ∈ M i, x ∈ T → g x = c i)
      (hcov : ∀ x ∈ T, ∃ i, x ∈ M i)
      (hm : ∀ i j, k i = k j ↔ c i = c j) : False := by
    have inH (x : Fin G.n) (hx : x ∉ B) : x ∈ H := by
      by_cases h : x ∈ A
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ ((hpart x).2 ⟨h, hx⟩)
    have inBT (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
      by_cases h : x ∈ B
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ ((hpart x).2 ⟨hx, h⟩)
    apply hnc
    apply PaperFour.Glue.partition_glue G 6 A B d g hab
    · exact fun x hx y hy => hd x (inH x hx) y (inH y hy)
    · exact fun x hx y hy => hg x (inBT x hx) y (inBT y hy)
    · intro x hxa hxb y hya hyb
      have hxt := (hpart x).2 ⟨hxa, hxb⟩
      have hyt := (hpart y).2 ⟨hya, hyb⟩
      obtain ⟨i, hi⟩ := hcov x hxt
      obtain ⟨j, hj⟩ := hcov y hyt
      rw [hdM i x hi hxt, hdM j y hj hyt, hgM i x hi hxt, hgM j y hj hyt]
      exact hm i j
  rcases hout with ⟨hzX, htX, hdeY⟩ | ⟨hzX, htY, hlink, hxy, hxd, hye⟩
  · obtain ⟨S, hSX, hzS, htS, hSc, hSt⟩ :=
      linked_split_at_end G X z t hzX hztne (hXc z hzX t htX)
    have hUY : U ⊆ Y := fun _ hu => hdeY (hUDE hu)
    have hyz : z ∉ Y := Finset.disjoint_left.mp hdis hzX
    have hyt : t ∉ Y := Finset.disjoint_left.mp hdis htX
    have sR : Disjoint S R := by
      apply Finset.disjoint_left.mpr
      intro x hx
      exact Finset.disjoint_left.mp xR (hSX hx)
    have sY : Disjoint S Y := by
      apply Finset.disjoint_left.mpr
      intro x hx
      exact Finset.disjoint_left.mp hdis (hSX hx)
    have tR : Disjoint ({t} : Finset (Fin G.n)) R := by
      apply Finset.disjoint_left.mpr
      intro x hx
      have he : x = t := by simpa using hx
      simpa only [he] using (Finset.disjoint_left.mp xR htX)
    have sT : Disjoint S ({t} : Finset (Fin G.n)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have he : x = t := by simpa using hy
      exact htS (he ▸ hx)
    have tY : Disjoint ({t} : Finset (Fin G.n)) Y := by
      apply Finset.disjoint_left.mpr
      intro x hx
      have he : x = t := by simpa using hx
      simpa only [he] using hyt
    have cS (x : Fin G.n) (hx : x ∈ S) (hxt : x ∈ T) : f x = 2 := by
      rcases term x hxt with hu | hr | he | he
      · exact (Finset.disjoint_left.mp sY hx (hUY hu)).elim
      · exact (Finset.disjoint_left.mp sR hx hr).elim
      · simpa only [he] using hz
      · exact (htS (he ▸ hx)).elim
    have cY (x : Fin G.n) (hx : x ∈ Y) (hxt : x ∈ T) : f x = 0 := by
      rcases term x hxt with hu | hr | he | he
      · exact hU x hu
      · exact (Finset.disjoint_left.mp yR hx hr).elim
      · exact (hyz (he ▸ hx)).elim
      · exact (hyt (he ▸ hx)).elim
    have singH : ({t} : Finset (Fin G.n)) ⊆ H := by
      intro x hx
      have he : x = t := by simpa using hx
      exact he.symm ▸ xH htX
    have singC : conn ({t} : Finset (Fin G.n)) := by
      intro a ha' b hb
      have ea : a = t := by simpa using ha'
      have eb : b = t := by simpa using hb
      rw [ea, eb]
      exact .refl (by simp)
    have singF (x : Fin G.n) (hx : x ∈ ({t} : Finset (Fin G.n))) (_ : x ∈ T) :
        f x = 3 := by
      have he : x = t := by simpa using hx
      simpa only [he] using ht
    obtain ⟨u, hu⟩ := hDU
    have huU := (Finset.mem_inter.mp hu).2
    let M (i : Fin 4) := if i = 0 then R else if i = 1 then S else if i = 2 then {t} else Y
    let k (i : Fin 4) : Fin 6 := if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 0
    have cert : ∀ i, M i ⊆ H ∧ (∃ x ∈ T, x ∈ M i) ∧ conn (M i) ∧
        ∀ x ∈ M i, x ∈ T → f x = k i := by
      intro i
      fin_cases i
      · exact ⟨hRH, ⟨p, hpt, hpR⟩, hRc, colR⟩
      · exact ⟨fun _ hx => xH (hSX hx), ⟨z, hzt, hzS⟩, hSc, cS⟩
      · exact ⟨singH, ⟨t, htt, Finset.mem_singleton_self t⟩, singC, singF⟩
      · exact ⟨yH, ⟨u, hUT huU, hUY huU⟩, hYc, cY⟩
    have dis : ∀ i j, i ≠ j → Disjoint (M i) (M j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | exact sR
        | exact sR.symm
        | exact tR
        | exact tR.symm
        | exact yR
        | exact yR.symm
        | exact sT
        | exact sT.symm
        | exact sY
        | exact sY.symm
        | exact tY
        | exact tY.symm
    have cov : ∀ x ∈ T, ∃ i, x ∈ M i := by
      intro x hx
      rcases term x hx with hu' | hr | he | he
      · exact ⟨3, hUY hu'⟩
      · exact ⟨0, hr⟩
      · exact ⟨1, he.symm ▸ hzS⟩
      · exact ⟨2, he.symm ▸ Finset.mem_singleton_self t⟩
    obtain ⟨c, g, hg, hgc, hed⟩ :=
      linked_owner_colours G A B T hc ha haB hbT M k f hf cert dis cov
    have hUi : G.graph.IsIndepSet (↑U : Set (Fin G.n)) :=
      linked_independent_colour G H U f 0 hf
        (fun _ h => Finset.mem_union_right _ (hUT h)) hU
    have dom (v : Fin G.n) (hv : v ∈ W) : ∃ a ∈ U, G.graph.Adj v a :=
      PaperFour.TripleDominate.triple_dominates G T halpha U hUT hcard hUi v
        (Finset.mem_sdiff.mpr ⟨hWT hv, fun hu' => Finset.disjoint_left.mp hUW hu' hv⟩)
    obtain ⟨a, haU, epa⟩ := dom p (by simp [W])
    obtain ⟨b, hbU, ezb⟩ := dom z (by simp [W])
    obtain ⟨v, hvU, etv⟩ := dom t (by simp [W])
    obtain ⟨w, hwS, ewt⟩ := hSt
    have h01 := hed 0 1 (by decide) (rx S hzS)
    have h02 := hed 0 2 (by decide) (rt {t} (by simp))
    have h03 := hed 0 3 (by decide) ⟨p, hpR, a, hUY haU, epa⟩
    have h12 := hed 1 2 (by decide) ⟨w, hwS, t, Finset.mem_singleton_self t, ewt⟩
    have h13 := hed 1 3 (by decide) ⟨z, hzS, b, hUY hbU, ezb⟩
    have h23 := hed 2 3 (by decide) ⟨t, Finset.mem_singleton_self t, v, hUY hvU, etv⟩
    apply close M k c f g hf hg (fun i => (cert i).2.2.2) hgc cov
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [k, h01, h02, h03, h12, h13, h23,
        Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  · have dh (x : Fin G.n) (hx : x ∈ D) := Finset.mem_sdiff.mp (hDE (Finset.mem_union_left E hx))
    have eh (x : Fin G.n) (hx : x ∈ E) := Finset.mem_sdiff.mp (hDE (Finset.mem_union_right D hx))
    have dR : Disjoint D R := by
      apply Finset.disjoint_left.mpr
      intro x hx hr
      exact (dh x hx).2 (Finset.mem_union_left _ hr)
    have eR : Disjoint E R := by
      apply Finset.disjoint_left.mpr
      intro x hx hr
      exact (eh x hx).2 (Finset.mem_union_left _ hr)
    have xd : Disjoint X D := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp hlink (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy)
    have xe : Disjoint X E := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp hlink (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
    have yd : Disjoint Y D := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp hlink (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hy)
    have ye : Disjoint Y E := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp hlink (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hy)
    have endcol (S : Finset (Fin G.n)) (hSR : Disjoint S R)
        (hSL : ∀ x ∈ S, x ∉ L) (x : Fin G.n) (hx : x ∈ S) (hxt : x ∈ T) :
        x ∈ U := by
      rcases term x hxt with hu | hr | he | he
      · exact hu
      · exact (Finset.disjoint_left.mp hSR hx hr).elim
      · exact (hSL x hx (he.symm ▸ hzL)).elim
      · exact (hSL x hx (he.symm ▸ htL)).elim
    have dU := endcol D dR (fun x hx hl => (dh x hx).2 (Finset.mem_union_right _ hl))
    have eU := endcol E eR (fun x hx hl => (eh x hx).2 (Finset.mem_union_right _ hl))
    have xend (x : Fin G.n) (hx : x ∈ X) (hxt : x ∈ T) : x = z := by
      rcases term x hxt with hu | hr | he | he
      · exact (Finset.disjoint_left.mp hlink (Finset.mem_union_left _ hx) (hUDE hu)).elim
      · exact (Finset.disjoint_left.mp xR hx hr).elim
      · exact he
      · exact (Finset.disjoint_left.mp hdis hx (he.symm ▸ htY)).elim
    have yend (x : Fin G.n) (hx : x ∈ Y) (hxt : x ∈ T) : x = t := by
      rcases term x hxt with hu | hr | he | he
      · exact (Finset.disjoint_left.mp hlink (Finset.mem_union_right _ hx) (hUDE hu)).elim
      · exact (Finset.disjoint_left.mp yR hx hr).elim
      · exact (Finset.disjoint_left.mp hdis (he.symm ▸ hzX) hx).elim
      · exact he
    obtain ⟨u, hu⟩ := hDU
    obtain ⟨v, hv⟩ := hEU
    let M (i : Fin 5) := if i = 0 then R else if i = 1 then X else if i = 2 then Y else if i = 3 then D else E
    let k₀ (i : Fin 5) : Fin 6 := if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 0
    have cert : ∀ i, M i ⊆ H ∧ (∃ x ∈ T, x ∈ M i) ∧ conn (M i) ∧
        ∀ x ∈ M i, x ∈ T → f x = k₀ i := by
      intro i
      fin_cases i
      · exact ⟨hRH, ⟨p, hpt, hpR⟩, hRc, colR⟩
      · exact ⟨xH, ⟨z, hzt, hzX⟩, hXc, fun x hx hxt => (congrArg f (xend x hx hxt)).trans hz⟩
      · exact ⟨yH, ⟨t, htt, htY⟩, hYc, fun x hx hxt => (congrArg f (yend x hx hxt)).trans ht⟩
      · exact ⟨fun x hx => (dh x hx).1, ⟨u, hUT (Finset.mem_inter.mp hu).2,
          (Finset.mem_inter.mp hu).1⟩, hDc, fun x hx hxt => hU x (dU x hx hxt)⟩
      · exact ⟨fun x hx => (eh x hx).1, ⟨v, hUT (Finset.mem_inter.mp hv).2,
          (Finset.mem_inter.mp hv).1⟩, hEc, fun x hx hxt => hU x (eU x hx hxt)⟩
    have dis : ∀ i j, i ≠ j → Disjoint (M i) (M j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | exact xR
        | exact xR.symm
        | exact yR
        | exact yR.symm
        | exact dR
        | exact dR.symm
        | exact eR
        | exact eR.symm
        | exact hdis
        | exact hdis.symm
        | exact xd
        | exact xd.symm
        | exact xe
        | exact xe.symm
        | exact yd
        | exact yd.symm
        | exact ye
        | exact ye.symm
        | exact hsep.1
        | exact hsep.1.symm
    have cov : ∀ x ∈ T, ∃ i, x ∈ M i := by
      intro x hx
      rcases term x hx with hu' | hr | he' | he'
      · rcases Finset.mem_union.mp (hUDE hu') with hd' | he'
        · exact ⟨3, hd'⟩
        · exact ⟨4, he'⟩
      · exact ⟨0, hr⟩
      · exact ⟨1, he'.symm ▸ hzX⟩
      · exact ⟨2, he'.symm ▸ htY⟩
    obtain ⟨c, g, hg, hgc, hed⟩ :=
      linked_owner_colours G A B T hc ha haB hbT M k₀ f hf cert dis cov
    have h01 := hed 0 1 (by decide) (rx X hzX)
    have h02 := hed 0 2 (by decide) (rt Y htY)
    have h12 := hed 1 2 (by decide) hxy
    have h13 := hed 1 3 (by decide) hxd
    have h14 := hed 1 4 (by decide) (rev (extend hEz hzX))
    have h23 := hed 2 3 (by decide) (rev (extend hDt htY))
    have h24 := hed 2 4 (by decide) hye
    let iD : Fin 6 := if c 3 = c 0 then 1 else 0
    let iE : Fin 6 := if c 4 = c 0 then 1 else if c 4 = c 3 then 0 else 5
    have dOne (h : c 3 = c 0) : iD = 1 := if_pos h
    have dZero (h : c 3 ≠ c 0) : iD = 0 := if_neg h
    have eOne (h : c 4 = c 0) : iE = 1 := if_pos h
    have eZero (h : c 4 ≠ c 0) (h' : c 4 = c 3) : iE = 0 := by
      change (if c 4 = c 0 then (1 : Fin 6) else if c 4 = c 3 then 0 else 5) = 0
      rw [if_neg h, if_pos h']
    have eFive (h : c 4 ≠ c 0) (h' : c 4 ≠ c 3) : iE = 5 := by
      change (if c 4 = c 0 then (1 : Fin 6) else if c 4 = c 3 then 0 else 5) = 5
      rw [if_neg h, if_neg h']
    have d1 : iD = 1 ↔ c 3 = c 0 := by
      by_cases h : c 3 = c 0
      · exact iff_of_true (dOne h) h
      · rw [dZero h]
        exact iff_of_false (by decide) h
    have e1 : iE = 1 ↔ c 4 = c 0 := by
      by_cases h : c 4 = c 0
      · exact iff_of_true (eOne h) h
      · by_cases h' : c 4 = c 3
        · rw [eZero h h']
          exact iff_of_false (by decide) h
        · rw [eFive h h']
          exact iff_of_false (by decide) h
    have dother : iD ≠ 2 ∧ iD ≠ 3 ∧ iD ≠ 4 := by
      by_cases h : c 3 = c 0
      · rw [dOne h]
        decide
      · rw [dZero h]
        decide
    have eother : iE ≠ 2 ∧ iE ≠ 3 ∧ iE ≠ 4 := by
      by_cases h : c 4 = c 0
      · rw [eOne h]
        decide
      · by_cases h' : c 4 = c 3
        · rw [eZero h h']
          decide
        · rw [eFive h h']
          decide
    have de : iD = iE ↔ c 3 = c 4 := by
      by_cases h : c 3 = c 4
      · by_cases h' : c 3 = c 0
        · exact iff_of_true ((dOne h').trans (eOne (h.symm.trans h')).symm) h
        · have hn : c 4 ≠ c 0 := fun he' => h' (h.trans he')
          exact iff_of_true ((dZero h').trans (eZero hn h.symm).symm) h
      · have hr : c 4 ≠ c 3 := fun he => h he.symm
        by_cases h' : c 3 = c 0
        · have hn : c 4 ≠ c 0 := fun he' => h (h'.trans he'.symm)
          rw [dOne h', eFive hn hr]
          exact iff_of_false (by decide) h
        · by_cases hn : c 4 = c 0
          · rw [dZero h', eOne hn]
            exact iff_of_false (by decide) h
          · rw [dZero h', eFive hn hr]
            exact iff_of_false (by decide) h
    have missD (h : iD = 1) : ¬ touch D R :=
      fun e => hed 3 0 (by decide) e (d1.mp h)
    have missE (h : iE = 1) : ¬ touch E R :=
      fun e => hed 4 0 (by decide) e (e1.mp h)
    have shift (S : Finset (Fin G.n)) (hS : S ∈ [D,E]) (i : Fin 6)
        (hi : i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4) (hm : i = 1 → ¬ touch S R)
        (a b : Fin G.n) (ha' : a ∈ S) (haH : a ∈ H) (hbH : b ∈ H)
        (hb : b ∉ S) (e : G.graph.Adj a b) : Equiv.swap 0 i (f a) ≠ f b := by
      have avoid : f b ≠ 0 ∧ f b ≠ i := by
        rcases Finset.mem_union.mp (hclosed S hS a ha' b hbH hb e) with hr | hl
        · rcases hfR b hr with he | he
          · exact ⟨by rw [he]; decide, fun hn => hm (hn.symm.trans he) ⟨a, ha', b, hr, e⟩⟩
          · exact ⟨by rw [he]; decide, fun hn => hi.2.2 (hn.symm.trans he)⟩
        · rcases hfL b hl with he | he
          · exact ⟨by rw [he]; decide, fun hn => hi.1 (hn.symm.trans he)⟩
          · exact ⟨by rw [he]; decide, fun hn => hi.2.1 (hn.symm.trans he)⟩
      have heval : Equiv.swap 0 i (f b) = f b := by
        first
        | exact Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2
        | exact Equiv.swap_apply_of_ne_of_ne (Ne.symm avoid.1) (Ne.symm avoid.2)
        | simp [Equiv.swap_apply_def, avoid.1, avoid.2]
      intro he
      apply hf a haH b hbH e
      exact (Equiv.swap (0 : Fin 6) i).injective (he.trans heval.symm)
    let F (x : Fin G.n) :=
      if x ∈ D then Equiv.swap 0 iD (f x) else if x ∈ E then Equiv.swap 0 iE (f x) else f x
    have hF : ∀ a ∈ H, ∀ b ∈ H, G.graph.Adj a b → F a ≠ F b := by
      intro a ha' b hb e
      by_cases ad : a ∈ D
      · by_cases bd : b ∈ D
        · simpa only [F, if_pos ad, if_pos bd] using
            (fun h => hf a ha' b hb e ((Equiv.swap (0 : Fin 6) iD).injective h) :
              Equiv.swap 0 iD (f a) ≠ Equiv.swap 0 iD (f b))
        · have be : b ∉ E := fun he => hsep.2 a ad b he e
          simpa only [F, if_pos ad, if_neg bd, if_neg be] using
            shift D (by simp) iD dother missD a b ad ha' hb bd e
      · by_cases ae : a ∈ E
        · by_cases bd : b ∈ D
          · exact (hsep.2 b bd a ae e.symm).elim
          · by_cases be : b ∈ E
            · simpa only [F, if_neg ad, if_neg bd, if_pos ae, if_pos be] using
                (fun h => hf a ha' b hb e ((Equiv.swap (0 : Fin 6) iE).injective h) :
                  Equiv.swap 0 iE (f a) ≠ Equiv.swap 0 iE (f b))
            · simpa only [F, if_neg ad, if_neg bd, if_pos ae, if_neg be] using
                shift E (by simp) iE eother missE a b ae ha' hb be e
        · by_cases bd : b ∈ D
          · simpa only [F, if_neg ad, if_neg ae, if_pos bd] using
              (shift D (by simp) iD dother missD b a bd hb ha' ad e.symm).symm
          · by_cases be : b ∈ E
            · simpa only [F, if_neg ad, if_neg ae, if_neg bd, if_pos be] using
                (shift E (by simp) iE eother missE b a be hb ha' ae e.symm).symm
            · simpa only [F, if_neg ad, if_neg ae, if_neg bd, if_neg be] using hf a ha' b hb e
    let k (i : Fin 5) : Fin 6 := if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else if i = 3 then iD else iE
    have hFk : ∀ i, ∀ x ∈ M i, x ∈ T → F x = k i := by
      intro i x hx hxt
      fin_cases i
      · change x ∈ R at hx
        change F x = 1
        simpa only [F, if_neg (Finset.disjoint_left.mp dR.symm hx),
          if_neg (Finset.disjoint_left.mp eR.symm hx)] using colR x hx hxt
      · change x ∈ X at hx
        change F x = 2
        have he : F x = f x := by
          simp only [F, if_neg (Finset.disjoint_left.mp xd hx),
            if_neg (Finset.disjoint_left.mp xe hx)]
        exact he.trans ((congrArg f (xend x hx hxt)).trans hz)
      · change x ∈ Y at hx
        change F x = 3
        have he : F x = f x := by
          simp only [F, if_neg (Finset.disjoint_left.mp yd hx),
            if_neg (Finset.disjoint_left.mp ye hx)]
        exact he.trans ((congrArg f (yend x hx hxt)).trans ht)
      · change x ∈ D at hx
        change F x = iD
        simp [F, hx, hU x (dU x hx hxt)]
      · change x ∈ E at hx
        change F x = iE
        have hn : x ∉ D := Finset.disjoint_left.mp hsep.1.symm hx
        simp [F, hx, hn, hU x (eU x hx hxt)]
    have d1' : 1 = iD ↔ c 0 = c 3 :=
      ⟨fun h => (d1.mp h.symm).symm, fun h => (d1.mpr h.symm).symm⟩
    have e1' : 1 = iE ↔ c 0 = c 4 :=
      ⟨fun h => (e1.mp h.symm).symm, fun h => (e1.mpr h.symm).symm⟩
    have de' : iE = iD ↔ c 4 = c 3 :=
      ⟨fun h => (de.mp h.symm).symm, fun h => (de.mpr h.symm).symm⟩
    apply close M k c F g hF hg hFk hgc cov
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [k, d1, e1, d1', e1', de, de', dother.1, dother.2.1, eother.1, eother.2.1,
        Ne.symm dother.1, Ne.symm dother.2.1, Ne.symm eother.1, Ne.symm eother.2.1,
        h01, h02, h12, h13, h14, h23, h24,
        Ne.symm h01, Ne.symm h02, Ne.symm h12, Ne.symm h13, Ne.symm h14,
        Ne.symm h23, Ne.symm h24]

end PaperFour.SeparatorTwoBlockLinkedMinorClose

#print axioms PaperFour.SeparatorTwoBlockLinkedMinorClose.separator_two_block_linked_minor_close
