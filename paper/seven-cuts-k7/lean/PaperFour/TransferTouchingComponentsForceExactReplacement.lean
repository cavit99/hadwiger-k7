import PaperFour.IsolatedCoarsePairExactFromDesignatedSplit
import PaperFour.RetainedColourFromOwnedCutPartition

namespace PaperFour.TransferTouchingComponentsForceExactReplacement
open C21 C21.Graph Finset
open scoped Classical
private theorem transfer_connected_union (G : Graph) (X Y : Finset (Fin G.n))
    (hX : ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, Within G.graph (fun w => w ∈ Y) a b)
    (hXY : ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y) :
    ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, Within G.graph (fun w => w ∈ X ∪ Y) a b := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hXY
  have toX : ∀ a ∈ X ∪ Y, Within G.graph (fun w => w ∈ X ∪ Y) a x := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hX a ha x hx).mono (fun _ hw => Finset.mem_union_left _ hw)
    · have p : Within G.graph (fun w => w ∈ X ∪ Y) a y :=
        (hY a ha y hy).mono (fun _ hw => Finset.mem_union_right _ hw)
      exact p.step hxy.symm (Finset.mem_union_left _ hx)
  intro a ha b hb
  exact (toX a ha).trans (toX b hb).reverse

private theorem transfer_colour_two_bags (G : Graph)
    (A B T X Y P V : Finset (Fin G.n)) (p t : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hA : A.Nonempty)
    (hABT : Disjoint A (B ∪ T)) (hBT : Disjoint B T)
    (hX : X ⊆ A ∪ T) (hY : Y ⊆ A ∪ T) (hXY : Disjoint X Y)
    (hXP : X ∩ T = P) (hYV : Y ∩ T = V) (hp : p ∈ P) (ht : t ∈ V)
    (hcX : ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b)
    (hcY : ∀ a ∈ Y, ∀ b ∈ Y, Within G.graph (fun w => w ∈ Y) a b)
    (hsP : G.graph.IsIndepSet (↑P : Set (Fin G.n)))
    (hsV : G.graph.IsIndepSet (↑V : Set (Fin G.n))) :
    ∃ f : Fin G.n → Fin 6,
      (∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → f a ≠ f b) ∧
      (∀ a ∈ P, f a = f p) ∧ (∀ a ∈ V, f a = f t) := by
  classical
  have hPx : ∀ x ∈ P, x ∈ X ∧ x ∈ T := by
    intro x hx
    rwa [← hXP, Finset.mem_inter] at hx
  have hVy : ∀ x ∈ V, x ∈ Y ∧ x ∈ T := by
    intro x hx
    rwa [← hYV, Finset.mem_inter] at hx
  have hPV : ∀ x ∈ P, x ∉ V := by
    intro x hx hy
    exact Finset.disjoint_left.mp hXY (hPx x hx).1 (hVy x hy).1
  have hpt : p ≠ t := by
    intro e
    exact hPV p hp (e.symm ▸ ht)
  let r : Fin G.n → Fin G.n := fun x => if x ∈ P then p else if x ∈ V then t else x
  let S := T.filter (fun i => r i = i)
  let N : Fin G.n → Finset (Fin G.n) := fun i => if i = p then X else if i = t then Y else {i}
  have hrp : ∀ x, r x = p ↔ x ∈ P := by
    intro x
    by_cases hx : x ∈ P
    · simp [r, hx]
    · by_cases hy : x ∈ V
      · simp [r, hx, hy, hpt.symm]
      · have he : x ≠ p := fun e => hx (e.symm ▸ hp)
        simp [r, hx, hy, he]
  have hrt : ∀ x, r x = t ↔ x ∈ V := by
    intro x
    by_cases hx : x ∈ P
    · simp [r, hx, hPV x hx, hpt]
    · by_cases hy : x ∈ V
      · simp [r, hx, hy]
      · have he : x ≠ t := fun e => hy (e.symm ▸ ht)
        simp [r, hx, hy, he]
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨(hPx p hp).2, (hrp p).mpr hp⟩
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨(hVy t ht).2, (hrt t).mpr ht⟩
  have hrS : ∀ x ∈ T, r x ∈ S := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [(hrp x).mpr hxP]
      exact hpS
    · by_cases hxV : x ∈ V
      · rw [(hrt x).mpr hxV]
        exact htS
      · have e : r x = x := by simp [r, hxP, hxV]
        rw [e]
        exact Finset.mem_filter.mpr ⟨hx, e⟩
  have hNp : N p = X := by simp [N]
  have hNt : N t = Y := by simp [N, hpt.symm]
  have hsmall (i : Fin G.n) (hip : i ≠ p) (hit : i ≠ t) : N i = {i} := by
    simp [N, hip, hit]
  have htrace : ∀ i ∈ S, ∀ x ∈ T, x ∈ N i ↔ r x = i := by
    intro i hi x hx
    by_cases hip : i = p
    · subst i
      simp only [hNp, hrp, ← hXP, Finset.mem_inter, hx, and_true]
    · by_cases hit : i = t
      · subst i
        simp only [hNt, hrt, ← hYV, Finset.mem_inter, hx, and_true]
      · rw [hsmall i hip hit, Finset.mem_singleton]
        constructor
        · intro e
          subst x
          exact (Finset.mem_filter.mp hi).2
        · intro e
          by_cases hxP : x ∈ P
          · exact (hip (e.symm.trans ((hrp x).mpr hxP))).elim
          · by_cases hxV : x ∈ V
            · exact (hit (e.symm.trans ((hrt x).mpr hxV))).elim
            · simpa [r, hxP, hxV] using e
  have hbags : ∀ i ∈ S,
      N i ⊆ A ∪ T ∧
        (∀ x ∈ T, x ∈ N i ↔ r x = i) ∧
        (∀ x ∈ N i, ∀ y ∈ N i, Within G.graph (fun w => w ∈ N i) x y) ∧
        G.graph.IsIndepSet (↑(N i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    by_cases hip : i = p
    · subst i
      rw [hNp]
      exact ⟨hX, by simpa only [hNp] using htrace p hi, hcX, by simpa only [hXP] using hsP⟩
    · by_cases hit : i = t
      · subst i
        rw [hNt]
        exact ⟨hY, by simpa only [hNt] using htrace t hi, hcY, by simpa only [hYV] using hsV⟩
      · have e := hsmall i hip hit
        rw [e]
        refine ⟨?_, by simpa only [e] using htrace i hi, ?_, ?_⟩
        · intro a ha
          rw [Finset.mem_singleton.mp ha]
          exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
        · intro a ha b hb
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact Within.refl (by simp)
        · intro a ha b hb hab
          change a ∈ ({i} : Finset (Fin G.n)) ∩ T at ha
          change b ∈ ({i} : Finset (Fin G.n)) ∩ T at hb
          have ea := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
          have eb := Finset.mem_singleton.mp (Finset.mem_inter.mp hb).1
          exact (hab (ea.trans eb.symm)).elim
  have hsingle : ∀ i ∈ S, ¬ (i = p ∨ i = t) → ∀ x ∈ N i, x ∈ T := by
    intro i hi h i' hi'
    rw [hsmall i (fun e => h (Or.inl e)) (fun e => h (Or.inr e))] at hi'
    rw [Finset.mem_singleton.mp hi']
    exact (Finset.mem_filter.mp hi).1
  have hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (N i) (N j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro x hxi hxj
    have hnot : x ∈ T → False := fun hx =>
      hij (((htrace i hi x hx).mp hxi).symm.trans ((htrace j hj x hx).mp hxj))
    by_cases hi' : i = p ∨ i = t
    · by_cases hj' : j = p ∨ j = t
      · rcases hi' with ei | ei <;> rcases hj' with ej | ej
        · exact hij (ei.trans ej.symm)
        · rw [ei, hNp] at hxi
          rw [ej, hNt] at hxj
          exact Finset.disjoint_left.mp hXY hxi hxj
        · rw [ei, hNt] at hxi
          rw [ej, hNp] at hxj
          exact Finset.disjoint_left.mp hXY hxj hxi
        · exact hij (ei.trans ej.symm)
      · exact hnot (hsingle j hj hj' x hxj)
    · exact hnot (hsingle i hi hi' x hxi)
  obtain ⟨f, hf, heq, _⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T S r N hcrit hABT hBT hA (fun _ hi => (Finset.mem_filter.mp hi).1)
      hrS (fun _ hi => (Finset.mem_filter.mp hi).2) hbags hdisj
  refine ⟨f, hf, ?_, ?_⟩
  · intro a ha
    exact heq a (hPx a ha).2 p (hPx p hp).2 (((hrp a).mpr ha).trans ((hrp p).mpr hp).symm)
  · intro a ha
    exact heq a (hVy a ha).2 t (hVy t ht).2 (((hrt a).mpr ha).trans ((hrt t).mpr ht).symm)

theorem transfer_touching_components_force_exact_replacement : ∀ (G : Graph) (T A B R M K₁ K₂ : Finset (Fin G.n)) (p q z t u v c : Fin G.n), let P := ({p,q} : Finset (Fin G.n)); let V := ({t,v,c} : Finset (Fin G.n)); let W := ({p,q,z,u} : Finset (Fin G.n)); let conn := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b; let touch := fun (X Y : Finset (Fin G.n)) => ∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b; let proper := fun (f : Fin G.n → Fin 6) => ∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → f a ≠ f b; let stable := fun (I : Finset (Fin G.n)) => G.graph.IsIndepSet (↑I : Set (Fin G.n)); SevenColour.CriticalAt 6 G → A.Nonempty → Disjoint A (B ∪ T) → Disjoint B T → [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → stable V → stable P → (∀ I ⊆ T, stable I → I.card ≤ 3) → (∀ I ⊆ W, I.card = 3 → ¬ stable I) → R ∪ M ∪ K₁ ∪ K₂ ⊆ A ∪ T → ([R,M,K₁,K₂] : List (Finset (Fin G.n))).Pairwise Disjoint → R ∩ T = P → M ∩ T = {t} → K₁ ∩ T = {v} → K₂ ∩ T = {c} → conn R → conn M → conn K₁ → conn K₂ → touch K₁ M → touch K₂ M → (∀ f : Fin G.n → Fin 6, proper f → (∀ a ∈ V, f a = 0) → f p = 1 → f q = 1 → f z = 2 → f u = 2 → (G.graph.Adj p z ∨ G.graph.Adj q z) → (G.graph.Adj p u ∨ G.graph.Adj q u) → ∃ i ∈ ({3,4,5} : Finset (Fin 6)), ¬ Within G.graph (fun w => w ∈ B ∪ T ∧ (f w = 2 ∨ f w = i)) z u) → ∃ f : Fin G.n → Fin 6, proper f ∧ ∀ a ∈ T, ∀ b ∈ T, f a = f b ↔ a = b ∨ (a ∈ V ∧ b ∈ V) ∨ (a ∈ P ∧ b ∈ P) := by
  classical
  intro G T A B R M K₁ K₂ p q z t u v c P V W conn touch proper stable
  intro hcrit hA hABT hBT hnd hT hsV hsP hsT hsW hsub hdis hRT hMT h₁T h₂T
  intro hcR hcM hc₁ hc₂ ht₁ ht₂ hsplit
  let L := M ∪ K₁ ∪ K₂
  have hcL : conn L := by
    have h₁ : touch M K₁ := by
      obtain ⟨a, ha, b, hb, e⟩ := ht₁
      exact ⟨b, hb, a, ha, e.symm⟩
    have h₂ : touch (M ∪ K₁) K₂ := by
      obtain ⟨a, ha, b, hb, e⟩ := ht₂
      exact ⟨b, Finset.mem_union_left _ hb, a, ha, e.symm⟩
    exact transfer_connected_union G (M ∪ K₁) K₂
      (transfer_connected_union G M K₁ hcM hc₁ h₁) hc₂ h₂
  have hLT : L ∩ T = V := by
    ext a
    have hm : a ∈ M ∧ a ∈ T ↔ a = t := by
      rw [← Finset.mem_inter, hMT, Finset.mem_singleton]
    have h₁ : a ∈ K₁ ∧ a ∈ T ↔ a = v := by
      rw [← Finset.mem_inter, h₁T, Finset.mem_singleton]
    have h₂ : a ∈ K₂ ∧ a ∈ T ↔ a = c := by
      rw [← Finset.mem_inter, h₂T, Finset.mem_singleton]
    simp only [L, V, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(ha | ha) | ha, haT⟩
      · exact Or.inl (hm.mp ⟨ha, haT⟩)
      · exact Or.inr (Or.inl (h₁.mp ⟨ha, haT⟩))
      · exact Or.inr (Or.inr (h₂.mp ⟨ha, haT⟩))
    · rintro (ha | ha | ha)
      · obtain ⟨haM, haT⟩ := hm.mpr ha
        exact ⟨Or.inl (Or.inl haM), haT⟩
      · obtain ⟨haK, haT⟩ := h₁.mpr ha
        exact ⟨Or.inl (Or.inr haK), haT⟩
      · obtain ⟨haK, haT⟩ := h₂.mpr ha
        exact ⟨Or.inr haK, haT⟩
  have hRsub : R ⊆ A ∪ T := by
    intro a ha
    exact hsub (Finset.mem_union_left K₂
      (Finset.mem_union_left K₁ (Finset.mem_union_left M ha)))
  have hLsub : L ⊆ A ∪ T := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact hsub (Finset.mem_union_left K₂
          (Finset.mem_union_left K₁ (Finset.mem_union_right R ha)))
      · exact hsub (Finset.mem_union_left K₂ (Finset.mem_union_right (R ∪ M) ha))
    · exact hsub (Finset.mem_union_right (R ∪ M ∪ K₁) ha)
  have hRL : Disjoint R L := by
    have hd := (List.pairwise_cons.mp hdis).1
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact Finset.disjoint_left.mp (hd M (by simp)) ha hb
      · exact Finset.disjoint_left.mp (hd K₁ (by simp)) ha hb
    · exact Finset.disjoint_left.mp (hd K₂ (by simp)) ha hb
  obtain ⟨f, hf, hfP, hfV⟩ :=
    transfer_colour_two_bags G A B T R L P V p t hcrit hA hABT hBT
      hRsub hLsub hRL hRT hLT (by simp [P]) (by simp [V]) hcR hcL hsP hsV
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hpq', hpz, hpt, hpu, hpv, hpc⟩, ⟨hqz, hqt, hqu, hqv, hqc⟩,
    ⟨hzt, hzu, hzv, hzc⟩, ⟨htu, htv, htc⟩, ⟨huv, huc⟩, hvc⟩ := hnd
  have hWnodup : [p,q,z,u].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hpq', hpz, hpu⟩, ⟨hqz, hqu⟩, hzu⟩
  have hTW : T = V ∪ W := by
    rw [hT]
    ext a
    simp only [V, W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc, or_left_comm, or_comm]
  have hVW : Disjoint V W := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases ha with ha | ha | ha
    · subst a
      rcases hb with e | e | e | e
      · exact hpt e.symm
      · exact hqt e.symm
      · exact hzt e.symm
      · exact htu e
    · subst a
      rcases hb with e | e | e | e
      · exact hpv e.symm
      · exact hqv e.symm
      · exact hzv e.symm
      · exact huv e.symm
    · subst a
      rcases hb with e | e | e | e
      · exact hpc e.symm
      · exact hqc e.symm
      · exact hzc e.symm
      · exact huc e.symm
  have hVcard : V.card = 3 := by
    have ht' : t ∉ ({v,c} : Finset (Fin G.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨htv, htc⟩
    have hv' : v ∉ ({c} : Finset (Fin G.n)) := by
      simpa only [Finset.mem_singleton] using hvc
    change ({t,v,c} : Finset (Fin G.n)).card = 3
    rw [Finset.card_insert_of_notMem ht', Finset.card_insert_of_notMem hv',
      Finset.card_singleton]
  have hpq : f p = f q := (hfP q (by simp [P])).symm
  exact IsolatedCoarsePairExactFromDesignatedSplit.isolated_coarse_pair_exact_from_designated_split
    G (B ∪ T) T V p q z u f hWnodup (fun _ ha => Finset.mem_union_right _ ha)
    hTW hVW hVcard hsT hsW hf
    (fun a ha b hb => (hfV a ha).trans (hfV b hb).symm) hpq hsplit

end PaperFour.TransferTouchingComponentsForceExactReplacement

#print axioms PaperFour.TransferTouchingComponentsForceExactReplacement.transfer_touching_components_force_exact_replacement
