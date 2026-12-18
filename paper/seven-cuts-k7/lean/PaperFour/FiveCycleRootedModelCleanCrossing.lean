import PaperFour.ModelToRooted
import PaperFour.SidePath
import PaperFour.FirstExit

namespace PaperFour.FiveCycleRootedModelCleanCrossing
open C21 C21.Graph Finset
open scoped Classical
theorem trim_cycle_carrier (G : Graph) (E S : Finset (Fin G.n))
    (x y w : Fin G.n) (hx : x ∈ E ∩ S) (hy : y ∈ E ∩ S)
    (hxw : x ≠ w) (hwS : w ∈ S) (hES : E ∩ S ⊆ {x, y, w})
    (hconn : ∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v) :
    ∃ z, (z = y ∨ z = w) ∧
      ∃ D : Finset (Fin G.n), D ⊆ E ∧ D ∩ S = {x, z} ∧
        (∀ u ∈ D, ∀ v ∈ D, Within G.graph (fun a => a ∈ D) u v) := by
  classical
  let P : Fin G.n → Prop := fun v => v ∈ E ∧ v ≠ w
  let D := E.filter (fun v => Within G.graph P x v)
  have hfinish {v : Fin G.n} (p : Within G.graph P x v) : P v := by
    cases p <;> assumption
  have hmem {v : Fin G.n} : v ∈ D ↔ Within G.graph P x v := by
    change v ∈ E.filter (fun u => Within G.graph P x u) ↔ _
    rw [mem_filter]
    exact ⟨fun h => h.2, fun p => ⟨(hfinish p).1, p⟩⟩
  have hxD : x ∈ D := hmem.mpr (.refl ⟨(mem_inter.mp hx).1, hxw⟩)
  have hDE : D ⊆ E := by
    intro v hv
    exact (hfinish (hmem.mp hv)).1
  have hfrom (v : Fin G.n) (p : Within G.graph P x v) :
      Within G.graph (fun a => a ∈ D) x v := by
    induction p with
    | refl h => exact .refl (hmem.mpr (.refl h))
    | step q e hz ih => exact .step ih e (hmem.mpr (.step q e hz))
  have hDconn : ∀ u ∈ D, ∀ v ∈ D, Within G.graph (fun a => a ∈ D) u v := by
    intro u hu v hv
    exact (hfrom u (hmem.mp hu)).reverse.trans (hfrom v (hmem.mp hv))
  have hroots (v : Fin G.n) (hv : v ∈ D) (hvS : v ∈ S) : v = x ∨ v = y := by
    have hs : v = x ∨ v = y ∨ v = w := by
      simpa only [mem_insert, mem_singleton] using
        (hES (mem_inter.mpr ⟨hDE hv, hvS⟩))
    exact hs.elim Or.inl (fun h => Or.inr (h.resolve_right (hfinish (hmem.mp hv)).2))
  by_cases hyD : y ∈ D
  · refine ⟨y, Or.inl rfl, D, hDE, ?_, hDconn⟩
    ext v
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · exact fun h => hroots v h.1 h.2
    · intro h
      rcases h with hv | hv
      · subst v
        exact ⟨hxD, (mem_inter.mp hx).2⟩
      · subst v
        exact ⟨hyD, (mem_inter.mp hy).2⟩
  · have hyE := (mem_inter.mp hy).1
    have hne : D ≠ E := by
      intro h
      apply hyD
      rw [h]
      exact hyE
    have hproper : D ⊂ E := by
      first
      | exact lt_of_le_of_ne hDE hne
      | exact ssubset_iff_subset_ne.mpr ⟨hDE, hne⟩
      | exact ⟨hDE, fun h => hyD (h hyE)⟩
    obtain ⟨a, ha, b, hb, hab⟩ :=
      PaperFour.FirstExit.first_exit G E D hconn ⟨x, hxD⟩ hproper
    have hbE := (mem_sdiff.mp hb).1
    have hbD := (mem_sdiff.mp hb).2
    have hbw : b = w := by
      by_contra hn
      exact hbD (hmem.mpr (.step (hmem.mp ha) hab ⟨hbE, hn⟩))
    have haw : G.graph.Adj a w := by
      rw [← hbw]
      exact hab
    refine ⟨w, Or.inr rfl, insert w D, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with hvw | hvD
      · rw [hvw, ← hbw]
        exact hbE
      · exact hDE hvD
    · ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · intro hv
        rcases hv.1 with hvw | hvD
        · exact Or.inr hvw
        · rcases hroots v hvD hv.2 with hvx | hvy
          · exact Or.inl hvx
          · subst v
            exact (hyD hvD).elim
      · intro hv
        rcases hv with hvx | hvw
        · subst v
          exact ⟨Or.inr hxD, (mem_inter.mp hx).2⟩
        · subst v
          exact ⟨Or.inl rfl, hwS⟩
    · have hlift (v : Fin G.n) (hv : v ∈ D) :
          Within G.graph (fun z => z ∈ insert w D) x v :=
        (hfrom v (hmem.mp hv)).mono (fun _ hz => mem_insert.mpr (Or.inr hz))
      have hnew (v : Fin G.n) (hv : v ∈ insert w D) :
          Within G.graph (fun z => z ∈ insert w D) x v := by
        rcases mem_insert.mp hv with hvw | hvD
        · rw [hvw]
          exact .step (hlift a ha) haw (mem_insert.mpr (Or.inl rfl))
        · exact hlift v hvD
      intro u hu v hv
      exact (hnew u hu).reverse.trans (hnew v hv)
theorem clean_crossing_of_cycle_carriers
    (G : Graph) (H : Finset (Fin G.n)) (s : Fin 5 → Fin G.n)
    (hs : Function.Injective s)
    (hcycle : ∀ i j, G.graph.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i)
    (e : Fin 5) (E F : Finset (Fin G.n))
    (hEH : E ⊆ H) (hFH : F ⊆ H) (hEF : Disjoint E F)
    (hEr : {s (e + 3), s (e + 1)} ⊆ E)
    (hFr : {s (e + 2), s (e + 4)} ⊆ F)
    (hEt : E ∩ (univ : Finset (Fin 5)).image s ⊆ {s (e + 3), s (e + 1), s e})
    (hFt : F ∩ (univ : Finset (Fin 5)).image s ⊆ {s (e + 2), s (e + 4), s e})
    (hEc : ∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v)
    (hFc : ∀ u ∈ F, ∀ v ∈ F, Within G.graph (fun z => z ∈ F) u v) :
    let S := (univ : Finset (Fin 5)).image s
    ∃ a b c d : Fin 5, [a,b,c,d].Nodup ∧
      ¬ G.graph.Adj (s a) (s b) ∧ ¬ G.graph.Adj (s c) (s d) ∧
      ∃ X Y : Finset (Fin G.n), X ⊆ H ∧ Y ⊆ H ∧ Disjoint X Y ∧
        X ∩ S = {s a,s b} ∧ Y ∩ S = {s c,s d} ∧
        (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
        (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) := by
  classical
  dsimp only
  let S := (univ : Finset (Fin 5)).image s
  let N (i j : Fin 5) := i ≠ j ∧ ¬ (i + 1 = j ∨ j + 1 = i)
  have hgeom : ∀ k : Fin 5,
      N (k + 3) (k + 1) ∧ N (k + 3) k ∧ N (k + 2) (k + 4) ∧ N (k + 2) k := by
    intro k
    dsimp [N]
    fin_cases k <;> decide
  have hsS (i : Fin 5) : s i ∈ S := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have htrim (U : Finset (Fin G.n)) (i j : Fin 5)
      (hne : i ≠ e) (hUr : {s i, s j} ⊆ U)
      (hUt : U ∩ S ⊆ {s i, s j, s e})
      (hUc : ∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) :
      ∃ k, (k = j ∨ k = e) ∧
        ∃ V : Finset (Fin G.n), V ⊆ U ∧ V ∩ S = {s i, s k} ∧
          (∀ u ∈ V, ∀ v ∈ V, Within G.graph (fun z => z ∈ V) u v) := by
    have hi : s i ∈ U ∩ S := mem_inter.mpr ⟨hUr (by simp), hsS i⟩
    have hj : s j ∈ U ∩ S := mem_inter.mpr ⟨hUr (by simp), hsS j⟩
    obtain ⟨z, hz, V, hVU, hVS, hVc⟩ :=
      trim_cycle_carrier G U S (s i) (s j) (s e) hi hj
        (fun h => hne (hs h)) (hsS e) hUt hUc
    rcases hz with h | h
    · exact ⟨j, Or.inl rfl, V, hVU, by simpa only [h] using hVS, hVc⟩
    · exact ⟨e, Or.inr rfl, V, hVU, by simpa only [h] using hVS, hVc⟩
  obtain ⟨b, hb, X, hXE, hXS, hXc⟩ :=
    htrim E (e + 3) (e + 1) (hgeom e).2.1.1 hEr hEt hEc
  obtain ⟨d, hd, Y, hYF, hYS, hYc⟩ :=
    htrim F (e + 2) (e + 4) (hgeom e).2.2.2.1 hFr hFt hFc
  have hab : N (e + 3) b := by
    rcases hb with h | h
    · rw [h]
      exact (hgeom e).1
    · rw [h]
      exact (hgeom e).2.1
  have hcd : N (e + 2) d := by
    rcases hd with h | h
    · rw [h]
      exact (hgeom e).2.2.1
    · rw [h]
      exact (hgeom e).2.2.2
  have hXY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvX hvY
    exact Finset.disjoint_left.mp hEF (hXE hvX) (hYF hvY)
  have hends {U : Finset (Fin G.n)} {i j : Fin 5} (h : U ∩ S = {s i, s j}) :
      s i ∈ U ∧ s j ∈ U := by
    have hi : s i ∈ U ∩ S := by rw [h]; simp
    have hj : s j ∈ U ∩ S := by rw [h]; simp
    exact ⟨(mem_inter.mp hi).1, (mem_inter.mp hj).1⟩
  obtain ⟨haX, hbX⟩ := hends hXS
  obtain ⟨hcY, hdY⟩ := hends hYS
  have hne {i j : Fin 5} (hi : s i ∈ X) (hj : s j ∈ Y) : i ≠ j := by
    intro hij
    subst j
    exact Finset.disjoint_left.mp hXY hi hj
  have hac := hne haX hcY
  have had := hne haX hdY
  have hbc := hne hbX hcY
  have hbd := hne hbX hdY
  refine ⟨e + 3, b, e + 2, d, ?_, ?_, ?_, X, Y,
    hXE.trans hEH, hYF.trans hFH, hXY, hXS, hYS, hXc, hYc⟩
  · simp [List.nodup_cons, hab.1, hac, had, hbc, hbd, hcd.1]
  · exact fun h => hab.2 ((hcycle _ _).mp h)
  · exact fun h => hcd.2 ((hcycle _ _).mp h)
private theorem crossing_within_of_induced_walk {V : Type} {K : SimpleGraph V}
    {B : Set V} {u v : B} (p : (K.induce B).Walk u v) :
    Within K (fun z => z ∈ B) u.val v.val := by
  induction p with
  | @nil a => exact .refl a.property
  | @cons a b c e q ih =>
    have he : K.Adj a.val b.val := e
    have h : Within K (fun z => z ∈ B) a.val b.val :=
      .step (.refl a.property) he b.property
    exact h.trans ih

private theorem crossing_within_of_preconnected {V : Type} {K : SimpleGraph V}
    {B : Set V} (h : (K.induce B).Preconnected) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) : Within K (fun z => z ∈ B) x y := by
  obtain ⟨p⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
  exact crossing_within_of_induced_walk p

private theorem crossing_set_disjoint_elim {V : Type} {A B : Set V} {x : V}
    (ha : x ∈ A) (hb : x ∈ B) (h : Disjoint A B) : False :=
  Set.disjoint_left.mp h ha hb

theorem crossing_model_bag_unique (G : Graph)
    (M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph)
    {i j : Fin 4} {x : Fin G.n} (hi : M.bag i x) (hj : M.bag j x) : i = j := by
  by_contra hij
  first
  | have h : Pairwise (fun a b : Fin 4 => Disjoint (M.bag a) (M.bag b)) := by
      cases M
      assumption
    exact crossing_set_disjoint_elim hi hj (h hij)
  | cases M
    first
    | solve_by_elim [crossing_set_disjoint_elim, Set.mem_univ]
    | apply hij
      solve_by_elim

private theorem crossing_within_bag (G : Graph)
    (M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph) (i : Fin 4) :
    ∀ x y : Fin G.n, M.bag i x → M.bag i y →
      Within G.graph (fun z => M.bag i z) x y := by
  cases M
  intro x y hx hy
  first
  | solve_by_elim
  | solve_by_elim [crossing_within_of_preconnected, SimpleGraph.Connected.preconnected]
  | exact?

private theorem crossing_touch_reorder {V : Type} {K : SimpleGraph V} {A B : Set V}
    (h : ∃ x y, x ∈ A ∧ y ∈ B ∧ K.Adj x y) :
    ∃ x ∈ A, ∃ y ∈ B, K.Adj x y := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  exact ⟨x, hx, y, hy, e⟩

private theorem crossing_touch_reorder_adj {V : Type} {K : SimpleGraph V} {A B : Set V}
    (h : ∃ x y, K.Adj x y ∧ x ∈ A ∧ y ∈ B) :
    ∃ x ∈ A, ∃ y ∈ B, K.Adj x y := by
  obtain ⟨x, y, e, hx, hy⟩ := h
  exact ⟨x, hx, y, hy, e⟩

private theorem crossing_model_touch (G : Graph)
    (M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph)
    (i j : Fin 4) (hij : i ≠ j) :
    ∃ x, M.bag i x ∧ ∃ y, M.bag j y ∧ G.graph.Adj x y := by
  have htop : (⊤ : SimpleGraph (Fin 4)).Adj i j := by simpa using hij
  cases M
  first
  | solve_by_elim
  | solve_by_elim [crossing_touch_reorder, crossing_touch_reorder_adj]
  | exact?

theorem crossing_two_bag_carrier (G : Graph)
    (M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph)
    (i j : Fin 4) (hij : i ≠ j) :
    let E := univ.filter (fun x : Fin G.n => M.bag i x ∨ M.bag j x)
    ∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v := by
  classical
  let E := univ.filter (fun x : Fin G.n => M.bag i x ∨ M.bag j x)
  change ∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v
  have hmem (v : Fin G.n) : v ∈ E ↔ M.bag i v ∨ M.bag j v := by
    simp [E]
  have hlift (k : Fin 4) (hk : k = i ∨ k = j) (u v : Fin G.n)
      (hu : M.bag k u) (hv : M.bag k v) :
      Within G.graph (fun z => z ∈ E) u v := by
    refine (crossing_within_bag G M k u v hu hv).mono ?_
    intro z hz
    apply (hmem z).mpr
    rcases hk with h | h
    · exact Or.inl (h ▸ hz)
    · exact Or.inr (h ▸ hz)
  obtain ⟨a, ha, b, hb, hab⟩ := crossing_model_touch G M i j hij
  have habE : Within G.graph (fun z => z ∈ E) a b :=
    .step (.refl ((hmem a).mpr (Or.inl ha))) hab ((hmem b).mpr (Or.inr hb))
  have hfrom (v : Fin G.n) (hv : v ∈ E) : Within G.graph (fun z => z ∈ E) a v := by
    rcases (hmem v).mp hv with h | h
    · exact hlift i (Or.inl rfl) a v ha h
    · exact habE.trans (hlift j (Or.inr rfl) b v hb h)
  intro u hu v hv
  exact (hfrom u hu).reverse.trans (hfrom v hv)
theorem five_cycle_rooted_model_clean_crossing : ∀ (G : Graph) (H : Finset (Fin G.n)) (s : Fin 5 → Fin G.n), Function.Injective s → (∀ i, s i ∈ H) → (∀ i j, G.graph.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i) → ∀ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, (∀ i x, M.bag i x → x ∈ H) → (∀ i, ∃ j, M.bag i (s j)) → let S := (univ : Finset (Fin 5)).image s; ∃ a b c d : Fin 5, [a,b,c,d].Nodup ∧ ¬ G.graph.Adj (s a) (s b) ∧ ¬ G.graph.Adj (s c) (s d) ∧ ∃ X Y : Finset (Fin G.n), X ⊆ H ∧ Y ⊆ H ∧ Disjoint X Y ∧ X ∩ S = {s a,s b} ∧ Y ∩ S = {s c,s d} ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) := by
  classical
  intro G H s hs _hSH hcycle M hM hroot
  choose r hr using hroot
  have hrinj : Function.Injective r := by
    intro i j h
    have hj : M.bag j (s (r i)) := by simpa only [h] using hr j
    exact crossing_model_bag_unique G M (hr i) hj
  let R := (univ : Finset (Fin 4)).image r
  have hcard : R.card = 4 := by
    simpa using (Finset.card_image_of_injective (univ : Finset (Fin 4)) hrinj)
  obtain ⟨e, he⟩ : ∃ e : Fin 5, e ∉ R := by
    by_contra! h
    have hR : R = (univ : Finset (Fin 5)) := by
      ext j
      simp [h j]
    simp [hR] at hcard
  have hRe : R = (univ : Finset (Fin 5)).erase e := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      exact mem_erase.mpr ⟨fun h => he (h ▸ hj), mem_univ _⟩
    · simp [hcard, Finset.card_erase_of_mem (mem_univ e)]
  have hcover (j : Fin 5) (hj : j ≠ e) : ∃ i : Fin 4, r i = j := by
    have hjR : j ∈ R := by
      rw [hRe]
      exact mem_erase.mpr ⟨hj, mem_univ _⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp
      (show j ∈ (univ : Finset (Fin 4)).image r from hjR)
    exact ⟨i, hi⟩
  have hshift (k : Fin 5) : Function.Injective (fun i : Fin 5 => k + i) := by
    intro i j h
    first
    | exact add_left_cancel h
    | revert h
      fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hnon (k : Fin 5) (hk : k ≠ 0) : e + k ≠ e := by
    intro h
    apply hk
    apply hshift e
    simpa using h
  obtain ⟨i₁, h₁⟩ := hcover (e + 1) (hnon 1 (by decide))
  obtain ⟨i₂, h₂⟩ := hcover (e + 2) (hnon 2 (by decide))
  obtain ⟨i₃, h₃⟩ := hcover (e + 3) (hnon 3 (by decide))
  obtain ⟨i₄, h₄⟩ := hcover (e + 4) (hnon 4 (by decide))
  have hindex {i j : Fin 4} {m n : Fin 5}
      (hi : r i = e + m) (hj : r j = e + n) (hmn : m ≠ n) : i ≠ j := by
    intro h
    exact hmn (hshift e (hi.symm.trans ((congrArg r h).trans hj)))
  let C (i j : Fin 4) : Finset (Fin G.n) :=
    univ.filter (fun x => M.bag i x ∨ M.bag j x)
  have hmem (i j : Fin 4) (x : Fin G.n) : x ∈ C i j ↔ M.bag i x ∨ M.bag j x := by
    simp [C]
  have hCH (i j : Fin 4) : C i j ⊆ H := by
    intro x hx
    exact ((hmem i j x).mp hx).elim (hM i x) (hM j x)
  have hroots {i j : Fin 4} {a b : Fin 5} (hi : r i = a) (hj : r j = b) :
      {s a, s b} ⊆ C i j := by
    intro x hx
    apply (hmem i j x).mpr
    rcases mem_insert.mp hx with hx | hx
    · left
      rw [hx, ← hi]
      exact hr i
    · right
      rw [mem_singleton.mp hx, ← hj]
      exact hr j
  have htrace {i j : Fin 4} {a b : Fin 5} (hi : r i = a) (hj : r j = b) :
      C i j ∩ (univ : Finset (Fin 5)).image s ⊆ {s a, s b, s e} := by
    intro x hx
    obtain ⟨k, _, hk⟩ := mem_image.mp (mem_inter.mp hx).2
    have hlabel : k = a ∨ k = b ∨ k = e := by
      by_cases hke : k = e
      · exact Or.inr (Or.inr hke)
      · obtain ⟨l, hl⟩ := hcover k hke
        have hxl : M.bag l x := by
          rw [← hk, ← hl]
          exact hr l
        rcases (hmem i j x).mp (mem_inter.mp hx).1 with hxi | hxj
        · have hli := crossing_model_bag_unique G M hxl hxi
          exact Or.inl (hl.symm.trans ((congrArg r hli).trans hi))
        · have hlj := crossing_model_bag_unique G M hxl hxj
          exact Or.inr (Or.inl (hl.symm.trans ((congrArg r hlj).trans hj)))
    rw [← hk]
    simp only [mem_insert, mem_singleton]
    rcases hlabel with h | h | h
    · exact Or.inl (congrArg s h)
    · exact Or.inr (Or.inl (congrArg s h))
    · exact Or.inr (Or.inr (congrArg s h))
  have hdisj : Disjoint (C i₃ i₁) (C i₂ i₄) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    rcases (hmem i₃ i₁ x).mp hx with hx | hx <;>
      rcases (hmem i₂ i₄ x).mp hy with hy | hy
    · exact hindex h₃ h₂ (by decide) (crossing_model_bag_unique G M hx hy)
    · exact hindex h₃ h₄ (by decide) (crossing_model_bag_unique G M hx hy)
    · exact hindex h₁ h₂ (by decide) (crossing_model_bag_unique G M hx hy)
    · exact hindex h₁ h₄ (by decide) (crossing_model_bag_unique G M hx hy)
  exact clean_crossing_of_cycle_carriers G H s hs hcycle e (C i₃ i₁) (C i₂ i₄)
    (hCH i₃ i₁) (hCH i₂ i₄) hdisj
    (hroots h₃ h₁) (hroots h₂ h₄) (htrace h₃ h₁) (htrace h₂ h₄)
    (crossing_two_bag_carrier G M i₃ i₁ (hindex h₃ h₁ (by decide)))
    (crossing_two_bag_carrier G M i₂ i₄ (hindex h₂ h₄ (by decide)))

end PaperFour.FiveCycleRootedModelCleanCrossing

#print axioms PaperFour.FiveCycleRootedModelCleanCrossing.five_cycle_rooted_model_clean_crossing
