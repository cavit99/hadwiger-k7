import PaperFour.SideComponent
import PaperFour.BagModel

namespace PaperFour.FourCliqueCommonNeighbourCap
open C21 C21.Graph Finset
open scoped Classical
private theorem cap_boundary_mem (G : Graph) (S : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary S ↔ v ∉ S ∧ ∃ u ∈ S, G.graph.Adj u v := by
  first
  | exact mem_vertexBoundary G.graph S v
  | exact G.mem_boundary
  | exact G.mem_boundary S v
  | exact C21.Graph.mem_boundary G S v
  | exact C21.Within.mem_vertexBoundary G.graph S v
  | exact PaperFour.Within.mem_vertexBoundary G.graph S v
  | exact Iff.rfl
  | solve
    | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] <;>
        aesop (add safe G.graph.symm)
    | simp [C21.Graph.boundary, vertexBoundary] <;> aesop (add safe G.graph.symm)
    | exact?

private theorem cap_component_boundary (G : Graph) {T S : Finset (Fin G.n)}
    {a : Fin G.n}
    (hS : ∀ v, v ∈ S ↔ Within G.graph (fun w => w ∉ T) a v) :
    G.boundary S ⊆ T := by
  intro v hv
  obtain ⟨hvS, u, huS, huv⟩ := (cap_boundary_mem G S v).1 hv
  by_contra hvT
  exact hvS ((hS v).2 (.step ((hS u).1 huS) huv hvT))

private theorem cap_separated_singleton (G : Graph) {S : Finset (Fin G.n)}
    {b : Fin G.n} (hb : b ∉ S) (he : ¬ ∃ u ∈ S, G.graph.Adj u b) :
    G.Separated S {b} := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro v hv h
    have hvb := Finset.mem_singleton.mp h
    exact hb (hvb ▸ hv)
  · intro u hu v hv huv
    have hvb := Finset.mem_singleton.mp hv
    exact he ⟨u, hu, hvb ▸ huv⟩

private theorem cap_within (G : Graph) (hK : KConnected 7 G)
    (T : Finset (Fin G.n)) (hT : T.card < 7) {a b : Fin G.n}
    (ha : a ∉ T) (hb : b ∉ T) :
    Within G.graph (fun v => v ∉ T) a b := by
  classical
  by_contra hp
  let S := Finset.univ.filter (fun v => Within G.graph (fun w => w ∉ T) a v)
  have hS (v : Fin G.n) : v ∈ S ↔ Within G.graph (fun w => w ∉ T) a v := by
    simp [S]
  have hbS : b ∉ S := fun h => hp ((hS b).1 h)
  have he : ¬ ∃ u ∈ S, G.graph.Adj u b := by
    rintro ⟨u, hu, e⟩
    exact hp (.step ((hS u).1 hu) e hb)
  have hlow := hK.2 S {b} ⟨a, (hS a).2 (.refl ha)⟩ ⟨b, by simp⟩
    (cap_separated_singleton G hbS he)
  exact (not_lt_of_ge (hlow.trans (Finset.card_le_card
    (cap_component_boundary G hS)))) hT

private inductive CapPath (G : Graph) :
    Fin G.n → Fin G.n → Finset (Fin G.n) → Prop
  | single (x) : CapPath G x x {x}
  | cons {x y z S} : G.graph.Adj x y → x ∉ S →
      CapPath G y z S → CapPath G x z (insert x S)

private theorem cap_path_start {G : Graph} {x y : Fin G.n}
    {S : Finset (Fin G.n)} (p : CapPath G x y S) : x ∈ S := by
  cases p <;> simp

private theorem cap_path_finish {G : Graph} {x y : Fin G.n}
    {S : Finset (Fin G.n)} (p : CapPath G x y S) : y ∈ S := by
  induction p with
  | single => simp
  | cons _ _ _ ih => exact Finset.mem_insert_of_mem ih

private theorem cap_path_suffix {G : Graph} {x y v : Fin G.n}
    {S : Finset (Fin G.n)} (p : CapPath G x y S) (hv : v ∈ S) :
    ∃ U, U ⊆ S ∧ CapPath G v y U := by
  induction p with
  | single a =>
      have h : v = a := Finset.mem_singleton.mp hv
      subst v
      exact ⟨{a}, fun _ h => h, .single a⟩
  | @cons a b c R e hf q ih =>
      rcases Finset.mem_insert.mp hv with h | h
      · subst v
        exact ⟨insert a R, fun _ h => h, .cons e hf q⟩
      · obtain ⟨U, hU, pU⟩ := ih h
        exact ⟨U, fun _ hu => Finset.mem_insert_of_mem (hU hu), pU⟩

private theorem cap_path_of_within_reverse {G : Graph} {Q : Fin G.n → Prop}
    {x y : Fin G.n} (p : Within G.graph Q x y) :
    ∃ S, CapPath G y x S ∧ ∀ v ∈ S, Q v := by
  classical
  induction p with
  | refl ha =>
      refine ⟨{x}, .single x, ?_⟩
      intro v hv
      have h : v = x := Finset.mem_singleton.mp hv
      subst v
      exact ha
  | @step b c q e hc ih =>
      obtain ⟨S, pS, hS⟩ := ih
      by_cases hm : c ∈ S
      · obtain ⟨U, hU, pU⟩ := cap_path_suffix pS hm
        exact ⟨U, pU, fun v hv => hS v (hU hv)⟩
      · refine ⟨insert c S, .cons e.symm hm pS, ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with h | h
        · exact h.symm ▸ hc
        · exact hS v h
private theorem cap_path_reach {G : Graph} {x y v : Fin G.n}
    {S : Finset (Fin G.n)} (p : CapPath G x y S) (hv : v ∈ S) :
    Within G.graph (fun w => w ∈ S) x v := by
  induction p with
  | single a =>
      have h : v = a := Finset.mem_singleton.mp hv
      subst v
      exact .refl (by simp)
  | @cons a b c R e hf q ih =>
      rcases Finset.mem_insert.mp hv with h | h
      · subst v
        exact .refl (by simp)
      · have hab : Within G.graph (fun w => w ∈ insert a R) a b :=
          .step (.refl (by simp)) e (Finset.mem_insert_of_mem (cap_path_start q))
        exact hab.trans ((ih h).mono (fun _ hw => Finset.mem_insert_of_mem hw))

private theorem cap_path_connected {G : Graph} {x y : Fin G.n}
    {S : Finset (Fin G.n)} (p : CapPath G x y S) :
    ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun w => w ∈ S) u v := by
  intro u hu v hv
  exact (cap_path_reach p hu).reverse.trans (cap_path_reach p hv)

private theorem cap_path_split {G : Graph} {x y : Fin G.n}
    {S : Finset (Fin G.n)} (p : CapPath G x y S) (P : Fin G.n → Prop)
    (h : ∃ d ∈ S, ∃ f ∈ S, d ≠ f ∧ P d ∧ P f) :
    ∃ u v A B, CapPath G x u A ∧ CapPath G v y B ∧
      A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ G.graph.Adj u v ∧
      (∃ d ∈ A, P d) ∧ (∃ f ∈ B, P f) := by
  classical
  induction p with
  | single a =>
      obtain ⟨d, hd, f, hf, hdf, _, _⟩ := h
      exact (hdf ((Finset.mem_singleton.mp hd).trans
        (Finset.mem_singleton.mp hf).symm)).elim
  | @cons a b c R e ha q ih =>
      obtain ⟨d, hd, f, hf, hdf, hPd, hPf⟩ := h
      by_cases hPa : P a
      · have ht : ∃ t ∈ R, P t := by
          rcases Finset.mem_insert.mp hd with hda | hdR
          · rcases Finset.mem_insert.mp hf with hfa | hfR
            · exact (hdf (hda.trans hfa.symm)).elim
            · exact ⟨f, hfR, hPf⟩
          · exact ⟨d, hdR, hPd⟩
        refine ⟨a, b, {a}, R, .single a, q, ?_, ?_, ?_, e, ⟨a, by simp, hPa⟩, ht⟩
        · intro t ht
          have hta := Finset.mem_singleton.mp ht
          simp [hta]
        · intro t ht
          exact Finset.mem_insert_of_mem ht
        · apply Finset.disjoint_left.mpr
          intro t ht htR
          exact ha ((Finset.mem_singleton.mp ht) ▸ htR)
      · have ht : ∀ t ∈ insert a R, P t → t ∈ R := by
          intro t ht hPt
          rcases Finset.mem_insert.mp ht with hta | htR
          · exact (hPa (hta ▸ hPt)).elim
          · exact htR
        obtain ⟨u, v, A, B, pA, pB, hA, hB, hAB, euv, hPA, hPB⟩ :=
          ih ⟨d, ht d hd hPd, f, ht f hf hPf, hdf, hPd, hPf⟩
        refine ⟨u, v, insert a A, B, .cons e (fun hm => ha (hA hm)) pA,
          pB, ?_, ?_, ?_, euv, ?_, hPB⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with hta | htA
          · simp [hta]
          · exact Finset.mem_insert_of_mem (hA htA)
        · intro t htB
          exact Finset.mem_insert_of_mem (hB htB)
        · apply Finset.disjoint_left.mpr
          intro t ht htB
          rcases Finset.mem_insert.mp ht with hta | htA
          · exact ha (hta ▸ hB htB)
          · exact Finset.disjoint_left.mp hAB htA htB
        · obtain ⟨t, htA, hPt⟩ := hPA
          exact ⟨t, Finset.mem_insert_of_mem htA, hPt⟩
private theorem cap_small_insert (G : Graph) (W : Finset (Fin G.n))
    (hW : W.card = 4) (t : Fin G.n) : (insert t W).card < 7 := by
  have hle : (insert t W).card ≤ W.card + 1 := by
    first
    | exact Finset.card_insert_le _ _
    | by_cases ht : t ∈ W
      · rw [Finset.insert_eq_of_mem ht]
        omega
      · first
        | exact le_of_eq (Finset.card_insert_of_notMem ht)
        | exact le_of_eq (Finset.card_insert_of_not_mem ht)
  omega

private theorem cap_two_contacts (G : Graph) (hK : KConnected 7 G)
    {W S Z : Finset (Fin G.n)} (hW : W.card = 4)
    (hZ : Z.Nonempty) (hZS : Disjoint Z S) (hboundary : G.boundary Z ⊆ W ∪ S)
    {x y : Fin G.n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ d ∈ S, ∃ f ∈ S, d ≠ f ∧
      (∃ a ∈ Z, G.graph.Adj a d) ∧ (∃ a ∈ Z, G.graph.Adj a f) := by
  classical
  let P := fun v => ∃ a ∈ Z, G.graph.Adj a v
  change ∃ d ∈ S, ∃ f ∈ S, d ≠ f ∧ P d ∧ P f
  by_contra hn
  have ht : ∃ t, ∀ s ∈ S, P s → s = t := by
    by_cases he : ∃ t ∈ S, P t
    · obtain ⟨t, htS, htP⟩ := he
      refine ⟨t, ?_⟩
      intro s hs hPs
      by_contra hst
      exact hn ⟨s, hs, t, htS, hst, hPs, htP⟩
    · exact ⟨x, fun s hs hPs => (he ⟨s, hs, hPs⟩).elim⟩
  obtain ⟨t, ht⟩ := ht
  have hb : ∃ b ∈ S, b ≠ t := by
    by_cases hxt : x = t
    · exact ⟨y, hy, fun hyt => hxy (hxt.trans hyt.symm)⟩
    · exact ⟨x, hx, hxt⟩
  obtain ⟨b, hbS, hbt⟩ := hb
  have hbZ : b ∉ Z := fun h => Finset.disjoint_left.mp hZS h hbS
  have hbP : ¬ P b := fun h => hbt (ht b hbS h)
  have hle : G.boundary Z ⊆ insert t W := by
    intro v hv
    rcases Finset.mem_union.mp (hboundary hv) with hvW | hvS
    · exact Finset.mem_insert_of_mem hvW
    · have hvP : P v := ((cap_boundary_mem G Z v).1 hv).2
      exact Finset.mem_insert.mpr (Or.inl (ht v hvS hvP))
  have hlow := hK.2 Z {b} hZ ⟨b, by simp⟩ (cap_separated_singleton G hbZ hbP)
  exact (not_lt_of_ge (hlow.trans (Finset.card_le_card hle))) (cap_small_insert G W hW t)

private theorem cap_bags_adj_swap (G : Graph) {A B : Finset (Fin G.n)}
    (h : ∃ a ∈ A, ∃ b ∈ B, G.graph.Adj a b) :
    ∃ b ∈ B, ∃ a ∈ A, G.graph.Adj b a := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  exact ⟨b, hb, a, ha, e.symm⟩

private theorem cap_three_bags (G : Graph) (hK : KConnected 7 G)
    {W Y : Finset (Fin G.n)} (hW : W.card = 4)
    {x y z : Fin G.n} (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxW : x ∉ W) (hyW : y ∉ W) (hzW : z ∉ W) :
    ∃ D : Fin 3 → Finset (Fin G.n),
      (∀ i, ∃ a ∈ D i, a ∈ Y) ∧
      (∀ i, ∀ a ∈ D i, ∀ b ∈ D i, Within G.graph (fun w => w ∈ D i) a b) ∧
      (∀ i, Disjoint (D i) W) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      (∀ i j, i ≠ j → ∃ a ∈ D i, ∃ b ∈ D j, G.graph.Adj a b) := by
  classical
  have hp := cap_within G hK (insert z W) (cap_small_insert G W hW z)
    (a := x) (b := y) (by simp [hxz, hxW]) (by simp [hyz, hyW])
  obtain ⟨S, pS, hS⟩ := cap_path_of_within_reverse hp.reverse
  have hzS : z ∉ S := fun h => hS z h (by simp)
  let T := W ∪ S
  have hzT : z ∉ T := by simp [T, hzW, hzS]
  let Z := Finset.univ.filter (fun v => Within G.graph (fun w => w ∉ T) z v)
  have hZ (v : Fin G.n) : v ∈ Z ↔ Within G.graph (fun w => w ∉ T) z v := by
    simp [Z]
  have hzZ : z ∈ Z := (hZ z).2 (.refl hzT)
  have hZT (v : Fin G.n) (hv : v ∈ Z) : v ∉ T := ((hZ v).1 hv).finish
  have hZS : Disjoint Z S := by
    apply Finset.disjoint_left.mpr
    intro a haZ haS
    exact hZT a haZ (Finset.mem_union.mpr (Or.inr haS))
  have hcontacts := cap_two_contacts G hK hW ⟨z, hzZ⟩ hZS
    (cap_component_boundary G hZ) (cap_path_start pS) (cap_path_finish pS) hxy
  obtain ⟨u, v, A, B, pA, pB, hA, hB, hAB, euv, hPA, hPB⟩ :=
    cap_path_split pS (fun t => ∃ a ∈ Z, G.graph.Adj a t) hcontacts
  have hdisjZ (U : Finset (Fin G.n)) (hU : U ⊆ S) : Disjoint U Z := by
    apply Finset.disjoint_left.mpr
    intro a ha haZ
    exact Finset.disjoint_left.mp hZS haZ (hU ha)
  have hAZ := hdisjZ A hA
  have hBZ := hdisjZ B hB
  have eAB : ∃ a ∈ A, ∃ b ∈ B, G.graph.Adj a b :=
    ⟨u, cap_path_finish pA, v, cap_path_start pB, euv⟩
  have eAZ : ∃ a ∈ A, ∃ b ∈ Z, G.graph.Adj a b := by
    obtain ⟨a, ha, b, hb, e⟩ := hPA
    exact ⟨a, ha, b, hb, e.symm⟩
  have eBZ : ∃ a ∈ B, ∃ b ∈ Z, G.graph.Adj a b := by
    obtain ⟨a, ha, b, hb, e⟩ := hPB
    exact ⟨a, ha, b, hb, e.symm⟩
  let D : Fin 3 → Finset (Fin G.n) := Fin.cases A (Fin.cases B (fun _ => Z))
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨x, cap_path_start pA, hx⟩
    · exact ⟨y, cap_path_finish pB, hy⟩
    · exact ⟨z, hzZ, hz⟩
  · intro i
    fin_cases i
    · exact cap_path_connected pA
    · exact cap_path_connected pB
    · exact fun _ ha _ hb => SideComponent.side_connected G T Z z hZ ha hb
  · intro i
    apply Finset.disjoint_left.mpr
    intro a ha haW
    fin_cases i
    · exact hS a (hA ha) (Finset.mem_insert_of_mem haW)
    · exact hS a (hB ha) (Finset.mem_insert_of_mem haW)
    · exact hZT a ha (Finset.mem_union.mpr (Or.inl haW))
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact hAB
      | exact hAB.symm
      | exact hAZ
      | exact hAZ.symm
      | exact hBZ
      | exact hBZ.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact eAB
      | exact cap_bags_adj_swap G eAB
      | exact eAZ
      | exact cap_bags_adj_swap G eAZ
      | exact eBZ
      | exact cap_bags_adj_swap G eBZ
theorem four_clique_common_neighbour_cap : ∀ (G : Graph) (W Y : Finset (Fin G.n)), KConnected 7 G → ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph → W.card = 4 → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → (∀ y ∈ Y, ∀ w ∈ W, G.graph.Adj y w) → Y.card ≤ 2 := by
  classical
  intro G W Y hK hminor hW hclique hYW
  by_contra! hY
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  have hxcard := Finset.card_erase_of_mem hx
  obtain ⟨y, hy'⟩ := Finset.card_pos.mp (show 0 < (Y.erase x).card by omega)
  have hycard := Finset.card_erase_of_mem hy'
  obtain ⟨z, hz'⟩ := Finset.card_pos.mp
    (show 0 < ((Y.erase x).erase y).card by omega)
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy'
  obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz'
  obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz'
  have hout (a : Fin G.n) (ha : a ∈ Y) : a ∉ W := by
    intro haW
    have e := hYW a ha a haW
    first
    | exact G.graph.loopless a e
    | exact (G.graph.ne_of_adj e) rfl
  obtain ⟨D, hrep, hDcon, hDW, hDdisj, hDadj⟩ :=
    cap_three_bags G hK hW hx hy hz hyx.symm hzx.symm hzy.symm
      (hout x hx) (hout y hy) (hout z hz)
  let I := {w : Fin G.n // w ∈ W} ⊕ Fin 3
  have hI : Fintype.card I = 7 := by
    change Fintype.card ({w : Fin G.n // w ∈ W} ⊕ Fin 3) = 7
    simp [Fintype.card_sum, Fintype.card_coe, hW]
  have eI : I ≃ Fin 7 := by
    simpa only [hI] using Fintype.equivFin I
  let E : I → Finset (Fin G.n)
    | .inl w => {w.val}
    | .inr i => D i
  have hEn (i : I) : (E i).Nonempty := by
    cases i with
    | inl w => exact ⟨w.val, by simp [E]⟩
    | inr i =>
        obtain ⟨a, ha, _⟩ := hrep i
        exact ⟨a, ha⟩
  have hEc (i : I) :
      ∀ a ∈ E i, ∀ b ∈ E i, Within G.graph (fun w => w ∈ E i) a b := by
    cases i with
    | inl w =>
        intro a ha b hb
        have hab : a = b :=
          (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
        rw [← hab]
        exact .refl ha
    | inr i => exact hDcon i
  have hcross (w : {w : Fin G.n // w ∈ W}) (i : Fin 3) :
      Disjoint ({w.val} : Finset (Fin G.n)) (D i) := by
    apply Finset.disjoint_left.mpr
    intro a ha hd
    have haw := Finset.mem_singleton.mp ha
    exact Finset.disjoint_left.mp (hDW i) hd (by simpa only [haw] using w.property)
  have hEd (i j : I) (hij : i ≠ j) : Disjoint (E i) (E j) := by
    cases i with
    | inl a =>
        cases j with
        | inl b =>
            apply Finset.disjoint_left.mpr
            intro w hw₁ hw₂
            have hab : a.val = b.val :=
              (Finset.mem_singleton.mp hw₁).symm.trans (Finset.mem_singleton.mp hw₂)
            exact hij (congrArg Sum.inl (Subtype.ext hab))
        | inr j => exact hcross a j
    | inr i =>
        cases j with
        | inl b => exact (hcross b i).symm
        | inr j => exact hDdisj i j (fun h => hij (congrArg Sum.inr h))
  have hEa (i j : I) (hij : i ≠ j) :
      ∃ a ∈ E i, ∃ b ∈ E j, G.graph.Adj a b := by
    cases i with
    | inl a =>
        cases j with
        | inl b =>
            refine ⟨a.val, by simp [E], b.val, by simp [E],
              hclique a.val a.property b.val b.property ?_⟩
            exact fun h => hij (congrArg Sum.inl (Subtype.ext h))
        | inr j =>
            obtain ⟨b, hb, hbY⟩ := hrep j
            exact ⟨a.val, by simp [E], b, hb, (hYW b hbY a.val a.property).symm⟩
    | inr i =>
        cases j with
        | inl b =>
            obtain ⟨a, ha, haY⟩ := hrep i
            exact ⟨a, ha, b.val, by simp [E], hYW a haY b.val b.property⟩
        | inr j => exact hDadj i j (fun h => hij (congrArg Sum.inr h))
  apply hminor
  exact BagModel.bag_model G (fun i => E (eI.symm i))
    (fun i => hEn (eI.symm i)) (fun i => hEc (eI.symm i))
    (fun i j hij => hEd (eI.symm i) (eI.symm j) (fun h => hij (eI.symm.injective h)))
    (fun i j hij => hEa (eI.symm i) (eI.symm j) (fun h => hij (eI.symm.injective h)))

end PaperFour.FourCliqueCommonNeighbourCap

#print axioms PaperFour.FourCliqueCommonNeighbourCap.four_clique_common_neighbour_cap
