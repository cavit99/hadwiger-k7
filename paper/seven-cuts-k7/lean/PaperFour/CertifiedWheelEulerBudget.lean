import PaperFour.DegreeSum
import PaperFour.Lift

namespace PaperFour.CertifiedWheelEulerBudget
open C21 C21.Graph Finset
open scoped Classical
private theorem wheel_fromRel_adj {V : Type*} {R : V → V → Prop} {x y : V} :
    (SimpleGraph.fromRel R).Adj x y ↔ x ≠ y ∧ (R x y ∨ R y x) := by
  first
  | rfl
  | simp only [SimpleGraph.fromRel]
    tauto

private theorem wheel_index_facts (s : ℕ) [NeZero s] (hs : s = 3 ∨ s = 4)
    (i : Fin s) : (i - 1) + 1 = i ∧ i ≠ i + 1 ∧ i - 1 ≠ i ∧ i + 1 ≠ i - 1 := by
  have h3 : ∀ j : Fin 3,
      (j - 1) + 1 = j ∧ j ≠ j + 1 ∧ j - 1 ≠ j ∧ j + 1 ≠ j - 1 := by
    decide
  have h4 : ∀ j : Fin 4,
      (j - 1) + 1 = j ∧ j ≠ j + 1 ∧ j - 1 ≠ j ∧ j + 1 ≠ j - 1 := by
    decide
  rcases hs with h | h
  · subst s
    exact h3 i
  · subst s
    exact h4 i
private theorem wheel_ambient_edge_budget (G : Graph) (A : Finset (Fin G.n))
    (s : ℕ) [NeZero s] (r : Fin s → Fin G.n) (hs : s = 3 ∨ s = 4)
    (hr : Function.Injective r) :
    let S := (univ : Finset (Fin s)).image r
    let U := A ∪ S
    Disjoint A S →
    let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y =>
      (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨
        ∃ i : Fin s, x = r i ∧ y = r (i + 1))
    let cone : SimpleGraph (Option (Fin G.n)) := SimpleGraph.fromRel (fun x y =>
      (∃ a b : Fin G.n, x = some a ∧ y = some b ∧ H.Adj a b) ∨
        (x = none ∧ ∃ a ∈ S, y = some a))
    let d := fun x : Fin G.n => (A ∩ G.neighbours x).card
    (∑ x ∈ A, d x) + 2 * (∑ x ∈ S, d x) + 4 * s ≤ 2 * cone.edgeFinset.card := by
  classical
  intro S U hAS H cone d
  let e := fun x : Fin G.n => (S ∩ G.neighbours x).card
  have hA {x : Fin G.n} (hx : x ∈ A) : x ∈ U := Finset.mem_union_left _ hx
  have hS {x : Fin G.n} (hx : x ∈ S) : x ∈ U := Finset.mem_union_right _ hx
  have hrS (i : Fin s) : r i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hScard : S.card = s := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hr]
    simp
  have hsome : Function.Injective (Option.some : Fin G.n → Option (Fin G.n)) := by
    intro x y h
    exact Option.some.inj h
  have hbase {x y : Fin G.n} (hx : x ∈ U) (hy : y ∈ U) (hxy : G.graph.Adj x y)
      (ha : x ∈ A ∨ y ∈ A) : H.Adj x y := by
    dsimp only [H]
    exact wheel_fromRel_adj.mpr ⟨hxy.ne, Or.inl (Or.inl ⟨hx, hy, hxy, ha⟩)⟩
  have hrim (i : Fin s) (hi : i ≠ i + 1) : H.Adj (r i) (r (i + 1)) := by
    dsimp only [H]
    exact wheel_fromRel_adj.mpr
      ⟨fun h => hi (hr h), Or.inl (Or.inr ⟨i, rfl, rfl⟩)⟩
  have hcone {x y : Fin G.n} (h : H.Adj x y) : cone.Adj (some x) (some y) := by
    dsimp only [cone]
    exact wheel_fromRel_adj.mpr
      ⟨fun he => h.ne (hsome he), Or.inl (Or.inl ⟨x, y, rfl, rfl, h⟩)⟩
  have hspoke {x : Fin G.n} (hx : x ∈ S) : cone.Adj none (some x) := by
    dsimp only [cone]
    exact wheel_fromRel_adj.mpr ⟨by simp, Or.inl (Or.inr ⟨rfl, x, hx, rfl⟩)⟩
  have hrow (v : Option (Fin G.n)) (B : Finset (Option (Fin G.n)))
      (hB : ∀ w ∈ B, cone.Adj v w) : B.card ≤ cone.degree v := by
    have hsub : B ⊆ cone.neighborFinset v := by
      intro w hw
      simpa only [SimpleGraph.mem_neighborFinset] using hB w hw
    simpa using Finset.card_le_card hsub
  have hArow (x : Fin G.n) (hx : x ∈ A) : d x + e x ≤ cone.degree (some x) := by
    have hh := hrow (some x) ((U ∩ G.neighbours x).image some) (by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hyU, hyN⟩ := Finset.mem_inter.mp hy
      exact hcone (hbase (hA hx) hyU ((G.mem_neighbours x y).mp hyN) (Or.inl hx)))
    have hu : U ∩ G.neighbours x = (A ∩ G.neighbours x) ∪ (S ∩ G.neighbours x) := by
      ext y
      simp only [U, Finset.mem_inter, Finset.mem_union]
      tauto
    have hd : Disjoint (A ∩ G.neighbours x) (S ∩ G.neighbours x) := by
      apply Finset.disjoint_left.mpr
      intro y hyA hyS
      exact Finset.disjoint_left.mp hAS (Finset.mem_inter.mp hyA).1
        (Finset.mem_inter.mp hyS).1
    rw [Finset.card_image_of_injective _ hsome, hu, Finset.card_union_of_disjoint hd] at hh
    exact hh
  have hSrow (x : Fin G.n) (hx : x ∈ S) : d x + 3 ≤ cone.degree (some x) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    rw [← hi]
    obtain ⟨hp, hn, hpn, hnp⟩ := wheel_index_facts s hs i
    let R : Finset (Option (Fin G.n)) := {none, some (r (i + 1)), some (r (i - 1))}
    let B := (A ∩ G.neighbours (r i)).image some
    have hne : r (i + 1) ≠ r (i - 1) := fun h => hnp (hr h)
    have hRc : R.card = 3 := by
      have h₁ : some (r (i + 1)) ∉ ({some (r (i - 1))} : Finset (Option (Fin G.n))) := by
        simpa using hne
      have h₂ : none ∉ ({some (r (i + 1)), some (r (i - 1))} :
          Finset (Option (Fin G.n))) := by
        simp
      simp only [R, Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁,
        Finset.card_singleton]
    have hd : Disjoint B R := by
      apply Finset.disjoint_left.mpr
      intro w hw hwR
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have hyA := (Finset.mem_inter.mp hy).1
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
      apply Finset.disjoint_left.mp hAS hyA
      rcases hwR with h | h | h
      · cases h
      · rw [Option.some.inj h]
        exact hrS (i + 1)
      · rw [Option.some.inj h]
        exact hrS (i - 1)
    have hh := hrow (some (r i)) (B ∪ R) (by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hyA, hyN⟩ := Finset.mem_inter.mp hy
        exact hcone (hbase (hS (hrS i)) (hA hyA)
          ((G.mem_neighbours (r i) y).mp hyN) (Or.inr hyA))
      · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h | h
        · rw [h]
          exact (hspoke (hrS i)).symm
        · rw [h]
          exact hcone (hrim i hn)
        · rw [h]
          have hj : i - 1 ≠ (i - 1) + 1 := by simpa only [hp] using hpn
          have hadj := hrim (i - 1) hj
          rw [hp] at hadj
          exact hcone hadj.symm)
    rw [Finset.card_union_of_disjoint hd, hRc] at hh
    dsimp only [B] at hh
    rw [Finset.card_image_of_injective _ hsome] at hh
    exact hh
  have hhub : s ≤ cone.degree none := by
    have hh := hrow none (S.image some) (by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact hspoke hx)
    rwa [Finset.card_image_of_injective _ hsome, hScard] at hh
  have hdeg (B : Finset (Fin G.n)) (x : Fin G.n) :
      (B ∩ G.neighbours x).card = ∑ y ∈ B, if G.graph.Adj x y then 1 else 0 := by
    have hB : B ∩ G.neighbours x = B.filter (fun y => G.graph.Adj x y) := by
      ext y
      simp [C21.Graph.mem_neighbours]
    calc
      _ = ∑ _y ∈ B.filter (fun y => G.graph.Adj x y), (1 : ℕ) := by rw [hB]; simp
      _ = _ := by rw [Finset.sum_filter]
  have hswap : (∑ x ∈ A, e x) = ∑ x ∈ S, d x := by
    simp only [e, d, hdeg]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [show G.graph.Adj y x ↔ G.graph.Adj x y from
      ⟨fun h => h.symm, fun h => h.symm⟩]
  have ha : (∑ x ∈ A, (d x + e x)) ≤ ∑ x ∈ A, cone.degree (some x) :=
    Finset.sum_le_sum (fun x hx => hArow x hx)
  have hb : (∑ x ∈ S, (d x + 3)) ≤ ∑ x ∈ S, cone.degree (some x) :=
    Finset.sum_le_sum (fun x hx => hSrow x hx)
  have hthree : (∑ _x ∈ S, (3 : ℕ)) = 3 * s := by
    simp [hScard, Nat.mul_comm]
  rw [Finset.sum_add_distrib, hswap] at ha
  rw [Finset.sum_add_distrib, hthree] at hb
  have hu : (∑ x ∈ A, cone.degree (some x)) + (∑ x ∈ S, cone.degree (some x)) ≤
      ∑ x : Fin G.n, cone.degree (some x) := by
    rw [← Finset.sum_union hAS]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
  have hh := cone.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option] at hh
  omega

theorem certified_wheel_euler_budget : ∀ (G : Graph) (A : Finset (Fin G.n)) (s : ℕ) [NeZero s] (r : Fin s → Fin G.n), (s = 3 ∨ s = 4) → Function.Injective r → let S := (univ : Finset (Fin s)).image r; let U := A ∪ S; Disjoint A S → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (V : Type) (J : SimpleGraph V) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨ ∃ i : Fin s, x = r i ∧ y = r (i + 1)); let cone := SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ a b : Fin G.n, x = some a ∧ y = some b ∧ H.Adj a b) ∨ (x = none ∧ ∃ a ∈ S, y = some a)); planar (Option (Fin G.n)) cone → (∀ (V : Finset (Fin G.n)) (J : SimpleGraph (Option (↥V))), 3 ≤ V.card + 1 → planar (Option (↥V)) J → J.edgeFinset.card + 6 ≤ 3 * (V.card + 1)) → let d := fun x : Fin G.n => (A ∩ G.neighbours x).card; (∑ x ∈ A, d x) + 2 * (∑ x ∈ S, d x) + 6 ≤ 6 * A.card + 2 * s := by
  classical
  intro G A s inst r hs hr S U hAS K33 planar H cone hp heuler d
  let f : Option (↥U) → Option (Fin G.n) := Option.map Subtype.val
  let J : SimpleGraph (Option (↥U)) := SimpleGraph.comap f cone
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => cases h
    | some x =>
      cases y with
      | none => cases h
      | some y => exact congrArg some (Subtype.ext (Option.some.inj h))
  have hminor {I : Type} (K : SimpleGraph I) (h : C21.IsMinor K J) :
      C21.IsMinor K cone := by
    obtain ⟨M⟩ := h
    refine ⟨{
      bag := fun i y => ∃ x, M.bag i x ∧ f x = y
      inhabited := fun i => by
        obtain ⟨x, hx⟩ := M.inhabited i
        exact ⟨f x, x, hx, rfl⟩
      exclusive := fun {i j y} hx₁ hx₂ => by
        obtain ⟨x₁, h₁, rfl⟩ := hx₁
        obtain ⟨x₂, h₂, hfx⟩ := hx₂
        have hxy : x₁ = x₂ := hf hfx.symm
        exact M.exclusive h₁ (hxy ▸ h₂)
      connected := fun {i y₁ y₂} hy₁ hy₂ => by
        obtain ⟨x₁, hx₁, rfl⟩ := hy₁
        obtain ⟨x₂, hx₂, rfl⟩ := hy₂
        have hw := M.connected hx₁ hx₂
        clear hx₁ hx₂
        induction hw with
        | refl h => exact C21.Within.refl ⟨_, h, rfl⟩
        | step _ hadj hb ih => exact C21.Within.step ih hadj ⟨_, hb, rfl⟩
      contact := fun {i j} hij => by
        obtain ⟨x, y, hx, hy, hxy⟩ := M.contact hij
        exact ⟨f x, f y, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hxy⟩
    }⟩
  have hpJ : planar (Option (↥U)) J :=
    ⟨fun h => hp.1 (hminor _ h), fun h => hp.2 (hminor _ h)⟩
  have hrU (i : Fin s) : r i ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hHs (x y : Fin G.n) (h : H.Adj x y) : x ∈ U ∧ y ∈ U := by
    dsimp only [H] at h
    rcases (wheel_fromRel_adj.mp h).2 with h | h
    · rcases h with h | ⟨i, hx, hy⟩
      · exact ⟨h.1, h.2.1⟩
      · rw [hx, hy]
        exact ⟨hrU i, hrU (i + 1)⟩
    · rcases h with h | ⟨i, hy, hx⟩
      · exact ⟨h.2.1, h.1⟩
      · rw [hx, hy]
        exact ⟨hrU (i + 1), hrU i⟩
  have hlift (x y : Option (Fin G.n))
      (h : (∃ a b : Fin G.n, x = some a ∧ y = some b ∧ H.Adj a b) ∨
        (x = none ∧ ∃ a ∈ S, y = some a)) : x ∈ Set.range f ∧ y ∈ Set.range f := by
    rcases h with ⟨a, b, hx, hy, hab⟩ | ⟨hx, a, ha, hy⟩
    · obtain ⟨ha, hb⟩ := hHs a b hab
      exact ⟨⟨some ⟨a, ha⟩, hx.symm⟩, ⟨some ⟨b, hb⟩, hy.symm⟩⟩
    · exact ⟨⟨none, hx.symm⟩, ⟨some ⟨a, Finset.mem_union_right _ ha⟩, hy.symm⟩⟩
  have hsupport (x y : Option (Fin G.n)) (h : cone.Adj x y) :
      x ∈ Set.range f ∧ y ∈ Set.range f := by
    dsimp only [cone] at h
    rcases (wheel_fromRel_adj.mp h).2 with h | h
    · exact hlift x y h
    · exact (hlift y x h).symm
  have hcard : cone.edgeFinset.card ≤ J.edgeFinset.card := by
    calc
      _ ≤ (J.edgeFinset.image (Sym2.map f)).card := by
        apply Finset.card_le_card
        intro edge
        refine Sym2.ind ?_ edge
        intro x y he
        have hxy : cone.Adj x y := by
          rw [SimpleGraph.mem_edgeFinset] at he
          exact he
        obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hsupport x y hxy
        have hab : J.Adj a b := hxy
        refine Finset.mem_image.mpr ⟨Sym2.mk a b, ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact hab
      _ ≤ _ := Finset.card_image_le
  have hScard : S.card = s := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]
  have hUcard : U.card = A.card + s := by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint hAS, hScard]
  have horder : 3 ≤ U.card + 1 := by
    rcases hs with h | h <;> omega
  have he : J.edgeFinset.card + 6 ≤ 3 * (U.card + 1) := by
    first
    | exact heuler U J horder hpJ
    | convert heuler U J horder hpJ using 3 <;> congr <;> apply Subsingleton.elim
  have hb : (∑ x ∈ A, d x) + 2 * (∑ x ∈ S, d x) + 4 * s ≤
      2 * cone.edgeFinset.card := wheel_ambient_edge_budget G A s r hs hr hAS
  have hfinish (m : ℕ)
      (hm : (∑ x ∈ A, d x) + 2 * (∑ x ∈ S, d x) + 4 * s ≤ 2 * m)
      (hm' : m + 6 ≤ 3 * (U.card + 1)) :
      (∑ x ∈ A, d x) + 2 * (∑ x ∈ S, d x) + 6 ≤ 6 * A.card + 2 * s := by
    omega
  exact hfinish _ (hb.trans (Nat.mul_le_mul_left 2 hcard)) he

end PaperFour.CertifiedWheelEulerBudget

#print axioms PaperFour.CertifiedWheelEulerBudget.certified_wheel_euler_budget
