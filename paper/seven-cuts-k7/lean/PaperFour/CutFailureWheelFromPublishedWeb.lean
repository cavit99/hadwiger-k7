import PaperFour.DiskWeb
import PaperFour.BagModel

namespace PaperFour.CutFailureWheelFromPublishedWeb
open C21 C21.Graph Finset
open scoped Classical
private theorem wheel_fromRel_adj {D : Type*} (R : D → D → Prop) (x y : D) :
    (SimpleGraph.fromRel R).Adj x y ↔ x ≠ y ∧ (R x y ∨ R y x) := by
  first
  | rfl
  | simp only [SimpleGraph.fromRel] <;> tauto

private theorem wheel_boundary_mem (G : Graph) (S : Finset (Fin G.n))
    (y : Fin G.n) :
    y ∈ G.boundary S ↔ y ∉ S ∧ ∃ x ∈ S, G.graph.Adj x y := by
  first
  | exact mem_vertexBoundary G.graph S y
  | exact C21.mem_vertexBoundary G.graph S y
  | exact C21.Within.mem_vertexBoundary G.graph S y
  | exact PaperFour.mem_vertexBoundary G.graph S y
  | simpa [C21.Graph.boundary, SimpleGraph.adj_comm]
  | exact?

private theorem wheel_within_lift {D : Type*} {J K : SimpleGraph D}
    (h : ∀ x y, J.Adj x y → K.Adj x y) {P : D → Prop} {x y : D}
    (p : Within J P x y) : Within K P x y := by
  induction p with
  | refl hx => exact .refl hx
  | step q e hz ih => exact .step ih (h _ _ e) hz

private theorem wheel_minor_lift {D E : Type*} [Fintype D] [Fintype E]
    {L : SimpleGraph E} {J K : SimpleGraph D}
    (h : ∀ x y, J.Adj x y → K.Adj x y) (hm : C21.IsMinor L J) :
    C21.IsMinor L K := by
  classical
  have hle : J ≤ K := by
    intro x y e
    exact h x y e
  have hind (S : Set D) : J.induce S ≤ K.induce S := by
    intro x y e
    exact h x.val y.val e
  have liftNested (P Q : D → Prop)
      (he : ∃ a, P a ∧ ∃ b, Q b ∧ J.Adj a b) :
      ∃ a, P a ∧ ∃ b, Q b ∧ K.Adj a b := by
    obtain ⟨a, ha, b, hb, e⟩ := he
    exact ⟨a, ha, b, hb, h a b e⟩
  have liftFlat (P Q : D → Prop)
      (he : ∃ a b, P a ∧ Q b ∧ J.Adj a b) :
      ∃ a b, P a ∧ Q b ∧ K.Adj a b := by
    obtain ⟨a, b, ha, hb, e⟩ := he
    exact ⟨a, b, ha, hb, h a b e⟩
  first
  | exact C21.IsMinor.mono hle hm
  | exact C21.IsMinor.mono hm hle
  | unfold C21.IsMinor at hm ⊢
    try simp only [and_assoc] at hm ⊢
    first
    | obtain ⟨bags, hb⟩ := hm
      refine ⟨bags, ?_⟩
      cases_type* And
    | obtain ⟨bags, h₁, h₂, h₃, h₄⟩ := hm
      refine ⟨bags, ?_, ?_, ?_, ?_⟩
    repeat' apply And.intro
    all_goals
      first
      | assumption
      | intros
        repeat' apply And.intro
        all_goals
          first
          | assumption
          | apply wheel_within_lift h
            solve_by_elim
          | apply liftNested
            solve_by_elim
          | apply liftFlat
            solve_by_elim
          | exact SimpleGraph.Connected.mono (hind _) (by solve_by_elim)
          | exact SimpleGraph.Connected.mono (by solve_by_elim) (hind _)
          | exact SimpleGraph.Reachable.mono (hind _) (by solve_by_elim)
          | exact SimpleGraph.Reachable.mono (by solve_by_elim) (hind _)
          | solve_by_elim [And.left, And.right]
          | grind [h]
theorem cut_failure_wheel_from_published_web : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (r : Fin 4 → Fin G.n), KConnected 7 G → T.card = 7 → Function.Injective r → let W := (univ : Finset (Fin 4)).image r; W ⊆ T → Disjoint A T → G.boundary A ⊆ T → G.Separated A B → B.Nonempty → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧ X ∩ T = {r 0,r 2} ∧ Y ∩ T = {r 1,r 3} ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y)) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (Z : Type) (J : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u)); (∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (t : Fin 4 → Fin G.n), Function.Injective t → (∀ i : Fin 4, t i ∈ U) → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ t 0 ∈ X ∧ t 2 ∈ X ∧ t 1 ∈ Y ∧ t 3 ∈ Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) → ∃ (V : Finset (Fin G.n)) (H K : SimpleGraph (Fin G.n)) (P : Finset (Fin G.n) → Finset (Fin G.n)), (univ : Finset (Fin 4)).image t ⊆ V ∧ V ⊆ U ∧ (∀ i : Fin 4, H.Adj (t i) (t (i + 1))) ∧ planar (Option (Fin G.n)) (cone H ((univ : Finset (Fin 4)).image t)) ∧ (∀ x y : Fin G.n, J.Adj x y → K.Adj x y) ∧ (∀ F ∈ V.powersetCard 3, P F ⊆ U \ V) ∧ (∀ F ∈ V.powersetCard 3, ∀ D ∈ V.powersetCard 3, F ≠ D → Disjoint (P F) (P D)) ∧ (∀ x ∈ U \ V, ∃ F ∈ V.powersetCard 3, x ∈ P F) ∧ (∀ x y : Fin G.n, K.Adj x y → (x ∈ V ∧ y ∈ V ∧ H.Adj x y) ∨ ∃ F ∈ V.powersetCard 3, (x ∈ P F ∧ y ∈ P F ∪ F) ∨ (y ∈ P F ∧ x ∈ P F ∪ F))) → let U := A ∪ W; let H₀ : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨ ∃ i : Fin 4, x = r i ∧ y = r (i + 1)); planar (Option (Fin G.n)) (cone H₀ W) := by
  classical
  intro G A B T r hc hT hr W hWT hAT hATbd hsep hB hbad K33 planar cone hweb U H₀
  let R : Fin G.n → Fin G.n → Prop := fun x y =>
    x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)
  let J := SimpleGraph.fromRel R
  have jInfo (x y : Fin G.n) (e : J.Adj x y) : R x y := by
    rcases ((wheel_fromRel_adj R x y).mp e).2 with h | h
    · exact h
    · exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.elim Or.inr Or.inl⟩
  have pin (i : Fin 4) : r i ∈ W :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hW : W.card = 4 := by
    simpa [W] using (Finset.card_image_of_injective (univ : Finset (Fin 4)) hr)
  have carrier (X Y : Finset (Fin G.n)) (hX : X ⊆ U) (hXY : Disjoint X Y)
      (i j k l : Fin 4) (hall : ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l)
      (hi : r i ∈ X) (hj : r j ∈ X) (hk : r k ∈ Y) (hl : r l ∈ Y) :
      X ∩ T = {r i, r j} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxT⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp (hX hxX) with hxA | hxW
      · exact (Finset.disjoint_left.mp hAT hxA hxT).elim
      · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hxW
        rw [← hm] at hxX ⊢
        rcases hall m with he | he | he | he
        · simp [he]
        · simp [he]
        · rw [he] at hxX
          exact (Finset.disjoint_left.mp hXY hxX hk).elim
        · rw [he] at hxX
          exact (Finset.disjoint_left.mp hXY hxX hl).elim
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with he | he
      · rw [he]
        exact Finset.mem_inter.mpr ⟨hi, hWT (pin i)⟩
      · rw [he]
        exact Finset.mem_inter.mpr ⟨hj, hWT (pin j)⟩
  have insideT : U ⊆ A ∪ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hw
    · exact Finset.mem_union.mpr (Or.inl ha)
    · exact Finset.mem_union.mpr (Or.inr (hWT hw))
  have noCross : ¬ (∃ X Y : Finset (Fin G.n),
      X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧
      r 0 ∈ X ∧ r 2 ∈ X ∧ r 1 ∈ Y ∧ r 3 ∈ Y ∧
      (∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) := by
    rintro ⟨X, Y, hX, hY, hd, h0, h2, h1, h3, hpaths⟩
    apply hbad
    refine ⟨X, Y, hX.trans insideT, hY.trans insideT, hd, ?_, ?_, ?_⟩
    · exact carrier X Y hX hd 0 2 1 3 (by intro m; fin_cases m <;> decide) h0 h2 h1 h3
    · exact carrier Y X hY hd.symm 1 3 0 2
        (by intro m; fin_cases m <;> decide) h1 h3 h0 h2
    · intro Z hZ x hx y hy
      exact wheel_within_lift (fun a b e => (jInfo a b e).2.2.1)
        (hpaths Z hZ x hx y hy)
  obtain ⟨V, H, K, P, hWV, hVU, hrim, hplanar, hJK, hP, hdP, hcover, hK⟩ :=
    hweb U J r hr (fun i => Finset.mem_union.mpr (Or.inr (pin i)))
      (fun x y e => ⟨(jInfo x y e).1, (jInfo x y e).2.1⟩) noCross
  have hPA (F : Finset (Fin G.n)) (hF : F ∈ V.powersetCard 3) : P F ⊆ A := by
    intro x hx
    obtain ⟨hxU, hxV⟩ := Finset.mem_sdiff.mp (hP F hF hx)
    exact (Finset.mem_union.mp hxU).resolve_right (fun hxW => hxV (hWV hxW))
  have emptyP (F : Finset (Fin G.n)) (hF : F ∈ V.powersetCard 3) : P F = ∅ := by
    have same (D : Finset (Fin G.n)) (hD : D ∈ V.powersetCard 3)
        {x : Fin G.n} (hxF : x ∈ P F) (hxD : x ∈ P D) : F = D := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdP F hF D hD hne) hxF hxD
    apply DiskWeb.no_web_pocket G T W A B (P F) F hc hT hWT hW hsep hB
      (hPA F hF) (le_of_eq (Finset.mem_powersetCard.mp hF).2)
    intro y hy
    obtain ⟨hyP, x, hxP, e⟩ := (wheel_boundary_mem G (P F) y).mp hy
    obtain ⟨hxU, hxV⟩ := Finset.mem_sdiff.mp (hP F hF hxP)
    by_cases hyU : y ∈ U
    · have eJ : J.Adj x y := (wheel_fromRel_adj R x y).mpr
        ⟨fun he => hyP (he ▸ hxP), Or.inl ⟨hxU, hyU, e, Or.inl (hPA F hF hxP)⟩⟩
      rcases hK x y (hJK x y eJ) with hcore | ⟨D, hD, horient⟩
      · exact (hxV hcore.1).elim
      · rcases horient with ⟨hxD, hyDF⟩ | ⟨hyD, hxDF⟩
        · have he := same D hD hxP hxD
          rw [← he] at hyDF
          exact Finset.mem_union.mpr
            (Or.inl ((Finset.mem_union.mp hyDF).resolve_left hyP))
        · have hxD : x ∈ P D := (Finset.mem_union.mp hxDF).resolve_right
            (fun hx => hxV ((Finset.mem_powersetCard.mp hD).1 hx))
          have he := same D hD hxP hxD
          rw [← he] at hyD
          exact (hyP hyD).elim
    · have hyA : y ∉ A := fun h => hyU (Finset.mem_union.mpr (Or.inl h))
      have hyW : y ∉ W := fun h => hyU (Finset.mem_union.mpr (Or.inr h))
      have hyT := hATbd ((wheel_boundary_mem G A y).mpr ⟨hyA, x, hPA F hF hxP, e⟩)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hyT, hyW⟩))
  have hUV : U ⊆ V := by
    intro x hx
    by_contra hxV
    obtain ⟨F, hF, hxP⟩ := hcover x (Finset.mem_sdiff.mpr ⟨hx, hxV⟩)
    rw [emptyP F hF] at hxP
    simp at hxP
  have hjH (x y : Fin G.n) (e : J.Adj x y) : H.Adj x y := by
    rcases hK x y (hJK x y e) with hcore | ⟨F, hF, ho⟩
    · exact hcore.2.2
    · rcases ho with ⟨hx, _⟩ | ⟨hy, _⟩
      · exact ((Finset.mem_sdiff.mp (hP F hF hx)).2 (hUV (jInfo x y e).1)).elim
      · exact ((Finset.mem_sdiff.mp (hP F hF hy)).2 (hUV (jInfo x y e).2.1)).elim
  have forward (x y : Fin G.n) (hne : x ≠ y)
      (e : R x y ∨ ∃ i : Fin 4, x = r i ∧ y = r (i + 1)) : H.Adj x y := by
    rcases e with h | ⟨i, hx, hy⟩
    · exact hjH x y ((wheel_fromRel_adj R x y).mpr ⟨hne, Or.inl h⟩)
    · rw [hx, hy]
      exact hrim i
  have hHH (x y : Fin G.n) (e : H₀.Adj x y) : H.Adj x y := by
    change (SimpleGraph.fromRel (fun a b =>
      R a b ∨ ∃ i : Fin 4, a = r i ∧ b = r (i + 1))).Adj x y at e
    obtain ⟨hne, h | h⟩ := (wheel_fromRel_adj _ x y).mp e
    · exact forward x y hne h
    · exact (forward y x (Ne.symm hne) h).symm
  let Q (M : SimpleGraph (Fin G.n)) (a b : Option (Fin G.n)) : Prop :=
    (∃ u v : Fin G.n, a = some u ∧ b = some v ∧ M.Adj u v) ∨
      (a = none ∧ ∃ u ∈ W, b = some u)
  have rel (a b : Option (Fin G.n)) (e : Q H₀ a b) : Q H a b := by
    rcases e with ⟨u, v, hu, hv, huv⟩ | ha
    · exact Or.inl ⟨u, v, hu, hv, hHH u v huv⟩
    · exact Or.inr ha
  have coneLift (x y : Option (Fin G.n)) (e : (cone H₀ W).Adj x y) :
      (cone H W).Adj x y := by
    change (SimpleGraph.fromRel (Q H₀)).Adj x y at e
    change (SimpleGraph.fromRel (Q H)).Adj x y
    obtain ⟨hne, h | h⟩ := (wheel_fromRel_adj _ x y).mp e
    · exact (wheel_fromRel_adj _ x y).mpr ⟨hne, Or.inl (rel x y h)⟩
    · exact (wheel_fromRel_adj _ x y).mpr ⟨hne, Or.inr (rel y x h)⟩
  exact ⟨fun hm => hplanar.1 (wheel_minor_lift coneLift hm),
    fun hm => hplanar.2 (wheel_minor_lift coneLift hm)⟩

end PaperFour.CutFailureWheelFromPublishedWeb

#print axioms PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
