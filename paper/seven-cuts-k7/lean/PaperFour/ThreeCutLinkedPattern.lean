import PaperFour.Cuts
import PaperFour.AllGlue
import PaperFour.LinkedDoubleOwnedMatching
import PaperFour.TwoBlockRetainedColour

namespace PaperFour.ThreeCutLinkedPattern
open C21 C21.Graph Finset
open scoped Classical
private theorem three_cut_component_boundary
    (G : Graph) (T : Finset (Fin G.n)) (a b : Fin G.n)
    (hc : KConnected 7 G) (hT : T.card = 7)
    (ha : a ∉ T) (hb : b ∉ T)
    (hab : ¬ Within G.graph (fun z => z ∉ T) a b) :
    let S := fun v : Fin G.n =>
      (Finset.univ : Finset (Fin G.n)).filter
        (fun x => Within G.graph (fun z => z ∉ T) v x)
    G.Separated (S a) (S b) ∧ G.boundary (S a) = T ∧
      ∀ t ∈ T, ∃ x ∈ S a, G.graph.Adj x t := by
  classical
  let S := fun v : Fin G.n =>
    (Finset.univ : Finset (Fin G.n)).filter
      (fun x => Within G.graph (fun z => z ∉ T) v x)
  change G.Separated (S a) (S b) ∧ G.boundary (S a) = T ∧
    ∀ t ∈ T, ∃ x ∈ S a, G.graph.Adj x t
  have hs (v x : Fin G.n) :
      x ∈ S v ↔ Within G.graph (fun z => z ∉ T) v x := by
    simp [S]
  have hmem (D : Finset (Fin G.n)) (x : Fin G.n) :
      x ∈ G.boundary D ↔ x ∉ D ∧ ∃ y ∈ D, G.graph.Adj y x := by
    first
    | exact G.mem_boundary D x
    | exact?
    | simp [C21.Graph.boundary, C21.Graph.mem_neighbours,
        Finset.disjoint_left] <;> aesop
    | have hsym (u v : Fin G.n) : G.graph.Adj u v ↔ G.graph.Adj v u :=
        ⟨fun h => h.symm, fun h => h.symm⟩
      simp [C21.Graph.boundary, C21.Graph.mem_neighbours,
        Finset.disjoint_left, hsym] <;> aesop
  have hSep : G.Separated (S a) (S b) := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hxa hxb
      exact hab (((hs a x).mp hxa).trans ((hs b x).mp hxb).reverse)
    · intro x hxa y hyb hxy
      have py := (hs b y).mp hyb
      exact hab ((((hs a x).mp hxa).step hxy py.finish).trans py.reverse)
  have hsub : G.boundary (S a) ⊆ T := by
    intro x hx
    by_contra hxt
    obtain ⟨hnot, y, hy, hyx⟩ := (hmem (S a) x).mp hx
    exact hnot ((hs a x).mpr (((hs a y).mp hy).step hyx hxt))
  have hlow : 7 ≤ (G.boundary (S a)).card :=
    hc.2 (S a) (S b)
      ⟨a, (hs a a).mpr (.refl ha)⟩
      ⟨b, (hs b b).mpr (.refl hb)⟩ hSep
  have heq : G.boundary (S a) = T :=
    Finset.eq_of_subset_of_card_le hsub (hT ▸ hlow)
  refine ⟨hSep, heq, ?_⟩
  intro t ht
  exact ((hmem (S a) t).mp (heq.symm ▸ ht)).2

private theorem three_cut_component_with_attachments
    (G : Graph) (T U : Finset (Fin G.n)) (c : Fin G.n)
    (hc : c ∉ T) (hUT : U ⊆ T) :
    let D := (Finset.univ : Finset (Fin G.n)).filter
      (fun x => Within G.graph (fun z => z ∉ T) c x)
    (∀ t ∈ T, ∃ x ∈ D, G.graph.Adj x t) →
      ∀ u ∈ D ∪ U, ∀ v ∈ D ∪ U,
        Within G.graph (fun z => z ∈ D ∪ U) u v := by
  classical
  let D := (Finset.univ : Finset (Fin G.n)).filter
    (fun x => Within G.graph (fun z => z ∉ T) c x)
  change (∀ t ∈ T, ∃ x ∈ D, G.graph.Adj x t) →
    ∀ u ∈ D ∪ U, ∀ v ∈ D ∪ U,
      Within G.graph (fun z => z ∈ D ∪ U) u v
  intro hcontact
  have hm (x : Fin G.n) :
      x ∈ D ↔ Within G.graph (fun z => z ∉ T) c x := by
    simp [D]
  have lift {x y : Fin G.n}
      (p : Within G.graph (fun z => z ∉ T) x y) :
      x ∈ D → Within G.graph (fun z => z ∈ D ∪ U) x y := by
    induction p with
    | refl _ =>
        intro hx
        exact .refl (Finset.mem_union_left U hx)
    | step q adj hz ih =>
        intro hx
        have hcz := ((hm _).mp hx).trans (q.step adj hz)
        exact (ih hx).step adj (Finset.mem_union_left U ((hm _).mpr hcz))
  have hroot (v : Fin G.n) (hv : v ∈ D ∪ U) :
      Within G.graph (fun z => z ∈ D ∪ U) c v := by
    have hcc : c ∈ D := (hm c).mpr (.refl hc)
    rcases Finset.mem_union.mp hv with hvD | hvU
    · exact lift ((hm v).mp hvD) hcc
    · obtain ⟨x, hx, e⟩ := hcontact v (hUT hvU)
      exact (lift ((hm x).mp hx) hcc).step e hv
  intro u hu v hv
  exact (hroot u hu).reverse.trans (hroot v hv)
private theorem three_cut_connected_induce
    {V : Type} (H : SimpleGraph V) (D : Set V)
    (hne : ∃ x, x ∈ D)
    (hpath : ∀ x ∈ D, ∀ y ∈ D, Within H (fun z => z ∈ D) x y) :
    (H.induce D).Connected := by
  have hw {x y : V} (p : Within H (fun z => z ∈ D) x y) :
      ∀ (hx : x ∈ D) (hy : y ∈ D),
        Nonempty ((H.induce D).Walk ⟨x, hx⟩ ⟨y, hy⟩) := by
    induction p with
    | refl _ =>
        intro hx hy
        exact ⟨.nil⟩
    | step q adj hz ih =>
        intro hx hy
        obtain ⟨w⟩ := ih hx q.finish
        refine ⟨w.append (.cons ?_ .nil)⟩
        change H.Adj _ _
        exact adj
  have hp : (H.induce D).Preconnected := by
    intro x y
    exact hw (hpath x.val x.property y.val y.property) x.property y.property
  obtain ⟨x, hx⟩ := hne
  letI : Nonempty D := ⟨⟨x, hx⟩⟩
  exact ⟨hp⟩
private theorem three_cut_three_block_quotient
    {V : Type} [Fintype V] (H : SimpleGraph V) (X Y Z : Finset V)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hX : 2 ≤ X.card) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hpath : ∀ W ∈ [X, Y, Z], ∀ u ∈ W, ∀ v ∈ W,
      Within H (fun z => z ∈ W) u v) :
    ∃ r : V → V,
      (∀ u v, r u = r v ↔
        u = v ∨ (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y) ∨ (u ∈ Z ∧ v ∈ Z)) ∧
      Paper2.order (Set.range r) < Paper2.order V ∧
      let q : V → Set.range r := fun v => ⟨r v, ⟨v, rfl⟩⟩
      ∀ i : Set.range r, (H.induce (q ⁻¹' {i})).Connected := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y, hy⟩ := hY
  obtain ⟨z, hz⟩ := hZ
  have nXY : ∀ ⦃v : V⦄, v ∈ X → v ∉ Y := Finset.disjoint_left.mp hXY
  have nXZ : ∀ ⦃v : V⦄, v ∈ X → v ∉ Z := Finset.disjoint_left.mp hXZ
  have nYX : ∀ ⦃v : V⦄, v ∈ Y → v ∉ X := Finset.disjoint_left.mp hXY.symm
  have nYZ : ∀ ⦃v : V⦄, v ∈ Y → v ∉ Z := Finset.disjoint_left.mp hYZ
  have nZX : ∀ ⦃v : V⦄, v ∈ Z → v ∉ X := Finset.disjoint_left.mp hXZ.symm
  have nZY : ∀ ⦃v : V⦄, v ∈ Z → v ∉ Y := Finset.disjoint_left.mp hYZ.symm
  let r : V → V := fun v => if v ∈ X then x else if v ∈ Y then y else if v ∈ Z then z else v
  have hrX (v : V) (h : v ∈ X) : r v = x := by simp [r, h]
  have hrY (v : V) (h : v ∈ Y) : r v = y := by simp [r, h, nYX h]
  have hrZ (v : V) (h : v ∈ Z) : r v = z := by simp [r, h, nZX h, nZY h]
  have hmark (v : V) :
      (r v ∈ X ↔ v ∈ X) ∧ (r v ∈ Y ↔ v ∈ Y) ∧ (r v ∈ Z ↔ v ∈ Z) := by
    by_cases h₁ : v ∈ X
    · simp [hrX v h₁, h₁, hx, nXY h₁, nXZ h₁, nXY hx, nXZ hx]
    by_cases h₂ : v ∈ Y
    · simp [hrY v h₂, h₁, h₂, hy, nYX hy, nYZ h₂, nYZ hy]
    by_cases h₃ : v ∈ Z
    · simp [hrZ v h₃, h₁, h₂, h₃, hz, nZX hz, nZY hz]
    · simp [r, h₁, h₂, h₃]
  have hre (u v : V) : r u = r v ↔
      u = v ∨ (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y) ∨ (u ∈ Z ∧ v ∈ Z) := by
    constructor
    · intro e
      have ex : u ∈ X ↔ v ∈ X := by rw [← (hmark u).1, ← (hmark v).1, e]
      have ey : u ∈ Y ↔ v ∈ Y := by rw [← (hmark u).2.1, ← (hmark v).2.1, e]
      have ez : u ∈ Z ↔ v ∈ Z := by rw [← (hmark u).2.2, ← (hmark v).2.2, e]
      by_cases huX : u ∈ X
      · exact Or.inr (Or.inl ⟨huX, ex.mp huX⟩)
      by_cases huY : u ∈ Y
      · exact Or.inr (Or.inr (Or.inl ⟨huY, ey.mp huY⟩))
      by_cases huZ : u ∈ Z
      · exact Or.inr (Or.inr (Or.inr ⟨huZ, ez.mp huZ⟩))
      left
      have hvX : v ∉ X := fun h => huX (ex.mpr h)
      have hvY : v ∉ Y := fun h => huY (ey.mpr h)
      have hvZ : v ∉ Z := fun h => huZ (ez.mpr h)
      simpa [r, huX, huY, huZ, hvX, hvY, hvZ] using e
    · rintro (e | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact congrArg r e
      · exact (hrX u hu).trans (hrX v hv).symm
      · exact (hrY u hu).trans (hrY v hv).symm
      · exact (hrZ u hu).trans (hrZ v hv).symm
  refine ⟨r, hre, ?_, ?_⟩
  · have hfix (v : V) : r (r v) = r v := by
      by_cases h₁ : v ∈ X
      · rw [hrX v h₁, hrX x hx]
      by_cases h₂ : v ∈ Y
      · rw [hrY v h₂, hrY y hy]
      by_cases h₃ : v ∈ Z
      · rw [hrZ v h₃, hrZ z hz]
      · simp [r, h₁, h₂, h₃]
    obtain ⟨w, hw, hwx⟩ : ∃ w ∈ X, w ≠ x := by
      by_contra hn
      have hs : X ⊆ {x} := by
        intro v hv
        have e : v = x := by
          by_contra e
          exact hn ⟨v, hv, e⟩
        exact Finset.mem_singleton.mpr e
      have hh : X.card ≤ 1 := by simpa using Finset.card_le_card hs
      omega
    letI : Fintype (Set.range r) := Fintype.ofFinite _
    have hns : ¬ Function.Surjective (fun i : Set.range r => i.val) := by
      intro hs
      obtain ⟨i, hi⟩ := hs w
      obtain ⟨v, hv⟩ := i.property
      have e : r v = w := hv.trans hi
      have ef : r w = w := by simpa only [e] using hfix v
      exact hwx (ef.symm.trans (hrX w hw))
    have hlt : Fintype.card (Set.range r) < Fintype.card V :=
      Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective hns
    simpa only [Paper2.order, ← Nat.card_eq_fintype_card] using hlt
  · let q : V → Set.range r := fun v => ⟨r v, ⟨v, rfl⟩⟩
    change ∀ i : Set.range r, (H.induce (q ⁻¹' {i})).Connected
    intro i
    apply three_cut_connected_induce
    · obtain ⟨v, hv⟩ := i.property
      refine ⟨v, ?_⟩
      change q v = i
      exact Subtype.ext hv
    · intro u hu v hv
      have eu : q u = i := hu
      have ev : q v = i := hv
      have e : r u = r v := congrArg Subtype.val (eu.trans ev.symm)
      have lift (W : Finset V) (hW : W ∈ [X, Y, Z]) (huW : u ∈ W) (hvW : v ∈ W)
          (he : ∀ t ∈ W, r t = r u) :
          Within H (fun t => t ∈ q ⁻¹' {i}) u v := by
        apply (hpath W hW u huW v hvW).mono
        intro t ht
        change q t = i
        exact (Subtype.ext (he t ht) : q t = q u).trans eu
      rcases (hre u v).mp e with huv | ⟨huW, hvW⟩ | ⟨huW, hvW⟩ | ⟨huW, hvW⟩
      · rw [← huv]
        exact .refl hu
      · exact lift X (by simp) huW hvW (fun t ht => (hrX t ht).trans (hrX u huW).symm)
      · exact lift Y (by simp) huW hvW (fun t ht => (hrY t ht).trans (hrY u huW).symm)
      · exact lift Z (by simp) huW hvW (fun t ht => (hrZ t ht).trans (hrZ u huW).symm)
private theorem three_cut_colour_connected_fibres
    {V W : Type} [Finite V] [Finite W] (H : SimpleGraph V)
    (hcrit : Paper2.MinorMinimalNonSixColourable H)
    (q : V → W) (hq : Function.Surjective q)
    (hconn : ∀ i : W, (H.induce (q ⁻¹' {i})).Connected)
    (hcard : Paper2.order W < Paper2.order V) :
    ∃ f : V → Fin 6,
      (∀ x y, q x = q y → f x = f y) ∧
      (∀ x y, H.Adj x y → q x ≠ q y → f x ≠ f y) := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let D : Fin (Fintype.card W) → Set V := fun i => q ⁻¹' {e.symm i}
  let J : SimpleGraph (Fin (Fintype.card W)) := by
    refine ⟨fun i j => i ≠ j ∧ ∃ x ∈ D i, ∃ y ∈ D j, H.Adj x y, ?_, ?_⟩
    · constructor
      rintro i j ⟨hne, x, hx, y, hy, hxy⟩
      exact ⟨hne.symm, y, hy, x, hx, hxy.symm⟩
    · constructor
      intro i hi
      exact hi.1 rfl
  have hDconn (i : Fin (Fintype.card W)) : (H.induce (D i)).Connected :=
    hconn (e.symm i)
  have hDne (i : Fin (Fintype.card W)) : (D i).Nonempty := by
    obtain ⟨x, hx⟩ := hq (e.symm i)
    exact ⟨x, hx⟩
  have hDdis : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have ex : q x = e.symm i := hx
    have ey : q x = e.symm j := hy
    exact hij (e.symm.injective (ex.symm.trans ey))
  have hDadj (i j : Fin (Fintype.card W)) (hij : J.Adj i j) :
      ∃ x ∈ D i, ∃ y ∈ D j, H.Adj x y := hij.2
  have hnoiso : IsEmpty (J ≃g H) := by
    refine ⟨fun iso => (ne_of_lt hcard) ?_⟩
    simpa only [Paper2.order, ← Nat.card_eq_fintype_card] using
      Nat.card_congr (e.trans iso.toEquiv)
  have hminor : Paper2.IsMinor J H := by
    first
    | exact?
    | refine ⟨D, ?_, ?_, ?_⟩ <;> first
      | exact hDconn
      | exact hDdis
      | exact hDadj
      | intro i j hij
        exact hDadj i j hij
      | exact?
    | refine ⟨⟨D, ?_, ?_, ?_⟩⟩ <;> first
      | exact hDconn
      | exact hDdis
      | exact hDadj
      | intro i j hij
        exact hDadj i j hij
      | exact?
    | refine ⟨D, ?_, ?_, ?_, ?_⟩ <;> first
      | exact hDconn
      | exact hDdis
      | exact hDadj
      | exact hDne
      | intro i j hij
        exact hDadj i j hij
      | exact?
  obtain ⟨c⟩ := hcrit.2 J hminor hnoiso
  refine ⟨fun x => c (e (q x)), ?_, ?_⟩
  · intro x y hxy
    exact congrArg (fun i => c (e i)) hxy
  · intro x y hxy hne
    have hmem (v : V) : v ∈ D (e (q v)) := by
      change q v = e.symm (e (q v))
      exact (e.symm_apply_apply _).symm
    have hj : J.Adj (e (q x)) (e (q y)) :=
      ⟨fun eq => hne (e.injective eq), x, hmem x, y, hmem y, hxy⟩
    first
    | exact c.valid hj
    | exact c.map_rel hj
    | exact?
theorem three_cut_linked_pattern : ∀ (G : Graph) (T U P Q : Finset (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun z => z ∉ T) a b → ¬ Within G.graph (fun z => z ∉ T) a c → ¬ Within G.graph (fun z => z ∉ T) b c → U ⊆ T → P ⊆ T → Q ⊆ T → U.Nonempty → Disjoint U P → Disjoint U Q → Disjoint P Q → P.card = 2 → Q.card = 2 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → let R := T \ (U ∪ P ∪ Q); (∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.graph.Adj x y) → (∃ p ∈ P, ∃ q ∈ Q, G.graph.Adj p q) → (∀ r ∈ R, (∃ p ∈ P, G.graph.Adj r p) ∧ (∃ q ∈ Q, G.graph.Adj r q)) → let S := fun v : Fin G.n => (Finset.univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun z => z ∉ T) v x); ∀ (X Y : Finset (Fin G.n)), X ⊆ S b ∪ T → Y ⊆ S b ∪ T → Disjoint X Y → X ∩ T = P → Y ∩ T = Q → (∀ W ∈ [X,Y], ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y) → ∃ f : Fin G.n → Fin 6, (∀ x ∈ S a ∪ T, ∀ y ∈ S a ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ (x ∈ U ∧ y ∈ U) ∨ (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q)) := by
  classical
  intro G T U P Q a b c hcrit hk hT ha hb hc hab hac hbc
    hUT hPT hQT hUne hUP hUQ hPQ hP hQ hiU hiP hiQ
    R hR hcross hRC S X Y hXB hYB hXY hXP hYQ hpath
  let Z := S c ∪ U
  have hout (v x : Fin G.n) (hx : x ∈ S v) : x ∉ T := by
    have p : Within G.graph (fun z => z ∉ T) v x := (Finset.mem_filter.mp hx).2
    exact p.finish
  have habD : Disjoint (S a) (S b) :=
    (three_cut_component_boundary G T a b hk hT ha hb hab).1.1
  have hacD : Disjoint (S a) (S c) :=
    (three_cut_component_boundary G T a c hk hT ha hc hac).1.1
  have hbcD : Disjoint (S b) (S c) :=
    (three_cut_component_boundary G T b c hk hT hb hc hbc).1.1
  have hcontact : ∀ t ∈ T, ∃ x ∈ S c, G.graph.Adj x t :=
    (three_cut_component_boundary G T c a hk hT hc ha
      (fun p => hac p.reverse)).2.2
  have hZdis (W L : Finset (Fin G.n)) (hW : W ⊆ S b ∪ T)
      (hWL : W ∩ T = L) (hLU : Disjoint L U) : Disjoint W Z := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hz
    rcases Finset.mem_union.mp hz with hvC | hvU
    · rcases Finset.mem_union.mp (hW hv) with hvB | hvT
      · exact (Finset.disjoint_left.mp hbcD hvB) hvC
      · exact hout c v hvC hvT
    · have hvL : v ∈ L := hWL ▸ Finset.mem_inter.mpr ⟨hv, hUT hvU⟩
      exact (Finset.disjoint_left.mp hLU hvL) hvU
  have hPX : P ⊆ X := by
    intro x hx
    exact (Finset.mem_inter.mp (hXP.symm ▸ hx)).1
  have hQY : Q ⊆ Y := by
    intro x hx
    exact (Finset.mem_inter.mp (hYQ.symm ▸ hx)).1
  have hXcard : 2 ≤ X.card := by
    simpa only [hP] using Finset.card_le_card hPX
  have hYne : Y.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
    exact ⟨x, hQY hx⟩
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    exact ⟨x, Finset.mem_union_right (S c) hx⟩
  have hXYZ : ∀ W ∈ [X, Y, Z], ∀ x ∈ W, ∀ y ∈ W,
      Within G.graph (fun z => z ∈ W) x y := by
    intro W hW
    have he : W = X ∨ W = Y ∨ W = Z := by simpa using hW
    rcases he with he | he | he
    · rw [he]
      exact hpath X (by simp)
    · rw [he]
      exact hpath Y (by simp)
    · rw [he]
      exact three_cut_component_with_attachments G T U c hc hUT hcontact
  obtain ⟨r, hr, hrCard, hrConn⟩ :=
    three_cut_three_block_quotient G.graph X Y Z hXY
      (hZdis X P hXB hXP hUP.symm) (hZdis Y Q hYB hYQ hUQ.symm)
      hXcard hYne hZne hXYZ
  let q : Fin G.n → Set.range r := fun v => ⟨r v, ⟨v, rfl⟩⟩
  have hsur : Function.Surjective q := by
    intro i
    obtain ⟨v, hv⟩ := i.property
    exact ⟨v, Subtype.ext hv⟩
  have hcritical : Paper2.MinorMinimalNonSixColourable G.graph := by
    first
    | exact hcrit
    | simpa only [SevenColour.CriticalAt, Paper2.MinorMinimalNonSixColourable] using hcrit
    | apply (C21.Graph.critical_iff_paper2 G).mp
      first
      | exact hcrit
      | simpa only [SevenColour.CriticalAt, C21.Graph.Critical] using hcrit
      | exact?
    | exact?
  obtain ⟨f, hsame, hproper⟩ :=
    three_cut_colour_connected_fibres G.graph hcritical q hsur hrConn hrCard
  have htag (x y : Fin G.n) : q x = q y ↔
      x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) ∨ (x ∈ Z ∧ y ∈ Z) := by
    have he : q x = q y ↔ r x = r y :=
      ⟨fun h => congrArg (fun i : Set.range r => i.val) h, fun h => Subtype.ext h⟩
    exact he.trans (hr x y)
  have hOn (W L D : Finset (Fin G.n)) (hAD : Disjoint (S a) D)
      (hWD : W ⊆ D ∪ T) (hWL : W ∩ T = L)
      (v : Fin G.n) (hv : v ∈ S a ∪ T) : v ∈ W ↔ v ∈ L := by
    constructor
    · intro hw
      have hvT : v ∈ T := by
        by_contra hn
        exact (Finset.disjoint_left.mp hAD
          ((Finset.mem_union.mp hv).resolve_right hn))
          ((Finset.mem_union.mp (hWD hw)).resolve_right hn)
      exact hWL ▸ Finset.mem_inter.mpr ⟨hw, hvT⟩
    · intro hl
      exact (Finset.mem_inter.mp (hWL.symm ▸ hl)).1
  have hZsub : Z ⊆ S c ∪ T := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvC | hvU
    · exact Finset.mem_union_left T hvC
    · exact Finset.mem_union_right (S c) (hUT hvU)
  have hZT : Z ∩ T = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvZ, hvT⟩ := Finset.mem_inter.mp hv
      exact (Finset.mem_union.mp hvZ).resolve_left (fun hvC => hout c v hvC hvT)
    · intro hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right (S c) hv, hUT hv⟩
  have hret (x : Fin G.n) (hx : x ∈ S a ∪ T) (y : Fin G.n) (hy : y ∈ S a ∪ T) :
      q x = q y ↔
        x = y ∨ (x ∈ U ∧ y ∈ U) ∨ (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q) := by
    rw [htag, hOn X P (S b) habD hXB hXP x hx, hOn X P (S b) habD hXB hXP y hy,
      hOn Y Q (S b) habD hYB hYQ x hx, hOn Y Q (S b) habD hYB hYQ y hy,
      hOn Z U (S c) hacD hZsub hZT x hx, hOn Z U (S c) hacD hZsub hZT y hy] <;> tauto
  have eqP (x y : Fin G.n) (hx : x ∈ P) (hy : y ∈ P) : q x = q y :=
    (htag x y).2 (Or.inr (Or.inl ⟨hPX hx, hPX hy⟩))
  have eqQ (x y : Fin G.n) (hx : x ∈ Q) (hy : y ∈ Q) : q x = q y :=
    (htag x y).2 (Or.inr (Or.inr (Or.inl ⟨hQY hx, hQY hy⟩)))
  have eqZ (x y : Fin G.n) (hx : x ∈ Z) (hy : y ∈ Z) : q x = q y :=
    (htag x y).2 (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩)))
  have transfer {x y p s : Fin G.n} (hp : q x = q p) (hs : q y = q s)
      (he : G.graph.Adj p s) (hd : q x ≠ q y) : f x ≠ f y := by
    intro hf
    exact hproper p s he (fun h => hd (hp.trans (h.trans hs.symm)))
      ((hsame x p hp).symm.trans (hf.trans (hsame y s hs)))
  have sepU (x y : Fin G.n) (hx : x ∈ U) (hy : y ∈ T) (hd : q x ≠ q y) :
      f x ≠ f y := by
    obtain ⟨v, hv, he⟩ := hcontact y hy
    exact transfer (eqZ x v (Finset.mem_union_right (S c) hx) (Finset.mem_union_left U hv))
      rfl he hd
  have sepPQ (x y : Fin G.n) (hx : x ∈ P) (hy : y ∈ Q) (hd : q x ≠ q y) :
      f x ≠ f y := by
    obtain ⟨p, hp, s, hs, he⟩ := hcross
    exact transfer (eqP x p hx hp) (eqQ y s hy hs) he hd
  have sepPR (x y : Fin G.n) (hx : x ∈ P) (hy : y ∈ R) (hd : q x ≠ q y) :
      f x ≠ f y := by
    obtain ⟨p, hp, he⟩ := (hRC y hy).1
    exact transfer (eqP x p hx hp) rfl he.symm hd
  have sepQR (x y : Fin G.n) (hx : x ∈ Q) (hy : y ∈ R) (hd : q x ≠ q y) :
      f x ≠ f y := by
    obtain ⟨s, hs, he⟩ := (hRC y hy).2
    exact transfer (eqQ x s hx hs) rfl he.symm hd
  have hparts (x : Fin G.n) (hx : x ∈ T) :
      x ∈ U ∨ x ∈ P ∨ x ∈ Q ∨ x ∈ R := by
    by_cases h : x ∈ U ∪ P ∪ Q
    · simpa only [Finset.mem_union, or_assoc] using
        (Or.inl h : x ∈ U ∪ P ∪ Q ∨ x ∈ R)
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, h⟩)))
  have hsepT (x y : Fin G.n) (hx : x ∈ T) (hy : y ∈ T) (hd : q x ≠ q y) :
      f x ≠ f y := by
    rcases hparts x hx with hxU | hxP | hxQ | hxR <;>
      rcases hparts y hy with hyU | hyP | hyQ | hyR <;>
      first
      | exact sepU x y hxU hy hd
      | exact (sepU y x hyU hx hd.symm).symm
      | exact (hd (eqP x y hxP hyP)).elim
      | exact (hd (eqQ x y hxQ hyQ)).elim
      | exact sepPQ x y hxP hyQ hd
      | exact (sepPQ y x hyP hxQ hd.symm).symm
      | exact sepPR x y hxP hyR hd
      | exact (sepPR y x hyP hxR hd.symm).symm
      | exact sepQR x y hxQ hyR hd
      | exact (sepQR y x hyQ hxR hd.symm).symm
      | exact hproper x y (hR x hxR y hyR (fun he => hd (congrArg q he))) hd
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy he
    apply hproper x y he
    intro h
    rcases (hret x hx y hy).1 h with e | ⟨hxU, hyU⟩ | ⟨hxP, hyP⟩ | ⟨hxQ, hyQ⟩
    · exact he.ne e
    · exact hiU hxU hyU he.ne he
    · exact hiP hxP hyP he.ne he
    · exact hiQ hxQ hyQ he.ne he
  · intro x hx y hy
    have he := hret x (Finset.mem_union_right (S a) hx) y (Finset.mem_union_right (S a) hy)
    refine ⟨fun hf => he.1 ?_, fun hp => hsame x y (he.2 hp)⟩
    by_contra hn
    exact hsepT x y hx hy hn hf

end PaperFour.ThreeCutLinkedPattern

#print axioms PaperFour.ThreeCutLinkedPattern.three_cut_linked_pattern
