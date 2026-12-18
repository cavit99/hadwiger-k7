import PaperFour.CutFailureWheelFromPublishedWeb
import PaperFour.CriticalSixTwoSetsExcludeThreePinDiskFromWeb
import PaperFour.CriticalSixPinnedInteriorRstSeparations

namespace PaperFour.CriticalSixSelectedTripodWithCertifiedWheelInputs
open C21 C21.Graph Finset
open scoped Classical
theorem selected_tripod_of_uncertified_three_rim
    {V : Type} [DecidableEq V] (L : SimpleGraph V)
    (E : Finset V) (r : Fin 3 → V)
    (certified : SimpleGraph V → Finset V → Prop)
    (hsep :
      let D := (univ : Finset (Fin 3)).image r
      ∀ P Q : Finset V, P ∪ Q = E ∪ D → D ⊆ P →
        (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ L.Adj x y) →
        ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧
          (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card))
    (hRST : ∀ (U : Finset V) (J : SimpleGraph V),
      let D := (univ : Finset (Fin 3)).image r
      D ⊆ U →
      (∀ x y, J.Adj x y → x ∈ U ∧ y ∈ U) →
      (∀ P Q : Finset V, P ∪ Q = U → D ⊆ P →
        (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ J.Adj x y) →
        ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧
          (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card)) →
      (¬ certified (SimpleGraph.fromRel (fun x y =>
        J.Adj x y ∨ ∃ i : Fin 3, x = r i ∧ y = r (i + 1))) D) →
      ∃ X Y : Finset V, X ⊆ U \ D ∧ Y ⊆ U \ D ∧
        X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
        (∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y) ∧
        (∀ d ∈ D, (∃ x ∈ X, J.Adj d x) ∧ (∃ y ∈ Y, J.Adj d y)))
    (hnp :
      let D := (univ : Finset (Fin 3)).image r
      let U := E ∪ D
      ¬ certified (SimpleGraph.fromRel (fun x y =>
        (x ∈ U ∧ y ∈ U ∧ L.Adj x y ∧ (x ∈ E ∨ y ∈ E)) ∨
          ∃ i : Fin 3, x = r i ∧ y = r (i + 1))) D) :
    let D := (univ : Finset (Fin 3)).image r
    ∃ X Y : Finset V, X ⊆ E ∧ Y ⊆ E ∧ X.Nonempty ∧ Y.Nonempty ∧
      Disjoint X Y ∧
      (∀ x ∈ X, ∀ y ∈ X, Within L (fun z => z ∈ X) x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, Within L (fun z => z ∈ Y) x y) ∧
      (∀ d ∈ D, (∃ x ∈ X, L.Adj d x) ∧ (∃ y ∈ Y, L.Adj d y)) := by
  let D := (univ : Finset (Fin 3)).image r
  let U := E ∪ D
  let J : SimpleGraph V :=
    { Adj := fun x y => x ∈ U ∧ y ∈ U ∧ L.Adj x y ∧ (x ∈ E ∨ y ∈ E)
      symm := by
        constructor
        intro x y h
        exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.elim Or.inr Or.inl⟩
      loopless := by
        constructor
        intro x h
        exact h.2.2.1.ne rfl }
  have hD : D ⊆ U := by
    intro x hx
    exact mem_union.mpr (Or.inr hx)
  have hmem (x y : V) (h : J.Adj x y) : x ∈ U ∧ y ∈ U :=
    ⟨h.1, h.2.1⟩
  have hJL (x y : V) (h : J.Adj x y) : L.Adj x y :=
    h.2.2.1
  have hinterior : U \ D ⊆ E := by
    intro x hx
    obtain ⟨hxU, hxD⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (show x ∈ E ∪ D from hxU)).resolve_right hxD
  have hJsep (P Q : Finset V) (hcover : P ∪ Q = U) (hDP : D ⊆ P)
      (hcross : ∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ J.Adj x y) :
      ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧
        (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card) := by
    refine hsep P Q hcover hDP ?_
    intro x hx y hy hxy
    obtain ⟨hxQ, hxP⟩ := mem_sdiff.mp hx
    have hxU : x ∈ U := by
      rw [← hcover]
      exact mem_union.mpr (Or.inr hxQ)
    have hyU : y ∈ U := by
      rw [← hcover]
      exact mem_union.mpr (Or.inl (mem_sdiff.mp hy).1)
    have hxE : x ∈ E :=
      hinterior (mem_sdiff.mpr ⟨hxU, fun hxD => hxP (hDP hxD)⟩)
    exact hcross x hx y hy ⟨hxU, hyU, hxy, Or.inl hxE⟩
  obtain ⟨X, Y, hX, hY, hXne, hYne, hXY, hpaths, hattach⟩ :=
    hRST U J hD hmem hJsep hnp
  have liftPath {Z : Finset V} {x y : V}
      (h : Within J (fun z => z ∈ Z) x y) : Within L (fun z => z ∈ Z) x y := by
    induction h with
    | refl hx => exact .refl hx
    | step q adj hz ih => exact .step ih (hJL _ _ adj) hz
  refine ⟨X, Y, hX.trans hinterior, hY.trans hinterior, hXne, hYne, hXY, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact liftPath (hpaths X (by simp) x hx y hy)
  · intro x hx y hy
    exact liftPath (hpaths Y (by simp) x hx y hy)
  · intro d hd
    obtain ⟨⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩⟩ := hattach d hd
    exact ⟨⟨x, hx, hJL d x hdx⟩, ⟨y, hy, hJL d y hdy⟩⟩
theorem incompatible_three_four_rim_budgets
    {V : Type} [DecidableEq V] (N : V → Finset V)
    (E W D : Finset V)
    (hsymm : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (hcover : ∀ x ∈ E, N x ⊆ E ∪ (W ∪ D))
    (hdegree : ∀ x ∈ E, 7 ≤ (N x).card)
    (hE : 3 ≤ E.card)
    (hthree : (∑ x ∈ E, (E ∩ N x).card) +
      2 * (∑ x ∈ D, (E ∩ N x).card) + 6 ≤ 6 * E.card + 2 * 3)
    (hfour : (∑ x ∈ E, (E ∩ N x).card) +
      2 * (∑ x ∈ W, (E ∩ N x).card) + 6 ≤ 6 * E.card + 2 * 4) :
    False := by
  have hcount (S : Finset V) (x : V) :
      (S ∩ N x).card = ∑ y ∈ S, if y ∈ N x then 1 else 0 := by
    have heq : S ∩ N x = S.filter (fun y => y ∈ N x) := by
      ext y
      simp
    calc
      (S ∩ N x).card = ∑ _y ∈ S.filter (fun y => y ∈ N x), (1 : ℕ) := by
        simp [← heq]
      _ = _ := by rw [Finset.sum_filter]
  have hswap (S : Finset V) :
      (∑ x ∈ E, (S ∩ N x).card) = ∑ y ∈ S, (E ∩ N y).card := by
    simp only [hcount]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [hsymm x y]
  have hpoint (x : V) (hx : x ∈ E) :
      7 ≤ (E ∩ N x).card + (W ∩ N x).card + (D ∩ N x).card := by
    have hsub : N x ⊆ (E ∩ N x) ∪ ((W ∩ N x) ∪ (D ∩ N x)) := by
      intro y hy
      rcases mem_union.mp (hcover x hx hy) with he | hwd
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨he, hy⟩))
      · rcases mem_union.mp hwd with hw | hd
        · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hw, hy⟩))))
        · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hd, hy⟩))))
    have h₀ := hdegree x hx
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le (E ∩ N x) ((W ∩ N x) ∪ (D ∩ N x))
    have h₃ := Finset.card_union_le (W ∩ N x) (D ∩ N x)
    omega
  have hsum : (∑ _x ∈ E, (7 : ℕ)) ≤
      ∑ x ∈ E, ((E ∩ N x).card + (W ∩ N x).card + (D ∩ N x).card) :=
    Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, hswap W, hswap D, Finset.sum_const, nsmul_eq_mul] at hsum
  change E.card * 7 ≤
    (∑ x ∈ E, (E ∩ N x).card) + (∑ x ∈ W, (E ∩ N x).card) +
      (∑ x ∈ D, (E ∩ N x).card) at hsum
  omega
theorem colorable_of_three_rim_palette
    {V : Type} [DecidableEq V] (L : SimpleGraph V)
    (E W D : Finset V) (g : V → Fin 6)
    (hboundary : ∀ x ∈ E, ∀ y ∉ E, L.Adj x y → y ∈ W ∪ D)
    (hout : ∀ x ∉ E, ∀ y ∉ E, L.Adj x y → g x ≠ g y)
    (hW : (W.image g).card ≤ 2)
    (hpalette : ∀ (S : Finset V) (K : Finset (Fin 6)),
      S ⊆ D → K.card = 4 → (∀ y ∈ S, g y ∈ K) →
      ∃ h : V → Fin 6, (∀ x ∈ E, h x ∈ K) ∧
        (∀ x ∈ E, ∀ y ∈ E, L.Adj x y → h x ≠ h y) ∧
        (∀ x ∈ E, ∀ y ∈ S, L.Adj x y → h x ≠ g y)) :
    L.Colorable 6 := by
  let C : Finset (Fin 6) := univ \ W.image g
  have hC : C.card = 6 - (W.image g).card := by
    simp [C, Finset.card_sdiff_of_subset (Finset.subset_univ (W.image g))]
  have hC₄ : 4 ≤ C.card := by omega
  obtain ⟨K, hKC, hK⟩ := Finset.exists_subset_card_eq hC₄
  let S := D.filter (fun y => g y ∈ K)
  have hSD : S ⊆ D := fun _ hy => (mem_filter.mp hy).1
  have hSK : ∀ y ∈ S, g y ∈ K := fun _ hy => (mem_filter.mp hy).2
  obtain ⟨h, hh, hin, havoid⟩ := hpalette S K hSD hK hSK
  have hcross (x y : V) (hx : x ∈ E) (hy : y ∉ E) (hxy : L.Adj x y) :
      h x ≠ g y := by
    rcases mem_union.mp (hboundary x hx y hy hxy) with hyW | hyD
    · intro he
      have hn : h x ∉ W.image g := (mem_sdiff.mp (hKC (hh x hx))).2
      exact hn (mem_image.mpr ⟨y, hyW, he.symm⟩)
    · by_cases hk : g y ∈ K
      · exact havoid x hx y (mem_filter.mpr ⟨hyD, hk⟩) hxy
      · intro he
        exact hk (he ▸ hh x hx)
  let f (x : V) : Fin 6 := if x ∈ E then h x else g x
  refine ⟨⟨f, ?_⟩⟩
  intro x y hxy
  change f x ≠ f y
  by_cases hx : x ∈ E
  · by_cases hy : y ∈ E
    · simpa only [f, if_pos hx, if_pos hy] using hin x hx y hy hxy
    · simpa only [f, if_pos hx, if_neg hy] using hcross x y hx hy hxy
  · by_cases hy : y ∈ E
    · simpa only [f, if_neg hx, if_pos hy] using (hcross y x hy hx hxy.symm).symm
    · simpa only [f, if_neg hx, if_neg hy] using hout x hx y hy hxy
theorem four_pins_linkage_of_balanced_case
    {V : Type} [DecidableEq V] (L : SimpleGraph V) (E T P Q : Finset V)
    (hET : Disjoint E T) (hP : P ⊆ T) (hQ : Q ⊆ T)
    (hPQ : Disjoint P Q) (hcard : P.card + Q.card = 4)
    (hE : E.Nonempty)
    (hconn : ∀ x ∈ E, ∀ y ∈ E, Within L (fun z => z ∈ E) x y)
    (hattach : ∀ t ∈ P ∪ Q, ∃ x ∈ E, L.Adj x t)
    (hbalanced : ∀ r : Fin 4 → V, Function.Injective r →
      P = {r 0, r 2} → Q = {r 1, r 3} →
      ∃ X Y : Finset V, X ⊆ E ∪ T ∧ Y ⊆ E ∪ T ∧ Disjoint X Y ∧
        X ∩ T = P ∧ Y ∩ T = Q ∧
        ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within L (fun z => z ∈ Z) x y) :
    ∃ X Y : Finset V, X ⊆ E ∪ T ∧ Y ⊆ E ∪ T ∧ Disjoint X Y ∧
      X ∩ T = P ∧ Y ∩ T = Q ∧
      ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within L (fun z => z ∈ Z) x y := by
  let link (C F : Finset V) : Prop :=
    ∃ X Y : Finset V, X ⊆ E ∪ T ∧ Y ⊆ E ∪ T ∧ Disjoint X Y ∧
      X ∩ T = C ∧ Y ∩ T = F ∧
      ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within L (fun z => z ∈ Z) x y
  change link P Q
  have hswap (C F : Finset V) (h : link C F) : link F C := by
    obtain ⟨X, Y, hX, hY, hXY, hC, hF, hpaths⟩ := h
    refine ⟨Y, X, hY, hX, hXY.symm, hF, hC, ?_⟩
    intro Z hZ
    exact hpaths Z (by simpa [or_comm] using hZ)
  have hsmall (C F : Finset V) (hCT : C ⊆ T) (hFT : F ⊆ T)
      (hCF : Disjoint C F) (hF : F.card ≤ 1)
      (hattachC : ∀ t ∈ C, ∃ x ∈ E, L.Adj x t) : link C F := by
    obtain ⟨e, he⟩ := hE
    have hreach (x : V) (hx : x ∈ E ∪ C) :
        Within L (fun z => z ∈ E ∪ C) e x := by
      rcases mem_union.mp hx with hxE | hxC
      · exact (hconn e he x hxE).mono (fun _ hz => mem_union.mpr (Or.inl hz))
      · obtain ⟨a, ha, hax⟩ := hattachC x hxC
        have hp : Within L (fun z => z ∈ E ∪ C) e a :=
          (hconn e he a ha).mono (fun _ hz => mem_union.mpr (Or.inl hz))
        exact hp.step hax hx
    have htrace : (E ∪ C) ∩ T = C := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxEC, hxT⟩ := mem_inter.mp hx
        exact (mem_union.mp hxEC).resolve_left
          (fun hxE => Finset.disjoint_left.mp hET hxE hxT)
      · intro hx
        exact mem_inter.mpr ⟨mem_union.mpr (Or.inr hx), hCT hx⟩
    refine ⟨E ∪ C, F, ?_, ?_, ?_, htrace, Finset.inter_eq_left.mpr hFT, ?_⟩
    · intro x hx
      exact mem_union.mpr ((mem_union.mp hx).imp_right (fun h => hCT h))
    · intro x hx
      exact mem_union.mpr (Or.inr (hFT hx))
    · apply Finset.disjoint_left.mpr
      intro x hx hxF
      rcases mem_union.mp hx with hxE | hxC
      · exact Finset.disjoint_left.mp hET hxE (hFT hxF)
      · exact Finset.disjoint_left.mp hCF hxC hxF
    · intro Z hZ
      have hz : Z = E ∪ C ∨ Z = F := by simpa using hZ
      rcases hz with hz | hz
      · rw [hz]
        intro x hx y hy
        exact (hreach x hx).reverse.trans (hreach y hy)
      · rw [hz]
        intro x hx y hy
        have hxy := Finset.card_le_one.mp hF x hx y hy
        rw [← hxy]
        exact .refl hx
  by_cases hp : P.card ≤ 1
  · exact hswap Q P (hsmall Q P hQ hP hPQ.symm hp
      (fun t ht => hattach t (mem_union.mpr (Or.inr ht))))
  by_cases hq : Q.card ≤ 1
  · exact hsmall P Q hP hQ hPQ hq
      (fun t ht => hattach t (mem_union.mpr (Or.inl ht)))
  have hp₂ : P.card = 2 := by omega
  have hq₂ : Q.card = 2 := by omega
  obtain ⟨a, c, hac, haP⟩ := Finset.card_eq_two.mp hp₂
  obtain ⟨b, d, hbd, hbQ⟩ := Finset.card_eq_two.mp hq₂
  have ha : a ∈ P := by simp [haP]
  have hc : c ∈ P := by simp [haP]
  have hb : b ∈ Q := by simp [hbQ]
  have hd : d ∈ Q := by simp [hbQ]
  have hne {x y : V} (hx : x ∈ P) (hy : y ∈ Q) : x ≠ y := by
    intro he
    exact Finset.disjoint_left.mp hPQ hx (by rwa [he])
  have hab := hne ha hb
  have had := hne ha hd
  have hcb := hne hc hb
  have hcd := hne hc hd
  let r : Fin 4 → V := ![a, b, c, d]
  have hr : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [r, hab, hac, had, hcb, hbd, hcd, hab.symm, hac.symm, had.symm,
        hcb.symm, hbd.symm, hcd.symm] at hij ⊢
  exact hbalanced r hr (by simpa [r] using haP) (by simpa [r] using hbQ)
theorem selected_mem_neighbours (G : Graph) (x y : Fin G.n) :
    y ∈ G.neighbours x ↔ G.graph.Adj x y := by
  classical
  first
  | exact?
  | simpa [C21.Graph.neighbours, C21.Graph.graph]
  | simp [C21.Graph.neighbours, C21.Graph.graph] <;> aesop

theorem selected_mem_boundary (G : Graph) (E : Finset (Fin G.n)) (y : Fin G.n) :
    y ∈ G.boundary E ↔ y ∉ E ∧ ∃ x ∈ E, G.graph.Adj x y := by
  classical
  have hsymm (a b : Fin G.n) : G.graph.Adj a b ↔ G.graph.Adj b a :=
    ⟨fun h => h.symm, fun h => h.symm⟩
  first
  | exact?
  | simpa [C21.Graph.boundary, selected_mem_neighbours, vertexBoundary,
      and_comm, and_left_comm, and_assoc, hsymm]
  | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
      vertexBoundary, and_comm, and_left_comm, and_assoc] <;> aesop

theorem selected_seven_min_degree (G : Graph) (hK : KConnected 7 G) (x : Fin G.n) :
    7 ≤ (G.neighbours x).card := by
  classical
  by_contra! hlt
  let F := insert x (G.neighbours x)
  have hxN : x ∉ G.neighbours x :=
    fun h => ((selected_mem_neighbours G x x).mp h).ne rfl
  have hF : F.card = (G.neighbours x).card + 1 := by
    change (insert x (G.neighbours x)).card = (G.neighbours x).card + 1
    first
    | exact Finset.card_insert_of_notMem hxN
    | exact Finset.card_insert_of_not_mem hxN
    | simpa [hxN]
  have hGn : 7 < G.n := hK.1
  obtain ⟨y, hy⟩ : ∃ y : Fin G.n, y ∉ F := by
    by_contra! hall
    have heq : F = univ := Finset.eq_univ_of_forall hall
    have hfull : F.card = G.n := by simp [heq]
    omega
  have hxy : x ≠ y := by
    intro he
    exact hy (mem_insert.mpr (Or.inl he.symm))
  have hsep : G.Separated {x} {y} := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro z hzx hzy
      exact hxy ((mem_singleton.mp hzx).symm.trans (mem_singleton.mp hzy))
    · intro a ha b hb hab
      rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab
      exact hy (mem_insert.mpr (Or.inr ((selected_mem_neighbours G x y).mpr hab)))
  have hbs : G.boundary {x} = G.neighbours x := by
    ext z
    rw [selected_mem_boundary, selected_mem_neighbours]
    constructor
    · rintro ⟨_, a, ha, haz⟩
      rwa [mem_singleton.mp ha] at haz
    · intro hxz
      exact ⟨fun hz => hxz.ne (mem_singleton.mp hz).symm, x, by simp, hxz⟩
  have hlower := hK.2 {x} {y} (by simp) (by simp) hsep
  rw [hbs] at hlower
  omega
theorem exterior_coloring_of_connected_pin_classes
    {V : Type} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    (E W X Y : Finset V) (hE : E.Nonempty) (hXY : Disjoint X Y)
    (hW : W ⊆ X ∪ Y)
    (hconn : ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within L (fun z => z ∈ Z) x y)
    (hstable : ∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z,
      x ∉ E → y ∉ E → ¬ L.Adj x y)
    (hquotient : ∀ (I : Type) [Fintype I] (b : I → Finset V) (J : SimpleGraph I),
      Fintype.card I < Fintype.card V →
      (∀ i, (b i).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (b i) (b j)) →
      (∀ i, ∀ x ∈ b i, ∀ y ∈ b i, Within L (fun z => z ∈ b i) x y) →
      (∀ i j, J.Adj i j → ∃ x ∈ b i, ∃ y ∈ b j, L.Adj x y) →
      J.Colorable 6) :
    ∃ g : V → Fin 6,
      (∀ x ∉ E, ∀ y ∉ E, L.Adj x y → g x ≠ g y) ∧ (W.image g).card ≤ 2 := by
  let q (x : V) : Finset V := if x ∈ X then X else if x ∈ Y then Y else {x}
  have hqmem (x : V) : x ∈ q x := by
    by_cases hx : x ∈ X
    · simpa [q, hx] using hx
    · by_cases hy : x ∈ Y
      · simpa [q, hx, hy] using hy
      · simp [q, hx, hy]
  have hqconst (x z : V) (hz : z ∈ q x) : q z = q x := by
    by_cases hx : x ∈ X
    · have hzX : z ∈ X := by simpa [q, hx] using hz
      simp [q, hx, hzX]
    · by_cases hy : x ∈ Y
      · have hzY : z ∈ Y := by simpa [q, hx, hy] using hz
        have hzX : z ∉ X := fun h => Finset.disjoint_left.mp hXY h hzY
        simp [q, hx, hy, hzX, hzY]
      · have hzEq : z = x := by simpa [q, hx, hy] using hz
        rw [hzEq]
  let R := (univ \ E).image q
  let I := ↥R
  have hqR (x : V) (hx : x ∉ E) : q x ∈ R :=
    mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have hproper : Fintype.card I < Fintype.card V := by
    calc
      Fintype.card I = R.card := Fintype.card_coe R
      _ ≤ (univ \ E).card := Finset.card_image_le
      _ < Fintype.card V := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ]
        have hp : 0 < E.card := hE.card_pos
        have hle : E.card ≤ Fintype.card V := by
          simpa only [Finset.card_univ] using
            Finset.card_le_card (Finset.subset_univ E)
        exact Nat.sub_lt (lt_of_lt_of_le hp hle) hp
  let J : SimpleGraph I :=
    { Adj := fun i j => i ≠ j ∧ ∃ x ∈ i.val, ∃ y ∈ j.val, L.Adj x y
      symm := by
        constructor
        rintro i j ⟨hij, x, hx, y, hy, hxy⟩
        exact ⟨hij.symm, y, hy, x, hx, hxy.symm⟩
      loopless := by
        constructor
        intro i h
        exact h.1 rfl }
  have hbne (i : I) : i.val.Nonempty := by
    obtain ⟨u, _, hu⟩ := mem_image.mp i.property
    exact ⟨u, hu ▸ hqmem u⟩
  have hbdisj (i j : I) (hij : i ≠ j) : Disjoint i.val j.val := by
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨u, _, hu⟩ := mem_image.mp i.property
    obtain ⟨v, _, hv⟩ := mem_image.mp j.property
    have h₁ : q z = i.val := (hqconst u z (by rwa [hu])).trans hu
    have h₂ : q z = j.val := (hqconst v z (by rwa [hv])).trans hv
    exact hij (Subtype.ext (h₁.symm.trans h₂))
  have hbconn (i : I) (x : V) (hx : x ∈ i.val) (y : V) (hy : y ∈ i.val) :
      Within L (fun z => z ∈ i.val) x y := by
    obtain ⟨u, _, hu⟩ := mem_image.mp i.property
    by_cases huX : u ∈ X
    · have hi : i.val = X := by simpa [q, huX] using hu.symm
      rw [hi] at hx hy ⊢
      exact hconn X (by simp) x hx y hy
    · by_cases huY : u ∈ Y
      · have hi : i.val = Y := by simpa [q, huX, huY] using hu.symm
        rw [hi] at hx hy ⊢
        exact hconn Y (by simp) x hx y hy
      · have hi : i.val = {u} := by simpa [q, huX, huY] using hu.symm
        have hxu : x = u := mem_singleton.mp (hi ▸ hx)
        have hyu : y = u := mem_singleton.mp (hi ▸ hy)
        rw [← hxu.trans hyu.symm]
        exact .refl hx
  obtain ⟨c⟩ := hquotient I (fun i => i.val) J hproper hbne hbdisj hbconn
    (fun _ _ hij => hij.2)
  let col (Z : Finset V) : Fin 6 := if h : Z ∈ R then c ⟨Z, h⟩ else 0
  let g (x : V) : Fin 6 := col (q x)
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy hxy
    have hqne : q x ≠ q y := by
      intro he
      have hym : y ∈ q x := by rw [he]; exact hqmem y
      by_cases hxX : x ∈ X
      · exact hstable X (by simp) x hxX y (by simpa [q, hxX] using hym) hx hy hxy
      · by_cases hxY : x ∈ Y
        · exact hstable Y (by simp) x hxY y (by simpa [q, hxX, hxY] using hym) hx hy hxy
        · have hyx : y = x := by simpa [q, hxX, hxY] using hym
          exact hxy.ne hyx.symm
    let i : I := ⟨q x, hqR x hx⟩
    let j : I := ⟨q y, hqR y hy⟩
    have hij : J.Adj i j :=
      ⟨fun he => hqne (congrArg Subtype.val he), x, hqmem x, y, hqmem y, hxy⟩
    have hc : c i ≠ c j := c.map_rel' hij
    simpa [g, col, i, j, hqR x hx, hqR y hy] using hc
  · have hsub : W.image g ⊆ ({col X, col Y} : Finset (Fin 6)) := by
      intro a ha
      obtain ⟨x, hx, he⟩ := mem_image.mp ha
      rw [← he]
      rcases mem_union.mp (hW hx) with hxX | hxY
      · simp [g, q, hxX]
      · have hxX : x ∉ X := fun h => Finset.disjoint_left.mp hXY h hxY
        simp [g, q, hxX, hxY]
    calc
      (W.image g).card ≤ ({col X, col Y} : Finset (Fin 6)).card :=
        Finset.card_le_card hsub
      _ ≤ 2 := by
        by_cases h : col X = col Y
        · simp [h]
        · simp [Finset.card_insert_of_notMem, h]
theorem selected_isMinor_of_connected_branches
    {V I : Type} (L : SimpleGraph V) (J : SimpleGraph I) (b : I → Finset V)
    (hbne : ∀ i, (b i).Nonempty)
    (hbdisj : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hbconn : ∀ i, ∀ x ∈ b i, ∀ y ∈ b i, Within L (fun z => z ∈ b i) x y)
    (hbedge : ∀ i j, J.Adj i j → ∃ x ∈ b i, ∃ y ∈ b j, L.Adj x y) :
    C21.IsMinor J L := by
  let s (i : I) : Set V := ↑(b i)
  have hsne (i : I) : (s i).Nonempty := hbne i
  have hsdisj (i j : I) (hij : i ≠ j) : Disjoint (s i) (s j) :=
    Set.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp (hbdisj i j hij) hx hy)
  have hpair : Pairwise (fun i j => Disjoint (s i) (s j)) :=
    fun _ _ hij => hsdisj _ _ hij
  have hsedge (i j : I) (hij : J.Adj i j) :
      ∃ x ∈ s i, ∃ y ∈ s j, L.Adj x y := hbedge i j hij
  unfold C21.IsMinor
  refine ⟨⟨s, ?_, ?_, ?_, ?_⟩⟩
  all_goals try assumption
  all_goals
    first
    | intro i
      exact hsne i
    | intro i j x hi hj
      classical
      by_contra hij
      exact Set.disjoint_left.mp (hsdisj i j hij) hi hj
    | intro i j hij x hi hj
      exact Set.disjoint_left.mp (hsdisj i j hij) hi hj
    | intro i j hij x h
      exact Set.disjoint_left.mp (hsdisj i j hij) h.1 h.2
    | intro i x y hx hy
      exact hbconn i x hx y hy
    | intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hsedge i j hij
      exact ⟨x, y, hx, hy, hxy⟩
theorem selected_critical_colors_smaller_minor
    (G : Graph) (hcrit : SevenColour.CriticalAt 6 G)
    {I : Type} [Fintype I] (J : SimpleGraph I)
    (hcard : Fintype.card I < G.n) (hminor : C21.IsMinor J G.graph) :
    J.Colorable 6 := by
  classical
  have hreverse {U : Type} [Fintype U] (M : SimpleGraph U)
      (hsmall : Fintype.card U < G.n) : ¬ C21.IsMinor G.graph M := by
    rintro ⟨⟨s, hn, hd, _, _⟩⟩
    let f (i : Fin G.n) : U := Classical.choose (hn i)
    have hf (i : Fin G.n) : s i (f i) := Classical.choose_spec (hn i)
    have hinj : Function.Injective f := by
      intro i j h
      have hi := hf i
      have hj := hf j
      rw [← h] at hj
      first
      | exact hd hi hj
      | exact hd i j (f i) hi hj
      | by_contra hij
        exact hd hij hi hj
      | by_contra hij
        exact hd i j hij (f i) hi hj
      | by_contra hij
        exact Set.disjoint_left.mp (hd i j hij) hi hj
    have hle : G.n ≤ Fintype.card U := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
    exact (Nat.not_lt_of_ge hle) hsmall
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let J' : SimpleGraph (Fin (Fintype.card I)) := J.comap e
  have hminor' : C21.IsMinor J' G.graph := by
    rcases hminor with ⟨⟨s, hn, hd, hconn, he⟩⟩
    refine ⟨⟨fun i => s (e i), fun i => hn (e i), ?_, ?_, ?_⟩⟩
    · first
      | intro i j x hi hj
        exact e.injective (hd hi hj)
      | intro i j x hi hj
        exact e.injective (hd (e i) (e j) x hi hj)
      | intro i j hij x hi hj
        exact hd (fun h => hij (e.injective h)) hi hj
      | intro i j hij
        exact hd (e i) (e j) (fun h => hij (e.injective h))
    · intro i x y hx hy
      exact hconn hx hy
    · intro i j hij
      have h : J.Adj (e i) (e j) := hij
      first
      | exact he h
      | exact he (e i) (e j) h
  let H : Graph := by
    first
    | exact ⟨Fintype.card I, J'⟩
    | exact ⟨Fintype.card I, J', inferInstance⟩
    | refine ⟨Fintype.card I, J'.Adj, ?_, ?_⟩
      all_goals first | exact J'.symm | exact J'.loopless | infer_instance
    | refine ⟨Fintype.card I, fun x y => decide (J'.Adj x y), ?_, ?_⟩
      all_goals
        first
        | intro x y
          exact decide_congr ⟨fun h => h.symm, fun h => h.symm⟩
        | intro x y h
          exact decide_eq_true (of_decide_eq_true h).symm
        | intro x
          simp
  have heq : H.graph = J' := by
    first
    | rfl
    | ext x y
      simp [H, C21.Graph.graph]
  have hminorH : C21.IsMinor H.graph G.graph := heq.symm ▸ hminor'
  have hcardH : H.n < G.n := hcard
  have hreverseH : ¬ C21.IsMinor G.graph H.graph :=
    hreverse H.graph (by simpa only [Fintype.card_fin] using hcardH)
  have hnotiso : ¬ Nonempty (H.graph ≃g G.graph) := by
    rintro ⟨iso⟩
    have hcardeq : Fintype.card (Fin H.n) = Fintype.card (Fin G.n) :=
      Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin] at hcardeq
    omega
  have hproper : H.ProperMinor G := ⟨hminorH, hnotiso⟩
  obtain ⟨_, hc⟩ := hcrit
  have hcol : J'.Colorable 6 := heq ▸ hc H hproper
  obtain ⟨c⟩ := hcol
  refine ⟨⟨fun i => c (e.symm i), ?_⟩⟩
  intro i j hij
  apply c.map_rel'
  change J.Adj (e (e.symm i)) (e (e.symm j))
  simpa only [Equiv.apply_symm_apply] using hij

theorem critical_six_selected_tripod_with_certified_wheel_inputs : ∀ (G : Graph) (A B W : Finset (Fin G.n)) (p : Fin G.n → Bool), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → B.Nonempty → 2 ≤ A.card → (G.boundary A).card = 7 → W ⊆ G.boundary A → W.card = 4 → (∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → p x ≠ p y) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (Z : Type) (J : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u)); let rim := fun (k : ℕ) [NeZero k] (C : Finset (Fin G.n)) (r : Fin k → Fin G.n) => let U := C ∪ (univ : Finset (Fin k)).image r; SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ C ∨ y ∈ C)) ∨ ∃ i : Fin k, x = r i ∧ y = r (i + 1)); (∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 4 → Fin G.n), Function.Injective r → (∀ i : Fin 4, r i ∈ U) → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ r 0 ∈ X ∧ r 2 ∈ X ∧ r 1 ∈ Y ∧ r 3 ∈ Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) → ∃ (V : Finset (Fin G.n)) (H K : SimpleGraph (Fin G.n)) (P : Finset (Fin G.n) → Finset (Fin G.n)), (univ : Finset (Fin 4)).image r ⊆ V ∧ V ⊆ U ∧ (∀ i : Fin 4, H.Adj (r i) (r (i + 1))) ∧ planar (Option (Fin G.n)) (cone H ((univ : Finset (Fin 4)).image r)) ∧ (∀ x y : Fin G.n, J.Adj x y → K.Adj x y) ∧ (∀ F ∈ V.powersetCard 3, P F ⊆ U \ V) ∧ (∀ F ∈ V.powersetCard 3, ∀ D ∈ V.powersetCard 3, F ≠ D → Disjoint (P F) (P D)) ∧ (∀ x ∈ U \ V, ∃ F ∈ V.powersetCard 3, x ∈ P F) ∧ (∀ x y : Fin G.n, K.Adj x y → (x ∈ V ∧ y ∈ V ∧ H.Adj x y) ∨ ∃ F ∈ V.powersetCard 3, (x ∈ P F ∧ y ∈ P F ∪ F) ∨ (y ∈ P F ∧ x ∈ P F ∪ F))) → (∀ (k : ℕ) [NeZero k] (E : Finset (Fin G.n)) (r : Fin k → Fin G.n), (k = 3 ∨ k = 4) → Function.Injective r → let D := (univ : Finset (Fin k)).image r; Disjoint E D → planar (Option (Fin G.n)) (cone (rim k E r) D) → let d := fun x : Fin G.n => (E ∩ G.neighbours x).card; (∑ x ∈ E, d x) + 2 * (∑ x ∈ D, d x) + 6 ≤ 6 * E.card + 2 * k) → (∀ (E : Finset (Fin G.n)) (r : Fin 3 → Fin G.n), Function.Injective r → let D := (univ : Finset (Fin 3)).image r; Disjoint E D → planar (Option (Fin G.n)) (cone (rim 3 E r) D) → ∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), S ⊆ D → K.card = 4 → (∀ x ∈ S, g x ∈ K) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ E, h x ∈ K) ∧ (∀ x ∈ E, ∀ y ∈ E, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ E, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y)) → (∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 3 → Fin G.n), Function.Injective r → let D := (univ : Finset (Fin 3)).image r; D ⊆ U → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → (∀ P Q : Finset (Fin G.n), P ∪ Q = U → D ⊆ P → (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ J.Adj x y) → ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧ (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card)) → let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n => J.Adj x y ∨ ∃ i : Fin 3, x = r i ∧ y = r (i + 1)); ¬ planar (Option (Fin G.n)) (cone H D) → ∃ X Y : Finset (Fin G.n), X ⊆ U \ D ∧ Y ⊆ U \ D ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y) ∧ (∀ d ∈ D, (∃ x ∈ X, J.Adj d x) ∧ (∃ y ∈ Y, J.Adj d y))) → ∃ E : Finset (Fin G.n), E ⊆ A ∧ 3 ≤ E.card ∧ (G.boundary E).card = 7 ∧ W ⊆ G.boundary E ∧ (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) ∧ ∃ X Y : Finset (Fin G.n), X ⊆ E ∧ Y ⊆ E ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y) ∧ (∀ d ∈ G.boundary E \ W, (∃ x ∈ X, G.graph.Adj d x) ∧ (∃ y ∈ Y, G.graph.Adj d y)) := by
  intro G A B W p hcrit hK hsepAB hBne hAcard hAbd hWA hWcard hp
    K33 planar cone rim hweb hbudget hpalette hRST
  obtain ⟨E, hEA, hEcard, hEbd, hWE, hEconn, hEsep⟩ :=
    PaperFour.CriticalSixPinnedInteriorRstSeparations.critical_six_pinned_interior_rst_separations
      G A B W hcrit hK hsepAB hBne hAcard hAbd hWA hWcard
  let T := G.boundary E
  let D := T \ W
  have hDcard : D.card = 3 := by
    rw [Finset.card_sdiff_of_subset hWE]
    omega
  let e3 : D ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hDcard)
  let r3 : Fin 3 → Fin G.n := fun i => (e3.symm i).1
  have hr3 : Function.Injective r3 := fun i j h =>
    e3.symm.injective (Subtype.ext h)
  have hDr3 : (univ : Finset (Fin 3)).image r3 = D := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (e3.symm i).2
    · intro hx
      exact ⟨e3 ⟨x, hx⟩, mem_univ _, by simp [r3]⟩
  have hETdisj : Disjoint E T := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxE hxT
    exact ((selected_mem_boundary G E x).mp hxT).1 hxE
  have hEDdisj : Disjoint E D :=
    Finset.disjoint_left.mpr (fun x hxE hxD =>
      Finset.disjoint_left.mp hETdisj hxE (Finset.mem_sdiff.mp hxD).1)
  have hEWdisj : Disjoint E W :=
    Finset.disjoint_left.mpr (fun x hxE hxW =>
      Finset.disjoint_left.mp hETdisj hxE (hWE hxW))
  by_cases hcert : planar (Option (Fin G.n)) (cone (rim 3 E r3) D)
  · exfalso
    have hD_budget :
        (∑ x ∈ E, (E ∩ G.neighbours x).card) +
          2 * (∑ x ∈ D, (E ∩ G.neighbours x).card) ≤ 6 * E.card := by
      have hb := hbudget 3 E r3 (Or.inl rfl) hr3
        (by simpa only [hDr3] using hEDdisj)
        (by simpa only [hDr3] using hcert)
      dsimp only at hb
      rw [hDr3] at hb
      omega
    have hW_budget :
        ∀ (P Q : Finset (Fin G.n)),
          P ∪ Q = W → Disjoint P Q → P.card = 2 → Q.card = 2 →
          G.graph.IsIndepSet (↑P : Set (Fin G.n)) →
          G.graph.IsIndepSet (↑Q : Set (Fin G.n)) →
          ¬ (∃ X Y : Finset (Fin G.n),
              X ⊆ E ∪ T ∧ Y ⊆ E ∪ T ∧ Disjoint X Y ∧
              X ∩ T = P ∧ Y ∩ T = Q ∧
              (∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z,
                Within G.graph (fun z => z ∈ Z) x y)) →
          (∑ x ∈ E, (E ∩ G.neighbours x).card) +
            2 * (∑ x ∈ W, (E ∩ G.neighbours x).card) ≤ 6 * E.card + 2 := by
      intro P Q hPQ hPQdisj hP2 hQ2 _ _ hno
      obtain ⟨a, c, hac, haP⟩ := Finset.card_eq_two.mp hP2
      obtain ⟨b, d, hbd, hbQ⟩ := Finset.card_eq_two.mp hQ2
      have ha : a ∈ P := by simp [haP]
      have hc : c ∈ P := by simp [haP]
      have hb : b ∈ Q := by simp [hbQ]
      have hd : d ∈ Q := by simp [hbQ]
      have hne {x y : Fin G.n} (hx : x ∈ P) (hy : y ∈ Q) : x ≠ y :=
        fun he => Finset.disjoint_left.mp hPQdisj hx (by rwa [he])
      have hab := hne ha hb
      have had := hne ha hd
      have hcb := hne hc hb
      have hcd := hne hc hd
      let r4 : Fin 4 → Fin G.n := ![a, b, c, d]
      have hr4 : Function.Injective r4 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp [r4, hab, hac, had, hcb, hbd, hcd, hab.symm, hac.symm, had.symm,
            hcb.symm, hbd.symm, hcd.symm] at hij ⊢
      have hr4_0 : r4 0 = a := rfl
      have hr4_1 : r4 1 = b := rfl
      have hr4_2 : r4 2 = c := rfl
      have hr4_3 : r4 3 = d := rfl
      have hWr4 : (univ : Finset (Fin 4)).image r4 = W := by
        rw [← hPQ, haP, hbQ]
        ext x
        rw [mem_image]
        constructor
        · rintro ⟨i, _, rfl⟩
          fin_cases i <;> simp [hr4_0, hr4_1, hr4_2, hr4_3]
        · intro hx
          simp only [mem_union, mem_insert, mem_singleton] at hx
          rcases hx with (rfl | rfl) | (rfl | rfl)
          · exact ⟨0, mem_univ _, hr4_0⟩
          · exact ⟨2, mem_univ _, hr4_2⟩
          · exact ⟨1, mem_univ _, hr4_1⟩
          · exact ⟨3, mem_univ _, hr4_3⟩
      have hr4P : ({r4 0, r4 2} : Finset (Fin G.n)) = P := by
        rw [hr4_0, hr4_2, haP]
      have hr4Q : ({r4 1, r4 3} : Finset (Fin G.n)) = Q := by
        rw [hr4_1, hr4_3, hbQ]
      have hsepEB : G.Separated E B := by
        refine ⟨Finset.disjoint_left.mpr (fun x hxE hxB =>
          Finset.disjoint_left.mp hsepAB.1 (hEA hxE) hxB), ?_⟩
        intro x hxE y hyB
        exact hsepAB.2 x (hEA hxE) y hyB
      have hno4 : ¬ (∃ X Y : Finset (Fin G.n),
          X ⊆ E ∪ T ∧ Y ⊆ E ∪ T ∧ Disjoint X Y ∧
          X ∩ T = {r4 0, r4 2} ∧ Y ∩ T = {r4 1, r4 3} ∧
          (∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z,
            Within G.graph (fun z => z ∈ Z) x y)) := by
        rw [hr4P, hr4Q]
        exact hno
      have hplanar4 : planar (Option (Fin G.n)) (cone (rim 4 E r4) W) := by
        have hwheel := PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
          G E B T r4 hK hEbd hr4 (by rw [hWr4]; exact hWE) hETdisj Subset.rfl hsepEB hBne hno4 hweb
        rw [← hWr4]
        exact hwheel
      have hb4 := hbudget 4 E r4 (Or.inr rfl) hr4
        (by simpa only [hWr4] using hEWdisj)
        (by simpa only [hWr4] using hplanar4)
      dsimp only at hb4
      rw [hWr4] at hb4
      omega
    have hpal :
        ∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6),
          S ⊆ D → K.card = 4 → (∀ s ∈ S, g s ∈ K) →
          (∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → g x ≠ g y) →
          ∃ h : Fin G.n → Fin 6,
            (∀ x ∈ E, h x ∈ K) ∧
            (∀ x ∈ E, ∀ y ∈ E, G.graph.Adj x y → h x ≠ h y) ∧
            (∀ x ∈ E, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y) := by
      intro S K g hSD hK4 hgK _
      exact hpalette E r3 hr3 (by simpa only [hDr3] using hEDdisj)
        (by simpa only [hDr3] using hcert) S K g
        (by simpa only [hDr3] using hSD) hK4 hgK
    exact PaperFour.CriticalSixTwoSetsExcludeThreePinDiskFromWeb.critical_six_two_sets_exclude_three_pin_disk_from_web
      G E W p hcrit hK hEcard hEconn hEbd hWE hWcard hp hD_budget hW_budget hpal
  · have hnp' :
        let D' := (univ : Finset (Fin 3)).image r3
        let U := E ∪ D'
        ¬ planar (Option (Fin G.n)) (cone (SimpleGraph.fromRel (fun x y =>
          (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ E ∨ y ∈ E)) ∨
            ∃ i : Fin 3, x = r3 i ∧ y = r3 (i + 1))) D') := by
      rw [← hDr3] at hcert
      exact hcert
    have hsep' :
        let D' := (univ : Finset (Fin 3)).image r3
        ∀ P Q : Finset (Fin G.n), P ∪ Q = E ∪ D' → D' ⊆ P →
          (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ G.graph.Adj x y) →
          ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧
            (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card) := by
      simpa only [hDr3] using hEsep
    have hRST' :
        ∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)),
          let D' := (univ : Finset (Fin 3)).image r3
          D' ⊆ U →
          (∀ x y, J.Adj x y → x ∈ U ∧ y ∈ U) →
          (∀ P Q : Finset (Fin G.n), P ∪ Q = U → D' ⊆ P →
            (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ J.Adj x y) →
            ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧
              (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card)) →
          (¬ planar (Option (Fin G.n)) (cone (SimpleGraph.fromRel (fun x y =>
            J.Adj x y ∨ ∃ i : Fin 3, x = r3 i ∧ y = r3 (i + 1))) D')) →
          ∃ X Y : Finset (Fin G.n), X ⊆ U \ D' ∧ Y ⊆ U \ D' ∧
            X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
            (∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y) ∧
            (∀ d ∈ D', (∃ x ∈ X, J.Adj d x) ∧ (∃ y ∈ Y, J.Adj d y)) := by
      intro U J
      exact hRST U J r3 hr3
    obtain ⟨X, Y, hX, hY, hXne, hYne, hXY, hXconn, hYconn, hattach⟩ :=
      selected_tripod_of_uncertified_three_rim G.graph E r3
        (fun H S => planar (Option (Fin G.n)) (cone H S))
        hsep' hRST' hnp'
    refine ⟨E, hEA, hEcard, hEbd, hWE, hEconn, X, Y, hX, hY, hXne, hYne, hXY, hXconn, hYconn, ?_⟩
    simpa only [hDr3] using hattach

end PaperFour.CriticalSixSelectedTripodWithCertifiedWheelInputs

#print axioms PaperFour.CriticalSixSelectedTripodWithCertifiedWheelInputs.critical_six_selected_tripod_with_certified_wheel_inputs
