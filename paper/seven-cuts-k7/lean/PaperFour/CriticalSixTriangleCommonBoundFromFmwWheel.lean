import PaperFour.TriangleCommonBoundAtCutFromFacialData
import PaperFour.BagModel

namespace PaperFour.CriticalSixTriangleCommonBoundFromFmwWheel
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_triangle_common_bound_from_fmw_wheel : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 3 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (X : Type) (K : SimpleGraph X) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) K ∧ ¬ C21.IsMinor K33 K; let cone := fun (n : ℕ) (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) => SimpleGraph.fromRel (fun u v : Option (Fin n) => (∃ x y, u = some x ∧ v = some y ∧ H.Adj x y) ∨ (u = none ∧ ∃ x ∈ S, v = some x)); (∀ (n : ℕ) (U : Finset (Fin n)) (H : SimpleGraph (Fin n)) (r : Fin 4 → Fin n), 4 < U.card → (∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U) → (∀ D : Finset (Fin n), D ⊆ U → D.card ≤ 3 → ∀ x ∈ U \ D, ∀ y ∈ U \ D, Within H (fun z => z ∈ U \ D) x y) → Function.Injective r → (∀ i, r i ∈ U) → (∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) H, ∀ i, M.bag i (r i)) ∨ (∃ (m : ℕ) (q : Fin m → Fin n), 4 ≤ m ∧ Function.Injective q ∧ (∀ i, q i ∈ U) ∧ (∀ i, ∃ j, q j = r i) ∧ (∀ i j, H.Adj (q i) (q j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧ (∀ x ∈ U \ univ.image q, ∀ y ∈ U \ univ.image q, Within H (fun z => z ∈ U \ univ.image q) x y) ∧ planar (Option (Fin n)) (cone n H (univ.image q)))) → (∀ (X : Type) [Fintype X] (H : SimpleGraph X), planar X H → ∃ f : X → Fin 4, ∀ x y, H.Adj x y → f x ≠ f y) → ∀ R : Finset (Fin G.n), (∀ x ∈ R, ∀ i, G.graph.Adj (t i) x) → R.card ≤ 3 := by
  classical
  intro G T t hc hk hT hcut ht K33 planar cone hfmw hfour R hR
  refine PaperFour.TriangleCommonBoundAtCutFromFacialData.triangle_common_bound_at_cut_from_facial_data
    G T t hc hk hT hcut ht ?_ R hR
  intro r hr hrAdj
  let P : Finset (Fin G.n) := univ.image t
  let U : Finset (Fin G.n) := univ \ P
  have hU (v : Fin G.n) : v ∈ U ↔ ∀ i, v ≠ t i := by
    constructor
    · intro hv i he
      exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i, mem_univ i, he.symm⟩)
    · intro hv
      refine mem_sdiff.mpr ⟨mem_univ v, ?_⟩
      intro hp
      obtain ⟨i, _, he⟩ := mem_image.mp hp
      exact hv i he.symm
  have hPcard : P.card ≤ 3 := calc
    P.card ≤ (univ : Finset (Fin 3)).card := card_image_le
    _ = 3 := card_fin 3
  have hUcard : 4 < U.card := by
    have hsum : U.card + P.card = G.n := by
      have h := card_sdiff_add_card_eq_card (subset_univ P)
      rw [card_univ, Fintype.card_fin] at h
      exact h
    have hn := hk.1
    omega
  let H : SimpleGraph (Fin G.n) :=
    { Adj := fun a b => G.graph.Adj a b ∧ a ∈ U ∧ b ∈ U
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => G.graph.loopless.irrefl a h.1⟩ }
  have hsupp (a b : Fin G.n) (e : H.Adj a b) : a ∈ U ∧ b ∈ U := e.2
  have hconnect (D : Finset (Fin G.n)) (_ : D ⊆ U) (hD : D.card ≤ 3) :
      ∀ x ∈ U \ D, ∀ y ∈ U \ D, Within H (fun z => z ∈ U \ D) x y := by
    intro x hx y hy
    by_contra hxy
    let A := (U \ D).filter (fun v => Within H (fun z => z ∈ U \ D) x v)
    have hxA : x ∈ A := mem_filter.mpr ⟨hx, Within.refl hx⟩
    have hyA : y ∉ A := fun ha => hxy (mem_filter.mp ha).2
    have hclose (a : Fin G.n) (ha : a ∈ A) (b : Fin G.n) (hb : b ∈ U \ D)
        (e : G.graph.Adj a b) : b ∈ A := by
      have ha' := mem_filter.mp ha
      have eH : H.Adj a b := ⟨e, (mem_sdiff.mp ha'.1).1, (mem_sdiff.mp hb).1⟩
      exact mem_filter.mpr ⟨hb, Within.step ha'.2 eH hb⟩
    have hsep : G.Separated A {y} := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro a ha hay
        rw [Finset.mem_singleton.mp hay] at ha
        exact hyA ha
      · intro a ha b hb e
        rw [Finset.mem_singleton.mp hb] at e
        exact hyA (hclose a ha y hy e)
    have hbd : G.boundary A ⊆ P ∪ D := by
      intro v hv
      have hv' : v ∉ A ∧ ∃ a ∈ A, G.graph.Adj a v :=
        (mem_vertexBoundary G.graph A v).mp hv
      by_contra hn
      have hvP : v ∉ P := fun h => hn (mem_union.mpr (Or.inl h))
      have hvD : v ∉ D := fun h => hn (mem_union.mpr (Or.inr h))
      have hvUD : v ∈ U \ D :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvP⟩, hvD⟩
      obtain ⟨a, ha, e⟩ := hv'.2
      exact hv'.1 (hclose a ha v hvUD e)
    have hlo := hk.2 A {y} ⟨x, hxA⟩ (singleton_nonempty y) hsep
    have hle := card_le_card hbd
    have hsum := card_union_le P D
    omega
  have hrU (i : Fin 4) : r i ∈ U := by
    apply (hU _).2
    intro j he
    have e := hrAdj j i
    rw [he] at e
    exact G.graph.loopless.irrefl _ e
  have liftPath {B : Fin G.n → Prop} {a b : Fin G.n}
      (p : Within H B a b) : Within G.graph B a b := by
    induction p with
    | refl h => exact .refl h
    | step _ e hz ih => exact .step ih e.1 hz
  rcases hfmw G.n U H r hUcard hsupp hconnect hr hrU with hroot | hface
  · obtain ⟨M, hM⟩ := hroot
    have avoid (k : Fin 3) (i : Fin 4) : ¬ M.bag i (t k) := by
      intro hki
      obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
        by_cases h : i = 0
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨0, h⟩
      have eij : (⊤ : SimpleGraph (Fin 4)).Adj i j := hij
      obtain ⟨a, b, ha, hb, e⟩ := M.contact eij
      have hpin : t k ∉ U := fun h => (hU _).1 h k rfl
      have stationary {v w : Fin G.n} (hv : v ∉ U)
          (p : Within H (M.bag i) v w) : w = v := by
        induction p with
        | refl _ => rfl
        | step _ adj _ ih =>
          exfalso
          apply hv
          rw [← ih]
          exact adj.2.1
      have heq : a = t k := stationary hpin (M.connected hki ha)
      exact hpin (heq ▸ (hsupp a b e).1)
    have lifted : ∃ N : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph,
        N.bag = M.bag := by
      refine ⟨{
        bag := M.bag
        inhabited := M.inhabited
        exclusive := fun ha hb => M.exclusive ha hb
        connected := fun ha hb => liftPath (M.connected ha hb)
        contact := fun hij => by
          obtain ⟨a, b, ha, hb, e⟩ := M.contact hij
          exact ⟨a, b, ha, hb, e.1⟩
      }, rfl⟩
    obtain ⟨N, hN⟩ := lifted
    exact Or.inl ⟨N, by simpa only [hN] using hM, by simpa only [hN] using avoid⟩
  · obtain ⟨m, q, hm, hq, hqU, hqr, hqAdj, hqConn, hplanar⟩ := hface
    let Z : Finset (Fin G.n) := univ \ (univ.image q ∪ P)
    have hZ (v : Fin G.n) : v ∈ Z ↔ v ∈ U \ univ.image q := by
      simp only [Z, U, mem_sdiff, mem_univ, true_and, mem_union, not_or, and_comm]
    refine Or.inr ⟨m, q, hm, hq, ?_, hqr, ?_, ?_, ?_⟩
    · intro i j
      exact (hU _).1 (hqU i) j
    · intro i j
      exact (show G.graph.Adj (q i) (q j) ↔ H.Adj (q i) (q j) from
        ⟨fun e => ⟨e, hqU i, hqU j⟩, fun e => e.1⟩).trans (hqAdj i j)
    · intro u hu v hv
      exact (liftPath (hqConn u ((hZ u).1 hu) v ((hZ v).1 hv))).mono
        (fun w hw => (hZ w).2 hw)
    · intro i hmiss
      obtain ⟨f, hf⟩ := hfour _ _ hplanar
      let g : Fin G.n → Option (Fin G.n) :=
        fun a => if a = t i then none else some a
      have kept (v : Fin G.n) (hv : ∀ j, j ≠ i → v ≠ t j) (hne : v ≠ t i) :
          v ∈ U := by
        apply (hU v).2
        intro j
        by_cases hj : j = i
        · exact hj ▸ hne
        · exact hv j hj
      have onCycle (v : Fin G.n) (hv : v ∈ U) (e : G.graph.Adj (t i) v) :
          v ∈ univ.image q := by
        by_contra h
        exact hmiss v ((hZ v).2 (mem_sdiff.mpr ⟨hv, h⟩)) e
      have apex (v : Fin G.n) (hv : v ∈ univ.image q) : f none ≠ f (some v) := by
        apply hf
        exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(fun h => nomatch h), Or.inl (Or.inr ⟨rfl, v, hv, rfl⟩)⟩
      refine ⟨fun v => f (g v), ?_⟩
      intro a ha b hb e
      have hab : a ≠ b := fun he => G.graph.loopless.irrefl a (he ▸ e)
      by_cases hai : a = t i
      · have hbi : b ≠ t i := fun he => hab (hai.trans he.symm)
        have e' : G.graph.Adj (t i) b := hai ▸ e
        simpa only [g, hai, hbi, ↓reduceIte] using
          apex b (onCycle b (kept b hb hbi) e')
      · by_cases hbi : b = t i
        · have e' : G.graph.Adj (t i) a := hbi ▸ e.symm
          simpa only [g, hai, hbi, ↓reduceIte] using
            (apex a (onCycle a (kept a ha hai) e')).symm
        · simp only [g, hai, hbi, ↓reduceIte]
          apply hf
          have eH : H.Adj a b := ⟨e, kept a ha hai, kept b hb hbi⟩
          have hne : (some a : Option (Fin G.n)) ≠ some b := fun h => hab (Option.some.inj h)
          exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl (Or.inl ⟨a, b, rfl, rfl, eH⟩)⟩

end PaperFour.CriticalSixTriangleCommonBoundFromFmwWheel

#print axioms PaperFour.CriticalSixTriangleCommonBoundFromFmwWheel.critical_six_triangle_common_bound_from_fmw_wheel
