import PaperFour.DenseLiterature
import PaperFour.CriticalSixTwoInteriorDataFromCertifiedWeb
import PaperFour.AlphaSplit
import PaperFour.DenseAlternatives
import PaperFour.DenseSpareWitnessClose
import PaperFour.DenseCloseCDH
import PaperFour.DenseCloseFamilyOne
import PaperFour.DenseCloseSmallModels
import PaperFour.DenseCloseC7to10
import PaperFour.DenseCloseC11to12

namespace PaperFour.DenseHasTriple
open C21 C21.Graph Finset
open scoped Classical

/-- Complete Paper 4 Dense Branch (`prop:half2` / `hasTriple`):
every nontrivial 7-cut `T` of a 7-contraction-critical graph `G` contains a stable triple. -/
theorem dense_has_triple (G : Graph) (lit : PaperFour.DenseLiterature.Literature G)
    (crit : SevenColour.CriticalAt 6 G) :
    ∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
      (∀ v, G.neighbours v ≠ T) →
      ∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
  intro T conn card cut nontriv
  by_contra hNoTriple
  have hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2 :=
    (PaperFour.AlphaSplit.alpha_split G T).mp hNoTriple
  obtain ⟨A, B, sep, cardA, cardB, part, connA, connB, bdA, bdB, hitA, hitB⟩ :=
    PaperFour.CriticalSixTwoInteriorDataFromCertifiedWeb.critical_six_two_interior_data_from_certified_web
      G T crit conn card cut nontriv lit.route.web lit.route.four
  have hcut : PaperFour.DenseLiterature.DenseCut G T A B :=
    ⟨crit, conn, card, cut, nontriv, hind, sep, cardA, cardB, part, connA, connB, bdA, bdB, hitA, hitB⟩
  have htwo : ∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T,
      Within G.graph (fun z => z ∉ T) a b ∨
      Within G.graph (fun z => z ∉ T) a c ∨
      Within G.graph (fun z => z ∉ T) b c := by
    have mem_side {x : Fin G.n} (hx : x ∉ T) : x ∈ A ∨ x ∈ B := by
      by_cases ha : x ∈ A
      · exact Or.inl ha
      · by_cases hb : x ∈ B
        · exact Or.inr hb
        · exact (hx ((part x).mpr ⟨ha, hb⟩)).elim
    have liftA {x y : Fin G.n} (hx : x ∈ A) (hy : y ∈ A) :
        Within G.graph (fun z => z ∉ T) x y :=
      C21.Within.mono (fun z hz hT => ((part z).mp hT).1 hz) (connA x hx y hy)
    have liftB {x y : Fin G.n} (hx : x ∈ B) (hy : y ∈ B) :
        Within G.graph (fun z => z ∉ T) x y :=
      C21.Within.mono (fun z hz hT => ((part z).mp hT).2 hz) (connB x hx y hy)
    intro a ha b hb c hc
    rcases mem_side ha with ha' | ha' <;>
      rcases mem_side hb with hb' | hb' <;>
      rcases mem_side hc with hc' | hc'
    · exact Or.inl (liftA ha' hb')
    · exact Or.inl (liftA ha' hb')
    · exact Or.inr (Or.inl (liftA ha' hc'))
    · exact Or.inr (Or.inr (liftB hb' hc'))
    · exact Or.inr (Or.inr (liftA hb' hc'))
    · exact Or.inr (Or.inl (liftB ha' hc'))
    · exact Or.inl (liftB ha' hb')
    · exact Or.inl (liftB ha' hb')
  have hsides : G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) :=
    ⟨sep, cardA, cardB, part, connA, connB, hitA, hitB⟩
  have hgood : ∀ t : Fin 7 → Fin G.n, Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) →
      let linked := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) =>
        ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧
          X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧
          (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
          (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)
      let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) =>
        ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph,
          (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t)
      let good := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) =>
        (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U a b c d → f i j = true →
          [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) ∧
        (∀ a b c d : Fin 7, [a,b,c,d].Nodup →
          ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) →
          linked U a b c d ∧ linked U a c b d ∧ linked U a d b c → rooted U [a,b,c,d])
      ∀ f : Fin 7 → Fin 7 → Bool, (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) →
        good A f ∧ good B f := by
    intro t hinj hrange linked rooted good f hf
    exact ⟨PaperFour.DenseLiterature.dense_root_table_good_one_side hcut lit.route t f hinj hrange hf,
      PaperFour.DenseLiterature.dense_root_table_good_one_side hcut.swap lit.route t f hinj hrange hf⟩
  have halt := PaperFour.DenseAlternatives.dense_alternatives G T crit conn card cut nontriv
    htwo hNoTriple A B hsides hgood
  rcases halt with ⟨s, hs, hrange, hC7⟩ | ⟨r, X, Y, hshape⟩ | ⟨s, hs, hrange, M, hMmem, hM⟩
  · exact PaperFour.DenseCloseSmallModels.close_c7_cycle hcut lit s hs hrange hC7
  · refine PaperFour.DenseSpareWitnessClose.dense_spare_witness_close G T A B X Y r
      crit conn card hind hsides hshape ?_
    intro a b c d i j k hnd hset hnot hnij
    let L : List (Fin G.n) := [a, b, c, d, i, j, k]
    let s : Fin 7 → Fin G.n := fun idx => L.get (idx.cast rfl)
    have hs : Function.Injective s := fun x y hxy =>
      Fin.ext (congrArg Fin.val ((List.Nodup.get_inj_iff hnd).mp hxy))
    have hrange : ∀ x, x ∈ T ↔ ∃ idx : Fin 7, s idx = x := by
      intro x
      rw [← hset]
      constructor
      · intro hx
        have hmem : x ∈ L := by
          simp only [L, List.mem_cons, List.not_mem_nil, or_false]
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hmem
        exact ⟨idx.cast rfl, rfl⟩
      · rintro ⟨idx, rfl⟩
        have hmem : L.get (idx.cast rfl) ∈ L := List.get_mem L _
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hBT : Disjoint B T := hcut.disjointB
    have hpairB := PaperFour.DenseLiterature.dense_omitted_pair_rule hcut lit.route s hs hrange
      B (by simp) 0 1 2 3 4 5 6 (by decide) ?_ hnij
    · exact hpairB.2
    · rintro ⟨L, R, hdis, h0, h1, h2, h3, hLsub, hRsub, hLconn, hRconn⟩
      have hL := (PaperFour.DenseLiterature.carrier_iff_insert hBT
        ((hrange a).mpr ⟨0, rfl⟩) ((hrange b).mpr ⟨1, rfl⟩)).mpr ⟨h0, h1, hLsub⟩
      have hR := (PaperFour.DenseLiterature.carrier_iff_insert hBT
        ((hrange c).mpr ⟨2, rfl⟩) ((hrange d).mpr ⟨3, rfl⟩)).mpr ⟨h2, h3, hRsub⟩
      exact hnot ⟨L, R, hL.1, hR.1, hdis, hL.2, hR.2, hLconn, hRconn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMmem
    rcases hMmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperFour.DenseCloseC7to10.close_c9 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseC7to10.close_c8 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseC7to10.close_c7 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseFamilyOne.close_c5 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseFamilyOne.close_c6 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseFamilyOne.close_c4 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseSmallModels.close_ta hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseFamilyOne.close_c3 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseFamilyOne.close_c1 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseC7to10.close_c10 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseFamilyOne.close_c2 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseCDH.close_h6 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseCDH.close_h5 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseSmallModels.close_td hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseSmallModels.close_td_prime hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseCDH.close_cd1 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseSmallModels.close_tc hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseSmallModels.close_tb_prime hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseC11to12.close_c12 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseC11to12.close_c11 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseSmallModels.close_tb hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseCDH.close_cd2 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseCDH.close_cd3 hcut lit s hs hrange hM
    · exact PaperFour.DenseCloseCDH.close_h4 hcut lit s hs hrange hM

#print axioms dense_has_triple
end PaperFour.DenseHasTriple
