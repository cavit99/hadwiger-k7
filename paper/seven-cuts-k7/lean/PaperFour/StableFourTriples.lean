import PaperFour.RouteLiterature
import PaperFour.PaletteCriticalSixBound
import PaperFour.CriticalSixRoutedTwoSetsFromLiterature
import PaperFour.IntersectingTwoHubProfiles
import PaperFour.IsolatedCoarsePairExactFromDesignatedSplit
import PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix
import PaperFour.PairRuleTriangleFreeStableRemainder
import PaperFour.IntersectingFourTripleDiagonals
import PaperFour.IntersectingFourTriplePathShape
import PaperFour.FourTripleActualDiagonalTypeDemand
import PaperFour.IntersectingFourTripleTypeClose

namespace PaperFour.StableFourTriples
open C21 C21.Graph Finset
open scoped Classical

private theorem separated_symm {G : Graph} {A B : Finset (Fin G.n)}
    (h : G.Separated A B) : G.Separated B A :=
  ⟨h.1.symm, fun x hx y hy e => h.2 y hy x hx e.symm⟩

private theorem pair_eq_iff {V : Type*} [DecidableEq V] {x y p q : V} (hxy : x ≠ y) :
    ({x, y} : Finset V) = {p, q} ↔ (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  constructor
  · intro h
    have hx : x ∈ ({p, q} : Finset V) := by rw [← h]; simp
    have hy : y ∈ ({p, q} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hxy rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext w
      simp [or_comm]

theorem stable_four_triples_no_square
    (G : Graph) (T A B : Finset (Fin G.n))
    (lit : PaperFour.RouteLiterature.Literature G)
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G) (hT : T.card = 7)
    (hsep : G.Separated A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hinter : ∀ U V : Finset (Fin G.n), U ⊆ T → V ⊆ T → U.card = 3 → V.card = 3 →
      G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑V : Set (Fin G.n)) →
      ¬ Disjoint U V) :
    PaperFour.RouteLiterature.NoComplementSquare G T := by
  intro r a b d e hnodup hsub hr hsq
  rcases hsq with ⟨hab, hbd, hde, hea⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcut : PaperFour.Cut G T := by
    obtain ⟨b0, hb0⟩ := hBne
    refine ⟨A, hAne, Finset.disjoint_left.mpr (fun x hx hxt => ((hpart x).mp hxt).1 hx),
      ?_, b0, fun hb0A => Finset.disjoint_left.mp hsep.1 hb0A hb0,
      fun hb0T => ((hpart b0).mp hb0T).2 hb0⟩
    intro x hx
    obtain ⟨hxa, y, hya, hyx⟩ := Bundle.boundary_mem_iff.mp hx
    exact (hpart x).mpr ⟨hxa, fun hxb => hsep.2 y hya x hxb hyx⟩
  have hcap : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I hIT hI
    have hle := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound
      G T I hcrit hcut (by omega) hIT hI
    omega
  have hN :
      (r ≠ a ∧ r ≠ b ∧ r ≠ d ∧ r ≠ e) ∧
      (a ≠ b ∧ a ≠ d ∧ a ≠ e) ∧
      (b ≠ d ∧ b ≠ e) ∧ d ≠ e := by
    simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnodup
  rcases hN with ⟨⟨hra_ne, hrb_ne, hrd_ne, hre_ne⟩, ⟨hab_ne, had_ne, hae_ne⟩,
    ⟨hbd_ne, hbe_ne⟩, hde_ne⟩
  have hra : ¬ G.graph.Adj r a := hr a (by simp)
  have hrb : ¬ G.graph.Adj r b := hr b (by simp)
  have hrd : ¬ G.graph.Adj r d := hr d (by simp)
  have hre : ¬ G.graph.Adj r e := hr e (by simp)
  have hrT : r ∈ T := hsub (by simp)
  have haT : a ∈ T := hsub (by simp)
  have hbT : b ∈ T := hsub (by simp)
  have hdT : d ∈ T := hsub (by simp)
  have heT : e ∈ T := hsub (by simp)
  have had : G.graph.Adj a d := by
    by_contra hnad
    let I : Finset (Fin G.n) := {r, a, b, d}
    have hIT : I ⊆ T := by
      intro w hw
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hIcard : I.card = 4 := by
      simp [I, Finset.card_insert_of_notMem, hra_ne, hrb_ne, hrd_ne, hab_ne, had_ne, hbd_ne]
    have hIind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro w hw z hz hwz adj
      change w ∈ I at hw
      change z ∈ I at hz
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw hz
      rcases hw with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
        first
        | exact hwz rfl
        | exact hra adj | exact hra adj.symm
        | exact hrb adj | exact hrb adj.symm
        | exact hrd adj | exact hrd adj.symm
        | exact hab adj | exact hab adj.symm
        | exact hbd adj | exact hbd adj.symm
        | exact hnad adj | exact hnad adj.symm
    have hle := hcap I hIT hIind
    omega
  have hbe : G.graph.Adj b e := by
    by_contra hnbe
    let I : Finset (Fin G.n) := {r, b, d, e}
    have hIT : I ⊆ T := by
      intro w hw
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hIcard : I.card = 4 := by
      simp [I, Finset.card_insert_of_notMem, hrb_ne, hrd_ne, hre_ne, hbd_ne, hbe_ne, hde_ne]
    have hIind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro w hw z hz hwz adj
      change w ∈ I at hw
      change z ∈ I at hz
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw hz
      rcases hw with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
        first
        | exact hwz rfl
        | exact hrb adj | exact hrb adj.symm
        | exact hrd adj | exact hrd adj.symm
        | exact hre adj | exact hre adj.symm
        | exact hbd adj | exact hbd adj.symm
        | exact hde adj | exact hde adj.symm
        | exact hnbe adj | exact hnbe adj.symm
    have hle := hcap I hIT hIind
    omega
  let u : Fin 2 → Fin G.n := fun i => if i = 0 then a else d
  let v : Fin 2 → Fin G.n := fun i => if i = 0 then b else e
  let C : Finset (Fin G.n) := {r, u 0, u 1, v 0, v 1}
  let U : Fin 2 → Fin 2 → Finset (Fin G.n) := fun i j => {r, u i, v j}
  let P : Fin 2 → Fin 2 → Finset (Fin G.n) := fun i j => {u (i + 1), v (j + 1)}
  have hCT : C ⊆ T := by
    intro w hw
    simp only [C, u, v, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hCcard : C.card = 5 := by
    simp [C, u, v, Finset.card_insert_of_notMem, hra_ne, hrb_ne, hrd_ne, hre_ne,
      hab_ne, had_ne, hae_ne, hbd_ne.symm, hbe_ne, hde_ne]
  have hTCcard : (T \ C).card = 2 := by
    rw [Finset.card_sdiff_of_subset hCT, hT, hCcard]
  obtain ⟨x, y, hxy_ne, hTC⟩ := Finset.card_eq_two.mp hTCcard
  have hxTC : x ∈ T \ C := by rw [hTC]; simp
  have hyTC : y ∈ T \ C := by rw [hTC]; simp
  have hxT : x ∈ T := (Finset.mem_sdiff.mp hxTC).1
  have hxC : x ∉ C := (Finset.mem_sdiff.mp hxTC).2
  have hyT : y ∈ T := (Finset.mem_sdiff.mp hyTC).1
  have hyC : y ∉ C := (Finset.mem_sdiff.mp hyTC).2
  have hneC (w : Fin G.n) (hw : w ∉ C) :
      r ≠ w ∧ a ≠ w ∧ d ≠ w ∧ b ≠ w ∧ e ≠ w := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hw <;> subst w <;> simp [C, u, v]
  obtain ⟨hrx_ne, hax_ne, hdx_ne, hbx_ne, hex_ne⟩ := hneC x hxC
  obtain ⟨hry_ne, hay_ne, hdy_ne, hby_ne, hey_ne⟩ := hneC y hyC
  have hnodup7 : [r, u 0, u 1, v 0, v 1, x, y].Nodup := by
    simp [u, v, List.nodup_cons, List.mem_cons, hra_ne, hrb_ne, hrd_ne, hre_ne,
      hab_ne, had_ne, hae_ne, hbd_ne.symm, hbe_ne, hde_ne,
      hrx_ne, hax_ne, hdx_ne, hbx_ne, hex_ne,
      hry_ne, hay_ne, hdy_ne, hby_ne, hey_ne, hxy_ne]
  have hT_ins : T = insert x (insert y C) := by
    ext w
    constructor
    · intro hw
      by_cases hwC : w ∈ C
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)
      · have hwTC : w ∈ ({x, y} : Finset (Fin G.n)) := by
          rw [← hTC]
          exact Finset.mem_sdiff.mpr ⟨hw, hwC⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwTC ⊢
        rcases hwTC with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · intro hw
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwC
      · exact hxT
      · exact hyT
      · exact hCT hwC
  have hT7 : T = {r, u 0, u 1, v 0, v 1, x, y} := by
    rw [hT_ins]
    ext w
    simp only [C, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (h | h | h | h | h | h | h) <;> simp [h]
  have hC_adj : ∀ w ∈ C, ∀ z ∈ C,
      G.graph.Adj w z ↔
        ({w, z} : Finset (Fin G.n)) = {u 0, u 1} ∨
        ({w, z} : Finset (Fin G.n)) = {v 0, v 1} := by
    intro w hw z hz
    by_cases hwz : w = z
    · subst z
      constructor
      · intro h; exact (h.ne rfl).elim
      · rintro (h | h)
        · have h1 : a ∈ ({w, w} : Finset (Fin G.n)) := by rw [h]; simp [u]
          have h2 : d ∈ ({w, w} : Finset (Fin G.n)) := by rw [h]; simp [u]
          simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h1 h2
          exact (had_ne (h1.trans h2.symm)).elim
        · have h1 : b ∈ ({w, w} : Finset (Fin G.n)) := by rw [h]; simp [v]
          have h2 : e ∈ ({w, w} : Finset (Fin G.n)) := by rw [h]; simp [v]
          simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h1 h2
          exact (hbe_ne (h1.trans h2.symm)).elim
    · rw [pair_eq_iff hwz, pair_eq_iff hwz]
      have hra' : ¬ G.graph.Adj a r := fun h => hra h.symm
      have hrb' : ¬ G.graph.Adj b r := fun h => hrb h.symm
      have hrd' : ¬ G.graph.Adj d r := fun h => hrd h.symm
      have hre' : ¬ G.graph.Adj e r := fun h => hre h.symm
      have hab' : ¬ G.graph.Adj b a := fun h => hab h.symm
      have hbd' : ¬ G.graph.Adj d b := fun h => hbd h.symm
      have hde' : ¬ G.graph.Adj e d := fun h => hde h.symm
      have hea' : ¬ G.graph.Adj a e := fun h => hea h.symm
      simp only [C, u, v, Finset.mem_insert, Finset.mem_singleton, ite_true, ite_false,
        (by decide : (1 : Fin 2) ≠ 0)] at hw hz ⊢
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact (hwz rfl).elim
        | simp [had, had.symm, hbe, hbe.symm,
            hra, hrb, hrd, hre, hab, hbd, hde, hea,
            hra', hrb', hrd', hre', hab', hbd', hde', hea',
            hra_ne, hrb_ne, hrd_ne, hre_ne, hab_ne, had_ne, hae_ne, hbd_ne, hbe_ne, hde_ne,
            hab_ne.symm, had_ne.symm, hae_ne.symm, hbd_ne.symm, hbe_ne.symm, hde_ne.symm]
  have hUstable : ∀ i j : Fin 2, G.graph.IsIndepSet (↑(U i j) : Set (Fin G.n)) := by
    intro i j w hw z hz hwz adj
    change w ∈ U i j at hw
    change z ∈ U i j at hz
    fin_cases i <;> fin_cases j <;>
      simp only [U, u, v, Finset.mem_insert, Finset.mem_singleton] at hw hz <;>
      rcases hw with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      first
      | exact hwz rfl
      | exact hra adj | exact hra adj.symm
      | exact hrb adj | exact hrb adj.symm
      | exact hrd adj | exact hrd adj.symm
      | exact hre adj | exact hre adj.symm
      | exact hab adj | exact hab adj.symm
      | exact hbd adj | exact hbd adj.symm
      | exact hde adj | exact hde adj.symm
      | exact hea adj | exact hea adj.symm
  have hUT : ∀ i j : Fin 2, U i j ⊆ T := by
    intro i j w hw
    fin_cases i <;> fin_cases j <;>
      simp only [U, u, v, Finset.mem_insert, Finset.mem_singleton] at hw <;>
      rcases hw with rfl | rfl | rfl <;> assumption
  have hUcard : ∀ i j : Fin 2, (U i j).card = 3 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, u, v, Finset.card_insert_of_notMem, hra_ne, hrb_ne, hrd_ne, hre_ne,
        hab_ne, hae_ne, hbd_ne.symm, hde_ne]
  have hPstable : ∀ i j : Fin 2, G.graph.IsIndepSet (↑(P i j) : Set (Fin G.n)) := by
    intro i j w hw z hz hwz adj
    change w ∈ P i j at hw
    change z ∈ P i j at hz
    have hPU : P i j ⊆ U (i + 1) (j + 1) := by
      intro t ht
      simp only [P, U, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl <;> simp
    exact hUstable (i + 1) (j + 1) (hPU hw) (hPU hz) hwz adj
  let E : Fin 2 → Finset (Fin G.n) := fun s => if s = 0 then A else B
  have hE_card : ∀ s : Fin 2, 2 ≤ (E s).card := by
    intro s
    fin_cases s <;> simpa [E] using (by first | exact hA | exact hB)
  have hE_ne : ∀ s : Fin 2, (E s).Nonempty := fun s =>
    Finset.card_pos.mp (by have := hE_card s; omega)
  have hE_sep : ∀ s : Fin 2, G.Separated (E s) (E (s + 1)) := by
    intro s
    fin_cases s
    · simpa [E] using hsep
    · simpa [E] using separated_symm hsep
  have hE_part : ∀ s : Fin 2, ∀ w, w ∈ T ↔ w ∉ E s ∧ w ∉ E (s + 1) := by
    intro s w
    fin_cases s
    · simpa [E] using hpart w
    · simpa [E] using (hpart w).trans and_comm
  have hframe :
      ∀ (s : Fin 2) (D : Finset (Fin G.n)), D ⊆ T → D.card = 3 →
        (∃ p : Fin G.n → Bool, ∀ w ∈ T \ D, ∀ z ∈ T \ D, G.graph.Adj w z → p w ≠ p z) →
        ∃ tag : Fin G.n → Bool, ∀ X Y : Finset (Fin G.n),
          X ⊆ T → Y ⊆ T → X.card = 3 → Y.card = 2 → Disjoint X Y →
          G.graph.IsIndepSet (↑X : Set (Fin G.n)) → G.graph.IsIndepSet (↑Y : Set (Fin G.n)) →
          (∃ c : Bool, (∀ w ∈ X \ D, tag w = c) ∧ (∀ z ∈ Y \ D, tag z = !c)) →
          ∃ f : Fin G.n → Fin 6,
            (∀ w ∈ E s ∪ T, ∀ z ∈ E s ∪ T, G.graph.Adj w z → f w ≠ f z) ∧
            (∀ w ∈ T, ∀ z ∈ T, f w = f z ↔ w = z ∨ (w ∈ X ∧ z ∈ X) ∨ (w ∈ Y ∧ z ∈ Y)) := by
    intro s D hDT hDcard ⟨p, hp⟩
    have hs1 : (s + 1) + 1 = s := by fin_cases s <;> decide
    have hsep_opp : G.Separated (E (s + 1)) (E s) := by
      simpa only [hs1] using hE_sep (s + 1)
    have hpart_opp : ∀ w, w ∈ T ↔ w ∉ E (s + 1) ∧ w ∉ E s := by
      intro w
      simpa only [hs1] using hE_part (s + 1) w
    obtain ⟨H, L, M, hH, hL, nH, nL, hHL, cH, cL, htouch, hM, hbags, hboth, heither⟩ :=
      PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
        G T (E (s + 1)) (E s) D p hcrit hK hT hsep_opp (hE_card (s + 1)) (hE_ne s)
        hpart_opp hDT hDcard hp lit.web lit.euler lit.four lit.rst
    have hM' : ∀ w ∈ T, w ∈ M w ∧ M w ⊆ insert w (E (s + 1)) ∧
        (∀ a' ∈ M w, ∀ b' ∈ M w, Within G.graph (fun z => z ∈ M w) a' b') ∧
        Disjoint (M w) H ∧ Disjoint (M w) L ∧
        ((∃ a' ∈ M w, ∃ b' ∈ H, G.graph.Adj a' b') ∨
         (∃ a' ∈ M w, ∃ b' ∈ L, G.graph.Adj a' b')) := by
      intro w hw
      obtain ⟨hroot, hsubM, _, hconnM, hdisH, hdisL⟩ := hM w hw
      refine ⟨hroot, hsubM, hconnM, hdisH, hdisL, ?_⟩
      by_cases hwD : w ∈ D
      · exact Or.inl (hboth w hwD).1
      · exact heither w (Finset.mem_sdiff.mpr ⟨hw, hwD⟩)
    obtain ⟨tag, htag⟩ :=
      PaperFour.IntersectingTwoHubProfiles.intersecting_two_hub_profiles
        G (E s) (E (s + 1)) T D H L M hcrit (hE_sep s) (hE_part s) hDT
        nH nL hH hL hHL cH cL htouch hM' hboth hbags
    refine ⟨tag, ?_⟩
    intro X Y hXT hYT hXcard hYcard hXY hXind hYind htag_cond
    obtain ⟨f, hf_prop, hfX, hfY, _⟩ := htag X Y hXT hYT hXcard hYcard hXY hXind hYind htag_cond
    obtain ⟨p0, q0, hpq, hY_eq⟩ := Finset.card_eq_two.mp hYcard
    have hXYsub : X ∪ Y ⊆ T := Finset.union_subset hXT hYT
    have hXYcard : (X ∪ Y).card = 5 := by
      rw [Finset.card_union_of_disjoint hXY, hXcard, hYcard]
    have hremCard : (T \ (X ∪ Y)).card = 2 := by
      rw [Finset.card_sdiff_of_subset hXYsub, hT, hXYcard]
    obtain ⟨z0, t0, hzt, hrem_eq⟩ := Finset.card_eq_two.mp hremCard
    have hp0Y : p0 ∈ Y := by rw [hY_eq]; simp
    have hq0Y : q0 ∈ Y := by rw [hY_eq]; simp
    have hz0R : z0 ∈ T \ (X ∪ Y) := by rw [hrem_eq]; simp
    have ht0R : t0 ∈ T \ (X ∪ Y) := by rw [hrem_eq]; simp
    have hpz : p0 ≠ z0 := fun h =>
      (Finset.mem_sdiff.mp hz0R).2 (Finset.mem_union_right X (h ▸ hp0Y))
    have hpt : p0 ≠ t0 := fun h =>
      (Finset.mem_sdiff.mp ht0R).2 (Finset.mem_union_right X (h ▸ hp0Y))
    have hqz : q0 ≠ z0 := fun h =>
      (Finset.mem_sdiff.mp hz0R).2 (Finset.mem_union_right X (h ▸ hq0Y))
    have hqt : q0 ≠ t0 := fun h =>
      (Finset.mem_sdiff.mp ht0R).2 (Finset.mem_union_right X (h ▸ hq0Y))
    have hW_nodup : [p0, q0, z0, t0].Nodup := by
      simp [List.nodup_cons, List.mem_cons, hpq, hpz, hpt, hqz, hqt, hzt]
    have hT_eq : T = X ∪ ({p0, q0, z0, t0} : Finset (Fin G.n)) := by
      ext w
      constructor
      · intro hw
        by_cases hwX : w ∈ X
        · exact Finset.mem_union_left _ hwX
        · refine Finset.mem_union_right _ ?_
          by_cases hwY : w ∈ Y
          · rw [hY_eq] at hwY
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwY ⊢
            rcases hwY with rfl | rfl <;> simp
          · have hwR : w ∈ T \ (X ∪ Y) :=
              Finset.mem_sdiff.mpr ⟨hw, fun h => (Finset.mem_union.mp h).elim hwX hwY⟩
            rw [hrem_eq] at hwR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
            rcases hwR with rfl | rfl <;> simp
      · intro hw
        rcases Finset.mem_union.mp hw with hwX | hwW
        · exact hXT hwX
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hwW
          rcases hwW with rfl | rfl | rfl | rfl
          · exact hYT hp0Y
          · exact hYT hq0Y
          · exact (Finset.mem_sdiff.mp hz0R).1
          · exact (Finset.mem_sdiff.mp ht0R).1
    have hdisj_XW : Disjoint X ({p0, q0, z0, t0} : Finset (Fin G.n)) := by
      apply Finset.disjoint_left.mpr
      intro w hwX hwW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwW
      rcases hwW with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hXY hwX hp0Y
      · exact Finset.disjoint_left.mp hXY hwX hq0Y
      · exact (Finset.mem_sdiff.mp hz0R).2 (Finset.mem_union_left Y hwX)
      · exact (Finset.mem_sdiff.mp ht0R).2 (Finset.mem_union_left Y hwX)
    have hnoW : ∀ I ⊆ ({p0, q0, z0, t0} : Finset (Fin G.n)), I.card = 3 →
        ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro I hIW hIcard hIind
      have hIT : I ⊆ T := hIW.trans (by rw [hT_eq]; exact Finset.subset_union_right)
      exact hinter X I hXT hIT hXcard hIcard hXind hIind (Disjoint.mono_right hIW hdisj_XW)
    have hfpq : f p0 = f q0 := hfY p0 hp0Y q0 hq0Y
    obtain ⟨g, hg_prop, hg_exact⟩ :=
      PaperFour.IsolatedCoarsePairExactFromDesignatedSplit.isolated_coarse_pair_exact_from_designated_split
        G (E s ∪ T) T X p0 q0 z0 t0 f hW_nodup Finset.subset_union_right hT_eq hdisj_XW
        hXcard hcap hnoW hf_prop hfX hfpq
        (fun g hg hgX hgp hgq hgz hgt _ _ =>
          PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix.isolated_two_pair_designated_spare_critical_six
            G T (E s) (E (s + 1)) X p0 q0 z0 t0 g hcrit hK (hE_sep s) (hE_part s)
            (hE_ne s) (hE_ne (s + 1)) hW_nodup hT_eq hdisj_XW hXcard hcap hnoW
            hg hgX hgp hgq hgz hgt)
    refine ⟨g, hg_prop, ?_⟩
    simpa only [← hY_eq] using hg_exact
  have hbase : ∀ i j : Fin 2,
      G.graph.IsIndepSet (↑(U i j) : Set (Fin G.n)) ∧
      G.graph.IsIndepSet (↑(P i j) : Set (Fin G.n)) ∧
      ∃ f : Fin G.n → Bool, ∀ w ∈ T \ U i j, ∀ z ∈ T \ U i j, G.graph.Adj w z → f w ≠ f z := by
    intro i j
    refine ⟨hUstable i j, hPstable i j, ?_⟩
    exact (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
      G T A B (U i j) hcrit hK hsep hpart hAne hBne hT (hUT i j) (hUcard i j)
      (hUstable i j) hcap).2
  obtain ⟨⟨s0, hdiag⟩, hrx, hry, hxy_adj⟩ :=
    PaperFour.IntersectingFourTripleDiagonals.intersecting_four_triple_diagonals
      G T E r x y u v hcrit hsep hpart hnodup7 hT7 hbase hframe
  let E' : Fin 2 → Finset (Fin G.n) := fun s => E (s + s0)
  have hsep' : G.Separated (E' 0) (E' 1) := by
    fin_cases s0
    · simpa [E', E] using hsep
    · simpa [E', E] using separated_symm hsep
  have hpart' : ∀ w, w ∈ T ↔ w ∉ E' 0 ∧ w ∉ E' 1 := by
    intro w
    fin_cases s0
    · simpa [E', E] using hpart w
    · simpa [E', E] using (hpart w).trans and_comm
  have hE'_ne : ∀ s : Fin 2, (E' s).Nonempty := fun s => hE_ne (s + s0)
  have hdiag' : ∀ i j : Fin 2,
      ((∃ f : Fin G.n → Fin 6,
          (∀ w ∈ E' 0 ∪ T, ∀ z ∈ E' 0 ∪ T, G.graph.Adj w z → f w ≠ f z) ∧
          (∀ w ∈ T, ∀ z ∈ T, f w = f z ↔
            w = z ∨ (w ∈ U i j ∧ z ∈ U i j) ∨ (w ∈ P i j ∧ z ∈ P i j))) ↔ i = j) ∧
      ((∃ f : Fin G.n → Fin 6,
          (∀ w ∈ E' 1 ∪ T, ∀ z ∈ E' 1 ∪ T, G.graph.Adj w z → f w ≠ f z) ∧
          (∀ w ∈ T, ∀ z ∈ T, f w = f z ↔
            w = z ∨ (w ∈ U i j ∧ z ∈ U i j) ∨ (w ∈ P i j ∧ z ∈ P i j))) ↔ i ≠ j) := by
    intro i j
    have h0s : (0 : Fin 2) + s0 = s0 := by fin_cases s0 <;> decide
    have h1s : (1 : Fin 2) + s0 = s0 + 1 := by fin_cases s0 <;> decide
    simpa only [E', h0s, h1s] using hdiag i j
  have hframe' :
      ∀ (s : Fin 2) (D : Finset (Fin G.n)), D ⊆ T → D.card = 3 →
        (∃ p : Fin G.n → Bool, ∀ w ∈ T \ D, ∀ z ∈ T \ D, G.graph.Adj w z → p w ≠ p z) →
        ∃ tag : Fin G.n → Bool, ∀ X Y : Finset (Fin G.n),
          X ⊆ T → Y ⊆ T → X.card = 3 → Y.card = 2 → Disjoint X Y →
          G.graph.IsIndepSet (↑X : Set (Fin G.n)) → G.graph.IsIndepSet (↑Y : Set (Fin G.n)) →
          (∃ c : Bool, (∀ w ∈ X \ D, tag w = c) ∧ (∀ z ∈ Y \ D, tag z = !c)) →
          ∃ f : Fin G.n → Fin 6,
            (∀ w ∈ E' s ∪ T, ∀ z ∈ E' s ∪ T, G.graph.Adj w z → f w ≠ f z) ∧
            (∀ w ∈ T, ∀ z ∈ T, f w = f z ↔ w = z ∨ (w ∈ X ∧ z ∈ X) ∨ (w ∈ Y ∧ z ∈ Y)) :=
    fun s => hframe (s + s0)
  have hno_rem : ∀ i j : Fin 2, ∀ I ⊆ T \ U i j, I.card = 3 →
      ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro i j I hI hIcard hIind
    have hIT : I ⊆ T := hI.trans Finset.sdiff_subset
    have hdisj : Disjoint (U i j) I := Finset.disjoint_left.mpr fun w hwU hwI =>
      (Finset.mem_sdiff.mp (hI hwI)).2 hwU
    exact hinter (U i j) I (hUT i j) hIT (hUcard i j) hIcard (hUstable i j) hIind hdisj
  obtain ⟨a', b', hor, hgraph⟩ :=
    PaperFour.IntersectingFourTriplePathShape.intersecting_four_triple_path_shape
      G T r x y u v hnodup7 hT_ins hC_adj hrx hry hxy_adj
      (fun i j => (hbase i j).2.2) hno_rem
  have hnodup7' : [r, u 0, u 1, v 0, v 1, a', b'].Nodup := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnodup7
    · simp [u, v, List.nodup_cons, List.mem_cons, hra_ne, hrb_ne, hrd_ne, hre_ne,
        hab_ne, had_ne, hae_ne, hbd_ne.symm, hbe_ne, hde_ne,
        hrx_ne, hax_ne, hdx_ne, hbx_ne, hex_ne,
        hry_ne, hay_ne, hdy_ne, hby_ne, hey_ne, hxy_ne.symm]
  have hT7' : T = {r, u 0, u 1, v 0, v 1, a', b'} := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hT7
    · rw [hT7]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h | h | h | h | h) <;> simp [h]
  have hmark :=
    PaperFour.FourTripleActualDiagonalTypeDemand.four_triple_actual_diagonal_type_demand
      G T E' r a' b' u v hcrit hK hsep' hpart' hE'_ne hnodup7' hT7' hcap hgraph hdiag'
  exact PaperFour.IntersectingFourTripleTypeClose.intersecting_four_triple_type_close
    G T E' r a' b' u v hcrit hsep' hpart' hnodup7' hT7' hgraph hdiag' hmark hframe'

#print axioms stable_four_triples_no_square
end PaperFour.StableFourTriples
