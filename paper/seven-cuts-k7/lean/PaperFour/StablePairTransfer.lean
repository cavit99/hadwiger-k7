import PaperFour.RouteLiterature
import PaperFour.PaletteCriticalSixBound
import PaperFour.PairRuleTriangleFreeStableRemainder
import PaperFour.IsolatedTriplePerfectRemainder
import PaperFour.SettingOneActualRimsOnFixedColouring
import PaperFour.SeparatorDoubleMissOnActualRims
import PaperFour.SeparatorThreeBlocksOnActualRims
import PaperFour.OrderingAlternativesOnActualRims
import PaperFour.IntersectingTransferUniqueMiss
import PaperFour.TransferOrderedBlockOwnsReplacement
import PaperFour.TransferTouchingComponentsForceExactReplacement
import PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix
import PaperFour.TransferJointReferenceFromActualExtremeMinors
import PaperFour.TransferOwnedArmsCloseReferenceCase
import PaperFour.TransferOwnedReplacementForcesRainbow

namespace PaperFour.StablePairTransfer
open C21 C21.Graph Finset
open scoped Classical

private theorem normalize_four (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3 := by
  have move (e : Equiv.Perm (Fin 6)) (x j : Fin 6) :
      ∃ g : Equiv.Perm (Fin 6), g x = j ∧
        ∀ y, y ≠ x → e y ≠ j → g y = e y := by
    refine ⟨e.trans (Equiv.swap (e x) j), by simp, ?_⟩
    intro y hy hj
    change Equiv.swap (e x) j (e y) = e y
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hy (e.injective h)) hj
  obtain ⟨e₀, ha, _⟩ := move (Equiv.refl _) a 0
  obtain ⟨e₁, hb, h₁⟩ := move e₀ b 1
  have ha₁ : e₁ a = 0 := (h₁ a hab (by rw [ha]; decide)).trans ha
  obtain ⟨e₂, hc, h₂⟩ := move e₁ c 2
  have ha₂ : e₂ a = 0 := (h₂ a hac (by rw [ha₁]; decide)).trans ha₁
  have hb₂ : e₂ b = 1 := (h₂ b hbc (by rw [hb]; decide)).trans hb
  obtain ⟨e₃, hd, h₃⟩ := move e₂ d 3
  exact ⟨e₃, (h₃ a had (by rw [ha₂]; decide)).trans ha₂,
    (h₃ b hbd (by rw [hb₂]; decide)).trans hb₂,
    (h₃ c hcd (by rw [hc]; decide)).trans hc, hd⟩

private theorem stable_pair_transfer_oriented
    (G : Graph) (T A B U R S : Finset (Fin G.n))
    (p q z t v c : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6)
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G)
    (hT : T.card = 7) (hsep : G.Separated A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hinter : ∀ X Y : Finset (Fin G.n), X ⊆ T → Y ⊆ T → X.card = 3 → Y.card = 3 →
      G.graph.IsIndepSet (↑X : Set (Fin G.n)) → G.graph.IsIndepSet (↑Y : Set (Fin G.n)) → ¬ Disjoint X Y)
    (hsquare : PaperFour.RouteLiterature.NoComplementSquare G T)
    (hcap : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hnodup4 : [p, q, z, t].Nodup)
    (hTW : T = U ∪ {p, q, z, t}) (hUW : Disjoint U {p, q, z, t})
    (hUcard : U.card = 3) (hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    (hl : l.IsPath)
    (hRS : R ∪ S ⊆ A ∪ T)
    (hLR : l.support.toFinset ⊆ (A ∪ T) \ R)
    (hRT : R ∩ T = {p, q}) (hLT : l.support.toFinset ∩ T = {z, t})
    (hRconn : ∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun w => w ∈ R) a b)
    (hSlink : Within G.graph (fun w => w ∈ S) p q)
    (hzR : G.graph.Adj z p ∨ G.graph.Adj z q)
    (htR : G.graph.Adj t p ∨ G.graph.Adj t q)
    (hzt_nadj : ¬ G.graph.Adj z t)
    (hf : ∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T → G.graph.Adj a b → f a ≠ f b)
    (hfU : ∀ u ∈ U, f u = 0)
    (hfp : f p = 1) (hfq : f q = 1) (hfz : f z = 2) (hft : f t = 3)
    (hfR : ∀ w ∈ R, f w = 1 ∨ f w = 4)
    (hfS : ∀ w ∈ S, f w = 1 ∨ f w = 5)
    (hfL : ∀ w ∈ l.support.toFinset, f w = 2 ∨ f w = 3)
    (hvU : v ∈ U) (hcU : c ∈ U) (hvc : v ≠ c)
    (hntv : ¬ G.graph.Adj t v) (hntc : ¬ G.graph.Adj t c) :
    ∃ u h : Fin G.n,
      u ∈ U ∧ h ∈ U ∧ (∀ w ∈ U, ¬ G.graph.Adj z w ↔ w = h) ∧
      let Y := insert t (U.erase u)
      G.graph.IsIndepSet (↑Y : Set (Fin G.n)) ∧
      ¬ PaperFour.RouteLiterature.Own G T A B 0 {Y} ∧
      ¬ PaperFour.RouteLiterature.Own G T A B 0 {Y, {p, q}} := by
  classical
  let H := A ∪ T
  let L := l.support.toFinset
  let P : Finset (Fin G.n) := {p, q}
  have hRsub : R ⊆ H := Finset.subset_union_left.trans hRS
  have hLsub : L ⊆ H := hLR.trans Finset.sdiff_subset
  have hUT : U ⊆ T := by rw [hTW]; exact Finset.subset_union_left
  have hWT : ({p, q, z, t} : Finset (Fin G.n)) ⊆ T := by rw [hTW]; exact Finset.subset_union_right
  have hpT : p ∈ T := hWT (by simp)
  have hqT : q ∈ T := hWT (by simp)
  have hzT : z ∈ T := hWT (by simp)
  have htT : t ∈ T := hWT (by simp)
  have hvT : v ∈ T := hUT hvU
  have hcT : c ∈ T := hUT hcU
  -- Extract the third vertex u of U
  have hu_ex : ∃ u ∈ U, u ≠ v ∧ u ≠ c ∧ U = {u, v, c} := by
    have hsub : ({v, c} : Finset (Fin G.n)) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({v, c} : Finset (Fin G.n)).card = 2 := Finset.card_pair hvc
    have hsdiff : (U \ {v, c}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hUcard, hcard2]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff
    have hu_mem : u ∈ U \ {v, c} := by rw [hu_eq]; exact Finset.mem_singleton_self u
    obtain ⟨huU, hu_not⟩ := Finset.mem_sdiff.mp hu_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
    refine ⟨u, huU, hu_not.1, hu_not.2, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · by_cases hxc : x = c
        · exact Or.inr (Or.inr hxc)
        · left
          have : x ∈ U \ {v, c} := Finset.mem_sdiff.mpr ⟨hx, by simp [hxv, hxc]⟩
          rw [hu_eq, Finset.mem_singleton] at this
          exact this
    · rintro (rfl | rfl | rfl) <;> assumption
  obtain ⟨u, huU, huv, huc, hUeq⟩ := hu_ex
  have huT : u ∈ T := hUT huU
  have hnod4' := hnodup4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnod4'
  obtain ⟨⟨hpq, hpz, hpt⟩, ⟨hqz, hqt⟩, hzt⟩ := hnod4'
  have hnod7 : [p, q, z, t, u, v, c].Nodup := by
    change ([p, q, z, t] ++ [u, v, c]).Nodup
    rw [List.nodup_append]
    refine ⟨hnodup4, by simp [huv, huc, hvc], ?_⟩
    rintro x hx y hy rfl
    exact Finset.disjoint_left.mp hUW (by rw [hUeq]; simpa using hy) (by simpa using hx)
  have hT7 : T = {p, q, z, t, u, v, c} := by
    rw [hTW, hUeq, Finset.union_comm]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  let V : Finset (Fin G.n) := {t, v, c}
  have hYV : insert t (U.erase u) = V := by
    rw [hUeq]
    ext x
    simp only [V, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
      · exact Or.inl rfl
      · exact (hne rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨huv.symm, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨huc.symm, Or.inr (Or.inr rfl)⟩
  have hVT : V ⊆ T := by
    intro x hx
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have htu : t ≠ u := fun he => Finset.disjoint_left.mp hUW huU (by simp [← he])
  have htv : t ≠ v := fun he => Finset.disjoint_left.mp hUW hvU (by simp [← he])
  have htc : t ≠ c := fun he => Finset.disjoint_left.mp hUW hcU (by simp [← he])
  have hVcard : V.card = 3 := by
    have ht' : t ∉ ({v, c} : Finset (Fin G.n)) := by simp [htv, htc]
    have hv' : v ∉ ({c} : Finset (Fin G.n)) := by simp [hvc]
    change (insert t (insert v ({c} : Finset (Fin G.n)))).card = 3
    rw [Finset.card_insert_of_notMem ht', Finset.card_insert_of_notMem hv', Finset.card_singleton]
  have hVind : G.graph.IsIndepSet (↑V : Set (Fin G.n)) := by
    intro a ha b hb hab e
    change a ∈ V at ha
    change b ∈ V at hb
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · exact hntv e
    · exact hntc e
    · exact hntv e.symm
    · exact hab rfl
    · exact hUind hvU hcU hab e
    · exact hntc e.symm
    · exact hUind hcU hvU hab e
    · exact hab rfl
  have hPind : G.graph.IsIndepSet (↑P : Set (Fin G.n)) := by
    intro a ha b hb hab e
    change a ∈ P at ha
    change b ∈ P at hb
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hf _ _ (Finset.mem_union_right _ hpT) (Finset.mem_union_right _ hqT) e (hfp.trans hfq.symm)
    · exact hf _ _ (Finset.mem_union_right _ hqT) (Finset.mem_union_right _ hpT) e (hfq.trans hfp.symm)
    · exact hab rfl
  have hut : G.graph.Adj u t := by
    by_contra hnut
    have htU : t ∉ U := fun h => Finset.disjoint_left.mp hUW h (by simp)
    have hsub4 : insert t U ⊆ T := Finset.insert_subset htT hUT
    have hcard4 : (insert t U).card = 4 := by
      rw [Finset.card_insert_of_notMem htU, hUcard]
    have hind4 : G.graph.IsIndepSet (↑(insert t U) : Set (Fin G.n)) := by
      intro a ha b hb hab e
      change a ∈ insert t U at ha
      change b ∈ insert t U at hb
      rcases Finset.mem_insert.mp ha with rfl | haU <;>
        rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hab rfl
      · rw [hUeq] at hbU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbU
        rcases hbU with rfl | rfl | rfl
        · exact hnut e.symm
        · exact hntv e
        · exact hntc e
      · rw [hUeq] at haU
        simp only [Finset.mem_insert, Finset.mem_singleton] at haU
        rcases haU with rfl | rfl | rfl
        · exact hnut e
        · exact hntv e.symm
        · exact hntc e.symm
      · exact hUind haU hbU hab e
    have hle := hcap (insert t U) hsub4 hind4
    omega
  -- Step 6: Three blocks on actual rims
  have h3blocks :=
    PaperFour.SeparatorThreeBlocksOnActualRims.separator_three_blocks_on_actual_rims
      G T A B U R p q z t l f hcrit hA hB hsep hpart hnodup4 hTW hUW hUcard hcap
      hl hRsub hLR hRT hLT hRconn hzR htR hf hfU hfp hfq hfz hft hfR hfL
  -- Step 7: Ordering alternatives on actual rims
  obtain ⟨halt, hmisses⟩ :=
    PaperFour.OrderingAlternativesOnActualRims.ordering_alternatives_on_actual_rims
      G T A B U R S p q z t l f hcrit hA hB hsep hpart hnodup4 hTW hUW hUcard hcap
      hf ⟨hfp, hfq, hfz, hft⟩ hfU hzR hzt_nadj (Or.inl htR) hl hRS hLR hRT hLT
      hRconn hSlink hfR hfS hfL
  -- Step 8: Unique miss of z in U
  obtain ⟨h₀, _, hh₀U, _, _, hnh₀z, _⟩ := hmisses htR
  have hnod5 : [u, v, c, z, t].Nodup := by
    have hn := hnod7
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn ⊢
    obtain ⟨_, _, ⟨_, hzu, hzv, hzc⟩, ⟨_, _, _⟩, ⟨_, _⟩, _⟩ := hn
    exact ⟨⟨huv, huc, Ne.symm hzu, Ne.symm htu⟩, ⟨hvc, Ne.symm hzv, Ne.symm htv⟩,
      ⟨Ne.symm hzc, Ne.symm htc⟩, hzt⟩
  have hsub5 : ({u, v, c, z, t} : Finset (Fin G.n)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hUind' : G.graph.IsIndepSet (↑({u, v, c} : Finset (Fin G.n)) : Set (Fin G.n)) := by
    rwa [← hUeq]
  have hmiss0 : ∃ h' ∈ ({u, v, c} : Finset (Fin G.n)), ¬ G.graph.Adj z h' :=
    ⟨h₀, hUeq ▸ hh₀U, fun e => hnh₀z e.symm⟩
  have hfour : ∀ I ⊆ T, I.card = 4 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro I hIT hIc hIi
    have := hcap I hIT hIi
    omega
  obtain ⟨h, hhU', huniq'⟩ :=
    PaperFour.IntersectingTransferUniqueMiss.intersecting_transfer_unique_miss
      G T u v c z t hnod5 hsub5 hUind' (fun e => hzt_nadj e.symm) hntv hntc hmiss0 hfour hsquare
  have hhU : h ∈ U := hUeq.symm ▸ hhU'
  have huniq : ∀ w ∈ U, ¬ G.graph.Adj z w ↔ w = h := by
    intro w hw
    exact huniq' w (hUeq ▸ hw)
  have hzAdj' : ∀ w ∈ ({u, v, c} : Finset (Fin G.n)), G.graph.Adj z w ↔ w ≠ h := by
    intro w hw
    have hiff := huniq' w hw
    exact ⟨fun hadj heq => hiff.mpr heq hadj, fun hne => Classical.byContradiction fun hna => hne (hiff.mp hna)⟩
  -- Step 9: Prove ownB
  have hownB : ∃ g : Fin G.n → Fin 6,
      (∀ a b : Fin G.n, a ∈ B ∪ T → b ∈ B ∪ T → G.graph.Adj a b → g a ≠ g b) ∧
      ∀ a b : Fin G.n, a ∈ T → b ∈ T →
        (g a = g b ↔ a = b ∨ (a ∈ V ∧ b ∈ V) ∨ (a ∈ P ∧ b ∈ P)) := by
    by_contra hno
    rcases halt with hAlt1 | hAlt2
    · obtain ⟨I, J, hIne, _hJne, hIJdis, hIJU, _hpaint, a, b, haB, hbB, hmodea, hfixb,
        hIprop, hJprop, _haJ, _hbI⟩ := hAlt1
      have haz : a z = 2 := by
        rcases hmodea with ⟨_, _, h2, _⟩ | ⟨⟨_, _, h2, _⟩, _⟩ <;> exact h2
      have hres :=
        PaperFour.TransferOrderedBlockOwnsReplacement.transfer_ordered_block_owns_replacement
          G T B I J p q z t u v c h a b hnod7 hT7 hIne hIJdis (hIJU.trans hUeq)
          haB hbB hfixb.1 hfixb.2.1 hfixb.2.2.1 hfixb.2.2.2
          (fun w hw => ⟨(hIprop w hw).1.trans haz.symm, (hIprop w hw).2⟩)
          (fun w hw => (hJprop w hw).1)
          hhU' hzAdj' hut hinter
      exact hno ⟨b, hbB, hres.2⟩
    · obtain ⟨hpaintAll, _⟩ := hAlt2
      let M := H \ (R ∪ L)
      let C := fun a : Fin G.n => M.filter (fun w => Within G.graph (fun b => b ∈ M) a w)
      have hreal : ∀ b : Fin G.n → Fin 6,
          (b p = 1 ∧ b q = 1 ∧ b z = 2 ∧ b t = 3) →
          (∀ a ∈ ({u, v, c} : Finset (Fin G.n)), b a ∈ ({0, 4, 5} : Finset (Fin 6))) →
          ∃ d : Fin G.n → Fin 6,
            (∀ a a' : Fin G.n, a ∈ A ∪ T → a' ∈ A ∪ T → G.graph.Adj a a' → d a ≠ d a') ∧
            ∀ a a' : Fin G.n, a ∈ T → a' ∈ T → (d a = d a' ↔ b a = b a') := by
        intro b hbfix hbfresh
        obtain ⟨d, hdprop, hdfix, hdU, _⟩ := hpaintAll b (fun a ha => hbfresh a (hUeq ▸ ha))
        have hdagree : ∀ a ∈ T, d a = b a := by
          intro a ha
          rw [hT7] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hdfix.1.trans hbfix.1.symm
          · exact hdfix.2.1.trans hbfix.2.1.symm
          · exact hdfix.2.2.1.trans hbfix.2.2.1.symm
          · exact hdfix.2.2.2.trans hbfix.2.2.2.symm
          · exact hdU _ huU
          · exact hdU _ hvU
          · exact hdU _ hcU
        exact ⟨d, hdprop, fun a a' ha ha' => by rw [hdagree a ha, hdagree a' ha']⟩
      have hUM : ∀ a ∈ U, a ∈ M := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hUT ha), ?_⟩
        intro hRL
        rcases Finset.mem_union.mp hRL with haR | haL
        · have : a ∈ R ∩ T := Finset.mem_inter.mpr ⟨haR, hUT ha⟩
          rw [hRT] at this
          exact Finset.disjoint_left.mp hUW ha (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp)
        · have : a ∈ L ∩ T := Finset.mem_inter.mpr ⟨haL, hUT ha⟩
          rw [hLT] at this
          exact Finset.disjoint_left.mp hUW ha (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp)
      have hCinj : Set.InjOn C (↑U : Set (Fin G.n)) := by
        intro a ha b hb heq
        by_contra hab
        have haM := hUM a ha
        have hbM := hUM b hb
        have hba : b ∈ C b := Finset.mem_filter.mpr ⟨hbM, Within.refl hbM⟩
        rw [← heq] at hba
        exact h3blocks a b ha hb hab (Finset.mem_filter.mp hba).2
      have himage : (({u, v, c} : Finset (Fin G.n)).image C).card = 3 := by
        rw [← hUeq, Finset.card_image_of_injOn hCinj, hUcard]
      obtain ⟨hCdata, hCdisj⟩ :=
        PaperFour.TransferJointReferenceFromActualExtremeMinors.reference_component_data
          G A T R L p q z t u v c hnod7 hT7 hRT hLT himage
      have hCconn : ∀ a ∈ ({u, v, c} : Finset (Fin G.n)),
          ∀ x ∈ C a, ∀ y ∈ C a, Within G.graph (fun w => w ∈ C a) x y := by
        intro a _ x hx y hy
        have hlift : ∀ {w : Fin G.n}, Within G.graph (fun b => b ∈ M) a w →
            Within G.graph (fun b => b ∈ C a) a w := by
          intro w hw
          induction hw with
          | refl hm => exact Within.refl (Finset.mem_filter.mpr ⟨hm, Within.refl hm⟩)
          | step p' e hm ih =>
            exact Within.step ih e (Finset.mem_filter.mpr ⟨hm, Within.step p' e hm⟩)
        exact (hlift (Finset.mem_filter.mp hx).2).reverse.trans (hlift (Finset.mem_filter.mp hy).2)
      -- Check if both C v and C c touch L.erase z
      have hnot_both_touch :
          ¬ ((∃ a ∈ C v, ∃ b ∈ L.erase z, G.graph.Adj a b) ∧
             (∃ a ∈ C c, ∃ b ∈ L.erase z, G.graph.Adj a b)) := by
        rintro ⟨hv_touch, hc_touch⟩
        have hABT : Disjoint A (B ∪ T) := Finset.disjoint_left.mpr fun x hx hy =>
          (Finset.mem_union.mp hy).elim (Finset.disjoint_left.mp hsep.1 hx)
            (fun hxT => ((hpart x).mp hxT).1 hx)
        have hBT : Disjoint B T := Finset.disjoint_left.mpr fun x hx hxT =>
          ((hpart x).mp hxT).2 hx
        have hsepBA : G.Separated B A :=
          ⟨hsep.1.symm, fun x hx y hy e => hsep.2 y hy x hx e.symm⟩
        have hpartBA : ∀ w, w ∈ T ↔ w ∉ B ∧ w ∉ A := fun w => (hpart w).trans and_comm
        have hWsub : ({p, q, z, u} : Finset (Fin G.n)) ⊆ T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hVWdisj : Disjoint V ({p, q, z, u} : Finset (Fin G.n)) := by
          rw [Finset.disjoint_left]
          intro x hxV hxW
          have hn := hnod7
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hn
          obtain ⟨⟨_, _, hpt', _, hpv', hpc'⟩, ⟨_, hqt', _, hqv', hqc'⟩,
            ⟨hzt', _, hzv', hzc'⟩, ⟨htu', _, _⟩, ⟨huv', huc'⟩, _⟩ := hn
          simp only [V, Finset.mem_insert, Finset.mem_singleton] at hxV
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
          rcases hxV with rfl | rfl | rfl <;> rcases hxW with rfl | rfl | rfl | rfl
          · exact hpt' rfl
          · exact hqt' rfl
          · exact hzt' rfl
          · exact htu' rfl
          · exact hpv' rfl
          · exact hqv' rfl
          · exact hzv' rfl
          · exact huv' rfl
          · exact hpc' rfl
          · exact hqc' rfl
          · exact hzc' rfl
          · exact huc' rfl
        have hnoW3 : ∀ I ⊆ ({p, q, z, u} : Finset (Fin G.n)), I.card = 3 →
            ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
          intro I hIW hIc hIi
          exact hinter V I hVT (hIW.trans hWsub) hVcard hIc hVind hIi
            (hVWdisj.mono_right hIW)
        have hLerase_sub : L.erase z ⊆ H := (Finset.erase_subset z L).trans hLsub
        have hCv_sub : C v ⊆ H := (hCdata v (by simp)).2.2.1.trans Finset.sdiff_subset
        have hCc_sub : C c ⊆ H := (hCdata c (by simp)).2.2.1.trans Finset.sdiff_subset
        have hsub_all : R ∪ L.erase z ∪ C v ∪ C c ⊆ H :=
          Finset.union_subset (Finset.union_subset (Finset.union_subset hRsub hLerase_sub) hCv_sub) hCc_sub
        have hdis_RL : Disjoint R (L.erase z) :=
          Finset.disjoint_left.mpr fun x hxR hxL =>
            (Finset.mem_sdiff.mp (hLR (Finset.mem_of_mem_erase hxL))).2 hxR
        have hdis_RC (a : Fin G.n) (ha : a ∈ ({u, v, c} : Finset (Fin G.n))) : Disjoint R (C a) :=
          Finset.disjoint_left.mpr fun x hxR hxC =>
            (Finset.mem_sdiff.mp ((hCdata a ha).2.2.1 hxC)).2 (Finset.mem_union_left _ hxR)
        have hdis_LC (a : Fin G.n) (ha : a ∈ ({u, v, c} : Finset (Fin G.n))) :
            Disjoint (L.erase z) (C a) :=
          Finset.disjoint_left.mpr fun x hxL hxC =>
            (Finset.mem_sdiff.mp ((hCdata a ha).2.2.1 hxC)).2
              (Finset.mem_union_right _ (Finset.mem_of_mem_erase hxL))
        have hdis_vc : Disjoint (C v) (C c) := hCdisj v (by simp) c (by simp) hvc
        have hpair_disj : ([R, L.erase z, C v, C c] : List (Finset (Fin G.n))).Pairwise Disjoint := by
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq]
          exact ⟨⟨hdis_RL, hdis_RC v (by simp), hdis_RC c (by simp)⟩,
            ⟨hdis_LC v (by simp), hdis_LC c (by simp)⟩, hdis_vc, fun _ h => h.elim, .nil⟩
        have hLerase_T : (L.erase z) ∩ T = {t} := by
          have htLT : t ∈ L ∩ T := by rw [hLT]; simp
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hxz, hxL⟩, hxT⟩
            have hxLT : x ∈ L ∩ T := Finset.mem_inter.mpr ⟨hxL, hxT⟩
            rw [hLT] at hxLT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxLT
            exact hxLT.resolve_left hxz
          · rintro rfl
            exact ⟨⟨Ne.symm hzt, (Finset.mem_inter.mp htLT).1⟩, htT⟩
        have hLerase_conn :=
          (PaperFour.TransferJointReferenceFromActualExtremeMinors.reference_walk_first_split
            G l hzt hl).2.2.2.2.2.1
        have hnod_W : [p, q, z, u].Nodup := by
          have hn := hnod7
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hn ⊢
          rcases hn with ⟨⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _⟩
          refine ⟨⟨hpq, hpz, ?_⟩, ⟨hqz, ?_⟩, ?_⟩ <;> assumption
        have hTVW : T = V ∪ {p, q, z, u} := by
          rw [hT7]
          ext x
          simp only [V, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            or_left_comm, or_comm]
        obtain ⟨g, hg_prop, hg_part⟩ :=
          PaperFour.TransferTouchingComponentsForceExactReplacement.transfer_touching_components_force_exact_replacement
            G T A B R (L.erase z) (C v) (C c) p q z t u v c
            hcrit hA hABT hBT hnod7 hT7 hVind hPind hcap hnoW3
            hsub_all hpair_disj hRT hLerase_T (hCdata v (by simp)).2.1 (hCdata c (by simp)).2.1
            (fun a ha b hb => hRconn a b ha hb) hLerase_conn
            (hCconn v (by simp)) (hCconn c (by simp)) hv_touch hc_touch
            (fun g hg hgV hgp hgq hgz hgu _ _ =>
              PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix.isolated_two_pair_designated_spare_critical_six
                G T B A V p q z u g hcrit hK hsepBA hpartBA hB hA hnod_W hTVW hVWdisj hVcard
                hcap hnoW3 hg hgV hgp hgq hgz hgu)
        exact hno ⟨g, fun a b ha hb => hg_prop a ha b hb, fun a b ha hb => hg_part a ha b hb⟩
      -- Helper to close when C c' does not touch L.erase z
      have close_with_no_touch :
          ∀ v' c' : Fin G.n,
            (v' = v ∧ c' = c) ∨ (v' = c ∧ c' = v) →
            ¬ (∃ a b : Fin G.n, a ∈ C c' ∧ b ∈ L.erase z ∧ G.graph.Adj a b) → False := by
        intro v' c' hswap hCc'_no
        have hUeq' : ({u, v', c'} : Finset (Fin G.n)) = {u, v, c} := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
        have hVeq' : ({t, v', c'} : Finset (Fin G.n)) = V := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · ext x; simp only [V, Finset.mem_insert, Finset.mem_singleton, or_comm]
        have hnd7' : [p, q, z, t, u, v', c'].Nodup := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnod7
          · have hn := hnod7
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true] at hn ⊢
            rcases hn with ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5⟩,
              ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, ⟨e1, e2⟩, f1⟩
            exact ⟨⟨a1, a2, a3, a4, a6, a5⟩, ⟨b1, b2, b3, b5, b4⟩,
              ⟨c1, c2, c4, c3⟩, ⟨d1, d3, d2⟩, ⟨e2, e1⟩, Ne.symm f1⟩
        have hT7' : T = {p, q, z, t, u, v', c'} := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hT7
          · rw [hT7]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
        have hzP : ∃ a b : Fin G.n, a ∈ ({z} : Finset (Fin G.n)) ∧ b ∈ P ∧ G.graph.Adj a b := by
          rcases hzR with e | e
          · exact ⟨z, p, by simp, by simp [P], e⟩
          · exact ⟨z, q, by simp, by simp [P], e⟩
        have htP : ∃ a b : Fin G.n, a ∈ ({t} : Finset (Fin G.n)) ∧ b ∈ P ∧ G.graph.Adj a b := by
          rcases htR with e | e
          · exact ⟨t, p, by simp, by simp [P], e⟩
          · exact ⟨t, q, by simp, by simp [P], e⟩
        have huP : ∃ a b : Fin G.n, a ∈ ({u} : Finset (Fin G.n)) ∧ b ∈ P ∧ G.graph.Adj a b := by
          by_contra hno_uP
          have hnup : ¬ G.graph.Adj u p := fun e => hno_uP ⟨u, p, by simp, by simp [P], e⟩
          have hnuq : ¬ G.graph.Adj u q := fun e => hno_uP ⟨u, q, by simp, by simp [P], e⟩
          have hup : u ≠ p := fun he => Finset.disjoint_left.mp hUW huU (by simp [he])
          have huq : u ≠ q := fun he => Finset.disjoint_left.mp hUW huU (by simp [he])
          let Q3 : Finset (Fin G.n) := {u, p, q}
          have hQ3T : Q3 ⊆ T := by
            intro x hx
            simp only [Q3, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hQ3c : Q3.card = 3 := by
            have hu' : u ∉ ({p, q} : Finset (Fin G.n)) := by simp [hup, huq]
            have hp' : p ∉ ({q} : Finset (Fin G.n)) := by simp [hpq]
            change (insert u (insert p ({q} : Finset (Fin G.n)))).card = 3
            rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hp', Finset.card_singleton]
          have hQ3i : G.graph.IsIndepSet (↑Q3 : Set (Fin G.n)) := by
            intro a ha b hb hab e
            change a ∈ Q3 at ha
            change b ∈ Q3 at hb
            simp only [Q3, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact hab rfl
            · exact hnup e
            · exact hnuq e
            · exact hnup e.symm
            · exact hab rfl
            · exact hPind (by simp [P]) (by simp [P]) hab e
            · exact hnuq e.symm
            · exact hPind (by simp [P]) (by simp [P]) hab e
            · exact hab rfl
          have hQ3V : Disjoint Q3 V := by
            rw [Finset.disjoint_left]
            intro x hxQ hxV
            have hn := hnod7
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true] at hn
            obtain ⟨⟨_, _, hpt', _, hpv', hpc'⟩, ⟨_, hqt', _, hqv', hqc'⟩,
              _, ⟨htu', _, _⟩, ⟨huv', huc'⟩, _⟩ := hn
            simp only [Q3, Finset.mem_insert, Finset.mem_singleton] at hxQ
            simp only [V, Finset.mem_insert, Finset.mem_singleton] at hxV
            rcases hxQ with rfl | rfl | rfl <;> rcases hxV with rfl | rfl | rfl
            · exact htu' rfl
            · exact huv' rfl
            · exact huc' rfl
            · exact hpt' rfl
            · exact hpv' rfl
            · exact hpc' rfl
            · exact hqt' rfl
            · exact hqv' rfl
            · exact hqc' rfl
          exact hinter Q3 V hQ3T hVT hQ3c hVcard hQ3i hVind hQ3V
        have hntv' : ¬ G.graph.Adj v' t := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact fun e => hntv e.symm
          · exact fun e => hntc e.symm
        have hntc' : ¬ G.graph.Adj c' t := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact fun e => hntc e.symm
          · exact fun e => hntv e.symm
        obtain ⟨hh_uv', d, hd_prop, hd_fix, hd_RL, hd_h, hd_c', hd_other, hzh_path, htv_path⟩ :=
          PaperFour.TransferJointReferenceFromActualExtremeMinors.transfer_joint_reference_from_actual_extreme_minors
            G A B T R p q z t u v' c' h l f
            hcrit hA hB hsep hpart hnd7' hT7' hcap hl hRsub hLR hRT hLT hRconn
            hf ⟨hfp, hfq, hfz, hft⟩ (fun a ha => hfU a (hUeq.symm ▸ hUeq' ▸ ha))
            hfR hfL (by rw [hUeq']; exact himage) hzP htP huP hut hntv' hntc'
            (hUeq'.symm ▸ hhU') (fun a ha => hzAdj' a (hUeq' ▸ ha))
            hCc'_no (by simpa only [hVeq'] using hno)
            (fun b hbfix hbfresh => hreal b hbfix (fun a ha => hbfresh a (hUeq'.symm ▸ ha)))
        exact PaperFour.TransferOwnedArmsCloseReferenceCase.transfer_owned_arms_close_reference_case
          G A B T R p q z t u v' c' h l d
          hcrit hA hB hsep hpart hnd7' hT7' hcap hl hRsub hLR hRT hLT hRconn
          (by rw [hUeq']; exact himage) hCc'_no hd_prop hd_fix
          (fun a ha => by rw [hd_RL a (Finset.mem_union_left _ ha)]; exact hfR a ha)
          (fun a ha => by rw [hd_RL a (Finset.mem_union_right _ ha)]; exact hfL a ha)
          hh_uv' hd_h hd_c' hd_other hzP htP huP hut
          (fun a ha hah => (hzAdj' a (hUeq' ▸ ha)).mpr hah)
          hzh_path htv_path
          (fun b hbfix hbfresh => hreal b hbfix (fun a ha => hbfresh a (hUeq'.symm ▸ ha)))
      by_cases hc_touch : ∃ a ∈ C c, ∃ b ∈ L.erase z, G.graph.Adj a b
      · have hv_no : ¬ ∃ a ∈ C v, ∃ b ∈ L.erase z, G.graph.Adj a b := fun hv_touch =>
          hnot_both_touch ⟨hv_touch, hc_touch⟩
        exact close_with_no_touch c v (Or.inr ⟨rfl, rfl⟩)
          (fun ⟨a, b, ha, hb, e⟩ => hv_no ⟨a, ha, b, hb, e⟩)
      · exact close_with_no_touch v c (Or.inl ⟨rfl, rfl⟩)
          (fun ⟨a, b, ha, hb, e⟩ => hc_touch ⟨a, ha, b, hb, e⟩)
  -- Step 10: Matching on T \ V = {p, q, z, u}
  have hbipV :=
    (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
      G T A B V hcrit hK hsep hpart hA hB hT hVT hVcard hVind hcap).2
  have hnoWV3 : ∀ I ⊆ T \ V, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro I hIW hIc hIi
    exact hinter V I hVT (hIW.trans Finset.sdiff_subset) hVcard hIc hVind hIi
      (Finset.disjoint_sdiff.mono_right hIW)
  have hPVsub : P ⊆ T \ V := by
    intro x hx
    have hn := hnod7
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    obtain ⟨⟨_, _, hpt', _, hpv', hpc'⟩, ⟨_, hqt', _, hqv', hqc'⟩, _, _, _, _⟩ := hn
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rcases hx with rfl | rfl <;> assumption
    · intro hxV
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hxV
      rcases hx with rfl | rfl <;> rcases hxV with rfl | rfl | rfl
      · exact hpt' rfl
      · exact hpv' rfl
      · exact hpc' rfl
      · exact hqt' rfl
      · exact hqv' rfl
      · exact hqc' rfl
  have hPcard : P.card = 2 := Finset.card_pair hpq
  obtain ⟨p', q', z', u', _hnd', hPeq', hWVP', ep'z', eq'u'⟩ :=
    PaperFour.IsolatedTriplePerfectRemainder.isolated_triple_perfect_remainder
      G T V hT hVT hVcard hbipV hnoWV3 P hPVsub hPcard hPind
  have hWVP_zu : (T \ V) \ P = {z, u} := by
    have hn := hnod7
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    obtain ⟨⟨_, hpz', _, hpu', _, _⟩, ⟨hqz', _, hqu', _, _⟩,
      ⟨hzt', _, hzv', hzc'⟩, ⟨htu', _, _⟩, ⟨huv', huc'⟩, _⟩ := hn
    ext x
    simp only [Finset.mem_sdiff, hT7, V, P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, hnotV⟩, hnotP⟩
      · exact (hnotP (Or.inl rfl)).elim
      · exact (hnotP (Or.inr rfl)).elim
      · exact Or.inl rfl
      · exact (hnotV (Or.inl rfl)).elim
      · exact Or.inr rfl
      · exact (hnotV (Or.inr (Or.inl rfl))).elim
      · exact (hnotV (Or.inr (Or.inr rfl))).elim
    · rintro (rfl | rfl)
      · refine ⟨⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩, ?_⟩
        · rintro (h | h | h)
          · exact hzt' h
          · exact hzv' h
          · exact hzc' h
        · rintro (h | h)
          · exact hpz' h.symm
          · exact hqz' h.symm
      · refine ⟨⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩, ?_⟩
        · rintro (h | h | h)
          · exact htu' h.symm
          · exact huv' h
          · exact huc' h
        · rintro (h | h)
          · exact hpu' h.symm
          · exact hqu' h.symm
  have hcross : (G.graph.Adj p z ∧ G.graph.Adj q u) ∨ (G.graph.Adj p u ∧ G.graph.Adj q z) := by
    have hp'_mem : p' ∈ ({p, q} : Finset (Fin G.n)) := by change p' ∈ P; rw [hPeq']; simp
    have hq'_mem : q' ∈ ({p, q} : Finset (Fin G.n)) := by change q' ∈ P; rw [hPeq']; simp
    have hz'_mem : z' ∈ ({z, u} : Finset (Fin G.n)) := by rw [← hWVP_zu, hWVP']; simp
    have hu'_mem : u' ∈ ({z, u} : Finset (Fin G.n)) := by rw [← hWVP_zu, hWVP']; simp
    have hpq' : p' ≠ q' := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at _hnd'
      exact _hnd'.1.1
    have hzu' : z' ≠ u' := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at _hnd'
      exact _hnd'.2.2.1.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'_mem hq'_mem hz'_mem hu'_mem
    rcases hp'_mem with rfl | rfl <;> rcases hq'_mem with rfl | rfl <;>
      rcases hz'_mem with rfl | rfl <;> rcases hu'_mem with rfl | rfl
    all_goals first
      | exact (hpq' rfl).elim
      | exact (hzu' rfl).elim
      | exact Or.inl ⟨ep'z', eq'u'⟩
      | exact Or.inr ⟨ep'z', eq'u'⟩
      | exact Or.inl ⟨eq'u', ep'z'⟩
      | exact Or.inr ⟨eq'u', ep'z'⟩
  -- Step 11: Owned replacement forces rainbow on B, blocking {V} and {V, P} on A
  have hnoUVC : ∀ a ∈ ({v, c} : Finset (Fin G.n)),
      ¬ Within G.graph (fun w => w ∈ (A ∪ T) \ (R ∪ L)) u a := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact h3blocks u _ huU hvU huv
    · exact h3blocks u _ huU hcU huc
  obtain ⟨_hrainbowB, hno_rainbowA, hno_ownA⟩ :=
    PaperFour.TransferOwnedReplacementForcesRainbow.transfer_owned_replacement_forces_rainbow
      G T A B R L p q z t u v c f hcrit hK hA hB hsep hpart hnod7 hT7 hcap
      hf (fun a ha => hfU a (hUeq.symm ▸ ha)) hfp hfq hfz hft
      (Finset.union_subset hRsub hLsub) hRT hLT hfR hfL hnoUVC hcross hownB
  refine ⟨u, h, huU, hhU, huniq, ?_⟩
  rw [hYV]
  refine ⟨hVind, ?_, ?_⟩
  · rintro ⟨d, hd_prop, hd_part⟩
    simp only [↓reduceIte] at hd_prop
    apply hno_rainbowA
    refine ⟨d, fun a b ha hb => hd_prop a ha b hb, ?_⟩
    intro a b ha hb
    by_cases hab : a = b
    · subst hab
      simp
    · rw [hd_part a ha b hb hab]
      simp [V, hab]
  · rintro ⟨d, hd_prop, hd_part⟩
    simp only [↓reduceIte] at hd_prop
    apply hno_ownA
    refine ⟨d, fun a b ha hb => hd_prop a ha b hb, ?_⟩
    intro a b ha hb
    by_cases hab : a = b
    · subst hab
      simp
    · rw [hd_part a ha b hb hab]
      simp [V, hab]

private theorem stable_pair_transfer_side
    (G : Graph) (T A B : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G) (hT : T.card = 7)
    (hsep : G.Separated A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hinter : ∀ U V : Finset (Fin G.n), U ⊆ T → V ⊆ T → U.card = 3 → V.card = 3 →
      G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑V : Set (Fin G.n)) → ¬ Disjoint U V)
    (hsquare : PaperFour.RouteLiterature.NoComplementSquare G T)
    (U P : Finset (Fin G.n))
    (hUT : U ⊆ T) (hUcard : U.card = 3) (hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    (hnoU : ¬ PaperFour.RouteLiterature.Own G T A B 0 {U})
    (hPsub : P ⊆ T \ U) (hPcard : P.card = 2)
    (hownUP : PaperFour.RouteLiterature.Own G T A B 0 {U, P}) :
    ∃ u t z h : Fin G.n,
      u ∈ U ∧ h ∈ U ∧ t ≠ z ∧ T \ (U ∪ P) = {t, z} ∧ ¬ G.graph.Adj t z ∧
      (∀ w ∈ U, ¬ G.graph.Adj z w ↔ w = h) ∧
      let Y := insert t (U.erase u)
      G.graph.IsIndepSet (↑Y : Set (Fin G.n)) ∧
      ¬ PaperFour.RouteLiterature.Own G T A B 0 {Y} ∧
      ¬ PaperFour.RouteLiterature.Own G T A B 0 {Y, P} := by
  classical
  -- Step 1: Cut G T and independence cap ≤ 3 on T
  have hcut : PaperFour.Cut G T := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨A, ⟨a, ha⟩, Finset.disjoint_left.mpr (fun x hx hxt => ((hpart x).mp hxt).1 hx),
      ?_, b, fun hbA => Finset.disjoint_left.mp hsep.1 hbA hb,
      fun hbT => ((hpart b).mp hbT).2 hb⟩
    intro x hx
    simp only [Graph.boundary, vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hxA, y, hyA, e⟩ := hx
    exact (hpart x).mpr ⟨hxA, fun hxB => hsep.2 y hyA x hxB e⟩
  have hcap : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I hIT hI
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound
      G T I hcrit hcut (by omega) hIT hI
    omega
  -- Step 2 & 3: Unpack f₀, prove P is stable, get matching (p, q, z, t) on T \ U
  obtain ⟨f₀, hf₀_prop, hf₀_eq⟩ := hownUP
  simp only [↓reduceIte] at hf₀_prop
  have hPind : G.graph.IsIndepSet (↑P : Set (Fin G.n)) := by
    intro x hx y hy hxy e
    change x ∈ P at hx
    change y ∈ P at hy
    have hxT : x ∈ T := (Finset.mem_sdiff.mp (hPsub hx)).1
    have hyT : y ∈ T := (Finset.mem_sdiff.mp (hPsub hy)).1
    have hfeq : f₀ x = f₀ y := (hf₀_eq x hxT y hyT hxy).mpr ⟨P, by simp, hx, hy⟩
    exact hf₀_prop x (Finset.mem_union_right _ hxT) y (Finset.mem_union_right _ hyT) e hfeq
  have hbip :=
    (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
      G T A B U hcrit hK hsep hpart hA hB hT hUT hUcard hUind hcap).2
  have hnoW3 : ∀ I ⊆ T \ U, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro I hIW hIc hIi
    exact hinter U I hUT (hIW.trans Finset.sdiff_subset) hUcard hIc hUind hIi
      (Finset.disjoint_sdiff.mono_right hIW)
  obtain ⟨p, q, z, t, hnodup4, hPeq, hWPeq, hpz, hqt⟩ :=
    PaperFour.IsolatedTriplePerfectRemainder.isolated_triple_perfect_remainder
      G T U hT hUT hUcard hbip hnoW3 P hPsub hPcard hPind
  have hnod4' := hnodup4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnod4'
  obtain ⟨⟨hpq, hpz_ne, hpt_ne⟩, ⟨hqz_ne, hqt_ne⟩, hzt_ne⟩ := hnod4'
  have hTUP : T \ (U ∪ P) = {z, t} := by
    rw [← hWPeq]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hpP : p ∈ P := by rw [hPeq]; simp
  have hqP : q ∈ P := by rw [hPeq]; simp
  have hzWP : z ∈ (T \ U) \ P := by rw [hWPeq]; simp
  have htWP : t ∈ (T \ U) \ P := by rw [hWPeq]; simp
  have hpT : p ∈ T := (Finset.mem_sdiff.mp (hPsub hpP)).1
  have hqT : q ∈ T := (Finset.mem_sdiff.mp (hPsub hqP)).1
  have hzT : z ∈ T := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzWP).1).1
  have htT : t ∈ T := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp htWP).1).1
  have hpU : p ∉ U := (Finset.mem_sdiff.mp (hPsub hpP)).2
  have hqU : q ∉ U := (Finset.mem_sdiff.mp (hPsub hqP)).2
  have hzU : z ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzWP).1).2
  have htU : t ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp htWP).1).2
  have hzP : z ∉ P := (Finset.mem_sdiff.mp hzWP).2
  have htP : t ∉ P := (Finset.mem_sdiff.mp htWP).2
  let W : Finset (Fin G.n) := {p, q, z, t}
  have hUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW
    rcases hxW with rfl | rfl | rfl | rfl <;> contradiction
  have hTW : T = U ∪ W := by
    ext x
    simp only [W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hxT
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · right
        by_cases hxP : x ∈ P
        · rw [hPeq] at hxP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
          rcases hxP with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hxWP : x ∈ (T \ U) \ P :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxT, hxU⟩, hxP⟩
          rw [hWPeq] at hxWP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxWP
          rcases hxWP with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (hxU | rfl | rfl | rfl | rfl)
      · exact hUT hxU
      · exact hpT
      · exact hqT
      · exact hzT
      · exact htT
  -- Normalize f₀ to f with U -> 0, p, q -> 1, z -> 2, t -> 3
  obtain ⟨u₀, hu₀U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have hu₀T : u₀ ∈ T := hUT hu₀U
  have hu₀P : u₀ ∉ P := fun h => (Finset.mem_sdiff.mp (hPsub h)).2 hu₀U
  have hne_col : ∀ x y : Fin G.n, x ∈ T → y ∈ T → x ≠ y →
      ¬ (x ∈ U ∧ y ∈ U) → ¬ (x ∈ P ∧ y ∈ P) → f₀ x ≠ f₀ y := by
    intro x y hxT hyT hxy hnotU hnotP heq
    obtain ⟨X, hX, hxX, hyX⟩ := (hf₀_eq x hxT y hyT hxy).mp heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact hnotU ⟨hxX, hyX⟩
    · exact hnotP ⟨hxX, hyX⟩
  have h01 : f₀ u₀ ≠ f₀ p := hne_col u₀ p hu₀T hpT (fun e => hpU (e ▸ hu₀U))
    (fun h => hpU h.2) (fun h => hu₀P h.1)
  have h02 : f₀ u₀ ≠ f₀ z := hne_col u₀ z hu₀T hzT (fun e => hzU (e ▸ hu₀U))
    (fun h => hzU h.2) (fun h => hu₀P h.1)
  have h03 : f₀ u₀ ≠ f₀ t := hne_col u₀ t hu₀T htT (fun e => htU (e ▸ hu₀U))
    (fun h => htU h.2) (fun h => hu₀P h.1)
  have h12 : f₀ p ≠ f₀ z := hne_col p z hpT hzT hpz_ne (fun h => hpU h.1) (fun h => hzP h.2)
  have h13 : f₀ p ≠ f₀ t := hne_col p t hpT htT hpt_ne (fun h => hpU h.1) (fun h => htP h.2)
  have h23 : f₀ z ≠ f₀ t := hne_col z t hzT htT hzt_ne (fun h => hzU h.1) (fun h => hzP h.1)
  obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := normalize_four (f₀ u₀) (f₀ p) (f₀ z) (f₀ t)
    h01 h02 h03 h12 h13 h23
  let f : Fin G.n → Fin 6 := fun x => σ (f₀ x)
  have hf : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → f a ≠ f b :=
    fun a ha b hb e he => hf₀_prop a ha b hb e (σ.injective he)
  have hfU : ∀ u ∈ U, f u = 0 := by
    intro u hu
    by_cases he : u = u₀
    · rw [he]; exact hσ0
    · have hf0eq : f₀ u = f₀ u₀ := (hf₀_eq u (hUT hu) u₀ hu₀T he).mpr ⟨U, by simp, hu, hu₀U⟩
      exact (congrArg σ hf0eq).trans hσ0
  have hfp : f p = 1 := hσ1
  have hfq : f q = 1 := by
    have hf0eq : f₀ q = f₀ p := (hf₀_eq q hqT p hpT (Ne.symm hpq)).mpr ⟨P, by simp, hqP, hpP⟩
    exact (congrArg σ hf0eq).trans hσ1
  have hfz : f z = 2 := hσ2
  have hft : f t = 3 := hσ3
  have hblocked : ¬ ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → g a ≠ g b) ∧
      (∀ u ∈ U, g u = 0) ∧
      Disjoint (U.image g) (W.image g) ∧
      Set.InjOn g (↑W : Set (Fin G.n)) := by
    rintro ⟨g, hg_prop, hgU, hgdisj, hginj⟩
    apply hnoU
    refine ⟨g, by simpa only [↓reduceIte] using hg_prop, ?_⟩
    intro x hxT y hyT hxy
    simp only [Finset.mem_singleton, exists_eq_left]
    constructor
    · intro hgx
      rw [hTW] at hxT hyT
      rcases Finset.mem_union.mp hxT with hxU | hxW <;>
        rcases Finset.mem_union.mp hyT with hyU | hyW
      · exact ⟨hxU, hyU⟩
      · exact (Finset.disjoint_left.mp hgdisj
          (Finset.mem_image.mpr ⟨x, hxU, rfl⟩)
          (Finset.mem_image.mpr ⟨y, hyW, hgx.symm⟩)).elim
      · exact (Finset.disjoint_left.mp hgdisj
          (Finset.mem_image.mpr ⟨y, hyU, rfl⟩)
          (Finset.mem_image.mpr ⟨x, hxW, hgx⟩)).elim
      · exact (hxy (hginj hxW hyW hgx)).elim
    · rintro ⟨hxU, hyU⟩
      exact (hgU x hxU).trans (hgU y hyU).symm
  -- Step 4: Actual rims on fixed colouring
  obtain ⟨hzt_nadj, r, l, _hr, hl, hRLsub, hRLdisj, hRT, hLT, hRconn, hfR, hfL, h15link⟩ :=
    PaperFour.SettingOneActualRimsOnFixedColouring.setting_one_actual_rims_on_fixed_colouring
      G T A B U p q z t f hcrit hK hsep hpart hA hB hnodup4 hTW hUW hUcard hcap
      (Or.inl ⟨hpz, hqt⟩) hf hfU hfp hfq hfz hft hblocked
  let R := r.support.toFinset
  let L := l.support.toFinset
  let S := (A ∪ T).filter (fun w => f w = 1 ∨ f w = 5)
  have hRS : R ∪ S ⊆ A ∪ T :=
    Finset.union_subset (Finset.subset_union_left.trans hRLsub) (Finset.filter_subset _ _)
  have hLR : L ⊆ (A ∪ T) \ R := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hRLsub (Finset.mem_union_right _ hx),
      Finset.disjoint_right.mp hRLdisj hx⟩
  have hSlink : Within G.graph (fun w => w ∈ S) p q :=
    h15link.mono (fun w hw => Finset.mem_filter.mpr hw)
  have hfS : ∀ w ∈ S, f w = 1 ∨ f w = 5 := fun w hw => (Finset.mem_filter.mp hw).2
  -- Step 5: Double miss on actual rims
  obtain ⟨a, v, c, ha_eq, hvU, hcU, hvc, hnav, hnac⟩ :=
    PaperFour.SeparatorDoubleMissOnActualRims.separator_double_miss_on_actual_rims
      G T A B U R S p q z t l f hcrit hA hB hsep hpart hnodup4 hTW hUW hUcard hcap
      hl hRS hLR hRT hLT (fun x y hx hy => hRconn x hx y hy) hSlink
      (Or.inl hpz.symm) (Or.inr hqt.symm) hzt_nadj
      (fun x y hx hy => hf x hx y hy) hfU hfp hfq hfz hft hfR hfS hfL
  rcases ha_eq with haz | hat
  · -- Case a = z: swap z ↔ t, l ↦ l.reverse, f ↦ swap 2 3 ∘ f
    rw [haz] at hnav hnac
    let f' : Fin G.n → Fin 6 := fun x => Equiv.swap (2 : Fin 6) 3 (f x)
    let l' : G.graph.Walk t z := l.reverse
    have hnodup_tz : [p, q, t, z].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hpq, hpt_ne, hpz_ne⟩, ⟨hqt_ne, hqz_ne⟩, Ne.symm hzt_ne⟩
    have hW_swap : ({p, q, t, z} : Finset (Fin G.n)) = W := by
      ext x; simp only [W, Finset.mem_insert, Finset.mem_singleton, or_comm]
    have hTW' : T = U ∪ {p, q, t, z} := by rw [hW_swap]; exact hTW
    have hUW' : Disjoint U {p, q, t, z} := by rw [hW_swap]; exact hUW
    have hLrev : l'.support.toFinset = L := by
      ext x; simp [l', L, SimpleGraph.Walk.support_reverse]
    have hLT' : l'.support.toFinset ∩ T = {t, z} := by
      rw [hLrev, hLT]; exact Finset.pair_comm z t
    have hf' : ∀ a b : Fin G.n, a ∈ A ∪ T → b ∈ A ∪ T → G.graph.Adj a b → f' a ≠ f' b :=
      fun a b ha hb e he => hf a ha b hb e ((Equiv.swap (2 : Fin 6) 3).injective he)
    have hf'U : ∀ u ∈ U, f' u = 0 := fun u hu => by dsimp [f']; rw [hfU u hu]; decide
    have hf'p : f' p = 1 := by dsimp [f']; rw [hfp]; decide
    have hf'q : f' q = 1 := by dsimp [f']; rw [hfq]; decide
    have hf't : f' t = 2 := by dsimp [f']; rw [hft]; decide
    have hf'z : f' z = 3 := by dsimp [f']; rw [hfz]; decide
    have hf'R : ∀ w ∈ R, f' w = 1 ∨ f' w = 4 := fun w hw => by
      dsimp [f']; rcases hfR w hw with h | h <;> rw [h] <;> decide
    have hf'S : ∀ w ∈ S, f' w = 1 ∨ f' w = 5 := fun w hw => by
      dsimp [f']; rcases hfS w hw with h | h <;> rw [h] <;> decide
    have hf'L : ∀ w ∈ l'.support.toFinset, f' w = 2 ∨ f' w = 3 := fun w hw => by
      rw [hLrev] at hw
      dsimp [f']; rcases hfL w hw with h | h <;> rw [h] <;> decide
    obtain ⟨u, h, huU, hhU, huniq, hYind, hnoY, hnoYP⟩ :=
      stable_pair_transfer_oriented G T A B U R S p q t z v c l' f'
        hcrit hK hT hsep hA hB hpart hinter hsquare hcap
        hnodup_tz hTW' hUW' hUcard hUind hl.reverse hRS (by rw [hLrev]; exact hLR) hRT hLT'
        (fun x y hx hy => hRconn x hx y hy) hSlink
        (Or.inr hqt.symm) (Or.inl hpz.symm) (fun e => hzt_nadj e.symm)
        hf' hf'U hf'p hf'q hf't hf'z hf'R hf'S hf'L hvU hcU hvc hnav hnac
    exact ⟨u, z, t, h, huU, hhU, hzt_ne, hTUP, hzt_nadj, huniq, hYind, hnoY,
      by rwa [hPeq]⟩
  · -- Case a = t
    rw [hat] at hnav hnac
    obtain ⟨u, h, huU, hhU, huniq, hYind, hnoY, hnoYP⟩ :=
      stable_pair_transfer_oriented G T A B U R S p q z t v c l f
        hcrit hK hT hsep hA hB hpart hinter hsquare hcap
        hnodup4 hTW hUW hUcard hUind hl hRS hLR hRT hLT
        (fun x y hx hy => hRconn x hx y hy) hSlink
        (Or.inl hpz.symm) (Or.inr hqt.symm) hzt_nadj
        (fun x y hx hy => hf x hx y hy) hfU hfp hfq hfz hft hfR hfS hfL
        hvU hcU hvc hnav hnac
    exact ⟨u, t, z, h, huU, hhU, Ne.symm hzt_ne, hTUP.trans (Finset.pair_comm z t),
      fun e => hzt_nadj e.symm, huniq, hYind, hnoY, by rwa [hPeq]⟩

theorem stable_pair_transfer
    (G : Graph) (T A B : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G) (hT : T.card = 7)
    (hsep : G.Separated A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hinter : ∀ U V : Finset (Fin G.n), U ⊆ T → V ⊆ T → U.card = 3 → V.card = 3 →
      G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑V : Set (Fin G.n)) → ¬ Disjoint U V)
    (hsquare : PaperFour.RouteLiterature.NoComplementSquare G T) :
    PaperFour.RouteLiterature.PairTransfer G T A B := by
  intro i X P hXT hXcard hXind hnoX hPsub hPcard hownXP
  fin_cases i
  · exact stable_pair_transfer_side G T A B hcrit hK hT hsep hA hB hpart hinter hsquare
      X P hXT hXcard hXind hnoX hPsub hPcard hownXP
  · have hsep' : G.Separated B A :=
      ⟨hsep.1.symm, fun x hx y hy e => hsep.2 y hy x hx e.symm⟩
    have hpart' : ∀ w, w ∈ T ↔ w ∉ B ∧ w ∉ A := fun w => (hpart w).trans and_comm
    have hown_iff : ∀ M : Finset (Finset (Fin G.n)),
        PaperFour.RouteLiterature.Own G T A B 1 M ↔
        PaperFour.RouteLiterature.Own G T B A 0 M := fun M => by
      simp [PaperFour.RouteLiterature.Own]
    obtain ⟨u, t, z, h, huX, hhX, htz, hTsub, htz_nadj, huniq, hYind, hnoY, hnoYP⟩ :=
      stable_pair_transfer_side G T B A hcrit hK hT hsep' hB hA hpart' hinter hsquare
        X P hXT hXcard hXind (mt (hown_iff {X}).mpr hnoX) hPsub hPcard ((hown_iff {X, P}).mp hownXP)
    exact ⟨u, t, z, h, huX, hhX, htz, hTsub, htz_nadj, huniq, hYind,
      mt (hown_iff _).mp hnoY, mt (hown_iff _).mp hnoYP⟩

#print axioms stable_pair_transfer
end PaperFour.StablePairTransfer
