import PaperFour.FixedContract
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.Glue
import PaperFour.IntervalSwap
import PaperFour.Palette

namespace PaperFour.OneEdgeTradeFreshCarrierFromContactQuotient
open C21 C21.Graph Finset
open scoped Classical
private noncomputable def tradeComponent (G : Graph) (S : Finset (Fin G.n))
    (x : Fin G.n) : Finset (Fin G.n) :=
  S.filter fun y => Within G.graph (fun v => v ∈ S) x y

private theorem tradeComponent_mem (G : Graph) (S : Finset (Fin G.n))
    (x y : Fin G.n) :
    y ∈ tradeComponent G S x ↔ Within G.graph (fun v => v ∈ S) x y := by
  simp only [tradeComponent, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.finish, h⟩⟩

private theorem tradeComponent_eq (G : Graph) (S : Finset (Fin G.n))
    {x y : Fin G.n} (h : y ∈ tradeComponent G S x) :
    tradeComponent G S y = tradeComponent G S x := by
  have p := (tradeComponent_mem G S x y).mp h
  ext z
  simp only [tradeComponent_mem]
  exact ⟨p.trans, p.reverse.trans⟩

private theorem tradeCarrier_walk {G : Graph} {P : Fin G.n → Prop}
    {a x y : Fin G.n} (hx : Within G.graph P a x) (hy : Within G.graph P a y) :
    Within G.graph (fun v => Within G.graph P a v) x y := by
  have lift : ∀ v, Within G.graph P a v →
      Within G.graph (fun w => Within G.graph P a w) a v := by
    intro v h
    induction h with
    | refl hp => exact .refl (.refl hp)
    | step p e hz ih => exact .step ih e (.step p e hz)
  exact (lift x hx).reverse.trans (lift y hy)

private noncomputable def tradePick {α : Type*} [LinearOrder α]
    (d : α) (S : Finset α) : α :=
  if h : S.Nonempty then S.min' h else d

private theorem tradePick_mem {α : Type*} [LinearOrder α]
    (d : α) (S : Finset α) (h : S.Nonempty) : tradePick d S ∈ S := by
  simpa only [tradePick, dif_pos h] using S.min'_mem h

private def tradeSwap (G : Graph) (S : Finset (Fin G.n))
    (b : Fin G.n → Fin 6) (i : Fin 6) (j : Fin G.n → Fin 6)
    (x : Fin G.n) : Fin 6 :=
  if x ∈ S then Equiv.swap i (j x) (b x) else b x

private theorem tradeSwap_proper (G : Graph) (D S : Finset (Fin G.n))
    (b : Fin G.n → Fin 6) (i : Fin 6) (j : Fin G.n → Fin 6)
    (hb : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → b x ≠ b y)
    (hj : ∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → j x = j y)
    (hout : ∀ x ∈ S, ∀ y ∈ D, y ∉ S → G.graph.Adj x y →
      b y ≠ i ∧ b y ≠ j x) :
    ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y →
      tradeSwap G S b i j x ≠ tradeSwap G S b i j y := by
  intro x hx y hy e
  by_cases hxs : x ∈ S
  · by_cases hys : y ∈ S
    · simpa only [tradeSwap, if_pos hxs, if_pos hys, hj x hxs y hys e] using
        (Equiv.swap i (j y)).injective.ne (hb x hx y hy e)
    · obtain ⟨h₁, h₂⟩ := hout x hxs y hy hys e
      simpa only [tradeSwap, if_pos hxs, if_neg hys,
        Equiv.swap_apply_of_ne_of_ne h₁ h₂] using
        (Equiv.swap i (j x)).injective.ne (hb x hx y hy e)
  · by_cases hys : y ∈ S
    · obtain ⟨h₁, h₂⟩ := hout y hys x hx hxs e.symm
      exact Ne.symm (by
        simpa only [tradeSwap, if_pos hys, if_neg hxs,
          Equiv.swap_apply_of_ne_of_ne h₁ h₂] using
          (Equiv.swap i (j y)).injective.ne (hb y hy x hx e.symm))
    · simpa only [tradeSwap, if_neg hxs, if_neg hys] using hb x hx y hy e

theorem one_edge_trade_fresh_carrier_from_contact_quotient : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let proper := fun (h : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → h a ≠ h b; let C := D.filter (fun v => Within G.graph (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 4)) p v); let R := (D \ C).filter (fun v => Within G.graph (fun w => w ∈ D \ C ∧ (g w = 3 ∨ g w = 4)) t v); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → proper f → proper g → (∀ u ∈ U, g u = 0) → g p = 1 → g q = 1 → g z = 2 → g t = 3 → f z = 2 → f t = 2 → (∀ w ∈ D, f w = g w ∨ f w = Equiv.swap (2 : Fin 6) 3 (g w)) → q ∈ C → G.graph.Adj p z → (∃ a ∈ C, ∃ b ∈ R, G.graph.Adj a b) → ∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun w => w ∈ D ∧ (g w = 0 ∨ g w = 4 ∨ g w = 5)) u v := by
  classical
  intro G T A B U p q z t f g D W proper C R hcrit hsep hcut hn hT hUW
    hcard hf hg hU hp hq hz ht hfz hft hrel hqC hpz hCR
  have hTcases : ∀ x ∈ T, x ∈ U ∨ x = p ∨ x = q ∨ x = z ∨ x = t := by
    intro x hx
    simp only [hT, W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  have hUT : U ⊆ T := by
    intro x hx
    rw [hT]
    exact Finset.mem_union_left W hx
  have hpT : p ∈ T := by simp [hT, W]
  have hqT : q ∈ T := by simp [hT, W]
  have hzT : z ∈ T := by simp [hT, W]
  have htT : t ∈ T := by simp [hT, W]
  have hTD : T ⊆ D := fun _ hx => Finset.mem_union_right A hx
  have hpq : p ≠ q := by
    intro e
    subst q
    simp at hn
  have hpU : p ∉ U := fun h => by simpa [hp] using hU p h
  have htU : t ∉ U := fun h => by simpa [ht] using hU t h
  have hzU : z ∉ U := fun h => by simpa [hz] using hU z h
  have hpt : p ≠ t := fun h => by simp [h, ht] at hp
  have hpz' : p ≠ z := fun h => by simp [h, hz] at hp
  have htz : t ≠ z := fun h => by simp [h, hz] at ht
  have hT4 : ∀ x ∈ T, g x ≠ 4 := by
    intro x hx
    rcases hTcases x hx with hu | rfl | rfl | rfl | rfl
    · simp [hU x hu]
    · simp [hp]
    · simp [hq]
    · simp [hz]
    · simp [ht]
  have hCm : ∀ x, x ∈ C ↔ Within G.graph
      (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 4)) p x := by
    intro x
    simp only [C, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨h.finish.1, h⟩⟩
  have hRm : ∀ x, x ∈ R ↔ Within G.graph
      (fun w => w ∈ D \ C ∧ (g w = 3 ∨ g w = 4)) t x := by
    intro x
    simp only [R, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨h.finish.1, h⟩⟩
  have hCb : ∀ x ∈ C, x ∈ D ∧ (g x = 1 ∨ g x = 4) :=
    fun x hx => ((hCm x).mp hx).finish
  have hRb : ∀ x ∈ R, x ∈ D \ C ∧ (g x = 3 ∨ g x = 4) :=
    fun x hx => ((hRm x).mp hx).finish
  have hpC : p ∈ C := (hCm p).mpr (.refl ⟨hTD hpT, Or.inl hp⟩)
  have htC : t ∉ C := fun hx => by simpa [ht] using (hCb t hx).2
  have hzC : z ∉ C := fun hx => by simpa [hz] using (hCb z hx).2
  have htR : t ∈ R := (hRm t).mpr
    (.refl ⟨Finset.mem_sdiff.mpr ⟨hTD htT, htC⟩, Or.inl ht⟩)
  have hzR : z ∉ R := fun hx => by simpa [hz] using (hRb z hx).2
  have hA : A.Nonempty := by
    by_contra ha
    have hone : ∀ x, x ∈ D ∧ (g x = 1 ∨ g x = 4) → g x = 1 := by
      intro x hx
      have hxT : x ∈ T := (Finset.mem_union.mp hx.1).resolve_left
        (fun h => ha ⟨x, h⟩)
      exact hx.2.resolve_right (hT4 x hxT)
    have heq : ∀ x, Within G.graph
        (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 4)) p x → p = x := by
      intro x h
      induction h with
      | refl => rfl
      | step path e hy ih =>
        exact False.elim (hg _ path.finish.1 _ hy.1 e
          ((hone _ path.finish).trans (hone _ hy).symm))
    exact hpq (heq q ((hCm q).mp hqC))
  let S := D \ (C ∪ R ∪ {z})
  have hSm : ∀ x, x ∈ S ↔ x ∈ D ∧ x ∉ C ∧ x ∉ R ∧ x ≠ z := by
    intro x
    simp only [S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hUS : U ⊆ S := by
    intro x hx
    refine (hSm x).mpr ⟨hTD (hUT hx), ?_, ?_, ?_⟩
    · intro hc
      simpa [hU x hx] using (hCb x hc).2
    · intro hr
      simpa [hU x hx] using (hRb x hr).2
    · intro e
      exact hzU (e ▸ hx)
  let E := tradeComponent G S
  let root := fun x => tradePick p (U ∩ E x)
  have hrootEq : ∀ x y, y ∈ E x → root y = root x := by
    intro x y hy
    exact congrArg (fun H => tradePick p (U ∩ H)) (tradeComponent_eq G S hy)
  have hrootU : ∀ x ∈ U, root x ∈ U ∩ E x := by
    intro x hx
    apply tradePick_mem
    exact ⟨x, Finset.mem_inter.mpr
      ⟨hx, (tradeComponent_mem G S x x).mpr (.refl (hUS hx))⟩⟩
  have hrootE : ∀ x, root x ∈ U → root x ∈ E x := by
    intro x hx
    by_cases h : (U ∩ E x).Nonempty
    · exact (Finset.mem_inter.mp (tradePick_mem p _ h)).2
    · exact False.elim (hpU (by simpa [root, tradePick, h] using hx))
  have hrootAdj : ∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → root x = root y := by
    intro x hx y hy e
    exact (hrootEq x y ((tradeComponent_mem G S x y).mpr
      (.step (.refl hx) e hy))).symm
  let K := ({p,t,z} : Finset (Fin G.n)) ∪ U.filter (fun i => root i = i)
  let r := fun x => if x ∈ C then p else if x ∈ R then t else if x = z then z else root x
  let M := fun i => if i = p then C else if i = t then R else if i = z then {z} else E i
  have hKp : p ∈ K := by simp [K]
  have hKt : t ∈ K := by simp [K]
  have hKz : z ∈ K := by simp [K]
  have hKcases : ∀ i ∈ K, i = p ∨ i = t ∨ i = z ∨ i ∈ U ∧ root i = i := by
    intro i hi
    simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter] at hi
    tauto
  have hKT : K ⊆ T := by
    intro i hi
    rcases hKcases i hi with rfl | rfl | rfl | hi
    · exact hpT
    · exact htT
    · exact hzT
    · exact hUT hi.1
  have hrp : r p = p := by simp [r, hpC]
  have hrq : r q = p := by simp [r, hqC]
  have hrt : r t = t := by simp [r, htC, htR]
  have hrz : r z = z := by simp [r, hzC, hzR]
  have hrS : ∀ x ∈ S, r x = root x := by
    intro x hx
    obtain ⟨_, hc, hr, hz'⟩ := (hSm x).mp hx
    simp [r, hc, hr, hz']
  have hMp : M p = C := by simp [M]
  have hMt : M t = R := by simp [M, hpt.symm]
  have hMz : M z = {z} := by simp [M, hpz'.symm, htz.symm]
  have hMU : ∀ i ∈ U, M i = E i := by
    intro i hi
    have h₁ : i ≠ p := fun e => hpU (e ▸ hi)
    have h₂ : i ≠ t := fun e => htU (e ▸ hi)
    have h₃ : i ≠ z := fun e => hzU (e ▸ hi)
    simp [M, h₁, h₂, h₃]
  have hrootK : ∀ x, root x ∈ U → root x ∈ K := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hx, hrootEq x (root x) (hrootE x hx)⟩)
  have hrK : ∀ x ∈ T, r x ∈ K := by
    intro x hx
    rcases hTcases x hx with hu | rfl | rfl | rfl | rfl
    · rw [hrS x (hUS hu)]
      exact hrootK x (Finset.mem_inter.mp (hrootU x hu)).1
    · simpa only [hrp] using hKp
    · simpa only [hrq] using hKp
    · simpa only [hrz] using hKz
    · simpa only [hrt] using hKt
  have hrfix : ∀ i ∈ K, r i = i := by
    intro i hi
    rcases hKcases i hi with rfl | rfl | rfl | hi
    · exact hrp
    · exact hrt
    · exact hrz
    · exact (hrS i (hUS hi.1)).trans hi.2
  have hMlabel : ∀ i ∈ K, ∀ x ∈ M i, r x = i := by
    intro i hi x hx
    rcases hKcases i hi with rfl | rfl | rfl | hi
    · rw [hMp] at hx
      simp [r, hx]
    · rw [hMt] at hx
      simp [r, (Finset.mem_sdiff.mp (hRb x hx).1).2, hx]
    · rw [hMz, Finset.mem_singleton] at hx
      exact (congrArg r hx).trans hrz
    · rw [hMU i hi.1] at hx
      exact (hrS x ((tradeComponent_mem G S i x).mp hx).finish).trans
        ((hrootEq i x hx).trans hi.2)
  have hown : ∀ x ∈ T, x ∈ M (r x) := by
    intro x hx
    rcases hTcases x hx with hu | rfl | rfl | rfl | rfl
    · obtain ⟨hi, he⟩ := Finset.mem_inter.mp (hrootU x hu)
      rw [hrS x (hUS hu), hMU _ hi]
      change x ∈ tradeComponent G S (root x)
      rw [tradeComponent_eq G S he]
      exact (tradeComponent_mem G S x x).mpr (.refl (hUS hu))
    · simpa only [hrp, hMp] using hpC
    · simpa only [hrq, hMp] using hqC
    · simp [hrz, hMz]
    · simpa only [hrt, hMt] using htR
  have hMD : ∀ i ∈ K, M i ⊆ D := by
    intro i hi x hx
    rcases hKcases i hi with rfl | rfl | rfl | hi
    · rw [hMp] at hx
      exact (hCb x hx).1
    · rw [hMt] at hx
      exact (Finset.mem_sdiff.mp (hRb x hx).1).1
    · rw [hMz, Finset.mem_singleton] at hx
      rw [hx]
      exact hTD hzT
    · rw [hMU i hi.1] at hx
      exact ((hSm x).mp ((tradeComponent_mem G S i x).mp hx).finish).1
  have hMwalk : ∀ i ∈ K, ∀ x ∈ M i, ∀ y ∈ M i,
      Within G.graph (fun v => v ∈ M i) x y := by
    intro i hi x hx y hy
    rcases hKcases i hi with rfl | rfl | rfl | hi
    · rw [hMp] at hx hy ⊢
      exact (tradeCarrier_walk ((hCm x).mp hx) ((hCm y).mp hy)).mono
        (fun v hv => (hCm v).mpr hv)
    · rw [hMt] at hx hy ⊢
      exact (tradeCarrier_walk ((hRm x).mp hx) ((hRm y).mp hy)).mono
        (fun v hv => (hRm v).mpr hv)
    · rw [hMz] at hx hy ⊢
      have e : x = y := (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
      rw [← e]
      exact .refl hx
    · rw [hMU i hi.1] at hx hy ⊢
      exact (tradeCarrier_walk ((tradeComponent_mem G S i x).mp hx)
        ((tradeComponent_mem G S i y).mp hy)).mono
        (fun v hv => (tradeComponent_mem G S i v).mpr hv)
  have hST : ∀ x ∈ T, x ∈ S → x ∈ U := by
    intro x hx hs
    obtain ⟨_, hc', hr', hz'⟩ := (hSm x).mp hs
    rcases hTcases x hx with hu | rfl | rfl | rfl | rfl
    · exact hu
    · exact (hc' hpC).elim
    · exact (hc' hqC).elim
    · exact (hz' rfl).elim
    · exact (hr' htR).elim
  have hMcolour : ∀ i ∈ K, ∀ x ∈ M i ∩ T, g x = g i := by
    intro i hi x hx
    obtain ⟨hxM, hxT⟩ := Finset.mem_inter.mp hx
    rcases hKcases i hi with rfl | rfl | rfl | hi
    · rw [hMp] at hxM
      exact ((hCb x hxM).2.resolve_right (hT4 x hxT)).trans hp.symm
    · rw [hMt] at hxM
      exact ((hRb x hxM).2.resolve_right (hT4 x hxT)).trans ht.symm
    · rw [hMz] at hxM
      exact congrArg g (Finset.mem_singleton.mp hxM)
    · rw [hMU i hi.1] at hxM
      exact (hU x (hST x hxT ((tradeComponent_mem G S i x).mp hxM).finish)).trans
        (hU i hi.1).symm
  have hABT : Disjoint A (B ∪ T) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (Finset.disjoint_left.mp hsep.1) hx hy
    · exact ((hcut x).mp hy).1 hx
  have hBT : Disjoint B T := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => ((hcut x).mp hy).2 hx
  obtain ⟨k, hkproper, hksame, hkedge⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T K r M hcrit hABT hBT hA hKT hrK hrfix
      (fun i hi => ⟨hMD i hi, fun x hx =>
        ⟨hMlabel i hi x, fun e => by rw [← e]; exact hown x hx⟩, hMwalk i hi, by
          intro x hx y hy _ e
          exact hg x (hTD (Finset.mem_inter.mp hx).2)
            y (hTD (Finset.mem_inter.mp hy).2) e
            ((hMcolour i hi x hx).trans (hMcolour i hi y hy).symm)⟩)
      (fun i hi j hj hne => Finset.disjoint_left.mpr fun x hx hy =>
        hne ((hMlabel i hi x hx).symm.trans (hMlabel j hj x hy)))
  have hcontact : ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
      (∃ x ∈ M i, ∃ y ∈ M j, G.graph.Adj x y) → k i ≠ k j := by
    intro i hi j hj hne he
    exact hkedge i (hKT hi) j (hKT hj)
      (by simpa only [hrfix i hi, hrfix j hj] using hne)
      (by simpa only [hrfix i hi, hrfix j hj] using he)
  have hkq : k q = k p := hksame q hqT p hpT (hrq.trans hrp.symm)
  have hkr : ∀ x ∈ T, k x = k (r x) := by
    intro x hx
    exact hksame x hx (r x) (hKT (hrK x hx)) (hrfix (r x) (hrK x hx)).symm
  have hkpz : k p ≠ k z := hcontact p hKp z hKz hpz'
    ⟨p, by simpa only [hMp] using hpC, z, by simp [hMz], hpz⟩
  have hkpt : k p ≠ k t := hcontact p hKp t hKt hpt (by
    simpa only [hMp, hMt] using hCR)
  have hno : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.notColorable
    | exact hcrit.not_colorable
    | unfold SevenColour.CriticalAt at hcrit
      aesop
  have hforbid : ∀ d, proper d →
      (∀ x ∈ T, ∀ y ∈ T, (d x = d y ↔ k x = k y)) → False := by
    intro d hd he
    apply hno
    have hnotB : ∀ x, x ∉ B → x ∈ D := by
      intro x hx
      by_cases ha : x ∈ A
      · exact Finset.mem_union_left T ha
      · exact hTD ((hcut x).mpr ⟨ha, hx⟩)
    have hnotA : ∀ x, x ∉ A → x ∈ B ∪ T := by
      intro x hx
      by_cases hb : x ∈ B
      · exact Finset.mem_union_left T hb
      · exact Finset.mem_union_right B ((hcut x).mpr ⟨hx, hb⟩)
    exact PaperFour.Glue.partition_glue G 6 A B d k hsep
      (fun x hx y hy => hd x (hnotB x hx) y (hnotB y hy))
      (fun x hx y hy => hkproper x (hnotA x hx) y (hnotA y hy))
      (fun x hx hx' y hy hy' => he x ((hcut x).mpr ⟨hx,hx'⟩)
        y ((hcut y).mpr ⟨hy,hy'⟩))
  let b := if k z = k t then f else g
  have hbf : k z = k t → b = f := fun e => by simp only [b, if_pos e]
  have hbg : k z ≠ k t → b = g := fun e => by simp only [b, if_neg e]
  have hb : proper b := by
    by_cases e : k z = k t
    · rw [hbf e]
      exact hf
    · rw [hbg e]
      exact hg
  have hstable : ∀ x ∈ D, g x ≠ 2 → g x ≠ 3 → b x = g x := by
    intro x hx h₂ h₃
    by_cases e : k z = k t
    · rw [hbf e]
      rcases hrel x hx with he | he
      · exact he
      · exact he.trans (Equiv.swap_apply_of_ne_of_ne h₂ h₃)
    · rw [hbg e]
  have hbp : b p = 1 :=
    (hstable p (hTD hpT) (by simp [hp]) (by simp [hp])).trans hp
  have hbq : b q = 1 :=
    (hstable q (hTD hqT) (by simp [hq]) (by simp [hq])).trans hq
  have hbc : ∀ x ∈ C, b x = 1 ∨ b x = 4 := by
    intro x hx
    obtain ⟨hd, hc⟩ := hCb x hx
    rcases hc with he | he
    · exact Or.inl ((hstable x hd (by simp [he]) (by simp [he])).trans he)
    · exact Or.inr ((hstable x hd (by simp [he]) (by simp [he])).trans he)
  have hbr : ∀ x ∈ R, (b x = 2 ∧ k z = k t) ∨ b x = 3 ∨ b x = 4 := by
    intro x hx
    obtain ⟨hd, hc⟩ := hRb x hx
    rcases hc with he | he
    · by_cases hzkt : k z = k t
      · rw [hbf hzkt]
        rcases hrel x (Finset.mem_sdiff.mp hd).1 with hf' | hf'
        · exact Or.inr (Or.inl (hf'.trans he))
        · refine Or.inl ⟨?_, hzkt⟩
          rw [hf', he]
          decide
      · rw [hbg hzkt]
        exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ((hstable x (Finset.mem_sdiff.mp hd).1
        (by simp [he]) (by simp [he])).trans he))
  have hbz : b z = 2 := by
    by_cases e : k z = k t
    · rw [hbf e]
      exact hfz
    · rw [hbg e]
      exact hz
  have hbt : b t = if k z = k t then 2 else 3 := by
    by_cases e : k z = k t
    · rw [hbf e, if_pos e]
      exact hft
    · rw [hbg e, if_neg e]
      exact ht
  have hbU : ∀ x ∈ U, b x = 0 := by
    intro x hx
    exact (hstable x (hTD (hUT hx)) (by simp [hU x hx]) (by simp [hU x hx])).trans (hU x hx)
  have houtS : ∀ y ∈ D, y ∉ S → y ∈ C ∨ y ∈ R ∨ y = z := by
    intro y hy hs
    by_cases hyC : y ∈ C
    · exact Or.inl hyC
    by_cases hyR : y ∈ R
    · exact Or.inr (Or.inl hyR)
    by_cases hyz : y = z
    · exact Or.inr (Or.inr hyz)
    exact False.elim (hs ((hSm y).mpr ⟨hy, hyC, hyR, hyz⟩))
  have hbout : ∀ y ∈ D, y ∉ S → b y ≠ 0 ∧ b y ≠ 5 := by
    intro y hy hs
    rcases houtS y hy hs with hc | hr | rfl
    · rcases hbc y hc with he | he <;> rw [he] <;> decide
    · rcases hbr y hr with ⟨he, _⟩ | he | he <;> rw [he] <;> decide
    · rw [hbz]
      decide
  let L : Finset (Fin 6) := {k p, k z, k t}
  let H := (U.image k) \ L
  let m := tradePick (k p) H
  let code := fun a : Fin 6 =>
    if a = k p then (1 : Fin 6) else if a = k z then 2 else
      if a = k t then 3 else if a = m then 0 else 5
  have hcode : ∀ a, (code a = 1 ↔ a = k p) ∧
      (code a = 2 ↔ a = k z) ∧
      (code a = 3 ↔ a = k t ∧ k z ≠ k t) ∧ code a ≠ 4 := by
    intro a
    by_cases e₁ : a = k p
    · have n₂ : a ≠ k z := fun e => hkpz (e₁.symm.trans e)
      have n₃ : a ≠ k t := fun e => hkpt (e₁.symm.trans e)
      have v : code a = 1 := by simp only [code, if_pos e₁]
      rw [v]
      refine ⟨⟨fun _ => e₁, fun _ => rfl⟩,
        ⟨fun h => False.elim ((by decide : (1 : Fin 6) ≠ 2) h), fun h => False.elim (n₂ h)⟩,
        ⟨fun h => False.elim ((by decide : (1 : Fin 6) ≠ 3) h), fun h => False.elim (n₃ h.1)⟩,
        by decide⟩
    · by_cases e₂ : a = k z
      · have n₃ : ¬ (a = k t ∧ k z ≠ k t) :=
          fun ⟨e, ne⟩ => ne (e₂.symm.trans e)
        have v : code a = 2 := by simp only [code, if_neg e₁, if_pos e₂]
        rw [v]
        refine ⟨⟨fun h => False.elim ((by decide : (2 : Fin 6) ≠ 1) h), fun h => False.elim (e₁ h)⟩,
          ⟨fun _ => e₂, fun _ => rfl⟩,
          ⟨fun h => False.elim ((by decide : (2 : Fin 6) ≠ 3) h), fun h => False.elim (n₃ h)⟩,
          by decide⟩
      · by_cases e₃ : a = k t
        · have nzt : k z ≠ k t := fun e => e₂ (e₃.trans e.symm)
          have v : code a = 3 := by simp only [code, if_neg e₁, if_neg e₂, if_pos e₃]
          rw [v]
          refine ⟨⟨fun h => False.elim ((by decide : (3 : Fin 6) ≠ 1) h), fun h => False.elim (e₁ h)⟩,
            ⟨fun h => False.elim ((by decide : (3 : Fin 6) ≠ 2) h), fun h => False.elim (e₂ h)⟩,
            ⟨fun _ => ⟨e₃, nzt⟩, fun _ => rfl⟩,
            by decide⟩
        · by_cases e₄ : a = m
          · have v : code a = 0 := by
              simp only [code, if_neg e₁, if_neg e₂, if_neg e₃, if_pos e₄]
            rw [v]
            refine ⟨⟨fun h => False.elim ((by decide : (0 : Fin 6) ≠ 1) h), fun h => False.elim (e₁ h)⟩,
              ⟨fun h => False.elim ((by decide : (0 : Fin 6) ≠ 2) h), fun h => False.elim (e₂ h)⟩,
              ⟨fun h => False.elim ((by decide : (0 : Fin 6) ≠ 3) h), fun h => False.elim (e₃ h.1)⟩,
              by decide⟩
          · have v : code a = 5 := by
              simp only [code, if_neg e₁, if_neg e₂, if_neg e₃, if_neg e₄]
            rw [v]
            refine ⟨⟨fun h => False.elim ((by decide : (5 : Fin 6) ≠ 1) h), fun h => False.elim (e₁ h)⟩,
              ⟨fun h => False.elim ((by decide : (5 : Fin 6) ≠ 2) h), fun h => False.elim (e₂ h)⟩,
              ⟨fun h => False.elim ((by decide : (5 : Fin 6) ≠ 3) h), fun h => False.elim (e₃ h.1)⟩,
              by decide⟩
  have hcardH : 3 ≤ H.card := by
    by_contra hlarge
    have hsmall : H.card ≤ 2 := by omega
    have hlast : ∀ a ∈ H, ∀ c ∈ H, a ≠ m → c ≠ m → a = c := by
      intro a ha c hc ham hcm
      by_contra hac
      have hm : m ∈ H := tradePick_mem (k p) H ⟨a, ha⟩
      have hs : ({a,c,m} : Finset (Fin 6)) ⊆ H := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hn' : ({a,c,m} : Finset (Fin 6)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hac, ham, hcm]
      have := Finset.card_le_card hs
      omega
    have hclass : ∀ x ∈ T, k x ∉ L → k x ∈ H := by
      intro x hx hnL
      refine Finset.mem_sdiff.mpr ⟨?_, hnL⟩
      rcases hTcases x hx with hu | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨x, hu, rfl⟩
      · exact (hnL (by simp [L])).elim
      · exact (hnL (by simp [L, hkq])).elim
      · exact (hnL (by simp [L])).elim
      · exact (hnL (by simp [L])).elim
    have hencode : ∀ x ∈ T, ∀ y ∈ T, code (k x) = code (k y) ↔ k x = k y := by
      intro x hx y hy
      refine ⟨?_, congrArg code⟩
      intro he
      have hagree : ∀ a : Fin 6, code (k x) = a ↔ code (k y) = a := fun a => by rw [he]
      have e₁ : k x = k p ↔ k y = k p :=
        (hcode _).1.symm.trans ((hagree 1).trans (hcode _).1)
      have e₂ : k x = k z ↔ k y = k z :=
        (hcode _).2.1.symm.trans ((hagree 2).trans (hcode _).2.1)
      have e₃ : k x = k t ∧ k z ≠ k t ↔ k y = k t ∧ k z ≠ k t :=
        (hcode _).2.2.1.symm.trans ((hagree 3).trans (hcode _).2.2.1)
      by_cases hx₁ : k x = k p
      · exact hx₁.trans (e₁.mp hx₁).symm
      by_cases hx₂ : k x = k z
      · exact hx₂.trans (e₂.mp hx₂).symm
      by_cases hx₃ : k x = k t
      · have hnzt : k z ≠ k t := fun e => hx₂ (hx₃.trans e.symm)
        exact hx₃.trans (e₃.mp ⟨hx₃, hnzt⟩).1.symm
      have hy₁ : k y ≠ k p := fun h => hx₁ (e₁.mpr h)
      have hy₂ : k y ≠ k z := fun h => hx₂ (e₂.mpr h)
      have hy₃ : k y ≠ k t := by
        intro h
        have hnzt : k z ≠ k t := fun e => hy₂ (h.trans e.symm)
        exact hx₃ (e₃.mpr ⟨h, hnzt⟩).1
      have hxH := hclass x hx (by simp [L, hx₁, hx₂, hx₃])
      have hyH := hclass y hy (by simp [L, hy₁, hy₂, hy₃])
      simp only [code, if_neg hx₁, if_neg hx₂, if_neg hx₃,
        if_neg hy₁, if_neg hy₂, if_neg hy₃] at he
      by_cases hxm : k x = m <;> by_cases hym : k y = m
      · exact hxm.trans hym.symm
      · rw [if_pos hxm, if_neg hym] at he
        exact False.elim ((by decide : (0 : Fin 6) ≠ 5) he)
      · rw [if_neg hxm, if_pos hym] at he
        exact False.elim ((by decide : (5 : Fin 6) ≠ 0) he)
      · exact hlast _ hxH _ hyH hxm hym
    let j := fun x => if root x ∈ U then code (k (root x)) else 0
    let d := tradeSwap G S b 0 j
    have hd : proper d := tradeSwap_proper G D S b 0 j hb
      (fun x hx y hy e => by simp only [j, hrootAdj x hx y hy e]) (by
      intro x hx y hy hys e
      refine ⟨(hbout y hy hys).1, ?_⟩
      by_cases hu : root x ∈ U
      · have hxi : x ∈ M (root x) := by
          rw [hMU _ hu]
          change x ∈ tradeComponent G S (root x)
          rw [tradeComponent_eq G S (hrootE x hu)]
          exact (tradeComponent_mem G S x x).mpr (.refl hx)
        have hmiss : ∀ i ∈ K, y ∈ M i → root x ≠ i → k (root x) ≠ k i :=
          fun i hi' hy' hn' => hcontact _ (hrootK x hu) i hi' hn' ⟨x, hxi, y, hy', e⟩
        have h₁ : y ∈ C → k (root x) ≠ k p := fun hc =>
          hmiss p hKp (by simpa only [hMp] using hc) (fun h => hpU (h ▸ hu))
        have h₂ : y ∈ R → k (root x) ≠ k t := fun hr =>
          hmiss t hKt (by simpa only [hMt] using hr) (fun h => htU (h ▸ hu))
        have h₃ : y = z → k (root x) ≠ k z := fun he =>
          hmiss z hKz (by simpa only [hMz, Finset.mem_singleton] using he)
            (fun h => hzU (h ▸ hu))
        simp only [j, if_pos hu]
        intro he
        rcases houtS y hy hys with hc | hr | hz'
        · rcases hbc y hc with hb' | hb'
          · exact h₁ hc ((hcode _).1.mp (he.symm.trans hb'))
          · exact (hcode _).2.2.2 (he.symm.trans hb')
        · rcases hbr y hr with ⟨hb', hzkt⟩ | hb' | hb'
          · exact h₂ hr (((hcode _).2.1.mp (he.symm.trans hb')).trans hzkt)
          · exact h₂ hr ((hcode _).2.2.1.mp (he.symm.trans hb')).1
          · exact (hcode _).2.2.2 (he.symm.trans hb')
        · have hb' : b y = 2 := by rw [hz', hbz]
          exact h₃ hz' ((hcode _).2.1.mp (he.symm.trans hb'))
      · simpa only [j, if_neg hu] using (hbout y hy hys).1)
    have hdcode : ∀ x ∈ T, d x = code (k x) := by
      intro x hx
      rcases hTcases x hx with hu | hxp | hxq | hxz | hxt
      · have hru := (Finset.mem_inter.mp (hrootU x hu)).1
        have he : k x = k (root x) := (hkr x hx).trans (congrArg k (hrS x (hUS hu)))
        simp [d, tradeSwap, hUS hu, hbU x hu, j, hru, he]
      · rw [hxp]
        have hns : p ∉ S := fun h => ((hSm p).mp h).2.1 hpC
        simp only [d, tradeSwap, if_neg hns, hbp]
        exact ((hcode (k p)).1.mpr rfl).symm
      · rw [hxq]
        have hns : q ∉ S := fun h => ((hSm q).mp h).2.1 hqC
        simp only [d, tradeSwap, if_neg hns, hbq]
        exact ((hcode (k q)).1.mpr hkq).symm
      · rw [hxz]
        have hns : z ∉ S := fun h => ((hSm z).mp h).2.2.2 rfl
        simp only [d, tradeSwap, if_neg hns, hbz]
        exact ((hcode (k z)).2.1.mpr rfl).symm
      · rw [hxt]
        have hns : t ∉ S := fun h => ((hSm t).mp h).2.2.1 htR
        simp only [d, tradeSwap, if_neg hns, hbt]
        by_cases he : k z = k t
        · rw [if_pos he]
          exact ((hcode (k t)).2.1.mpr he.symm).symm
        · rw [if_neg he]
          exact ((hcode (k t)).2.2.1.mpr ⟨rfl, he⟩).symm
    exact hforbid d hd (fun x hx y hy => by
      rw [hdcode x hx, hdcode y hy]
      exact hencode x hx y hy)
  have hHI : H ⊆ U.image k := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have himage : (U.image k).card = 3 := by
    have ha := Finset.card_le_card hHI
    have hb' : (U.image k).card ≤ U.card := by
      first | exact Finset.card_image_le | apply Finset.card_image_le
    omega
  have hHeq : H = U.image k :=
    Finset.eq_of_subset_of_card_le hHI (by omega)
  have hkfresh : ∀ x ∈ U, k x ∉ L := by
    intro x hx
    have hh : k x ∈ H := by
      rw [hHeq]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    exact (Finset.mem_sdiff.mp hh).2
  have hkInj : Set.InjOn k (↑U : Set (Fin G.n)) := by
    first
    | exact Finset.card_image_iff.mp (himage.trans hcard.symm)
    | intro x hx y hy he
      by_contra hxy
      have hsub : U.image k ⊆ (U.erase y).image k := by
        intro a ha
        obtain ⟨i, hi, e⟩ := Finset.mem_image.mp ha
        by_cases hiy : i = y
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxy, hx⟩,
            he.trans ((congrArg k hiy).symm.trans e)⟩
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hiy, hi⟩, e⟩
      have ha := Finset.card_le_card hsub
      have hb' : ((U.erase y).image k).card ≤ (U.erase y).card := by
        first | exact Finset.card_image_le | apply Finset.card_image_le
      have hc' := Finset.card_erase_of_mem (show y ∈ U from hy)
      omega
  have hrInj : ∀ x ∈ U, ∀ y ∈ U, root x = root y → x = y := by
    intro x hx y hy he
    apply hkInj hx hy
    have hx' := (hkr x (hUT hx)).trans (congrArg k (hrS x (hUS hx)))
    have hy' := (hkr y (hUT hy)).trans (congrArg k (hrS y (hUS hy)))
    exact hx'.trans ((congrArg k he).trans hy'.symm)
  intro u hu v hv
  let F := D.filter (fun x => g x = 0 ∨ g x = 4 ∨ g x = 5)
  have hUF : U ⊆ F := fun x hx => Finset.mem_filter.mpr ⟨hTD (hUT hx), Or.inl (hU x hx)⟩
  have hFgoal : ∀ x y, y ∈ tradeComponent G F x →
      Within G.graph (fun w => w ∈ D ∧ (g w = 0 ∨ g w = 4 ∨ g w = 5)) x y :=
    fun x y hy => ((tradeComponent_mem G F x y).mp hy).mono
      (fun _ hw => Finset.mem_filter.mp hw)
  by_contra hbad
  have huvF : v ∉ tradeComponent G F u := fun h => hbad (hFgoal u v h)
  have huv : u ≠ v := by
    intro e
    apply huvF
    rw [← e]
    exact (tradeComponent_mem G F u u).mpr (.refl (hUF hu))
  have hthird : ∃ w ∈ U, w ≠ u ∧ w ≠ v := by
    by_contra hn'
    have hs : U ⊆ ({u,v} : Finset (Fin G.n)) := by
      intro x hx
      by_contra h
      exact hn' ⟨x, hx, by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h⟩
    have hs' := Finset.card_le_card hs
    have hc' : ({u,v} : Finset (Fin G.n)).card = 2 := by
      simp [Finset.card_insert_of_notMem, huv]
    omega
  obtain ⟨w, hw, hwu, hwv⟩ := hthird
  have hUe : U = {w,u,v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp [hcard, Finset.card_insert_of_notMem, hwu, hwv, huv]
  obtain ⟨s, l, hs, hl, hsl, hsingle⟩ :
      ∃ s l, s ∈ U ∧ l ∈ U ∧ s ≠ l ∧
        ∀ x ∈ U, x ∈ tradeComponent G F s → x = s := by
    by_cases he : w ∈ tradeComponent G F u
    · refine ⟨v, u, hv, hu, huv.symm, ?_⟩
      intro x hx h
      rw [hUe] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxw | hxu | hxv
      · rw [hxw] at h
        exact (huvF ((tradeComponent_mem G F u v).mpr
          (((tradeComponent_mem G F u w).mp he).trans
            ((tradeComponent_mem G F v w).mp h).reverse))).elim
      · rw [hxu] at h
        exact (huvF ((tradeComponent_mem G F u v).mpr
          ((tradeComponent_mem G F v u).mp h).reverse)).elim
      · exact hxv
    · refine ⟨u, v, hu, hv, huv, ?_⟩
      intro x hx h
      rw [hUe] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxw | hxu | hxv
      · rw [hxw] at h
        exact (he h).elim
      · exact hxu
      · rw [hxv] at h
        exact (huvF h).elim
  let P := tradeComponent G F s
  let j := fun x => if root x = root l then (5 : Fin 6) else 0
  let d := tradeSwap G S b 0 j
  have hd : proper d := tradeSwap_proper G D S b 0 j hb
    (fun x hx y hy e => by simp only [j, hrootAdj x hx y hy e]) (by
      intro x hx y hy hn e
      obtain ⟨h₀, h₅⟩ := hbout y hy hn
      refine ⟨h₀, ?_⟩
      dsimp only [j]
      split <;> assumption)
  have hdU : ∀ x ∈ U, d x = if x = l then 5 else 0 := by
    intro x hx
    by_cases he : x = l
    · rw [he]
      simp [d, tradeSwap, hUS hl, hbU l hl, j]
    · have hr : root x ≠ root l := fun h => he (hrInj x hx l hl h)
      simp [d, tradeSwap, hUS hx, hbU x hx, j, he, hr]
  have hdfresh : ∀ x ∈ D, d x = 0 ∨ d x = 4 ∨ d x = 5 → x ∈ F := by
    intro x hx hd'
    have hb' : b x = 0 ∨ b x = 4 ∨ b x = 5 := by
      by_contra hbfresh
      have h₀ : b x ≠ 0 := fun h => hbfresh (Or.inl h)
      have h₅ : b x ≠ 5 := fun h => hbfresh (Or.inr (Or.inr h))
      have he : d x = b x := by
        by_cases hxs : x ∈ S
        · by_cases hjx : root x = root l
          · simp [d, tradeSwap, hxs, j, hjx, Equiv.swap_apply_of_ne_of_ne h₀ h₅]
          · simp [d, tradeSwap, hxs, j, hjx]
        · simp [d, tradeSwap, hxs]
      rw [he] at hd'
      exact hbfresh hd'
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    have ha : ∀ a : Fin 6, Equiv.swap (2 : Fin 6) 3 a = a →
        b x = a → g x = a := by
      intro a hfix he
      by_cases hzt : k z = k t
      · rw [hbf hzt] at he
        rcases hrel x hx with h | h
        · exact h.symm.trans he
        · exact (Equiv.swap (2 : Fin 6) 3).injective
            (h.symm.trans (he.trans hfix.symm))
      · rw [hbg hzt] at he
        exact he
    rcases hb' with h | h | h
    · exact Or.inl (ha 0 (by decide) h)
    · exact Or.inr (Or.inl (ha 4 (by decide) h))
    · exact Or.inr (Or.inr (ha 5 (by decide) h))
  let c := tradeSwap G P d 0 (fun _ => 4)
  have hc : proper c := tradeSwap_proper G D P d 0 (fun _ => 4) hd
    (fun _ _ _ _ _ => rfl) (by
      intro x hx y hy hn e
      have hnf : y ∉ F := fun hyF => hn ((tradeComponent_mem G F s y).mpr
        (.step ((tradeComponent_mem G F s x).mp hx) e hyF))
      exact ⟨fun h => hnf (hdfresh y hy (Or.inl h)),
        fun h => hnf (hdfresh y hy (Or.inr (Or.inl h)))⟩)
  have hcU : ∀ x ∈ U, c x = if x = s then 4 else if x = l then 5 else 0 := by
    intro x hx
    by_cases he : x = s
    · rw [he]
      have hsP : s ∈ P := (tradeComponent_mem G F s s).mpr (.refl (hUF hs))
      simp [c, tradeSwap, hsP, hdU s hs, hsl]
    · have hnP : x ∉ P := fun hh => he (hsingle x hx hh)
      simp [c, tradeSwap, hnP, hdU x hx, he]
  have hcInj : ∀ x ∈ U, ∀ y ∈ U, c x = c y ↔ k x = k y := by
    intro x hx y hy
    refine ⟨?_, fun e => congrArg c (hkInj hx hy e)⟩
    intro he
    have ht4 : ∀ a ∈ U, c a = 4 ↔ a = s := by
      intro a ha
      rw [hcU a ha]
      by_cases e₁ : a = s
      · rw [if_pos e₁]
        exact ⟨fun _ => e₁, fun _ => rfl⟩
      · rw [if_neg e₁]
        by_cases e₂ : a = l
        · rw [if_pos e₂]
          exact ⟨fun e => ((by decide : (5 : Fin 6) ≠ 4) e).elim, fun e => (e₁ e).elim⟩
        · rw [if_neg e₂]
          exact ⟨fun e => ((by decide : (0 : Fin 6) ≠ 4) e).elim, fun e => (e₁ e).elim⟩
    have ht5 : ∀ a ∈ U, c a = 5 ↔ a = l := by
      intro a ha
      rw [hcU a ha]
      by_cases e₁ : a = s
      · rw [if_pos e₁]
        exact ⟨fun e => ((by decide : (4 : Fin 6) ≠ 5) e).elim,
          fun e => (hsl (e₁.symm.trans e)).elim⟩
      · rw [if_neg e₁]
        by_cases e₂ : a = l
        · rw [if_pos e₂]
          exact ⟨fun _ => e₂, fun _ => rfl⟩
        · rw [if_neg e₂]
          exact ⟨fun e => ((by decide : (0 : Fin 6) ≠ 5) e).elim, fun e => (e₂ e).elim⟩
    have es : x = s ↔ y = s := by rw [← ht4 x hx, ← ht4 y hy, he]
    have el : x = l ↔ y = l := by rw [← ht5 x hx, ← ht5 y hy, he]
    by_cases hxs : x = s
    · exact congrArg k (hxs.trans (es.mp hxs).symm)
    by_cases hxl : x = l
    · exact congrArg k (hxl.trans (el.mp hxl).symm)
    have hys : y ≠ s := fun h => hxs (es.mpr h)
    have hyl : y ≠ l := fun h => hxl (el.mpr h)
    suffices hxy : x = y by exact congrArg k hxy
    by_contra hxy
    have hsub : ({s,l,x,y} : Finset (Fin G.n)) ⊆ U := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    have hfour : ({s,l,x,y} : Finset (Fin G.n)).card = 4 := by
      simp [Finset.card_insert_of_notMem, hsl, Ne.symm hxs, Ne.symm hys, Ne.symm hxl, Ne.symm hyl, hxy]
    have := Finset.card_le_card hsub
    omega
  have hfixed : ∀ x ∈ T, x ∉ U → c x = b x := by
    intro x hx hxu
    have hnS : x ∉ S := fun h => hxu (hST x hx h)
    have hnP : x ∉ P := by
      intro h
      have hxf : g x = 0 ∨ g x = 4 ∨ g x = 5 :=
        (Finset.mem_filter.mp ((tradeComponent_mem G F s x).mp h).finish).2
      rcases hTcases x hx with hu' | rfl | rfl | rfl | rfl
      · exact hxu hu'
      · rw [hp] at hxf
        exact (by decide : ¬ ((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 4 ∨ (1 : Fin 6) = 5)) hxf
      · rw [hq] at hxf
        exact (by decide : ¬ ((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 4 ∨ (1 : Fin 6) = 5)) hxf
      · rw [hz] at hxf
        exact (by decide : ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5)) hxf
      · rw [ht] at hxf
        exact (by decide : ¬ ((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5)) hxf
    simp [c, d, tradeSwap, hnS, hnP]
  have hqU : q ∉ U := fun h => by simpa [hq] using hU q h
  have hcp := (hfixed p hpT hpU).trans hbp
  have hcq := (hfixed q hqT hqU).trans hbq
  have hcz := (hfixed z hzT hzU).trans hbz
  have hct := (hfixed t htT htU).trans hbt
  have hcfresh : ∀ x ∈ U, c x ≠ 1 ∧ c x ≠ 2 ∧ c x ≠ 3 := by
    intro x hx
    rw [hcU x hx]
    split_ifs <;> decide
  have hknot : ∀ x ∈ U, k x ≠ k p ∧ k x ≠ k z ∧ k x ≠ k t := by
    intro x hx
    simpa only [L, Finset.mem_insert, Finset.mem_singleton, not_or] using hkfresh x hx
  have hmixed : ∀ x ∈ U, ∀ y ∈ T, y ∉ U → (c x = c y ↔ k x = k y) := by
    intro x hx y hy hn'
    obtain ⟨hc₁, hc₂, hc₃⟩ := hcfresh x hx
    obtain ⟨hk₁, hk₂, hk₃⟩ := hknot x hx
    rcases hTcases y hy with hyu | rfl | rfl | rfl | hyt
    · exact (hn' hyu).elim
    · simp [hcp, hc₁, hk₁]
    · simp [hcq, hkq, hc₁, hk₁]
    · simp [hcz, hc₂, hk₂]
    · rw [hyt]
      by_cases he : k z = k t
      · have hkt' : k x ≠ k t := fun e => hk₂ (e.trans he.symm)
        have hct' : c t = 2 := hct.trans (if_pos he)
        exact ⟨fun e => False.elim (hc₂ (e.trans hct')), fun e => False.elim (hkt' e)⟩
      · have hct' : c t = 3 := hct.trans (if_neg he)
        exact ⟨fun e => False.elim (hc₃ (e.trans hct')), fun e => False.elim (hk₃ e)⟩
  have htag : ∀ x ∈ T, x ∉ U → c x = code (k x) := by
    intro x hx hxu
    rcases hTcases x hx with hu' | rfl | rfl | rfl | hxt
    · exact (hxu hu').elim
    · exact hcp.trans ((hcode _).1.mpr rfl).symm
    · exact hcq.trans ((hcode _).1.mpr hkq).symm
    · exact hcz.trans ((hcode _).2.1.mpr rfl).symm
    · rw [hxt]
      by_cases he : k z = k t
      · exact hct.trans ((if_pos he).trans ((hcode _).2.1.mpr he.symm).symm)
      · exact hct.trans ((if_neg he).trans ((hcode _).2.2.1.mpr ⟨rfl, he⟩).symm)
  have htagInj : ∀ x ∈ T, x ∉ U → ∀ y ∈ T, y ∉ U →
      (c x = c y ↔ k x = k y) := by
    intro x hx hxu y hy hyu
    rw [htag x hx hxu, htag y hy hyu]
    refine ⟨?_, congrArg code⟩
    intro e
    have hP : k x = k p ↔ k y = k p := by
      rw [← (hcode (k x)).1, ← (hcode (k y)).1, e]
    have hZ : k x = k z ↔ k y = k z := by
      rw [← (hcode (k x)).2.1, ← (hcode (k y)).2.1, e]
    rcases hTcases x hx with hu' | rfl | rfl | rfl | hxt
    · exact (hxu hu').elim
    · exact (hP.mp rfl).symm
    · exact hkq.trans (hP.mp hkq).symm
    · exact (hZ.mp rfl).symm
    · rw [hxt] at hZ e ⊢
      by_cases he : k z = k t
      · exact he.symm.trans (hZ.mp he.symm).symm
      · have h₃ := (hcode (k t)).2.2.1.mpr ⟨rfl, he⟩
        exact ((hcode (k y)).2.2.1.mp (e.symm.trans h₃)).1.symm
  apply hforbid c hc
  intro x hx y hy
  by_cases hxu : x ∈ U
  · by_cases hyu : y ∈ U
    · exact hcInj x hxu y hyu
    · exact hmixed x hxu y hy hyu
  · by_cases hyu : y ∈ U
    · exact eq_comm.trans ((hmixed y hyu x hx hxu).trans eq_comm)
    · exact htagInj x hx hxu y hy hyu

end PaperFour.OneEdgeTradeFreshCarrierFromContactQuotient

#print axioms PaperFour.OneEdgeTradeFreshCarrierFromContactQuotient.one_edge_trade_fresh_carrier_from_contact_quotient
