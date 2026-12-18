import PaperFour.FixedContract
import PaperFour.Glue
import PaperFour.FirstExit
import PaperFour.StarWithin

namespace PaperFour.SeparatorTerminalLinkageClose
open C21 C21.Graph Finset
open scoped Classical
private def linkageConnected (G : Graph) (X : Finset (Fin G.n)) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b

private def linkageTouches (G : Graph) (X Y : Finset (Fin G.n)) : Prop :=
  ∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b

private theorem linkageGrow (G : Graph) (E X Y : Finset (Fin G.n))
    {x y : Fin G.n} (hx : x ∈ X) (hy : y ∈ Y)
    (hXY : Disjoint X Y) (hX : linkageConnected G X)
    (hp : Within G.graph (fun w => w ∈ E) x y) :
    ∃ W, X ⊆ W ∧ W ⊆ X ∪ E ∧ Disjoint W Y ∧
      linkageConnected G W ∧ linkageTouches G W Y := by
  let Good (b : Fin G.n) : Prop :=
    ∃ W, X ⊆ W ∧ W ⊆ X ∪ E ∧ Disjoint W Y ∧
      linkageConnected G W ∧ (b ∈ W ∨ linkageTouches G W Y)
  have hstart : Good x :=
    ⟨X, fun _ ha => ha, fun _ ha => Finset.mem_union.mpr (Or.inl ha),
      hXY, hX, Or.inl hx⟩
  have hstep {b d : Fin G.n} (e : G.graph.Adj b d) (hd : d ∈ E)
      (ih : Good b) : Good d := by
    obtain ⟨W, hXW, hWE, hWY, hW, hb | hhit⟩ := ih
    · by_cases hdY : d ∈ Y
      · exact ⟨W, hXW, hWE, hWY, hW, Or.inr ⟨b, hb, d, hdY, e⟩⟩
      · have hins : W ⊆ insert d W :=
          fun _ ha => Finset.mem_insert.mpr (Or.inr ha)
        have hreach : ∀ a ∈ insert d W,
            Within G.graph (fun w => w ∈ insert d W) b a := by
          intro a ha
          rcases Finset.mem_insert.mp ha with had | haW
          · subst a
            exact .step (.refl (hins hb)) e (Finset.mem_insert_self _ _)
          · exact (hW b hb a haW).mono (fun _ hw => hins hw)
        refine ⟨insert d W, fun _ ha => hins (hXW ha), ?_, ?_, ?_,
          Or.inl (Finset.mem_insert_self _ _)⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with had | haW
          · subst a
            exact Finset.mem_union.mpr (Or.inr hd)
          · exact hWE haW
        · apply Finset.disjoint_left.mpr
          intro a ha haY
          rcases Finset.mem_insert.mp ha with had | haW
          · exact hdY (had ▸ haY)
          · exact Finset.disjoint_left.mp hWY haW haY
        · intro a ha b' hb'
          exact (hreach a ha).reverse.trans (hreach b' hb')
    · exact ⟨W, hXW, hWE, hWY, hW, Or.inr hhit⟩
  have hgood : Good y := by
    clear hy
    induction hp with
    | refl _ => exact hstart
    | step _ e hd ih => exact hstep e hd ih
  obtain ⟨W, hXW, hWE, hWY, hW, hw | hhit⟩ := hgood
  · exact (Finset.disjoint_left.mp hWY hw hy).elim
  · exact ⟨W, hXW, hWE, hWY, hW, hhit⟩

private theorem linkagePairingBags (G : Graph)
    (S F K L Mu Mv : Finset (Fin G.n)) (z t u v : Fin G.n)
    (hzt : z ≠ t) (hzL : z ∈ L) (htL : t ∈ L) (hu : u ∈ Mu) (hv : v ∈ Mv)
    (hut : G.graph.Adj u t) (hvz : G.graph.Adj v z)
    (hFS : F ⊆ S) (hKS : K ⊆ S) (hLS : L ⊆ S)
    (hFK : Disjoint F K) (hLM : Disjoint L (Mu ∪ Mv))
    (hcF : linkageConnected G F) (hcK : linkageConnected G K)
    (hcL : linkageConnected G L)
    (hcMu : linkageConnected G Mu) (hcMv : linkageConnected G Mv)
    (hpair : (z ∈ F ∧ t ∈ F ∧ Mu ∪ Mv ⊆ K) ∨
      (z ∈ F ∧ t ∈ K ∧ Mu ⊆ F ∧ Mv ⊆ K)) :
    ∃ X Y H I : Finset (Fin G.n),
      X ⊆ S ∧ Y ⊆ S ∧ H ⊆ S ∧ I ⊆ S ∧
      Disjoint X Y ∧ Disjoint X (H ∪ I) ∧ Disjoint Y (H ∪ I) ∧
      (H = I ∨ Disjoint H I) ∧ z ∈ X ∧ t ∈ Y ∧ Mu ⊆ H ∧ Mv ⊆ I ∧
      linkageConnected G X ∧ linkageConnected G Y ∧
      linkageConnected G H ∧ linkageConnected G I ∧
      linkageTouches G X Y ∧ linkageTouches G H X ∧ linkageTouches G H Y ∧
      linkageTouches G I X ∧ linkageTouches G I Y := by
  have hsingle (a : Fin G.n) : linkageConnected G {a} := by
    intro b hb d hd
    have hba := Finset.mem_singleton.mp hb
    have hda := Finset.mem_singleton.mp hd
    subst b
    subst d
    exact .refl (Finset.mem_singleton_self a)
  have hgrow {E Y : Finset (Fin G.n)} {a b : Fin G.n}
      (ha : a ∈ E) (hb : b ∈ E) (hbY : b ∈ Y) (haY : a ∉ Y)
      (hcE : linkageConnected G E) :
      ∃ W, W ⊆ E ∧ a ∈ W ∧ Disjoint W Y ∧
        linkageConnected G W ∧ linkageTouches G W Y := by
    have hdis : Disjoint ({a} : Finset (Fin G.n)) Y := by
      apply Finset.disjoint_left.mpr
      intro d hd hdY
      have hda := Finset.mem_singleton.mp hd
      subst d
      exact haY hdY
    obtain ⟨W, haW, hWE, hWY, hcW, htouch⟩ :=
      linkageGrow G E {a} Y (Finset.mem_singleton_self a) hbY hdis
        (hsingle a) (hcE a ha b hb)
    refine ⟨W, ?_, haW (Finset.mem_singleton_self a), hWY, hcW, htouch⟩
    intro d hd
    rcases Finset.mem_union.mp (hWE hd) with hda | hdE
    · have heq := Finset.mem_singleton.mp hda
      subst d
      exact ha
    · exact hdE
  rcases hpair with ⟨hzF, htF, hMK⟩ | ⟨hzF, htK, hMuF, hMvK⟩
  · obtain ⟨X, hXF, hzX, hXY, hcX, hXYedge⟩ :=
      hgrow hzF htF (Finset.mem_singleton_self t)
        (fun h => hzt (Finset.mem_singleton.mp h)) hcF
    have hxt : linkageTouches G K X :=
      ⟨v, hMK (Finset.mem_union.mpr (Or.inr hv)), z, hzX, hvz⟩
    have htt : linkageTouches G K {t} :=
      ⟨u, hMK (Finset.mem_union.mpr (Or.inl hu)), t, Finset.mem_singleton_self t, hut⟩
    refine ⟨X, {t}, K, K, fun _ h => hFS (hXF h),
      Finset.singleton_subset_iff.mpr (hFS htF), hKS, hKS,
      hXY, ?_, ?_, Or.inl rfl, hzX, Finset.mem_singleton_self t,
      fun _ h => hMK (Finset.mem_union.mpr (Or.inl h)),
      fun _ h => hMK (Finset.mem_union.mpr (Or.inr h)),
      hcX, hsingle t, hcK, hcK, hXYedge, hxt, htt, hxt, htt⟩
    · simpa using (Finset.disjoint_left.mpr
        (fun _ hx hk => Finset.disjoint_left.mp hFK (hXF hx) hk) : Disjoint X K)
    · simpa using (Finset.disjoint_left.mpr
        (fun _ hy hk => Finset.disjoint_left.mp hFK
          ((Finset.singleton_subset_iff.mpr htF) hy) hk) :
          Disjoint ({t} : Finset (Fin G.n)) K)
  · have hzMu : z ∉ Mu :=
      fun h => Finset.disjoint_left.mp hLM hzL (Finset.mem_union.mpr (Or.inl h))
    have htMv : t ∉ Mv :=
      fun h => Finset.disjoint_left.mp hLM htL (Finset.mem_union.mpr (Or.inr h))
    obtain ⟨X, hXF, hzX, hXMu, hcX, hXMuEdge⟩ :=
      hgrow hzF (hMuF hu) hu hzMu hcF
    obtain ⟨Y, hYK, htY, hYMv, hcY, hYMvEdge⟩ :=
      hgrow htK (hMvK hv) hv htMv hcK
    have hXY : Disjoint X Y := Finset.disjoint_left.mpr
      (fun _ hx hy => Finset.disjoint_left.mp hFK (hXF hx) (hYK hy))
    obtain ⟨W, hXW, hWL, hWY, hcW, hWYedge⟩ :=
      linkageGrow G L X Y hzX htY hXY hcX (hcL z hzL t htL)
    refine ⟨W, Y, Mu, Mv, ?_, fun _ h => hKS (hYK h), fun _ h => hFS (hMuF h),
      fun _ h => hKS (hMvK h), hWY, ?_, ?_, Or.inr ?_,
      hXW hzX, htY, fun _ h => h, fun _ h => h, hcW, hcY, hcMu, hcMv,
      hWYedge, ?_, ⟨u, hu, t, htY, hut⟩, ⟨v, hv, z, hXW hzX, hvz⟩, ?_⟩
    · intro a ha
      exact (Finset.mem_union.mp (hWL ha)).elim (fun h => hFS (hXF h)) (fun h => hLS h)
    · apply Finset.disjoint_left.mpr
      intro a ha hm
      rcases Finset.mem_union.mp (hWL ha) with hx | hl
      · rcases Finset.mem_union.mp hm with hmu | hmv
        · exact Finset.disjoint_left.mp hXMu hx hmu
        · exact Finset.disjoint_left.mp hFK (hXF hx) (hMvK hmv)
      · exact Finset.disjoint_left.mp hLM hl hm
    · apply Finset.disjoint_left.mpr
      intro a hy hm
      rcases Finset.mem_union.mp hm with hmu | hmv
      · exact Finset.disjoint_left.mp hFK (hMuF hmu) (hYK hy)
      · exact Finset.disjoint_left.mp hYMv hy hmv
    · exact Finset.disjoint_left.mpr
        (fun _ hmu hmv => Finset.disjoint_left.mp hFK (hMuF hmu) (hMvK hmv))
    · obtain ⟨a, ha, b, hb, e⟩ := hXMuEdge
      exact ⟨b, hb, a, hXW ha, e.symm⟩
    · obtain ⟨a, ha, b, hb, e⟩ := hYMvEdge
      exact ⟨b, hb, a, ha, e.symm⟩
private theorem linkageNormalize (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 6 → Fin 6, Function.Injective e ∧ e a = 1 ∧ e b = 2 ∧ e c = 3 := by
  have hswap (x y w : Fin 6) (hx : w ≠ x) (hy : w ≠ y) :
      Equiv.swap x y w = w := by
    first
    | exact Equiv.swap_apply_of_ne_of_ne hx hy
    | simp [Equiv.swap_apply_def, hx, hy]
  let e₁ := Equiv.swap a 1
  let e₂ := Equiv.swap (e₁ b) 2
  let e₃ := Equiv.swap (e₂ (e₁ c)) 3
  have h₁a : e₁ a = 1 := by simp [e₁]
  have h₁b : e₁ b ≠ 1 := fun h => hab (e₁.injective (h₁a.trans h.symm))
  have h₁c : e₁ c ≠ 1 := fun h => hac (e₁.injective (h₁a.trans h.symm))
  have h₂1 : e₂ 1 = 1 := hswap _ _ _ h₁b.symm (by decide)
  have h₂b : e₂ (e₁ b) = 2 := by simp [e₂]
  have h₂c₁ : e₂ (e₁ c) ≠ 1 := fun h => h₁c (e₂.injective (h.trans h₂1.symm))
  have h₂c₂ : e₂ (e₁ c) ≠ 2 := fun h =>
    hbc.symm (e₁.injective (e₂.injective (h.trans h₂b.symm)))
  have h₃1 : e₃ 1 = 1 := hswap _ _ _ h₂c₁.symm (by decide)
  have h₃2 : e₃ 2 = 2 := hswap _ _ _ h₂c₂.symm (by decide)
  refine ⟨fun x => e₃ (e₂ (e₁ x)), e₃.injective.comp (e₂.injective.comp e₁.injective),
    ?_, ?_, ?_⟩
  · change e₃ (e₂ (e₁ a)) = 1
    rw [h₁a, h₂1, h₃1]
  · change e₃ (e₂ (e₁ b)) = 2
    rw [h₂b, h₃2]
  · change e₃ (e₂ (e₁ c)) = 3
    simp [e₃]

private theorem linkageGlueColour (G : Graph) (T A B R : Finset (Fin G.n))
    (p q z t u v c : Fin G.n) (M : Fin G.n → Finset (Fin G.n))
    (g : Fin G.n → Fin 6) :
    let D := A ∪ T
    let U : Finset (Fin G.n) := {u,v,c}
    let proper := fun (f : Fin G.n → Fin 6) =>
      ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b
    let fixed := fun (f : Fin G.n → Fin 6) =>
      f p = 1 ∧ f q = 1 ∧ f z = 2 ∧ f t = 3
    let fresh := fun (i : Fin 6) => i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3
    G.Separated A B →
    (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) →
    T = {p,q,z,t,u,v,c} →
    (∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → g a ≠ g b) →
    g p = g q → g p ≠ g z → g p ≠ g t → g z ≠ g t →
    (∀ a ∈ U, g a ≠ g z ∧ g a ≠ g t) →
    (∀ a ∈ U, g a = g p → ¬ linkageTouches G (M a) R) →
    (∀ b : Fin G.n → Fin 6, (∀ a ∈ U, fresh (b a)) →
      ∃ f : Fin G.n → Fin 6, proper f ∧ fixed f ∧ ∀ a ∈ U, f a = b a) →
    (∀ a ∈ U, ¬ linkageTouches G (M a) R → ∀ b : Fin G.n → Fin 6,
      (∀ w ∈ U.erase a, fresh (b w)) →
      ∃ f : Fin G.n → Fin 6, proper f ∧ fixed f ∧ f a = 1 ∧
        ∀ w ∈ U.erase a, f w = b w) →
    (∀ a ∈ U, ∀ b ∈ U, ¬ linkageTouches G (M a) R →
      ¬ linkageTouches G (M b) R → a = b) →
    G.graph.Colorable 6 := by
  intro D U proper fixed fresh hsep hT hshape hg hpq hpz hpt hzt
    hother hswitch hpres hpresSwitch hunique
  obtain ⟨e, he, hep, hez, het⟩ := linkageNormalize (g p) (g z) (g t) hpz hpt hzt
  let g' : Fin G.n → Fin 6 := fun x => e (g x)
  have hp' : g' p = 1 := hep
  have hq' : g' q = 1 := (congrArg e hpq).symm.trans hep
  have hz' : g' z = 2 := hez
  have ht' : g' t = 3 := het
  have hfresh (w : Fin G.n) (hw : w ∈ U) (hwp : g w ≠ g p) : fresh (g' w) := by
    obtain ⟨hwz, hwt⟩ := hother w hw
    exact ⟨fun h => hwp (he (h.trans hp'.symm)),
      fun h => hwz (he (h.trans hz'.symm)), fun h => hwt (he (h.trans ht'.symm))⟩
  have hfind : ∃ f : Fin G.n → Fin 6,
      proper f ∧ fixed f ∧ ∀ w ∈ U, f w = g' w := by
    by_cases hhit : ∃ a ∈ U, g a = g p
    · obtain ⟨a, ha, hap⟩ := hhit
      have hs := hswitch a ha hap
      have hrest : ∀ w ∈ U.erase a, fresh (g' w) := by
        intro w hw
        obtain ⟨hwa, hwU⟩ := Finset.mem_erase.mp hw
        exact hfresh w hwU (fun hwp => hwa (hunique w hwU a ha (hswitch w hwU hwp) hs))
      obtain ⟨f, hf, hfix, hfa, hfw⟩ := hpresSwitch a ha hs g' hrest
      refine ⟨f, hf, hfix, ?_⟩
      intro w hw
      by_cases hwa : w = a
      · rw [hwa]
        exact hfa.trans ((congrArg e hap).trans hep).symm
      · exact hfw w (Finset.mem_erase.mpr ⟨hwa, hw⟩)
    · exact hpres g' (fun w hw => hfresh w hw (fun hwp => hhit ⟨w, hw, hwp⟩))
  obtain ⟨f, hf, hfix, hU⟩ := hfind
  obtain ⟨hfp, hfq, hfz, hft⟩ := hfix
  have hmatch (x : Fin G.n) (hx : x ∈ T) : f x = g' x := by
    rw [hshape] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx
    · rw [hx]
      exact hfp.trans hp'.symm
    · rw [hx]
      exact hfq.trans hq'.symm
    · rw [hx]
      exact hfz.trans hz'.symm
    · rw [hx]
      exact hft.trans ht'.symm
    · rw [hx]
      exact hU u (by simp [U])
    · rw [hx]
      exact hU v (by simp [U])
    · rw [hx]
      exact hU c (by simp [U])
  have hD (x : Fin G.n) (hx : x ∉ B) : x ∈ D := by
    by_cases hxA : x ∈ A
    · exact Finset.mem_union.mpr (Or.inl hxA)
    · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨hxA, hx⟩))
  refine PaperFour.Glue.partition_glue G 6 A B f g' hsep ?_ ?_ ?_
  · intro x hx y hy hxy
    exact hf x (hD x hx) y (hD y hy) hxy
  · intro x hx y hy hxy heq
    exact hg x hx y hy hxy (he heq)
  · intro x hxA hxB y hyA hyB
    rw [hmatch x ((hT x).mpr ⟨hxA, hxB⟩), hmatch y ((hT y).mpr ⟨hyA, hyB⟩)]
private theorem linkageInduceConnected (G : Graph) (E : Set (Fin G.n))
    (hne : E.Nonempty)
    (hw : ∀ a ∈ E, ∀ b ∈ E, Within G.graph (fun x => x ∈ E) a b) :
    (SimpleGraph.induce E G.graph).Connected := by
  have hwalk {a b : Fin G.n} (p : Within G.graph (fun x => x ∈ E) a b) :
      ∀ (ha : a ∈ E) (hb : b ∈ E),
        (SimpleGraph.induce E G.graph).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    induction p with
    | refl _ =>
        intro ha hb
        exact ⟨.nil⟩
    | step p adj hz ih =>
        intro ha hb
        have he : (SimpleGraph.induce E G.graph).Adj ⟨_, p.finish⟩ ⟨_, hb⟩ := adj
        exact (ih ha p.finish).trans ⟨.cons he .nil⟩
  have hpre : (SimpleGraph.induce E G.graph).Preconnected := by
    intro a b
    exact hwalk (hw a a.property b b.property) a.property b.property
  have hnonempty : Nonempty E := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨⟨a, ha⟩⟩
  constructor <;> first | exact hpre | exact hnonempty
private def linkageImageGraph (G : Graph) {W : Type} (f : Fin G.n → W) :
    SimpleGraph W where
  Adj r s := r ≠ s ∧ ∃ a b, f a = r ∧ f b = s ∧ G.graph.Adj a b
  symm := by
    constructor
    rintro r s ⟨hne, a, b, ha, hb, e⟩
    exact ⟨hne.symm, b, a, hb, ha, e.symm⟩
  loopless := by
    constructor
    intro r h
    exact h.1 rfl
private theorem linkageQuotientFibres (G : Graph) (m : ℕ)
    (Q : Fin m → Finset (Fin G.n))
    (hdis : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hcon : ∀ i, linkageConnected G (Q i))
    (hlarge : ∃ i, ∃ a ∈ Q i, ∃ b ∈ Q i, a ≠ b) :
    ∃ (W : Type) (hW : Fintype W) (f : Fin G.n → W),
      @Fintype.card W hW < G.n ∧
      (∀ r : W, (SimpleGraph.induce (f ⁻¹' {r}) G.graph).Connected) ∧
      (∀ i, ∀ a ∈ Q i, ∀ b ∈ Q i, f a = f b) ∧
      (∀ a b, f a = f b → a = b ∨ ∃ i, a ∈ Q i ∧ b ∈ Q i) := by
  classical
  let label (a : Fin G.n) : Fin m ⊕ Fin G.n :=
    if h : ∃ i, a ∈ Q i then Sum.inl (Classical.choose h) else Sum.inr a
  have hinl (i : Fin m) (a : Fin G.n) : label a = Sum.inl i ↔ a ∈ Q i := by
    unfold label
    split
    · rename_i h
      have hc : a ∈ Q (Classical.choose h) := Classical.choose_spec h
      constructor
      · intro he
        have hi := Sum.inl.inj he
        exact hi ▸ hc
      · intro ha
        have hi : Classical.choose h = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdis _ _ hne) hc ha
        exact congrArg Sum.inl hi
    · rename_i h
      constructor
      · intro he
        cases he
      · intro ha
        exact (h ⟨i, ha⟩).elim
  have hinr (a b : Fin G.n) (h : label a = Sum.inr b) : a = b := by
    unfold label at h
    split at h
    · cases h
    · exact Sum.inr.inj h
  let W : Type := ↥(Set.range label)
  letI : Fintype W := Fintype.ofFinite W
  let f (a : Fin G.n) : W := ⟨label a, ⟨a, rfl⟩⟩
  have hconst (i : Fin m) (a : Fin G.n) (ha : a ∈ Q i)
      (b : Fin G.n) (hb : b ∈ Q i) : f a = f b :=
    Subtype.ext (((hinl i a).mpr ha).trans ((hinl i b).mpr hb).symm)
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨a, ha⟩ := r.property
    exact ⟨a, Subtype.ext ha⟩
  have hni : ¬ Function.Injective f := by
    intro hi
    obtain ⟨i, a, ha, b, hb, hab⟩ := hlarge
    exact hab (hi (hconst i a ha b hb))
  have hcard : Fintype.card W < G.n := by
    first
    | simpa only [Fintype.card_fin] using
        Fintype.card_lt_of_surjective_not_injective f hs hni
    | let rep : W → Fin G.n := fun r => Classical.choose (hs r)
      have hrep (r : W) : f (rep r) = r := Classical.choose_spec (hs r)
      have hi : Function.Injective rep := fun h =>
        (hrep _).symm.trans ((congrArg f h).trans (hrep _))
      have hns : ¬ Function.Surjective rep := by
        intro hrs
        apply hni
        intro a b hab
        obtain ⟨r, hr⟩ := hrs a
        obtain ⟨s, hs'⟩ := hrs b
        have hra : r = f a := (hrep r).symm.trans (congrArg f hr)
        have hsb : s = f b := (hrep s).symm.trans (congrArg f hs')
        exact hr.symm.trans ((congrArg rep (hra.trans (hab.trans hsb.symm))).trans hs')
      simpa only [Fintype.card_fin] using
        Fintype.card_lt_of_injective_not_surjective rep hi hns
  refine ⟨W, inferInstance, f, hcard, ?_, hconst, ?_⟩
  · intro r
    apply linkageInduceConnected
    · obtain ⟨a, ha⟩ := hs r
      exact ⟨a, ha⟩
    · intro a ha b hb
      have ha' : label a = r.val :=
        congrArg (fun s : W => s.val) (show f a = r from ha)
      have hb' : label b = r.val :=
        congrArg (fun s : W => s.val) (show f b = r from hb)
      cases hr : r.val with
      | inl i =>
          have haQ := (hinl i a).mp (ha'.trans hr)
          have hbQ := (hinl i b).mp (hb'.trans hr)
          exact (hcon i a haQ b hbQ).mono (fun x hx =>
            show f x = r from Subtype.ext (((hinl i x).mpr hx).trans hr.symm))
      | inr d =>
          have hab := (hinr a d (ha'.trans hr)).trans (hinr b d (hb'.trans hr)).symm
          rw [← hab]
          exact .refl ha
  · intro a b hab
    have he : label a = label b := congrArg (fun s : W => s.val) hab
    cases ha : label a with
    | inl i =>
        exact Or.inr ⟨i, (hinl i a).mp ha, (hinl i b).mp (he.symm.trans ha)⟩
    | inr d =>
        exact Or.inl ((hinr a d ha).trans (hinr b d (he.symm.trans ha)).symm)
private theorem linkageColourQuotient (G : Graph) (m : ℕ)
    (Q : Fin m → Finset (Fin G.n)) (A : Finset (Fin G.n))
    (hdis : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hcon : ∀ i, linkageConnected G (Q i))
    (hlarge : ∃ i, ∃ a ∈ Q i, ∃ b ∈ Q i, a ≠ b)
    (hind : ∀ i, ∀ a ∈ Q i, ∀ b ∈ Q i, a ∉ A → b ∉ A → ¬ G.graph.Adj a b) :
    ∃ (W : Type) (hW : Fintype W) (f : Fin G.n → W),
      @Fintype.card W hW < G.n ∧
      (∀ r : W, (SimpleGraph.induce (f ⁻¹' {r}) G.graph).Connected) ∧
      ((linkageImageGraph G f).Colorable 6 →
        ∃ g : Fin G.n → Fin 6,
          (∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → g a ≠ g b) ∧
          (∀ i, ∀ a ∈ Q i, ∀ b ∈ Q i, g a = g b) ∧
          (∀ i j, i ≠ j → linkageTouches G (Q i) (Q j) →
            ∀ a ∈ Q i, ∀ b ∈ Q j, g a ≠ g b)) := by
  obtain ⟨W, hW, f, hcard, hfconn, hfconst, hfibre⟩ :=
    linkageQuotientFibres G m Q hdis hcon hlarge
  refine ⟨W, hW, f, hcard, hfconn, ?_⟩
  rintro ⟨col⟩
  have hindex (i j : Fin m) {a : Fin G.n} (hi : a ∈ Q i) (hj : a ∈ Q j) :
      i = j := by
    by_contra hij
    exact Finset.disjoint_left.mp (hdis i j hij) hi hj
  have himage (i j : Fin m) (hij : i ≠ j) {a b : Fin G.n}
      (ha : a ∈ Q i) (hb : b ∈ Q j) : f a ≠ f b := by
    intro heq
    rcases hfibre a b heq with hab | ⟨l, hal, hbl⟩
    · exact hij (hindex i j ha (hab.symm ▸ hb))
    · exact hij ((hindex i l ha hal).trans (hindex j l hb hbl).symm)
  have hproper {a b : Fin G.n} (hedge : G.graph.Adj a b) (hne : f a ≠ f b) :
      col (f a) ≠ col (f b) := by
    have hadj : (linkageImageGraph G f).Adj (f a) (f b) :=
      ⟨hne, a, b, rfl, rfl, hedge⟩
    first
    | exact col.valid hadj
    | exact col.map_rel hadj
  refine ⟨fun a => col (f a), ?_, ?_, ?_⟩
  · intro a ha b hb hedge
    apply hproper hedge
    intro heq
    rcases hfibre a b heq with hab | ⟨i, hai, hbi⟩
    · subst b
      exact G.graph.loopless.irrefl a hedge
    · exact hind i a hai b hbi ha hb hedge
  · intro i a ha b hb
    exact congrArg (fun w => col w) (hfconst i a ha b hb)
  · intro i j hij htouch a ha b hb
    obtain ⟨x, hx, y, hy, hedge⟩ := htouch
    change col (f a) ≠ col (f b)
    rw [hfconst i a ha x hx, hfconst j b hb y hy]
    exact hproper hedge (himage i j hij hx hy)
private theorem linkageFinishQuotient (G : Graph) (T A : Finset (Fin G.n))
    (p q z t u v c : Fin G.n) (M : Fin G.n → Finset (Fin G.n))
    (Q : Fin 6 → Finset (Fin G.n))
    (hdis : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hcon : ∀ i, linkageConnected G (Q i))
    (hsub : ∀ i, Q i ⊆ A ∪ T)
    (hpq : p ≠ q) (hp : p ∈ Q 0) (hq : q ∈ Q 0) (hz : z ∈ Q 1) (ht : t ∈ Q 2)
    (h01 : linkageTouches G (Q 0) (Q 1))
    (h02 : linkageTouches G (Q 0) (Q 2))
    (h12 : linkageTouches G (Q 1) (Q 2))
    (hterm : ∀ a ∈ ({u,v,c} : Finset (Fin G.n)), ∃ i : Fin 6,
      i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ a ∈ Q i ∧ M a ⊆ Q i ∧
      linkageTouches G (Q i) (Q 1) ∧ linkageTouches G (Q i) (Q 2))
    (f₀ : Fin G.n → Fin 6) (s : Fin 6 → Fin 6)
    (hproper : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → f₀ a ≠ f₀ b)
    (hcover : ∀ a ∈ T, ∃ i, a ∈ Q i ∧ f₀ a = s i)
    (hglue : ∀ g : Fin G.n → Fin 6,
      (∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → g a ≠ g b) →
      g p = g q → g p ≠ g z → g p ≠ g t → g z ≠ g t →
      (∀ a ∈ ({u,v,c} : Finset (Fin G.n)), g a ≠ g z ∧ g a ≠ g t) →
      (∀ a ∈ ({u,v,c} : Finset (Fin G.n)), g a = g p → ¬ linkageTouches G (M a) (Q 0)) →
      G.graph.Colorable 6) :
    ∃ (W : Type) (hW : Fintype W) (f : Fin G.n → W),
      @Fintype.card W hW < G.n ∧
      (∀ r : W, (SimpleGraph.induce (f ⁻¹' {r}) G.graph).Connected) ∧
      ((linkageImageGraph G f).Colorable 6 → G.graph.Colorable 6) := by
  have hflat (i : Fin 6) (a : Fin G.n) (ha : a ∈ Q i) (haA : a ∉ A) :
      f₀ a = s i := by
    have haT : a ∈ T := (Finset.mem_union.mp (hsub i ha)).resolve_left haA
    obtain ⟨j, haj, hfa⟩ := hcover a haT
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis i j hne) ha haj
    simpa only [hij] using hfa
  have hind (i : Fin 6) (a : Fin G.n) (ha : a ∈ Q i)
      (b : Fin G.n) (hb : b ∈ Q i) (haA : a ∉ A) (hbA : b ∉ A) :
      ¬ G.graph.Adj a b := by
    intro e
    exact hproper a (hsub i ha) b (hsub i hb) e
      ((hflat i a ha haA).trans (hflat i b hb hbA).symm)
  obtain ⟨W, hW, f, hcard, hconn, hcolour⟩ :=
    linkageColourQuotient G 6 Q A hdis hcon ⟨0, p, hp, q, hq, hpq⟩ hind
  refine ⟨W, hW, f, hcard, hconn, ?_⟩
  intro hc
  obtain ⟨g, hg, hconst, hdiff⟩ := hcolour hc
  refine hglue g hg (hconst 0 p hp q hq)
    (hdiff 0 1 (by decide) h01 p hp z hz)
    (hdiff 0 2 (by decide) h02 p hp t ht)
    (hdiff 1 2 (by decide) h12 z hz t ht) ?_ ?_
  · intro a ha
    obtain ⟨i, _, hi1, hi2, hai, _, he1, he2⟩ := hterm a ha
    exact ⟨hdiff i 1 hi1 he1 a hai z hz, hdiff i 2 hi2 he2 a hai t ht⟩
  · intro a ha hap htouch
    obtain ⟨i, hi0, _, _, hai, hMi, _, _⟩ := hterm a ha
    obtain ⟨x, hx, y, hy, hedge⟩ := htouch
    exact hdiff i 0 hi0 ⟨x, hMi hx, y, hy, hedge⟩ a hai p hp hap
private theorem linkageReduction (G : Graph) (T A B R L F K : Finset (Fin G.n))
    (p q z t u v c : Fin G.n) (M : Fin G.n → Finset (Fin G.n)) :
    let D := A ∪ T
    let U : Finset (Fin G.n) := {u,v,c}
    let proper := fun (f : Fin G.n → Fin 6) =>
      ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b
    let fixed := fun (f : Fin G.n → Fin 6) => f p = 1 ∧ f q = 1 ∧ f z = 2 ∧ f t = 3
    let fresh := fun (i : Fin 6) => i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3
    G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) →
    [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} →
    R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} →
    linkageConnected G R → linkageConnected G L →
    linkageTouches G {z} {p,q} → linkageTouches G {t} {p,q} →
    G.graph.Adj u t → G.graph.Adj v z → G.graph.Adj c z → G.graph.Adj c t →
    (∀ a ∈ U, M a ∩ T = {a} ∧ M a ⊆ D \ (R ∪ L) ∧ linkageConnected G (M a)) →
    F ∪ K ⊆ D \ (R ∪ M c) → Disjoint F K →
    linkageConnected G F → linkageConnected G K →
    ((z ∈ F ∧ t ∈ F ∧ M u ∪ M v ⊆ K) ∨
      (z ∈ F ∧ t ∈ K ∧ M u ⊆ F ∧ M v ⊆ K)) →
    (∀ b : Fin G.n → Fin 6, (∀ a ∈ U, fresh (b a)) →
      ∃ f : Fin G.n → Fin 6, proper f ∧ fixed f ∧ ∀ a ∈ U, f a = b a) →
    (∀ a ∈ U, ¬ linkageTouches G (M a) R → ∀ b : Fin G.n → Fin 6,
      (∀ w ∈ U.erase a, fresh (b w)) →
      ∃ f : Fin G.n → Fin 6, proper f ∧ fixed f ∧ f a = 1 ∧
        ∀ w ∈ U.erase a, f w = b w) →
    (∀ a ∈ U, ∀ b ∈ U, ¬ linkageTouches G (M a) R →
      ¬ linkageTouches G (M b) R → a = b) →
    ∃ (W : Type) (hW : Fintype W) (f : Fin G.n → W),
      @Fintype.card W hW < G.n ∧
      (∀ r : W, (SimpleGraph.induce (f ⁻¹' {r}) G.graph).Connected) ∧
      ((linkageImageGraph G f).Colorable 6 → G.graph.Colorable 6) := by
  classical
  intro D U proper fixed fresh hsep hT hnd hshape hRD hLD hRT hLT hcR hcL
    hez het hut hvz hcz hct hM hFK hdisFK hcF hcK hpair hpres hpresSwitch hunique
  have hpq : p ≠ q := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have hnd' := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have hzt : z ≠ t := fun h => (List.nodup_cons.mp hnd').1 (by simp [h])
  have huU : u ∈ U := by simp [U]
  have hvU : v ∈ U := by simp [U]
  have hcU : c ∈ U := by simp [U]
  have hroot (a : Fin G.n) (ha : a ∈ U) : a ∈ M a := by
    have hm : a ∈ M a ∩ T := by rw [(hM a ha).1]; simp
    exact (Finset.mem_inter.mp hm).1
  have hRmem {a : Fin G.n} (ha : a ∈ ({p,q} : Finset (Fin G.n))) : a ∈ R := by
    have hm : a ∈ R ∩ T := by rw [hRT]; exact ha
    exact (Finset.mem_inter.mp hm).1
  have hLmem {a : Fin G.n} (ha : a ∈ ({z,t} : Finset (Fin G.n))) : a ∈ L := by
    have hm : a ∈ L ∩ T := by rw [hLT]; exact ha
    exact (Finset.mem_inter.mp hm).1
  let S := D \ (R ∪ M c)
  have hFS : F ⊆ S := fun _ ha => hFK (Finset.mem_union.mpr (Or.inl ha))
  have hKS : K ⊆ S := fun _ ha => hFK (Finset.mem_union.mpr (Or.inr ha))
  have hML {a x : Fin G.n} (ha : a ∈ U) (hx : x ∈ M a) (hxL : x ∈ L) : False :=
    (Finset.mem_sdiff.mp ((hM a ha).2.1 hx)).2 (Finset.mem_union.mpr (Or.inr hxL))
  have hLS : L ⊆ S := by
    intro a ha
    obtain ⟨haD, haR⟩ := Finset.mem_sdiff.mp (hLD ha)
    exact Finset.mem_sdiff.mpr ⟨haD, fun h =>
      (Finset.mem_union.mp h).elim haR (fun hc => hML hcU hc ha)⟩
  have hLM : Disjoint L (M u ∪ M v) := by
    apply Finset.disjoint_left.mpr
    intro a ha hm
    exact (Finset.mem_union.mp hm).elim (fun hu => hML huU hu ha) (fun hv => hML hvU hv ha)
  obtain ⟨X, Y, H, I, hXS, hYS, hHS, hIS, hXY, hXHI, hYHI, hHI,
      hzX, htY, hMuH, hMvI, hcX, hcY, hcH, hcI, heXY, heHX, heHY, heIX, heIY⟩ :=
    linkagePairingBags G S F K L (M u) (M v) z t u v hzt
      (hLmem (by simp)) (hLmem (by simp)) (hroot u huU) (hroot v hvU) hut hvz
      hFS hKS hLS hdisFK hLM hcF hcK hcL (hM u huU).2.2 (hM v hvU).2.2 hpair
  let J : Finset (Fin G.n) := if H = I then ∅ else I
  let j : Fin 6 := if H = I then 3 else 4
  let Q : Fin 6 → Finset (Fin G.n) := ![R,X,Y,H,J,M c]
  have hJI : J ⊆ I := by
    intro a ha
    by_cases he : H = I
    · simp [J, he] at ha
    · simpa [J, he] using ha
  have hIQ : I ⊆ Q j := by
    intro a ha
    by_cases he : H = I
    · simpa [Q, j, he] using ha
    · simpa [Q, j, J, he] using ha
  have havoid {V : Finset (Fin G.n)} (hVS : V ⊆ S) :
      Disjoint R V ∧ Disjoint V (M c) := by
    constructor
    · exact Finset.disjoint_left.mpr
        (fun _ hr hv => (Finset.mem_sdiff.mp (hVS hv)).2 (Finset.mem_union.mpr (Or.inl hr)))
    · exact Finset.disjoint_left.mpr
        (fun _ hv hc => (Finset.mem_sdiff.mp (hVS hv)).2 (Finset.mem_union.mpr (Or.inr hc)))
  obtain ⟨hRX, hXC⟩ := havoid hXS
  obtain ⟨hRY, hYC⟩ := havoid hYS
  obtain ⟨hRH, hHC⟩ := havoid hHS
  obtain ⟨hRJ, hJC⟩ := havoid (show J ⊆ S from fun _ h => hIS (hJI h))
  have hRC : Disjoint R (M c) := Finset.disjoint_left.mpr
    (fun _ hr hc => (Finset.mem_sdiff.mp ((hM c hcU).2.1 hc)).2 (Finset.mem_union.mpr (Or.inl hr)))
  have hXH : Disjoint X H := Finset.disjoint_left.mpr
    (fun _ hx hh => Finset.disjoint_left.mp hXHI hx (Finset.mem_union.mpr (Or.inl hh)))
  have hXJ : Disjoint X J := Finset.disjoint_left.mpr
    (fun _ hx hj => Finset.disjoint_left.mp hXHI hx (Finset.mem_union.mpr (Or.inr (hJI hj))))
  have hYH : Disjoint Y H := Finset.disjoint_left.mpr
    (fun _ hy hh => Finset.disjoint_left.mp hYHI hy (Finset.mem_union.mpr (Or.inl hh)))
  have hYJ : Disjoint Y J := Finset.disjoint_left.mpr
    (fun _ hy hj => Finset.disjoint_left.mp hYHI hy (Finset.mem_union.mpr (Or.inr (hJI hj))))
  have hHJ : Disjoint H J := by
    by_cases he : H = I
    · simp [J, he]
    · simpa [J, he] using hHI.resolve_left he
  have hdis : ∀ i k : Fin 6, i ≠ k → Disjoint (Q i) (Q k) := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> simp [Q] at hik ⊢ <;>
      first | assumption | exact Disjoint.symm (by assumption)
  have hcJ : linkageConnected G J := by
    by_cases he : H = I
    · intro a ha
      simp [J, he] at ha
    · simpa [J, he] using hcI
  have hcC := (hM c hcU).2.2
  have hcQ : ∀ i, linkageConnected G (Q i) := by
    intro i
    fin_cases i <;> simp [Q] <;> assumption
  have hSD {V : Finset (Fin G.n)} (hVS : V ⊆ S) : V ⊆ D :=
    fun _ ha => (Finset.mem_sdiff.mp (hVS ha)).1
  have hXD := hSD hXS
  have hYD := hSD hYS
  have hHD := hSD hHS
  have hJD := hSD (show J ⊆ S from fun _ h => hIS (hJI h))
  have hCD : M c ⊆ D := fun _ h => (Finset.mem_sdiff.mp ((hM c hcU).2.1 h)).1
  have hQD : ∀ i, Q i ⊆ D := by
    intro i
    fin_cases i <;> simp [Q] <;> assumption
  have hcontact {a : Fin G.n} {V : Finset (Fin G.n)} (ha : a ∈ V)
      (he : linkageTouches G {a} {p,q}) : linkageTouches G R V := by
    obtain ⟨x, hx, y, hy, hxy⟩ := he
    have hxa := Finset.mem_singleton.mp hx
    exact ⟨y, hRmem hy, a, ha, hxa ▸ hxy.symm⟩
  have hterm : ∀ a ∈ U, ∃ i : Fin 6,
      i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ a ∈ Q i ∧ M a ⊆ Q i ∧
      linkageTouches G (Q i) (Q 1) ∧ linkageTouches G (Q i) (Q 2) := by
    intro a ha
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · subst a
      exact ⟨3, by decide, by decide, by decide, hMuH (hroot u huU), hMuH, heHX, heHY⟩
    · subst a
      have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by
        by_cases he : H = I <;> simp [j, he]
      refine ⟨j, hj.1, hj.2.1, hj.2.2, hIQ (hMvI (hroot v hvU)),
        fun _ h => hIQ (hMvI h), ?_, ?_⟩
      · obtain ⟨x, hx, y, hy, he⟩ := heIX
        exact ⟨x, hIQ hx, y, hy, he⟩
      · obtain ⟨x, hx, y, hy, he⟩ := heIY
        exact ⟨x, hIQ hx, y, hy, he⟩
    · subst a
      exact ⟨5, by decide, by decide, by decide, hroot c hcU, fun _ h => h,
        ⟨c, hroot c hcU, z, hzX, hcz⟩, ⟨c, hroot c hcU, t, htY, hct⟩⟩
  obtain ⟨f₀, hf₀, ⟨hfp, hfq, hfz, hft⟩, hfU⟩ := hpres (fun _ => 4) (by
    intro a ha
    change (4 : Fin 6) ≠ 1 ∧ (4 : Fin 6) ≠ 2 ∧ (4 : Fin 6) ≠ 3
    decide)
  let s : Fin 6 → Fin 6 := ![1,2,3,4,4,4]
  have hvcolour : s j = 4 := by
    by_cases he : H = I <;> simp [s, j, he]
  have hpR : p ∈ R := hRmem (by simp)
  have hqR : q ∈ R := hRmem (by simp)
  have hcover : ∀ a ∈ T, ∃ i, a ∈ Q i ∧ f₀ a = s i := by
    intro a ha
    rw [hshape] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha | ha | ha | ha
    · subst a
      exact ⟨0, hpR, hfp⟩
    · subst a
      exact ⟨0, hqR, hfq⟩
    · subst a
      exact ⟨1, hzX, hfz⟩
    · subst a
      exact ⟨2, htY, hft⟩
    · subst a
      exact ⟨3, hMuH (hroot u huU), hfU u huU⟩
    · subst a
      exact ⟨j, hIQ (hMvI (hroot v hvU)), (hfU v hvU).trans hvcolour.symm⟩
    · subst a
      exact ⟨5, hroot c hcU, hfU c hcU⟩
  refine linkageFinishQuotient G T A p q z t u v c M Q hdis hcQ hQD hpq hpR hqR
    hzX htY (hcontact hzX hez) (hcontact htY het) heXY hterm f₀ s hf₀ hcover ?_
  intro g hg hpq' hpz' hpt' hzt' hother hswitch
  exact linkageGlueColour G T A B R p q z t u v c M g hsep hT hshape
    hg hpq' hpz' hpt' hzt' hother hswitch hpres hpresSwitch hunique
theorem separator_terminal_linkage_close : ∀ (G : Graph) (T A B R L F K : Finset (Fin G.n)) (p q z t u v c : Fin G.n) (M : Fin G.n → Finset (Fin G.n)), let D := A ∪ T; let U : Finset (Fin G.n) := {u,v,c}; let conn := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b; let touch := fun (X Y : Finset (Fin G.n)) => ∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b; let proper := fun (f : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b; let fixed := fun (f : Fin G.n → Fin 6) => f p = 1 ∧ f q = 1 ∧ f z = 2 ∧ f t = 3; let fresh := fun (i : Fin 6) => i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → conn L → touch {z} {p,q} → touch {t} {p,q} → G.graph.Adj u t → G.graph.Adj v z → G.graph.Adj c z → G.graph.Adj c t → (∀ a ∈ U, M a ∩ T = {a} ∧ M a ⊆ D \ (R ∪ L) ∧ conn (M a)) → (∀ a ∈ U, ∀ b ∈ U, a ≠ b → Disjoint (M a) (M b)) → F ∪ K ⊆ D \ (R ∪ M c) → Disjoint F K → conn F → conn K → ((z ∈ F ∧ t ∈ F ∧ M u ∪ M v ⊆ K) ∨ (z ∈ F ∧ t ∈ K ∧ M u ⊆ F ∧ M v ⊆ K)) → (∀ b : Fin G.n → Fin 6, (∀ a ∈ U, fresh (b a)) → ∃ f : Fin G.n → Fin 6, proper f ∧ fixed f ∧ ∀ a ∈ U, f a = b a) → (∀ a ∈ U, ¬ touch (M a) R → ∀ b : Fin G.n → Fin 6, (∀ w ∈ U.erase a, fresh (b w)) → ∃ f : Fin G.n → Fin 6, proper f ∧ fixed f ∧ f a = 1 ∧ ∀ w ∈ U.erase a, f w = b w) → (∀ a ∈ U, ∀ b ∈ U, ¬ touch (M a) R → ¬ touch (M b) R → a = b) → False := by
  intro G T A B R L F K p q z t u v c M D U conn touch proper fixed fresh
    hcrit hsep hT hnd hshape hRD hLD hRT hLT hcR hcL
    hez het hut hvz hcz hct hM _hdisM hFK hdisFK hcF hcK hpair hpres hpresSwitch hunique
  obtain ⟨W, hW, f, hcard, hfconn, hcol⟩ :=
    linkageReduction G T A B R L F K p q z t u v c M
      hsep hT hnd hshape hRD hLD hRT hLT hcR hcL
      hez het hut hvz hcz hct hM hFK hdisFK hcF hcK hpair hpres hpresSwitch hunique
  let e : W ≃ Fin (@Fintype.card W hW) := @Fintype.equivFin W hW
  let f' : Fin G.n → Fin (@Fintype.card W hW) := fun x => e (f x)
  have hfconn' : ∀ i : Fin (@Fintype.card W hW),
      (SimpleGraph.induce (f' ⁻¹' {i}) G.graph).Connected := by
    intro i
    have hpre : f' ⁻¹' {i} = f ⁻¹' {e.symm i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f', ← e.eq_symm_apply]
    rw [hpre]
    exact hfconn (e.symm i)
  let H : Graph := ⟨@Fintype.card W hW, Paper2.TreeContraction.quotientGraph G.graph f'⟩
  have hminor : H.Minor G :=
    ⟨C21.Model.ofPaper2 (Paper2.ExtMader.quotientMinorModel G.graph f' hfconn')⟩
  have hnotiso : ¬ Nonempty (H.graph ≃g G.graph) := by
    rintro ⟨iso⟩
    have hce : Fintype.card (Fin (@Fintype.card W hW)) = Fintype.card (Fin G.n) :=
      Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin] at hce
    omega
  obtain ⟨col⟩ := hcrit.2 H ⟨hminor, hnotiso⟩
  have himageCol : (linkageImageGraph G f).Colorable 6 := by
    refine ⟨⟨fun r => col (e r), ?_⟩⟩
    intro r s hrs
    obtain ⟨hne, a, b, ha, hb, hadj⟩ := hrs
    have hene : e r ≠ e s := fun h => hne (e.injective h)
    have hadj' : H.graph.Adj (e r) (e s) :=
      ⟨hene, a, b, congrArg e ha, congrArg e hb, hadj⟩
    exact col.map_rel hadj'
  exact hcrit.1 (hcol himageCol)

end PaperFour.SeparatorTerminalLinkageClose

#print axioms PaperFour.SeparatorTerminalLinkageClose.separator_terminal_linkage_close
