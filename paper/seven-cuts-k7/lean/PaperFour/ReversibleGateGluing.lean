import PaperFour.SideContract
import PaperFour.Quotient
import PaperFour.Glue
import PaperFour.StableImage

namespace PaperFour.ReversibleGateGluing
open C21 C21.Graph Finset
open scoped Classical
private noncomputable def gateSwitch {V : Type} (c : V → Fin 6)
    (i : Fin 6) (S : V → Prop) (v : V) : Fin 6 := by
  classical
  exact if S v then Equiv.swap 0 i (c v) else c v

private theorem gateSwitch_proper {V : Type} (G : SimpleGraph V)
    (D : Finset V) (c : V → Fin 6) (i : Fin 6) (S : V → Prop)
    (hc : ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → c a ≠ c b)
    (hs : ∀ a ∈ D, ∀ b ∈ D, S a → ¬ S b → G.Adj a b →
      (c a = 0 ∨ c a = i) → c b ≠ 0 ∧ c b ≠ i) :
    ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → gateSwitch c i S a ≠ gateSwitch c i S b := by
  classical
  have cross : ∀ a ∈ D, ∀ b ∈ D, S a → ¬ S b → G.Adj a b →
      Equiv.swap 0 i (c a) ≠ c b := by
    intro a ha b hb hsa hsb hab
    by_cases h : c a = 0 ∨ c a = i
    · obtain ⟨h0, hi⟩ := hs a ha b hb hsa hsb hab h
      intro eq
      apply hc a ha b hb hab
      apply (Equiv.swap (0 : Fin 6) i).injective
      exact eq.trans (Equiv.swap_apply_of_ne_of_ne h0 hi).symm
    · rw [Equiv.swap_apply_of_ne_of_ne
        (fun e => h (Or.inl e)) (fun e => h (Or.inr e))]
      exact hc a ha b hb hab
  intro a ha b hb hab
  by_cases hsa : S a <;> by_cases hsb : S b
  · simpa only [gateSwitch, if_pos hsa, if_pos hsb] using
      (Equiv.swap (0 : Fin 6) i).injective.ne (hc a ha b hb hab)
  · simpa only [gateSwitch, if_pos hsa, if_neg hsb] using cross a ha b hb hsa hsb hab
  · simpa only [gateSwitch, if_neg hsa, if_pos hsb] using
      (cross b hb a ha hsb hsa hab.symm).symm
  · simpa only [gateSwitch, if_neg hsa, if_neg hsb] using hc a ha b hb hab

private theorem gateKempe {V : Type} (G : SimpleGraph V) (D R H E : Finset V)
    (w e : V) (c : V → Fin 6) (i : Fin 6)
    (hc : ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → c a ≠ c b)
    (hE : ∀ a ∈ E, a ∈ D ∧ a ∉ R ∧ a ≠ w)
    (hR : ∀ a ∈ R, c a ≠ 0 ∧ c a ≠ i)
    (hw : c w ≠ 0 ∧ c w ≠ i)
    (hsep : ∀ a ∈ H, ∀ b ∈ insert e E,
      ¬ Within G (fun z => z ∈ D ∧ z ∉ R ∧ z ≠ w) a b)
    (hH : ∀ a ∈ H, a ∈ D ∧ a ∉ R ∧ a ≠ w) :
    ∃ d : V → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.Adj a b → d a ≠ d b) ∧
      (∀ a ∈ H, c a = 0 → d a = i) ∧
      (∀ a ∈ insert e E, d a = c a) ∧
      (∀ a ∈ E, ∀ b, G.Adj a b → d b = c b) ∧
      (∀ a, c a ≠ 0 → c a ≠ i → d a = c a) := by
  classical
  let Q := fun z => z ∈ D ∧ z ∉ R ∧ z ≠ w
  let F := fun z => Q z ∧ (c z = 0 ∨ c z = i)
  let S := fun v => ∃ a ∈ H, Within G F a v
  have avoid : ∀ v ∈ insert e E, ¬ S v := by
    intro v hv hvS
    obtain ⟨a, ha, p⟩ := hvS
    exact hsep a ha v hv (p.mono (fun _ hz => hz.1))
  refine ⟨gateSwitch c i S, ?_, ?_, ?_, ?_, ?_⟩
  · apply gateSwitch_proper G D c i S hc
    intro a ha b hb hsa hsb hab _
    by_contra hn
    have hbcol : c b = 0 ∨ c b = i := by
      by_cases h0 : c b = 0
      · exact Or.inl h0
      · exact Or.inr (by by_contra hi; exact hn ⟨h0, hi⟩)
    have hnbR : b ∉ R := fun hr => hbcol.elim (hR b hr).1 (hR b hr).2
    have hnbw : b ≠ w := by
      intro h
      subst b
      exact hbcol.elim hw.1 hw.2
    obtain ⟨x, hx, p⟩ := hsa
    exact hsb ⟨x, hx, .step p hab ⟨⟨hb, hnbR, hnbw⟩, hbcol⟩⟩
  · intro a ha h0
    have hsa : S a := ⟨a, ha, .refl ⟨hH a ha, Or.inl h0⟩⟩
    simp [gateSwitch, hsa, h0]
  · intro a ha
    simp [gateSwitch, avoid a ha]
  · intro a ha b hab
    have hsb : ¬ S b := by
      rintro ⟨x, hx, p⟩
      exact hsep x hx a (Finset.mem_insert_of_mem ha)
        (.step (p.mono (fun _ hz => hz.1)) hab.symm (hE a ha))
    simp [gateSwitch, hsb]
  · intro a h0 hi
    have hsa : ¬ S a := fun ⟨_, _, p⟩ => p.finish.2.elim h0 hi
    simp [gateSwitch, hsa]

private theorem gateReach {V : Type} {G : SimpleGraph V} {W : V → Prop}
    {k : V → V} {a b : V} (p : Within G W a b)
    (hk : ∀ x, W x → ∀ y, W y → k x = k y) :
    (show SimpleGraph V from
      { Adj := fun x y => G.Adj x y ∧ k x = k y
        symm := by
          constructor
          intro x y h
          exact ⟨h.1.symm, h.2.symm⟩
        loopless := by
          constructor
          intro x h
          obtain ⟨hirr⟩ := G.loopless
          exact hirr x h.1 }).Reachable a b := by
  induction p with
  | refl => exact ⟨.nil⟩
  | step q adj hz ih =>
    exact ih.trans ⟨.cons ⟨adj, hk _ q.finish _ hz⟩ .nil⟩
private theorem gateQuotient (G : Graph) (A D : Finset (Fin G.n))
    (key : Fin G.n → Fin G.n) (g : Fin G.n → Fin 6)
    (crit : SevenColour.CriticalAt 6 G)
    (hg : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b)
    (hkIn : ∀ a ∈ D, key a ∈ D)
    (hkOut : ∀ a ∉ D, key a = a)
    (hkColour : ∀ a ∈ D, a ∉ A → g (key a) = g a)
    {K : Fin G.n → Prop} {p r : Fin G.n}
    (hp : Within G.graph K p r) (hpr : p ≠ r)
    (hkK : ∀ a, K a → ∀ b, K b → key a = key b) :
    ∃ s : Fin G.n → Fin 6,
      (∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → s a ≠ s b) ∧
      (∀ {W : Fin G.n → Prop} {a b : Fin G.n}, Within G.graph W a b →
        (∀ x, W x → ∀ y, W y → key x = key y) → s a = s b) ∧
      (∀ {a b : Fin G.n}, G.graph.Adj a b → key a ≠ key b → s a ≠ s b) := by
  classical
  let J : SimpleGraph (Fin G.n) :=
    { Adj := fun a b => G.graph.Adj a b ∧ key a = key b
      symm := by
        constructor
        intro a b h
        exact ⟨h.1.symm, h.2.symm⟩
      loopless := by
        constructor
        intro a h
        obtain ⟨hirr⟩ := G.graph.loopless
        exact hirr a h.1 }
  have hsub : J ≤ G.graph := by
    intro a b h
    change G.graph.Adj a b ∧ key a = key b at h
    exact h.1
  have reachKey {a b : Fin G.n} (h : J.Reachable a b) : key a = key b := by
    obtain ⟨walk⟩ := h
    induction walk with
    | nil => rfl
    | cons edge _ ih =>
        change G.graph.Adj _ _ ∧ key _ = key _ at edge
        exact edge.2.trans ih
  have hpJ : J.Reachable p r := gateReach hp hkK
  obtain ⟨s, hs, hsAdj⟩ :=
    PaperFour.Quotient.colour_components G 6 crit J hsub p r hpJ hpr
  have across {a b : Fin G.n} (edge : G.graph.Adj a b) (hne : key a ≠ key b) :
      s a ≠ s b :=
    hsAdj a b edge (fun path => hne (reachKey path))
  refine ⟨s, ?_, ?_, fun edge hne => across edge hne⟩
  · intro a ha b hb edge
    apply across edge
    intro heq
    by_cases haD : a ∈ D
    · have hbD : b ∈ D := by
        by_contra hn
        rw [hkOut b hn] at heq
        exact hn (heq ▸ hkIn a haD)
      apply hg a haD b hbD edge
      calc
        g a = g (key a) := (hkColour a haD ha).symm
        _ = g (key b) := congrArg g heq
        _ = g b := hkColour b hbD hb
    · have hbD : b ∉ D := by
        intro hbD
        rw [hkOut a haD] at heq
        exact haD (heq.symm ▸ hkIn b hbD)
      rw [hkOut a haD, hkOut b hbD] at heq
      subst b
      obtain ⟨hirr⟩ := G.graph.loopless
      exact hirr a edge
  · intro W a b path hW
    have pathJ : J.Reachable a b := gateReach path hW
    exact hs a b pathJ
private theorem gateBranchColour (G : Graph) (A T : Finset (Fin G.n))
    (C : Fin 4 → Finset (Fin G.n)) (rep : Fin 4 → Fin G.n)
    (g : Fin G.n → Fin 6) (r : Fin G.n)
    (crit : SevenColour.CriticalAt 6 G)
    (hg : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → g a ≠ g b)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hsub : ∀ i, C i ⊆ A ∪ T)
    (hrep : ∀ i, rep i ∈ C i ∧ rep i ∈ T)
    (hconn : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i,
      Within G.graph (fun v => v ∈ C i) a b)
    (hcolour : ∀ i, ∀ a ∈ C i, a ∈ T → g a = g (rep i))
    (hr : r ∈ C 0) (hne : rep 0 ≠ r) :
    ∃ s : Fin G.n → Fin 6,
      (∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → s a ≠ s b) ∧
      (∀ i, ∀ a ∈ C i, s a = s (rep i)) ∧
      (∀ i, ∀ a ∈ C i, ∀ b ∉ C i, G.graph.Adj a b → s a ≠ s b) := by
  classical
  let key (v : Fin G.n) : Fin G.n :=
    if hv : ∃ i, v ∈ C i then rep (Classical.choose hv) else v
  have unique {v : Fin G.n} {i j : Fin 4} (hi : v ∈ C i) (hj : v ∈ C j) :
      i = j := by
    by_contra h
    exact (Finset.disjoint_left.mp (hdis i j h)) hi hj
  have keyAt (i : Fin 4) (v : Fin G.n) (hv : v ∈ C i) : key v = rep i := by
    have hex : ∃ j, v ∈ C j := ⟨i, hv⟩
    have eq : Classical.choose hex = i := unique (Classical.choose_spec hex) hv
    simp only [key, dif_pos hex, eq]
  have keyMem (i : Fin 4) (v : Fin G.n) (hv : key v ∈ C i) : v ∈ C i := by
    by_cases hex : ∃ j, v ∈ C j
    · let j := Classical.choose hex
      have hj : v ∈ C j := Classical.choose_spec hex
      rw [keyAt j v hj] at hv
      have eq : j = i := unique (hrep j).1 hv
      exact eq ▸ hj
    · simpa only [key, dif_neg hex] using hv
  have keyIn (v : Fin G.n) (hv : v ∈ A ∪ T) : key v ∈ A ∪ T := by
    by_cases hex : ∃ i, v ∈ C i
    · obtain ⟨i, hi⟩ := hex
      rw [keyAt i v hi]
      exact Finset.mem_union_right _ (hrep i).2
    · simpa only [key, dif_neg hex] using hv
  have keyOut (v : Fin G.n) (hv : v ∉ A ∪ T) : key v = v := by
    have hn : ¬ ∃ i, v ∈ C i := fun ⟨i, hi⟩ => hv (hsub i hi)
    simp only [key, dif_neg hn]
  have keyColour (v : Fin G.n) (hv : v ∈ A ∪ T) (ha : v ∉ A) :
      g (key v) = g v := by
    by_cases hex : ∃ i, v ∈ C i
    · obtain ⟨i, hi⟩ := hex
      rw [keyAt i v hi]
      exact (hcolour i v hi ((Finset.mem_union.mp hv).resolve_left ha)).symm
    · simp only [key, dif_neg hex]
  have keySame (i : Fin 4) (a : Fin G.n) (ha : a ∈ C i)
      (b : Fin G.n) (hb : b ∈ C i) : key a = key b :=
    (keyAt i a ha).trans (keyAt i b hb).symm
  obtain ⟨s, hsProper, hsPath, hsAdj⟩ :=
    gateQuotient G A (A ∪ T) key g crit hg keyIn keyOut keyColour
      (hconn 0 _ (hrep 0).1 _ hr) hne (keySame 0)
  refine ⟨s, hsProper, ?_, ?_⟩
  · intro i a ha
    exact hsPath (hconn i a ha _ (hrep i).1) (keySame i)
  · intro i a ha b hb edge
    apply hsAdj edge
    intro eq
    have hk : key a ∈ C i := by rw [keyAt i a ha]; exact (hrep i).1
    exact hb (keyMem i b (eq ▸ hk))
private theorem gateSideColour (G : Graph) (A T U P R L X Y : Finset (Fin G.n))
    (e m p r x z : Fin G.n) (g : Fin G.n → Fin 6)
    (crit : SevenColour.CriticalAt 6 G)
    (hg : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → g a ≠ g b)
    (hcover : ∀ a ∈ T, a ∈ U ∨ a ∈ P ∨ a ∈ L)
    (hUT : U ⊆ T) (hPT : P ⊆ T)
    (hRT : R ∩ T = P)
    (hLT : ∀ a ∈ L, a ∈ T → a = e ∨ a = m)
    (hRD : R ⊆ A ∪ T) (hLD : L ⊆ A ∪ T)
    (hXD : X ⊆ (A ∪ T) \ (R ∪ L)) (hYD : Y ⊆ (A ∪ T) \ (R ∪ L))
    (hRL : Disjoint R L) (hXY : Disjoint X Y)
    (hRc : ∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun v => v ∈ R) a b)
    (hLc : ∀ a ∈ L, ∀ b ∈ L, Within G.graph (fun v => v ∈ L) a b)
    (hXc : ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun v => v ∈ X) a b)
    (hYc : ∀ a ∈ Y, ∀ b ∈ Y, Within G.graph (fun v => v ∈ Y) a b)
    (hMc : ∀ a ∈ L.erase e, ∀ b ∈ L.erase e,
      Within G.graph (fun v => v ∈ L.erase e) a b)
    (heL : e ∈ L) (hmL : m ∈ L) (hmT : m ∈ T) (hem : e ≠ m)
    (hp : p ∈ P) (hr : r ∈ P) (hpr : p ≠ r) (hx : x ∈ X ∩ U) (hz : z ∈ Y ∩ U)
    (hgP : ∀ a ∈ P, g a = 1) (hgU : ∀ a ∈ U, g a = 0) :
    ∃ s : Fin G.n → Fin 6,
      (∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → s a ≠ s b) ∧
      (∀ W ∈ [R, X, Y, L.erase e], ∀ a ∈ W, ∀ b ∈ W, s a = s b) ∧
      (∀ W ∈ [R, X, Y, L.erase e], ∀ a ∈ W, ∀ b ∉ W, G.graph.Adj a b → s a ≠ s b) ∧
      s e ≠ s m := by
  classical
  let M := L.erase e
  have hmM : m ∈ M := Finset.mem_erase.mpr ⟨hem.symm, hmL⟩
  have hPR : P ⊆ R := by
    intro a ha
    rw [← hRT] at ha
    exact (Finset.mem_inter.mp ha).1
  have outside {W : Finset (Fin G.n)} (hW : W ⊆ (A ∪ T) \ (R ∪ L))
      {a : Fin G.n} (ha : a ∈ W) : a ∉ R ∧ a ∉ L := by
    simpa only [Finset.mem_union, not_or] using (Finset.mem_sdiff.mp (hW ha)).2
  have gateU {W : Finset (Fin G.n)} (hW : W ⊆ (A ∪ T) \ (R ∪ L))
      {a : Fin G.n} (ha : a ∈ W) (hat : a ∈ T) : a ∈ U := by
    rcases hcover a hat with hu | hp' | hl
    · exact hu
    · exact ((outside hW ha).1 (hPR hp')).elim
    · exact ((outside hW ha).2 hl).elim
  have hRX : Disjoint R X :=
    Finset.disjoint_left.mpr (fun _ ha hb => (outside hXD hb).1 ha)
  have hRY : Disjoint R Y :=
    Finset.disjoint_left.mpr (fun _ ha hb => (outside hYD hb).1 ha)
  have hRM : Disjoint R M :=
    Finset.disjoint_left.mpr (fun _ ha hb =>
      (Finset.disjoint_left.mp hRL) ha (Finset.mem_of_mem_erase hb))
  have hXM : Disjoint X M :=
    Finset.disjoint_left.mpr (fun _ ha hb => (outside hXD ha).2 (Finset.mem_of_mem_erase hb))
  have hYM : Disjoint Y M :=
    Finset.disjoint_left.mpr (fun _ ha hb => (outside hYD ha).2 (Finset.mem_of_mem_erase hb))
  let C (i : Fin 4) := if i.val = 0 then R else if i.val = 1 then X else if i.val = 2 then Y else M
  let rep (i : Fin 4) := if i.val = 0 then p else if i.val = 1 then x else if i.val = 2 then z else m
  have hc0 : C 0 = R := rfl
  have hc1 : C 1 = X := rfl
  have hc2 : C 2 = Y := rfl
  have hc3 : C 3 = M := rfl
  have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    fin_cases i <;> decide
  have hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
    intro i j h
    rcases cases4 i with rfl | rfl | rfl | rfl <;>
      rcases cases4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact (h rfl).elim
      | exact hRX
      | exact hRY
      | exact hRM
      | exact hXY
      | exact hXM
      | exact hYM
      | exact hRX.symm
      | exact hRY.symm
      | exact hRM.symm
      | exact hXY.symm
      | exact hXM.symm
      | exact hYM.symm
  have hsub (i : Fin 4) : C i ⊆ A ∪ T := by
    rcases cases4 i with rfl | rfl | rfl | rfl
    · exact hRD
    · exact fun _ ha => (Finset.mem_sdiff.mp (hXD ha)).1
    · exact fun _ ha => (Finset.mem_sdiff.mp (hYD ha)).1
    · exact fun _ ha => hLD (Finset.mem_of_mem_erase ha)
  have hrep (i : Fin 4) : rep i ∈ C i ∧ rep i ∈ T := by
    rcases cases4 i with rfl | rfl | rfl | rfl
    · exact ⟨hPR hp, hPT hp⟩
    · exact ⟨(Finset.mem_inter.mp hx).1, hUT (Finset.mem_inter.mp hx).2⟩
    · exact ⟨(Finset.mem_inter.mp hz).1, hUT (Finset.mem_inter.mp hz).2⟩
    · exact ⟨hmM, hmT⟩
  have hconn (i : Fin 4) : ∀ a ∈ C i, ∀ b ∈ C i,
      Within G.graph (fun v => v ∈ C i) a b := by
    rcases cases4 i with rfl | rfl | rfl | rfl
    · exact hRc
    · exact hXc
    · exact hYc
    · exact hMc
  have hcol (i : Fin 4) : ∀ a ∈ C i, a ∈ T → g a = g (rep i) := by
    rcases cases4 i with rfl | rfl | rfl | rfl
    · intro a ha hat
      have haP : a ∈ P := by rw [← hRT]; exact Finset.mem_inter.mpr ⟨ha, hat⟩
      exact (hgP a haP).trans (hgP p hp).symm
    · exact fun a ha hat =>
        (hgU a (gateU hXD ha hat)).trans (hgU x (Finset.mem_inter.mp hx).2).symm
    · exact fun a ha hat =>
        (hgU a (gateU hYD ha hat)).trans (hgU z (Finset.mem_inter.mp hz).2).symm
    · intro a ha hat
      have ham := (hLT a (Finset.mem_of_mem_erase ha) hat).resolve_left (Finset.mem_erase.mp ha).1
      exact congrArg g ham
  obtain ⟨s, hsProper, hsConst, hsAdj⟩ :=
    gateBranchColour G A T C rep g r crit hg hdis hsub hrep hconn hcol (hPR hr) hpr
  have index (W : Finset (Fin G.n)) (hW : W ∈ [R, X, Y, M]) : ∃ i, C i = W := by
    simp at hW
    rcases hW with rfl | rfl | rfl | rfl
    · exact ⟨0, hc0⟩
    · exact ⟨1, hc1⟩
    · exact ⟨2, hc2⟩
    · exact ⟨3, hc3⟩
  refine ⟨s, hsProper, ?_, ?_, ?_⟩
  · intro W hW a ha b hb
    obtain ⟨i, rfl⟩ := index W hW
    exact (hsConst i a ha).trans (hsConst i b hb).symm
  · intro W hW a ha b hb edge
    obtain ⟨i, rfl⟩ := index W hW
    exact hsAdj i a ha b hb edge
  · intro eq
    have noEdge (a : Fin G.n) (ha : a ∈ M) : ¬ G.graph.Adj a e := by
      intro edge
      have heM : e ∉ C 3 := by simp [hc3, M]
      exact hsAdj 3 a ha e heM edge ((hsConst 3 a ha).trans eq.symm)
    have avoid {a : Fin G.n} (path : Within G.graph (fun v => v ∈ L) m a) : a ≠ e := by
      induction path with
      | refl => exact hem.symm
      | step q adj hz ih =>
          intro eq'
          rw [eq'] at adj
          exact noEdge _ (Finset.mem_erase.mpr ⟨ih, q.finish⟩) adj
    exact avoid (hLc m hmL e heL) rfl
private theorem gatePaint {V : Type} (G : SimpleGraph V)
    (D R E H U Z : Finset V) (w e : V) (c : V → Fin 6) (iE iH : Fin 6)
    (hc : ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → c a ≠ c b)
    (hU : ∀ a ∈ U, c a = 0)
    (hE : ∀ a ∈ E, a ∈ D ∧ a ∉ R ∧ a ≠ w)
    (hH : ∀ a ∈ H, a ∈ D ∧ a ∉ R ∧ a ≠ w)
    (hEH : Disjoint E H)
    (hanti : ∀ a ∈ E, ∀ b ∈ H, ¬ G.Adj a b)
    (hZ : ∀ a ∈ Z, a ∉ E ∧ a ∉ H)
    (hsep : ∀ a ∈ H, ∀ b ∈ insert e E,
      ¬ Within G (fun v => v ∈ D ∧ v ∉ R ∧ v ≠ w) a b)
    (hEne : iE ≠ c e)
    (hlocal : ∀ (W : Finset V) (i : Fin 6),
      (W = E ∧ i = iE) ∨ (W = H ∧ i = iH) →
      i ≠ c e → ∀ a ∈ W, ∀ b ∈ D, b ∉ W → G.Adj a b → c b ≠ 0 ∧ c b ≠ i)
    (hhard : iH = c e →
      (∀ a ∈ R, c a ≠ 0 ∧ c a ≠ iH) ∧
      (c w ≠ 0 ∧ c w ≠ iH) ∧
      (∀ a ∈ Z, a ≠ e → c a ≠ 0 ∧ c a ≠ iH)) :
    ∃ d : V → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.Adj a b → d a ≠ d b) ∧
      (∀ a ∈ U, a ∈ E → d a = iE) ∧
      (∀ a ∈ U, a ∈ H → d a = iH) ∧
      (∀ a ∈ Z, d a = c a) := by
  classical
  obtain ⟨b, hb, hbH, hbE, hbN, hbZ⟩ :
      ∃ b : V → Fin 6,
        (∀ a ∈ D, ∀ v ∈ D, G.Adj a v → b a ≠ b v) ∧
        (∀ a ∈ U, a ∈ H → b a = iH) ∧
        (∀ a ∈ E, b a = c a) ∧
        (∀ a ∈ E, ∀ v, G.Adj a v → b v = c v) ∧
        (∀ a ∈ Z, b a = c a) := by
    by_cases hi : iH = c e
    · obtain ⟨hR, hw, hfix⟩ := hhard hi
      obtain ⟨b, hb, hbH, hbE, hbN, hbFix⟩ :=
        gateKempe G D R H E w e c iH hc hE hR hw hsep hH
      refine ⟨b, hb, fun a ha haH => hbH a haH (hU a ha),
        fun a ha => hbE a (Finset.mem_insert_of_mem ha), hbN, ?_⟩
      intro a ha
      by_cases hae : a = e
      · subst a
        exact hbE e (Finset.mem_insert_self _ _)
      · exact hbFix a (hfix a ha hae).1 (hfix a ha hae).2
    · let b := gateSwitch c iH (fun a => a ∈ H)
      have fix (a : V) (ha : a ∉ H) : b a = c a := by
        simp [b, gateSwitch, ha]
      refine ⟨b, ?_, ?_, ?_, ?_, fun a ha => fix a (hZ a ha).2⟩
      · apply gateSwitch_proper G D c iH _ hc
        intro a _ v hv ha hn edge _
        exact hlocal H iH (Or.inr ⟨rfl, rfl⟩) hi a ha v hv hn edge
      · intro a ha haH
        simp [b, gateSwitch, haH, hU a ha]
      · exact fun a ha => fix a (Finset.disjoint_left.mp hEH ha)
      · intro a ha v edge
        exact fix v (fun hv => hanti a ha v hv edge)
  let d := gateSwitch b iE (fun a => a ∈ E)
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · apply gateSwitch_proper G D b iE _ hb
    intro a _ v hv ha hnv edge _
    rw [hbN a ha v edge]
    exact hlocal E iE (Or.inl ⟨rfl, rfl⟩) hEne a ha v hv hnv edge
  · intro a ha haE
    simp [d, gateSwitch, haE, hbE a haE, hU a ha]
  · intro a ha haH
    have hnaE : a ∉ E := fun haE => (Finset.disjoint_left.mp hEH) haE haH
    simpa [d, gateSwitch, hnaE] using hbH a ha haH
  · intro a ha
    simpa [d, gateSwitch, (hZ a ha).1] using hbZ a ha
theorem reversible_gate_gluing : ∀ (G : Graph) (T A B U P R L X Y : Finset (Fin G.n)) (y t w : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let conn := fun (W : Finset (Fin G.n)) => ∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun z => z ∈ W) a b; let touch := fun (W Z : Finset (Fin G.n)) => ∃ a ∈ W, ∃ b ∈ Z, G.graph.Adj a b; let proper := fun (c : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → touch {y} P → proper f → proper g → (∀ u ∈ U, g u = 0) → (∀ p ∈ P, g p = 1 ∧ f p = 1) → g y = 2 → g t = 3 → f t = 1 → (∀ v ∈ D, f v = g v ∨ f v = Equiv.swap (1 : Fin 6) 3 (g v)) → R ⊆ D → L ⊆ D → R ∩ T = P → L ∩ T = {y,t} → conn R → conn L → conn (L.erase y) → conn (L.erase t) → (∀ v ∈ R, g v = 1 ∨ g v = 4) → (∀ v ∈ L, g v = 2 ∨ g v = 3) → Disjoint X Y → U ⊆ X ∪ Y → (∀ W ∈ [X,Y], W ⊆ D \ (R ∪ L) ∧ (W ∩ U).Nonempty ∧ conn W ∧ (∀ a ∈ W, ∀ b ∈ D \ (R ∪ L), G.graph.Adj a b → b ∈ W)) → touch X {t} → touch Y {y} → ¬ touch X {y} → ¬ touch Y {t} → w ∈ L → (∀ a ∈ insert y Y, ∀ b ∈ insert t X, ¬ Within G.graph (fun z => z ∈ D ∧ z ∉ R ∧ z ≠ w) a b) → False := by
  classical
  intro G T A B U P R L X Y y t w f g D conn touch proper
  intro crit sep hT hsplit _ hPsep hyt _ hPcard alpha hyP hf hg hgU hgP hgy hgt hft
  intro hfg hRD hLD hRT hLT hRc hLc hLy hLt hRg hLg hXY hUcov hW
  intro hXt hYy _ hYt hw hcut
  obtain ⟨hxD, ⟨x, hx⟩, hxC, hxClosed⟩ := hW X (by simp)
  obtain ⟨hzD, ⟨z, hz⟩, hzC, hzClosed⟩ := hW Y (by simp)
  have hxX := (Finset.mem_inter.mp hx).1
  have hzY := (Finset.mem_inter.mp hz).1
  have hpair : ∃ p ∈ P, ∃ r ∈ P, p ≠ r := by
    first
    | exact Finset.one_lt_card.mp (by omega)
    | by_contra! h
      have hh : P.card ≤ 1 := Finset.card_le_one.mpr h
      omega
  obtain ⟨p, hp, r, hr, hpr⟩ := hpair
  have hUT : U ⊆ T := by intro a ha; simp [hsplit, ha]
  have hPT : P ⊆ T := by intro a ha; simp [hsplit, ha]
  have hPR : P ⊆ R := by
    intro a ha
    rw [← hRT] at ha
    exact (Finset.mem_inter.mp ha).1
  have hyT : y ∈ T := by simp [hsplit]
  have htT : t ∈ T := by simp [hsplit]
  have endsL : ∀ a ∈ ({y,t} : Finset _), a ∈ L := by
    intro a ha
    rw [← hLT] at ha
    exact (Finset.mem_inter.mp ha).1
  have hyL := endsL y (by simp)
  have htL := endsL t (by simp)
  have cover (a : Fin G.n) (ha : a ∈ T) : a ∈ U ∨ a ∈ P ∨ a = y ∨ a = t := by
    simpa only [hsplit, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      or_assoc] using ha
  have hRL : Disjoint R L := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases hRg a ha with h | h <;> rcases hLg a hb with h' | h' <;> omega
  let e := if g w = 2 then t else y
  let m := if g w = 2 then y else t
  let E := if g w = 2 then X else Y
  let H := if g w = 2 then Y else X
  have heL : e ∈ L := by by_cases hw2 : g w = 2 <;> simp [e, hw2, hyL, htL]
  have hmL : m ∈ L := by by_cases hw2 : g w = 2 <;> simp [m, hw2, hyL, htL]
  have hmT : m ∈ T := by by_cases hw2 : g w = 2 <;> simp [m, hw2, hyT, htT]
  have hem : e ≠ m := by by_cases hw2 : g w = 2 <;> simp [e, m, hw2, hyt, hyt.symm]
  have hmM : m ∈ L.erase e := Finset.mem_erase.mpr ⟨hem.symm, hmL⟩
  have hMc : conn (L.erase e) := by
    by_cases hw2 : g w = 2
    · simpa [e, hw2] using hLt
    · simpa [e, hw2] using hLy
  have hcoverL (a : Fin G.n) (ha : a ∈ T) : a ∈ U ∨ a ∈ P ∨ a ∈ L := by
    rcases cover a ha with ha | ha | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hyL)
    · exact Or.inr (Or.inr htL)
  have hLT' (a : Fin G.n) (ha : a ∈ L) (hat : a ∈ T) : a = e ∨ a = m := by
    have hh : a ∈ ({y,t} : Finset _) := hLT ▸ Finset.mem_inter.mpr ⟨ha, hat⟩
    by_cases hw2 : g w = 2 <;> simpa [e, m, hw2, or_comm] using hh
  obtain ⟨s, hsProper, hsConst, hsAdj, hsem⟩ :=
    gateSideColour G A T U P R L X Y e m p r x z g crit hg hcoverL hUT hPT hRT hLT'
      hRD hLD hxD hzD hRL hXY hRc hLc hxC hzC hMc heL hmL hmT hem hp hr hpr hx hz
      (fun a ha => (hgP a ha).1) hgU
  have sR (a : Fin G.n) (ha : a ∈ R) : s a = s p :=
    hsConst R (by simp) a ha p (hPR hp)
  have sX (a : Fin G.n) (ha : a ∈ X) : s a = s x :=
    hsConst X (by simp) a ha x hxX
  have sY (a : Fin G.n) (ha : a ∈ Y) : s a = s z :=
    hsConst Y (by simp) a ha z hzY
  have hytS : s y ≠ s t := by
    by_cases hw2 : g w = 2
    · simpa [e, m, hw2] using hsem.symm
    · simpa [e, m, hw2] using hsem
  have hyS : s y ≠ s p := by
    obtain ⟨a, ha, b, hb, edge⟩ := hyP
    have eq : a = y := Finset.mem_singleton.mp ha
    rw [eq] at edge
    have hny : y ∉ R := fun hh => (Finset.disjoint_left.mp hRL) hh hyL
    intro eq'
    exact hsAdj R (by simp) b (hPR hb) y hny edge.symm ((sR b (hPR hb)).trans eq'.symm)
  have gateD (W : Finset (Fin G.n)) (hW' : W = X ∨ W = Y) : W ⊆ D \ (R ∪ L) := by
    rcases hW' with rfl | rfl <;> assumption
  have gateClosed (W : Finset (Fin G.n)) (hW' : W = X ∨ W = Y) :
      ∀ a ∈ W, ∀ b ∈ D \ (R ∪ L), G.graph.Adj a b → b ∈ W := by
    rcases hW' with rfl | rfl <;> assumption
  have gateOut {W : Finset (Fin G.n)} (hW' : W = X ∨ W = Y)
      {a : Fin G.n} (ha : a ∈ W) : a ∉ R ∪ L :=
    (Finset.mem_sdiff.mp (gateD W hW' ha)).2
  have nmerge : s z = s t → s t ≠ s p := by
    intro hzt htp
    have hPt (a : Fin G.n) (ha : a ∈ P) : ¬ G.graph.Adj a t := by
      intro edge
      exact hsAdj R (by simp) a (hPR ha) t
        (fun hh => (Finset.disjoint_left.mp hRL) hh htL) edge
        ((sR a (hPR ha)).trans htp.symm)
    have hPz (a : Fin G.n) (ha : a ∈ P) : ¬ G.graph.Adj a z := by
      intro edge
      exact hsAdj R (by simp) a (hPR ha) z
        (fun hh => gateOut (Or.inr rfl) hzY (Finset.mem_union_left _ hh)) edge
        ((sR a (hPR ha)).trans (hzt.trans htp).symm)
    have hzt' : ¬ G.graph.Adj z t := fun edge => hYt ⟨z, hzY, t, by simp, edge⟩
    have htP : t ∉ P := fun hh => (Finset.disjoint_left.mp hPsep) hh (by simp)
    have hzP : z ∉ P := fun hh => gateOut (Or.inr rfl) hzY (Finset.mem_union_left _ (hPR hh))
    have hztne : z ≠ t := by
      intro eq
      exact gateOut (Or.inr rfl) hzY (Finset.mem_union_right _ (eq.symm ▸ htL))
    let I := insert z (insert t P)
    have hI : I ⊆ T := by
      intro a ha
      simp only [I, Finset.mem_insert] at ha
      rcases ha with rfl | rfl | ha
      · exact hUT (Finset.mem_inter.mp hz).2
      · exact htT
      · exact hPT ha
    have hind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro a ha b hb hab
      change a ∈ I at ha
      change b ∈ I at hb
      simp only [I, Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact (hab rfl).elim
      · exact hzt'
      · exact fun edge => hPz _ hb edge.symm
      · exact fun edge => hzt' edge.symm
      · exact (hab rfl).elim
      · exact fun edge => hPt _ hb edge.symm
      · exact hPz _ ha
      · exact hPt _ ha
      · exact fun edge => hg _ (hRD (hPR ha)) _ (hRD (hPR hb)) edge
          ((hgP _ ha).1.trans (hgP _ hb).1.symm)
    have hn : z ∉ insert t P := by simp [hztne, hzP]
    have hcard : I.card = 4 := by
      change (insert z (insert t P)).card = 4
      rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem htP, hPcard]
    have hle := alpha I hI hind
    omega
  let k : Fin 6 → Fin 6 := fun i =>
    if i = s p then 1 else if i = s y then 2 else if i = s t then 3
    else if i = s x then 0 else 5
  let back : Fin 6 → Fin 6 := fun i =>
    if i = 1 then s p else if i = 2 then s y else if i = 3 then s t
    else if i = 0 then s x else s z
  let seen := fun i => i = s p ∨ i = s y ∨ i = s t ∨ i = s x ∨ i = s z
  have round (i : Fin 6) (hi : seen i) : back (k i) = i := by
    change i = s p ∨ i = s y ∨ i = s t ∨ i = s x ∨ i = s z at hi
    unfold k
    split_ifs <;> simp [back] <;> symm <;> tauto
  have inj {i j : Fin 6} (hi : seen i) (hj : seen j) (eq : k i = k j) : i = j :=
    (round i hi).symm.trans ((congrArg back eq).trans (round j hj))
  have spSeen : seen (s p) := Or.inl rfl
  have sySeen : seen (s y) := Or.inr (Or.inl rfl)
  have stSeen : seen (s t) := Or.inr (Or.inr (Or.inl rfl))
  have gateSeen {W : Finset (Fin G.n)} (hW' : W = X ∨ W = Y)
      {a : Fin G.n} (ha : a ∈ W) : seen (s a) := by
    rcases hW' with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sX a ha))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (sY a ha))))
  have kp : k (s p) = 1 := by simp [k]
  have ky : k (s y) = 2 := by simp [k, hyS]
  have kt : k (s t) = if s t = s p then 1 else 3 := by simp [k, hytS.symm]
  have no4 (i : Fin 6) : k i ≠ 4 := by unfold k; split_ifs <;> decide
  have no3 (hm : s t = s p) (i : Fin 6) : k i ≠ 3 := by
    by_cases hi : i = s p
    · simp [k, hi]
    · simp only [k, hm, if_neg hi]
      split_ifs <;> decide
  let c := if s t = s p then f else g
  have hc : proper c := by
    by_cases hm : s t = s p
    · simpa [c, hm] using hf
    · simpa [c, hm] using hg
  have crel (a : Fin G.n) (ha : a ∈ D) :
      c a = g a ∨ c a = Equiv.swap (1 : Fin 6) 3 (g a) := by
    by_cases hm : s t = s p
    · simpa [c, hm] using hfg a ha
    · exact Or.inl (by simp [c, hm])
  have cu (a : Fin G.n) (ha : a ∈ U) : c a = 0 := by
    rcases crel a (Finset.mem_union_right _ (hUT ha)) with h | h <;>
      rw [h, hgU a ha] <;> decide
  have cp (a : Fin G.n) (ha : a ∈ P) : c a = 1 := by
    by_cases hm : s t = s p <;> simp [c, hm, (hgP a ha).1, (hgP a ha).2]
  have cy : c y = 2 := by
    rcases crel y (hLD hyL) with h | h <;> rw [h, hgy] <;> decide
  have ct : c t = k (s t) := by
    rw [kt]
    by_cases hm : s t = s p <;> simp [c, hm, hft, hgt]
  have cyk : c y = k (s y) := cy.trans ky.symm
  have cek : c e = k (s e) ∧ c m = k (s m) := by
    by_cases hw2 : g w = 2 <;> simp [e, m, hw2, cyk, ct]
  have emSeen : seen (s e) ∧ seen (s m) := by
    by_cases hw2 : g w = 2 <;> simp [e, m, hw2, sySeen, stSeen]
  have cR (a : Fin G.n) (ha : a ∈ R) : c a = 1 ∨ c a = 3 ∨ c a = 4 := by
    rcases crel a (hRD ha) with h | h <;> rcases hRg a ha with h' | h' <;>
      rw [h, h'] <;> decide
  have cL (a : Fin G.n) (ha : a ∈ L) : c a = 2 ∨ c a = 1 ∨ c a = 3 := by
    rcases crel a (hLD ha) with h | h <;> rcases hLg a ha with h' | h' <;>
      rw [h, h'] <;> decide
  have Rmatch {a : Fin G.n} (ha : a ∈ R) {i : Fin 6} (eq : c a = k i) : k i = 1 := by
    by_cases hm : s t = s p
    · rcases cR a ha with h | h | h
      · exact eq.symm.trans h
      · exact (no3 hm i (eq.symm.trans h)).elim
      · exact (no4 i (eq.symm.trans h)).elim
    · rcases hRg a ha with h | h
      · simpa [c, hm, h] using eq.symm
      · exact (no4 i (by simpa [c, hm, h] using eq.symm)).elim
  have Lmatch {a : Fin G.n} (ha : a ∈ L) {i : Fin 6} (eq : c a = k i) :
      k i = c y ∨ k i = c t := by
    by_cases hm : s t = s p
    · rcases cL a ha with h | h | h
      · exact Or.inl (eq.symm.trans (h.trans cy.symm))
      · exact Or.inr (eq.symm.trans (h.trans (by simp [c, hm, hft])))
      · exact (no3 hm i (eq.symm.trans h)).elim
    · rcases hLg a ha with h | h
      · exact Or.inl (by simpa [c, hm, h, hgy] using eq.symm)
      · exact Or.inr (by simpa [c, hm, h, hgt] using eq.symm)
  let iE := if g w = 2 then k (s x) else k (s z)
  let iH := if g w = 2 then k (s z) else k (s x)
  have Ecase : E = X ∨ E = Y := by by_cases hw2 : g w = 2 <;> simp [E, hw2]
  have Hcase : H = X ∨ H = Y := by by_cases hw2 : g w = 2 <;> simp [H, hw2]
  have codeE (a : Fin G.n) (ha : a ∈ E) : k (s a) = iE := by
    by_cases hw2 : g w = 2
    · simpa [iE, hw2] using congrArg k (sX a (by simpa [E, hw2] using ha))
    · simpa [iE, hw2] using congrArg k (sY a (by simpa [E, hw2] using ha))
  have codeH (a : Fin G.n) (ha : a ∈ H) : k (s a) = iH := by
    by_cases hw2 : g w = 2
    · simpa [iH, hw2] using congrArg k (sY a (by simpa [H, hw2] using ha))
    · simpa [iH, hw2] using congrArg k (sX a (by simpa [H, hw2] using ha))
  have disEH : Disjoint E H := by
    by_cases hw2 : g w = 2
    · simpa [E, H, hw2] using hXY
    · simpa [E, H, hw2] using hXY.symm
  have gateQ (W : Finset (Fin G.n)) (hW' : W = X ∨ W = Y) (a : Fin G.n) (ha : a ∈ W) :
      a ∈ D ∧ a ∉ R ∧ a ≠ w := by
    have hout := gateOut hW' ha
    exact ⟨(Finset.mem_sdiff.mp (gateD W hW' ha)).1,
      fun hr' => hout (Finset.mem_union_left _ hr'),
      fun eq => hout (Finset.mem_union_right _ (eq.symm ▸ hw))⟩
  have dir : ∀ a ∈ H, ∀ b ∈ insert e E,
      ¬ Within G.graph (fun v => v ∈ D ∧ v ∉ R ∧ v ≠ w) a b := by
    by_cases hw2 : g w = 2
    · simp only [H, E, e, if_pos hw2]
      exact fun a ha b hb => hcut a (Finset.mem_insert_of_mem ha) b hb
    · simp only [H, E, e, if_neg hw2]
      exact fun a ha b hb path => hcut b hb a (Finset.mem_insert_of_mem ha) path.reverse
  have listGate {W : Finset (Fin G.n)} (hW' : W = X ∨ W = Y) :
      W ∈ [R, X, Y, L.erase e] := by rcases hW' with rfl | rfl <;> simp
  have easy : iE ≠ c e := by
    have htch : touch E {e} := by
      by_cases hw2 : g w = 2
      · simpa [E, e, hw2] using hXt
      · simpa [E, e, hw2] using hYy
    obtain ⟨a, ha, b, hb, edge⟩ := htch
    have eq : b = e := Finset.mem_singleton.mp hb
    rw [eq] at edge
    intro heq
    have hne : e ∉ E := fun he' => gateOut Ecase he' (Finset.mem_union_right _ heL)
    exact hsAdj E (listGate Ecase) a ha e hne edge
      (inj (gateSeen Ecase ha) emSeen.1 ((codeE a ha).trans (heq.trans cek.1)))
  have localGuard (W : Finset (Fin G.n)) (i : Fin 6)
      (hWi : (W = E ∧ i = iE) ∨ (W = H ∧ i = iH)) (hi : i ≠ c e)
      (a : Fin G.n) (ha : a ∈ W) (b : Fin G.n) (hb : b ∈ D)
      (hnb : b ∉ W) (edge : G.graph.Adj a b) : c b ≠ 0 ∧ c b ≠ i := by
    have ⟨hW', hk⟩ : (W = X ∨ W = Y) ∧ k (s a) = i := by
      rcases hWi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Ecase, codeE a ha⟩
      · exact ⟨Hcase, codeH a ha⟩
    have hbl : b ∈ R ∪ L := by
      by_contra hn
      exact hnb (gateClosed W hW' a ha b (Finset.mem_sdiff.mpr ⟨hb, hn⟩) edge)
    have hdiff := hsAdj W (listGate hW') a ha b hnb edge
    rcases Finset.mem_union.mp hbl with hbr | hbl
    · refine ⟨?_, ?_⟩
      · intro h0
        rcases cR b hbr with h | h | h <;> omega
      · intro eq
        have eq' : c b = k (s a) := eq.trans hk.symm
        exact hdiff ((inj (gateSeen hW' ha) spSeen ((Rmatch hbr eq').trans kp.symm)).trans
          (sR b hbr).symm)
    · refine ⟨?_, ?_⟩
      · intro h0
        rcases cL b hbl with h | h | h <;> omega
      · intro eq
        have hbe : b ≠ e := fun heq => hi (eq.symm.trans (congrArg c heq))
        have hh := Lmatch hbl (eq.trans hk.symm)
        have hm : k (s a) = c m := by
          by_cases hw2 : g w = 2
          · have hn : k (s a) ≠ c t := by simpa [hk, e, hw2] using hi
            simpa [m, hw2] using hh.resolve_right hn
          · have hn : k (s a) ≠ c y := by simpa [hk, e, hw2] using hi
            simpa [m, hw2] using hh.resolve_left hn
        have hbM : b ∈ L.erase e := Finset.mem_erase.mpr ⟨hbe, hbl⟩
        exact hdiff ((inj (gateSeen hW' ha) emSeen.2 (hm.trans cek.2)).trans
          (hsConst (L.erase e) (by simp) b hbM m hmM).symm)
  let Z := P ∪ ({y,t} : Finset (Fin G.n))
  have Zout (a : Fin G.n) (ha : a ∈ Z) : a ∉ E ∧ a ∉ H := by
    have hzRL : a ∈ R ∪ L := (Finset.mem_union.mp ha).elim
      (fun hp' => Finset.mem_union_left _ (hPR hp'))
      (fun hl => Finset.mem_union_right _ (endsL a hl))
    exact ⟨fun he' => gateOut Ecase he' hzRL, fun hh' => gateOut Hcase hh' hzRL⟩
  have hard (hi : iH = c e) :
      (∀ a ∈ R, c a ≠ 0 ∧ c a ≠ iH) ∧
      (c w ≠ 0 ∧ c w ≠ iH) ∧
      (∀ a ∈ Z, a ≠ e → c a ≠ 0 ∧ c a ≠ iH) := by
    by_cases hw2 : g w = 2
    · have hzt : s z = s t := by
        apply inj (gateSeen (Or.inr rfl) hzY) stSeen
        simpa [iH, e, hw2, ct] using hi
      have hn := nmerge hzt
      have cg : c = g := by simp [c, hn]
      have he3 : iH = 3 := by rw [hi, cg]; simp [e, hw2, hgt]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases hRg a ha with h | h <;> rw [he3, cg, h] <;> decide
      · rw [he3, cg, hw2]
        decide
      · intro a ha hae
        have hat : a ≠ t := by simpa [e, hw2] using hae
        rcases Finset.mem_union.mp ha with hp' | hends
        · rw [cp a hp', he3]
          decide
        · have hay : a = y := by simpa [hat] using hends
          rw [hay, cy, he3]
          decide
    · have he2 : iH = 2 := by rw [hi]; simp [e, hw2, cy]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases cR a ha with h | h | h <;> rw [he2, h] <;> decide
      · have hw3 := (hLg w hw).resolve_left hw2
        rcases crel w (hLD hw) with h | h <;> rw [he2, h, hw3] <;> decide
      · intro a ha hae
        have hay : a ≠ y := by simpa [e, hw2] using hae
        rcases Finset.mem_union.mp ha with hp' | hends
        · rw [cp a hp', he2]
          decide
        · have hat : a = t := by simpa [hay] using hends
          rw [hat, ct, kt, he2]
          split_ifs <;> decide
  obtain ⟨d, hd, hdE, hdH, hdZ⟩ :=
    gatePaint G.graph D R E H U Z w e c iE iH hc cu (gateQ E Ecase) (gateQ H Hcase)
      disEH
      (fun a ha b hb edge => (Finset.disjoint_left.mp disEH)
        (gateClosed E Ecase a ha b (gateD H Hcase hb) edge) hb)
      Zout (fun a ha b hb => dir a ha b (by simpa only [Finset.mem_insert] using hb))
      easy localGuard hard
  have boundary (a : Fin G.n) (ha : a ∈ T) : d a = k (s a) := by
    rcases cover a ha with hu | hp' | hay | hat
    · have huv := Finset.mem_union.mp (hUcov hu)
      have hh : a ∈ E ∨ a ∈ H := by
        by_cases hw2 : g w = 2
        · simpa [E, H, hw2] using huv
        · simpa [E, H, hw2, or_comm] using huv
      rcases hh with hea | hha
      · exact (hdE a hu hea).trans (codeE a hea).symm
      · exact (hdH a hu hha).trans (codeH a hha).symm
    · rw [hdZ a (Finset.mem_union_left _ hp'), cp a hp', sR a (hPR hp'), kp]
    · rw [hay]
      exact (hdZ y (by simp [Z])).trans cyk
    · rw [hat]
      exact (hdZ t (by simp [Z])).trans ct
  have seenT (a : Fin G.n) (ha : a ∈ T) : seen (s a) := by
    rcases cover a ha with hu | hp' | hay | hat
    · rcases Finset.mem_union.mp (hUcov hu) with hx' | hy'
      · exact gateSeen (Or.inl rfl) hx'
      · exact gateSeen (Or.inr rfl) hy'
    · exact Or.inl (sR a (hPR hp'))
    · rw [hay]
      exact sySeen
    · rw [hat]
      exact stSeen
  have hdProper : ∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → d a ≠ d b := by
    intro a ha b hb edge
    have inside (v : Fin G.n) (hv : v ∉ B) : v ∈ D := by
      by_cases hvA : v ∈ A
      · exact Finset.mem_union_left _ hvA
      · exact Finset.mem_union_right _ ((hT v).mpr ⟨hvA, hv⟩)
    exact hd a (inside a ha) b (inside b hb) edge
  have matchPartition : ∀ a ∉ A, a ∉ B → ∀ b ∉ A, b ∉ B →
      (d a = d b ↔ s a = s b) := by
    intro a haA haB b hbA hbB
    have ha := (hT a).mpr ⟨haA, haB⟩
    have hb := (hT b).mpr ⟨hbA, hbB⟩
    rw [boundary a ha, boundary b hb]
    exact ⟨inj (seenT a ha) (seenT b hb), congrArg k⟩
  have hcol : G.graph.Colorable 6 :=
    PaperFour.Glue.partition_glue G 6 A B d s sep hdProper hsProper matchPartition
  have hn : ¬ G.graph.Colorable 6 := by
    first
    | exact crit.1
    | exact crit.2
    | cases crit <;> assumption
  exact hn hcol

end PaperFour.ReversibleGateGluing

#print axioms PaperFour.ReversibleGateGluing.reversible_gate_gluing
