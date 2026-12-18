import PaperFour.IsolatedDoubleNoRainbowKempeObstruction
import PaperFour.MarkedPairTwoSparePaths
import PaperFour.Glue

namespace PaperFour.FourTriplePathOffDiagonalDemand
open C21 C21.Graph Finset
open scoped Classical
private theorem sendColour (s : Equiv.Perm (Fin 6)) (x y : Fin 6) :
    ∃ t : Equiv.Perm (Fin 6), t x = y ∧
      ∀ v, v ≠ x → s v ≠ y → t v = s v := by
  refine ⟨s.trans (Equiv.swap (s x) y), ?_, ?_⟩
  · change Equiv.swap (s x) y (s x) = y
    simp
  · intro v hv hy
    change Equiv.swap (s x) y (s v) = s v
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hv (s.injective e)) hy

private theorem normalizeThree (x y z : Fin 6)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ s : Equiv.Perm (Fin 6), s x = 0 ∧ s y = 1 ∧ s z = 2 := by
  obtain ⟨s, hs, _⟩ := sendColour (Equiv.refl _) x 0
  obtain ⟨t, ht, ht'⟩ := sendColour s y 1
  have ht0 : t x = 0 := (ht' x hxy (by rw [hs]; decide)).trans hs
  obtain ⟨p, hp, hp'⟩ := sendColour t z 2
  exact ⟨p, (hp' x hxz (by rw [ht0]; decide)).trans ht0,
    (hp' y hyz (by rw [ht]; decide)).trans ht, hp⟩

private theorem withinOfWalk {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    {x y : V} (s : H.Walk x y) :
    (∀ v ∈ s.support, P v) → Within H P x y := by
  induction s with
  | nil =>
      intro h
      exact .refl (h _ (by simp))
  | @cons u v w e s ih =>
      intro h
      have hu : P u := h u (by simp)
      have hvw : Within H P v w := ih (by
        intro z hz
        exact h z (by simp [SimpleGraph.Walk.support, hz]))
      exact ((Within.refl hu).step e hvw.start).trans hvw

theorem four_triple_path_off_diagonal_demand : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (l a b r : Fin G.n), let W := ({l,a,b,r} : Finset (Fin G.n)); let K := ({1,2,3} : Finset (Fin 6)); let proper := fun (E : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ x ∈ E ∪ T, ∀ y ∈ E ∪ T, G.graph.Adj x y → g x ≠ g y; let exactU := fun (g : Fin G.n → Fin 6) => ∀ u ∈ U, ∀ w ∈ T, g w = g u ↔ w ∈ U; let own := fun (E P : Finset (Fin G.n)) => ∃ g, proper E g ∧ exactU g ∧ (∀ x ∈ W, ∀ y ∈ W, g x = g y ↔ x = y ∨ (x ∈ P ∧ y ∈ P)); let link := fun (E : Finset (Fin G.n)) (g : Fin G.n → Fin 6) (i j : Fin 6) (x y : Fin G.n) => Within G.graph (fun w => w ∈ E ∪ T ∧ (g w = i ∨ g w = j)) x y; let obstruct := fun (E : Finset (Fin G.n)) => ∃ (p q z t : Fin G.n) (g : Fin G.n → Fin 6), [p,q,z,t].Nodup ∧ W = {p,q,z,t} ∧ proper E g ∧ (∀ u ∈ U, g u = 0) ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ link E g 1 4 p q ∧ link E g 1 5 p q ∧ ((g t = 2 ∧ link E g 2 3 z t) ∨ (g t = 3 ∧ ∀ i ∈ K, ∀ j ∈ K, i < j → (∀ x ∈ W, ∀ y ∈ W, g x = i → g y = j → ¬ G.graph.Adj x y) → ∃ e, proper E e ∧ (∀ w ∈ E ∪ T, e w = g w ∨ e w = Equiv.swap i j (g w)) ∧ (∀ w ∈ W, g w = i ∨ g w = j → e w = i))); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [l,a,b,r].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y ↔ ({x,y} : Finset (Fin G.n)) = {l,a} ∨ ({x,y} : Finset (Fin G.n)) = {a,b} ∨ ({x,y} : Finset (Fin G.n)) = {b,r}) → own A {l,r} → (∃ f, proper B f ∧ exactU f) → own B {a,r} ∨ own B {b,l} ∨ obstruct A ∨ obstruct B := by
  classical
  intro G T A B U l a b r W K proper exactU own link obstruct
  intro hcrit hsep hcover hnd hT hd hcard hedges hown hB
  obtain ⟨hla, hlb, hlr, hab, har, hbr⟩ :
      l ≠ a ∧ l ≠ b ∧ l ≠ r ∧ a ≠ b ∧ a ≠ r ∧ b ≠ r := by
    simpa [List.nodup_cons, and_assoc] using hnd
  have hl : l ∈ W := by simp [W]
  have ha : a ∈ W := by simp [W]
  have hb : b ∈ W := by simp [W]
  have hr : r ∈ W := by simp [W]
  have ela := (hedges l hl a ha).2 (Or.inl rfl)
  have eab := (hedges a ha b hb).2 (Or.inr (Or.inl rfl))
  have ebr := (hedges b hb r hr).2 (Or.inr (Or.inr rfl))
  have uT : U ⊆ T := by
    intro x hx
    rw [hT]
    exact mem_union.mpr (Or.inl hx)
  have wT : W ⊆ T := by
    intro x hx
    rw [hT]
    exact mem_union.mpr (Or.inr hx)
  have onW (E : Finset (Fin G.n)) : W ⊆ E ∪ T :=
    fun _ hx => mem_union.mpr (Or.inr (wT hx))
  obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have sameU (f : Fin G.n → Fin 6) (hf : exactU f) (v : Fin G.n)
      (hv : v ∈ U) : f v = f u :=
    (hf u hu v (uT hv)).2 hv
  have diffU (f : Fin G.n → Fin 6) (hf : exactU f) (v : Fin G.n)
      (hv : v ∈ W) : f u ≠ f v := by
    intro e
    exact Finset.disjoint_left.mp hd ((hf u hu v (wT hv)).1 e.symm) hv
  have ncol : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2
    | exact hcrit.not_colorable
    | exact hcrit.notColorable
    | exact hcrit.noncolorable
    | unfold SevenColour.CriticalAt at hcrit
      aesop
  have incompatible (f g : Fin G.n → Fin 6) (hf : proper A f) (hg : proper B g)
      (hfu : exactU f) (hgu : exactU g)
      (hm : ∀ x ∈ W, ∀ y ∈ W, f x = f y ↔ g x = g y) : False := by
    apply ncol
    refine PaperFour.Glue.partition_glue G 6 A B f g hsep ?_ ?_ ?_
    · have side : ∀ x, x ∉ B → x ∈ A ∪ T := by
        intro x hx
        by_cases h : x ∈ A
        · exact mem_union.mpr (Or.inl h)
        · exact mem_union.mpr (Or.inr ((hcover x).2 ⟨h, hx⟩))
      intro x hx y hy e
      exact hf x (side x hx) y (side y hy) e
    · have side : ∀ x, x ∉ A → x ∈ B ∪ T := by
        intro x hx
        by_cases h : x ∈ B
        · exact mem_union.mpr (Or.inl h)
        · exact mem_union.mpr (Or.inr ((hcover x).2 ⟨hx, h⟩))
      intro x hx y hy e
      exact hg x (side x hx) y (side y hy) e
    · intro x hxA hxB y hyA hyB
      have hx := (hcover x).2 ⟨hxA, hxB⟩
      have hy := (hcover y).2 ⟨hyA, hyB⟩
      have hx' : x ∈ U ∨ x ∈ W := mem_union.mp (hT ▸ hx)
      have hy' : y ∈ U ∨ y ∈ W := mem_union.mp (hT ▸ hy)
      rcases hx' with hxU | hxW
      · simpa only [eq_comm] using (hfu x hxU y hy).trans (hgu x hxU y hy).symm
      · rcases hy' with hyU | hyW
        · exact (hfu y hyU x hx).trans (hgu y hyU x hx).symm
        · exact hm x hxW y hyW
  obtain ⟨fA, hfA, hfuA, hsymbol⟩ := hown
  by_cases rainbowA : ∃ f, proper A f ∧ exactU f ∧ Set.InjOn f ↑W
  · obtain ⟨fR, hfR, hfuR, hinjR⟩ := rainbowA
    have noRainbowB : ¬ ∃ f, proper B f ∧ exactU f ∧ Set.InjOn f ↑W := by
      rintro ⟨f, hf, hfu, hinj⟩
      apply incompatible fR f hfR hf hfuR hfu
      intro x hx y hy
      exact ⟨fun e => congrArg f (hinjR hx hy e),
        fun e => congrArg fR (hinj hx hy e)⟩
    obtain ⟨f, hf, hfu⟩ := hB
    have cLA := hf l (onW B hl) a (onW B ha) ela
    have cAB := hf a (onW B ha) b (onW B hb) eab
    have cBR := hf b (onW B hb) r (onW B hr) ebr
    let R (P : Finset (Fin G.n)) (x y : Fin G.n) : Prop :=
      x = y ∨ (x ∈ P ∧ y ∈ P)
    have pattern (P : Finset (Fin G.n))
        (qLA : f l = f a ↔ R P l a) (qLB : f l = f b ↔ R P l b)
        (qLR : f l = f r ↔ R P l r) (qAB : f a = f b ↔ R P a b)
        (qAR : f a = f r ↔ R P a r) (qBR : f b = f r ↔ R P b r) :
        ∀ x ∈ W, ∀ y ∈ W, f x = f y ↔ R P x y := by
      have diag (x : Fin G.n) : f x = f x ↔ R P x x :=
        ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      have symm (x y : Fin G.n) (h : R P x y) : R P y x :=
        h.elim (fun e => Or.inl e.symm) (fun e => Or.inr ⟨e.2, e.1⟩)
      have flip (x y : Fin G.n) (h : f x = f y ↔ R P x y) :
          f y = f x ↔ R P y x :=
        ⟨fun e => symm x y (h.mp e.symm), fun e => (h.mpr (symm y x e)).symm⟩
      intro x hx y hy
      simp only [W, mem_insert, mem_singleton] at hx hy
      rcases hx with ex | ex | ex | ex <;>
        rcases hy with ey | ey | ey | ey <;> rw [ex, ey]
      · exact diag l
      · exact qLA
      · exact qLB
      · exact qLR
      · exact flip _ _ qLA
      · exact diag a
      · exact qAB
      · exact qAR
      · exact flip _ _ qLB
      · exact flip _ _ qAB
      · exact diag b
      · exact qBR
      · exact flip _ _ qLR
      · exact flip _ _ qAR
      · exact flip _ _ qBR
      · exact diag r
    by_cases cLR : f l = f r
    · have nLB : f l ≠ f b := fun e => cBR (e.symm.trans cLR)
      have nAR : f a ≠ f r := fun e => cLA (cLR.trans e.symm)
      have hp : ∀ x ∈ W, ∀ y ∈ W, f x = f y ↔ R {l,r} x y := by
        refine pattern {l,r} (iff_of_false cLA ?_) (iff_of_false nLB ?_)
          (iff_of_true cLR ?_) (iff_of_false cAB ?_) (iff_of_false nAR ?_)
          (iff_of_false cBR ?_) <;>
          simp [R, hla, hlb, hlr, hab, har, hbr, hla.symm, hlb.symm, hlr.symm]
      exact (incompatible fA f hfA hf hfuA hfu
        (fun x hx y hy => (hsymbol x hx y hy).trans (hp x hx y hy).symm)).elim
    · by_cases cLB : f l = f b
      · by_cases cAR : f a = f r
        · right; right; right
          have hW : W = {l,b,a,r} := by
            ext x
            simp only [W, mem_insert, mem_singleton]
            tauto
          have nd : [l,b,a,r].Nodup := by
            simp [List.nodup_cons, hla, hlb, hlr, hab.symm, har, hbr]
          have noTriple : ∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet ↑I := by
            intro I hIW hI hi
            have hleft : ∃ v, ∀ x ∈ I, x = l ∨ x = a → x = v := by
              by_cases il : l ∈ I
              · refine ⟨l, ?_⟩
                have ia : a ∉ I := fun ia => hi il ia hla ela
                intro x hx hx'
                rcases hx' with rfl | rfl
                · rfl
                · exact (ia hx).elim
              · refine ⟨a, ?_⟩
                intro x hx hx'
                rcases hx' with rfl | rfl
                · exact (il hx).elim
                · rfl
            have hright : ∃ v, ∀ x ∈ I, x = b ∨ x = r → x = v := by
              by_cases ib : b ∈ I
              · refine ⟨b, ?_⟩
                have ir : r ∉ I := fun ir => hi ib ir hbr ebr
                intro x hx hx'
                rcases hx' with rfl | rfl
                · rfl
                · exact (ir hx).elim
              · refine ⟨r, ?_⟩
                intro x hx hx'
                rcases hx' with rfl | rfl
                · exact (ib hx).elim
                · rfl
            obtain ⟨v, hv⟩ := hleft
            obtain ⟨w, hw⟩ := hright
            have hs : I ⊆ {v,w} := by
              intro x hx
              have hx' : x = l ∨ x = a ∨ x = b ∨ x = r := by
                simpa only [W, mem_insert, mem_singleton] using hIW hx
              simp only [mem_insert, mem_singleton]
              rcases hx' with he | he | he | he
              · exact Or.inl (hv x hx (Or.inl he))
              · exact Or.inl (hv x hx (Or.inr he))
              · exact Or.inr (hw x hx (Or.inl he))
              · exact Or.inr (hw x hx (Or.inr he))
            have hle := Finset.card_le_card hs
            have htwo : ({v,w} : Finset (Fin G.n)).card ≤ 2 := by
              by_cases e : v = w
              · simp [e]
              · simp [Finset.card_insert_of_notMem, e]
            omega
          obtain ⟨s, s0, s1, s2⟩ :=
            normalizeThree (f u) (f l) (f a) (diffU f hfu l hl) (diffU f hfu a ha) cLA
          let g : Fin G.n → Fin 6 := fun x => s (f x)
          have hg : proper B g := fun x hx y hy e he => hf x hx y hy e (s.injective he)
          have hgU : ∀ v ∈ U, g v = 0 := fun v hv => (congrArg s (sameU f hfu v hv)).trans s0
          have hgb : g b = 1 := (congrArg s cLB.symm).trans s1
          have hgr : g r = 2 := (congrArg s cAR.symm).trans s2
          have hT' : T = U ∪ {l,b,a,r} := by rw [← hW]; exact hT
          have hd' : Disjoint U {l,b,a,r} := by rw [← hW]; exact hd
          have hi' : ∀ I ⊆ ({l,b,a,r} : Finset (Fin G.n)), I.card = 3 →
              ¬ G.graph.IsIndepSet ↑I := by rw [← hW]; exact noTriple
          have hn' : ¬ ∃ e, proper B e ∧ exactU e ∧
              Set.InjOn e (↑({l,b,a,r} : Finset (Fin G.n)) : Set (Fin G.n)) := by
            rw [← hW]
            exact noRainbowB
          simpa only [← hW] using
            (PaperFour.IsolatedDoubleNoRainbowKempeObstruction.isolated_double_no_rainbow_kempe_obstruction
              G B T U l b a r g nd hT' hd' hcard hi' hg hgU s1 hgb s2 hgr hn')
        · right; left
          refine ⟨f, hf, hfu, ?_⟩
          refine pattern {b,l} (iff_of_false cLA ?_) (iff_of_true cLB ?_)
            (iff_of_false cLR ?_) (iff_of_false cAB ?_) (iff_of_false cAR ?_)
            (iff_of_false cBR ?_) <;>
            simp [R, hla, hlb, hlr, hab, har, hbr, hla.symm, hlb.symm, hlr.symm,
              hab.symm, hbr.symm]
      · by_cases cAR : f a = f r
        · left
          refine ⟨f, hf, hfu, ?_⟩
          refine pattern {a,r} (iff_of_false cLA ?_) (iff_of_false cLB ?_)
            (iff_of_false cLR ?_) (iff_of_false cAB ?_) (iff_of_true cAR ?_)
            (iff_of_false cBR ?_) <;>
            simp [R, hla, hlb, hlr, hab, har, hbr, hab.symm, har.symm]
        · exfalso
          have hp : ∀ x ∈ W, ∀ y ∈ W, f x = f y ↔ R ∅ x y := by
            refine pattern ∅ (iff_of_false cLA ?_) (iff_of_false cLB ?_)
              (iff_of_false cLR ?_) (iff_of_false cAB ?_) (iff_of_false cAR ?_)
              (iff_of_false cBR ?_) <;>
              simp [R, hla, hlb, hlr, hab, har, hbr]
          refine noRainbowB ⟨f, hf, hfu, ?_⟩
          intro x hx y hy he
          simpa [R] using (hp x hx y hy).mp he
  · right; right; left
    have cLA := hfA l (onW A hl) a (onW A ha) ela
    have cAB := hfA a (onW A ha) b (onW A hb) eab
    have cBR := hfA b (onW A hb) r (onW A hr) ebr
    have cLR : fA l = fA r :=
      (hsymbol l hl r hr).2 (Or.inr ⟨by simp, by simp⟩)
    have cLB : fA l ≠ fA b := fun e => cBR (e.symm.trans cLR)
    obtain ⟨s, s0, s1, s2⟩ :=
      normalizeThree (fA u) (fA l) (fA a) (diffU fA hfuA l hl) (diffU fA hfuA a ha) cLA
    obtain ⟨p, p3, hp⟩ := sendColour s (fA b) 3
    let g : Fin G.n → Fin 6 := fun x => p (fA x)
    have g0 : g u = 0 :=
      (hp _ (diffU fA hfuA b hb) (by rw [s0]; decide)).trans s0
    have gl : g l = 1 := (hp _ cLB (by rw [s1]; decide)).trans s1
    have ga : g a = 2 := (hp _ cAB (by rw [s2]; decide)).trans s2
    have gb : g b = 3 := p3
    have gr : g r = 1 := (congrArg p cLR.symm).trans gl
    have hg : proper A g := fun x hx y hy e he => hfA x hx y hy e (p.injective he)
    have hgU : ∀ v ∈ U, g v = 0 := fun v hv => (congrArg p (sameU fA hfuA v hv)).trans g0
    have hW : W = {l,r,a,b} := by
      ext x
      simp only [W, mem_insert, mem_singleton]
      tauto
    have nd : [l,r,a,b].Nodup := by
      simp [List.nodup_cons, hla, hlb, hlr, har.symm, hbr.symm, hab]
    have hT' : T = U ∪ {l,r,a,b} := by rw [← hW]; exact hT
    have hd' : Disjoint U {l,r,a,b} := by rw [← hW]; exact hd
    have hn' : ¬ ∃ e, proper A e ∧ exactU e ∧
        Set.InjOn e (↑({l,r,a,b} : Finset (Fin G.n)) : Set (Fin G.n)) := by
      rw [← hW]
      exact rainbowA
    have spare (h : Fin 6) (hh : h ∈ ({4,5} : Finset (Fin 6))) :
        link A g 1 h l r := by
      obtain ⟨s, _, hs, _, hc⟩ :=
        PaperFour.MarkedPairTwoSparePaths.marked_pair_two_spare_paths
          G A T U l r a b g nd hT' hd' hcard hg hgU gl gr ga gb hn' h hh
      exact withinOfWalk s (fun x hx => by
        have hx' : x ∈ s.support.toFinset := by simpa using hx
        exact ⟨hs hx', hc x hx'⟩)
    refine ⟨l, r, a, b, g, nd, hW, hg, hgU, gl, gr, ga,
      spare 4 (by simp), spare 5 (by simp), Or.inr ⟨gb, ?_⟩⟩
    intro i hi j hj hij hanti
    simp only [K, mem_insert, mem_singleton] at hi hj
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      subst i <;> subst j
    all_goals try (exfalso; revert hij; decide)
    · exact (hanti l hl a ha gl ga ela).elim
    · exact (hanti r hr b hb gr gb ebr.symm).elim
    · exact (hanti a ha b hb ga gb eab).elim

end PaperFour.FourTriplePathOffDiagonalDemand

#print axioms PaperFour.FourTriplePathOffDiagonalDemand.four_triple_path_off_diagonal_demand
