import PaperFour.TwoPairProtectedReroute
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.StableIntervalEveryFreshPartition
import PaperFour.IntervalSwap
import PaperFour.Glue

namespace PaperFour.TwoPairFixedPathExclusionCriticalSix
open C21 C21.Graph Finset
open scoped Classical
theorem two_pair_fixed_path_exclusion_critical_six : ∀ (G : Graph) (T A B U R S L : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let H := A ∪ T; let conn := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ a ∈ H, ∀ b ∈ H, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → R ∪ S ∪ L ⊆ H → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → conn L → Within G.graph (fun w => w ∈ S) p q → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ S, f w = 1 ∨ f w = 5) → (∀ w ∈ L, f w = 2 ∨ f w = 3) → False := by
  classical
  intro G T A B U R S L p q z t f H conn hc hsep hT _hA hnd hTU hdisj
    hU hstab hf hfU hfp hfq hfz hft hsub hRT hLT hrconn hlconn hs hrf hsf hlf
  have hR : R ⊆ H := by
    intro x hx
    exact hsub (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx))))
  have hS : S ⊆ H := by
    intro x hx
    exact hsub (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx))))
  have hL : L ⊆ H := by
    intro x hx
    exact hsub (Finset.mem_union.mpr (Or.inr hx))
  have hLS : L ∪ R ∪ S ⊆ H := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hL hx
      · exact hR hx
    · exact hS hx
  have hUH : U ⊆ H := by
    intro x hx
    have hxT : x ∈ T := by
      rw [hTU]
      exact Finset.mem_union.mpr (Or.inl hx)
    exact Finset.mem_union.mpr (Or.inr hxT)
  have hpq : p ≠ q := by
    intro he
    subst q
    simp at hnd
  have hpR : p ∈ R := by
    have hp : p ∈ R ∩ T := by rw [hRT]; simp
    exact (Finset.mem_inter.mp hp).1
  have hqR : q ∈ R := by
    have hq : q ∈ R ∩ T := by rw [hRT]; simp
    exact (Finset.mem_inter.mp hq).1
  have hzL : z ∈ L := by
    have hz : z ∈ L ∩ T := by rw [hLT]; simp
    exact (Finset.mem_inter.mp hz).1
  have htL : t ∈ L := by
    have ht : t ∈ L ∩ T := by rw [hLT]; simp
    exact (Finset.mem_inter.mp ht).1
  obtain ⟨hC, ⟨b, hb, hbpq, hbzt, hbpz, _hbU, hbdisj⟩, hexcl⟩ :=
    TwoPairProtectedReroute.two_pair_protected_reroute G A B T U R L p q z t f
      hc hsep hT hnd hTU hdisj hU hstab hf hfU hfp hfq hfz hft hR hL
      hRT hLT hrconn hlconn hrf hlf
  let P : Fin G.n → Finset (Fin G.n) := fun u =>
    (H \ L).filter (fun x =>
      Within G.graph (fun w => w ∈ H \ L ∧ (f w = 0 ∨ f w = 2)) u x)
  have hmemP (u x : Fin G.n) :
      x ∈ P u ↔ x ∈ H \ L ∧
        Within G.graph (fun w => w ∈ H \ L ∧ (f w = 0 ∨ f w = 2)) u x := by
    exact Finset.mem_filter
  have hfinishP (u x : Fin G.n)
      (hw : Within G.graph (fun w => w ∈ H \ L ∧ (f w = 0 ∨ f w = 2)) u x) :
      x ∈ P u :=
    (hmemP u x).2 ⟨hw.finish.1, hw⟩
  have hwalkP (u x : Fin G.n)
      (hw : Within G.graph (fun w => w ∈ H \ L ∧ (f w = 0 ∨ f w = 2)) u x) :
      Within G.graph (fun w => w ∈ P u) u x := by
    induction hw with
    | refl hx =>
      exact Within.refl (hfinishP _ _ (Within.refl hx))
    | step hw e hx ih =>
      exact Within.step ih e (hfinishP _ _ (Within.step hw e hx))
  have hP : ∀ u ∈ U, u ∈ P u ∧ P u ⊆ H \ L ∧
      ∀ w ∈ P u, (f w = 0 ∨ f w = 2 ∨ f w = 3) ∧
        Within G.graph (fun a => a ∈ P u) u w := by
    intro u hu
    have hnL : u ∉ L := by
      intro huL
      rcases hlf u huL with he | he
      · exact (by decide : (0 : Fin 6) ≠ 2) ((hfU u hu).symm.trans he)
      · exact (by decide : (0 : Fin 6) ≠ 3) ((hfU u hu).symm.trans he)
    have huHL : u ∈ H \ L := Finset.mem_sdiff.mpr ⟨hUH hu, hnL⟩
    refine ⟨hfinishP u u (Within.refl ⟨huHL, Or.inl (hfU u hu)⟩), ?_, ?_⟩
    · intro w hw
      exact ((hmemP u w).1 hw).1
    · intro w hw
      have hwalk := ((hmemP u w).1 hw).2
      refine ⟨?_, hwalkP u w hwalk⟩
      rcases hwalk.finish.2 with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
  have hC' :
      (Finset.image (fun u => (H \ (L ∪ R)).filter
        (fun w => Within G.graph (fun a => a ∈ H \ (L ∪ R)) u w)) U).card = 3 := by
    simpa only [Finset.union_comm L R] using hC
  have hr : Within G.graph (fun w => w ∈ R) p q := hrconn p hpR q hqR
  obtain ⟨g, hg, hfix, hmatchU, _⟩ :=
    StableIntervalEveryFreshPartition.stable_interval_every_fresh_partition
      G H U L R S P p q z t f hpq hUH hU hLS hzL htL hf hfU hfp hfq hfz
      hlf hrf hsf hr hs hP hC' hexcl b
  have hgp : g p = 1 := (hfix p (hR hpR) 1 (by simp)).2 hfp
  have hgq : g q = 1 := (hfix q (hR hqR) 1 (by simp)).2 hfq
  have hgz : g z = 2 := (hfix z (hL hzL) 2 (by simp)).2 hfz
  have hgt : g t = 2 := (hfix t (hL htL) 2 (by simp)).2 hft
  have hgU : ∀ u ∈ U, g u ≠ 1 ∧ g u ≠ 2 := by
    intro u hu
    constructor
    · intro he
      exact (by decide : (0 : Fin 6) ≠ 1)
        ((hfU u hu).symm.trans ((hfix u (hUH hu) 1 (by simp)).1 he))
    · intro he
      exact (by decide : (0 : Fin 6) ≠ 2)
        ((hfU u hu).symm.trans ((hfix u (hUH hu) 2 (by simp)).1 he))
  let W : Finset (Fin G.n) := {p, q, z, t}
  have hW : ∀ x ∈ W, (g x = 1 ∧ b x = b p) ∨ (g x = 2 ∧ b x = b z) := by
    intro x hx
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with he | he | he | he
    · exact Or.inl ⟨he ▸ hgp, congrArg b he⟩
    · exact Or.inl ⟨he ▸ hgq, (congrArg b he).trans hbpq.symm⟩
    · exact Or.inr ⟨he ▸ hgz, congrArg b he⟩
    · exact Or.inr ⟨he ▸ hgt, (congrArg b he).trans hbzt.symm⟩
  have hmatchUW : ∀ x ∈ U, ∀ y ∈ W, g x = g y ↔ b x = b y := by
    intro x hx y hy
    constructor
    · intro he
      rcases hW y hy with h | h
      · exact ((hgU x hx).1 (he.trans h.1)).elim
      · exact ((hgU x hx).2 (he.trans h.1)).elim
    · intro he
      have hx' : b x ∈ Finset.image b U := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hy' : b y ∈ Finset.image b W := Finset.mem_image.mpr ⟨y, hy, rfl⟩
      rw [← he] at hy'
      exact (Finset.disjoint_left.mp hbdisj hx' hy').elim
  have hmatch : ∀ x ∈ T, ∀ y ∈ T, g x = g y ↔ b x = b y := by
    intro x hx y hy
    rw [hTU] at hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hmatchU x hx y hy
    · exact hmatchUW x hx y hy
    · exact ⟨fun he => ((hmatchUW y hy x hx).1 he.symm).symm,
        fun he => ((hmatchUW y hy x hx).2 he.symm).symm⟩
    · have h12 : (1 : Fin 6) ≠ 2 := by decide
      rcases hW x hx with ⟨hxg, hxb⟩ | ⟨hxg, hxb⟩ <;>
        rcases hW y hy with ⟨hyg, hyb⟩ | ⟨hyg, hyb⟩ <;>
        rw [hxg, hyg, hxb, hyb] <;> simp [h12, Ne.symm h12, hbpz, Ne.symm hbpz]
  have hcoverA (x : Fin G.n) (hx : x ∉ B) : x ∈ H := by
    by_cases ha : x ∈ A
    · exact Finset.mem_union.mpr (Or.inl ha)
    · exact Finset.mem_union.mpr (Or.inr ((hT x).2 ⟨ha, hx⟩))
  have hcoverB (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
    by_cases hb' : x ∈ B
    · exact Finset.mem_union.mpr (Or.inl hb')
    · exact Finset.mem_union.mpr (Or.inr ((hT x).2 ⟨hx, hb'⟩))
  have hcol : G.graph.Colorable 6 :=
    Glue.partition_glue G 6 A B g b hsep
      (fun x hx y hy e => hg x (hcoverA x hx) y (hcoverA y hy) e)
      (fun x hx y hy e => hb x (hcoverB x hx) y (hcoverB y hy) e)
      (fun x hxa hxb y hya hyb => hmatch x ((hT x).2 ⟨hxa, hxb⟩)
        y ((hT y).2 ⟨hya, hyb⟩))
  first
  | exact hc.1 hcol
  | exact hc.2 hcol
  | exact hc.not_colorable hcol
  | exact hc.notColorable hcol
  | solve
    | unfold SevenColour.CriticalAt at hc
      aesop
  | exact?

end PaperFour.TwoPairFixedPathExclusionCriticalSix

#print axioms PaperFour.TwoPairFixedPathExclusionCriticalSix.two_pair_fixed_path_exclusion_critical_six
