import PaperFour.MarkedPairTwoSparePaths
import PaperFour.OrderingUnlinkedEndsPairRuleFrame
import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.SwitchOne
import PaperFour.WalkNodup

namespace PaperFour.SettingOneActualRimsOnFixedColouring
open C21 C21.Graph Finset
open scoped Classical
private theorem rims_walk_start {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) : a ∈ w.support := by
  cases w <;> simp [SimpleGraph.Walk.support]

private theorem rims_walk_end {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) : b ∈ w.support := by
  induction w <;> simp_all [SimpleGraph.Walk.support]

private theorem rims_walk_support_within {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) :
    ∀ v ∈ w.support, Within G (fun x => x ∈ w.support) a v := by
  induction w with
  | @nil x =>
      intro v hv
      have he : v = x := by simpa [SimpleGraph.Walk.support] using hv
      subst v
      exact Within.refl hv
  | @cons x y z e w ih =>
      intro v hv
      have hx := rims_walk_start (SimpleGraph.Walk.cons e w)
      have lift (u : V) (hu : u ∈ w.support) :
          u ∈ (SimpleGraph.Walk.cons e w).support := by
        simp [SimpleGraph.Walk.support, hu]
      have hv' : v = x ∨ v ∈ w.support := by
        simpa [SimpleGraph.Walk.support] using hv
      rcases hv' with he | hv'
      · subst v
        exact Within.refl hx
      · exact ((Within.refl hx).step e (lift y (rims_walk_start w))).trans
          ((ih v hv').mono lift)

private theorem rims_path_of_within {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {a b : V} (h : Within G P a b) :
    ∃ w : G.Walk a b, w.IsPath ∧ ∀ v ∈ w.support, P v := by
  classical
  have backward {x y : V} (p : Within G P x y) :
      ∃ w : G.Walk y x, ∀ v ∈ w.support, P v := by
    induction p with
    | refl hx =>
        refine ⟨.nil, ?_⟩
        intro v hv
        simp [SimpleGraph.Walk.support] at hv
        subst v
        exact hx
    | step q e hz ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨.cons e.symm w, ?_⟩
        intro v hv
        simp only [SimpleGraph.Walk.support, List.mem_cons] at hv
        rcases hv with he | hv
        · exact he.symm ▸ hz
        · exact hw v hv
  obtain ⟨w, hw⟩ := backward h.reverse
  refine ⟨w.bypass, ?_, ?_⟩
  · first | exact w.bypass_isPath | exact w.isPath_bypass | exact?
  · intro v hv
    exact hw v (w.support_bypass_subset_support hv)
private theorem rims_terminal_link (G : Graph) (A B T Z : Finset (Fin G.n))
    (hk : KConnected 7 G) (hsep : G.Separated A B)
    (hT : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hcard : T.card = 7)
    (hAZ : Disjoint A Z) {u v : Fin G.n}
    (hu : u ∈ T) (hv : v ∈ T) (huZ : u ∉ Z) (hvZ : v ∉ Z) :
    Within G.graph (fun w => w ∈ (A ∪ T) \ Z) u v := by
  classical
  have boundary_mem (X : Finset (Fin G.n)) (w : Fin G.n) :
      w ∈ G.boundary X ↔ w ∉ X ∧ ∃ x ∈ X, G.graph.Adj x w := by
    have hs (x y : Fin G.n) (e : G.graph.Adj x y) : G.graph.Adj y x := e.symm
    first
    | exact?
    | simp [C21.Graph.boundary] <;> aesop <;> done
    | simp [C21.Graph.boundary, C21.Graph.neighbours] <;> aesop <;> done
    | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] at hs ⊢
      aesop
  obtain ⟨a, ha⟩ := hA
  let X := A.filter (fun x => Within G.graph (fun w => w ∈ A) a x)
  have memX (x : Fin G.n) :
      x ∈ X ↔ x ∈ A ∧ Within G.graph (fun w => w ∈ A) a x :=
    Finset.mem_filter
  have hXB : G.Separated X B := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hx hxB
      exact Finset.disjoint_left.mp hsep.1 ((memX x).mp hx).1 hxB
    · intro x hx y hy
      exact hsep.2 x ((memX x).mp hx).1 y hy
  have hsub : G.boundary X ⊆ T := by
    intro w hw
    obtain ⟨hwX, x, hx, e⟩ := (boundary_mem X w).mp hw
    obtain ⟨hxA, hax⟩ := (memX x).mp hx
    exact (hT w).mpr
      ⟨fun hwA => hwX ((memX w).mpr ⟨hwA, hax.step e hwA⟩),
        fun hwB => hsep.2 x hxA w hwB e⟩
  have hsize := hk.2 X B ⟨a, (memX a).mpr ⟨ha, Within.refl ha⟩⟩ hB hXB
  have hboundary : G.boundary X = T :=
    Finset.eq_of_subset_of_card_le hsub (by simpa only [hcard] using hsize)
  have liftA (w : Fin G.n) (hw : w ∈ A) : w ∈ (A ∪ T) \ Z :=
    Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inl hw), Finset.disjoint_left.mp hAZ hw⟩
  have liftT (w : Fin G.n) (hw : w ∈ T) (hwZ : w ∉ Z) : w ∈ (A ∪ T) \ Z :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hw), hwZ⟩
  have hu' : u ∈ G.boundary X := by rwa [hboundary]
  have hv' : v ∈ G.boundary X := by rwa [hboundary]
  obtain ⟨_, x, hx, ex⟩ := (boundary_mem X u).mp hu'
  obtain ⟨_, y, hy, ey⟩ := (boundary_mem X v).mp hv'
  obtain ⟨hxA, hax⟩ := (memX x).mp hx
  have hxy := (hax.reverse.trans ((memX y).mp hy).2).mono liftA
  exact (((Within.refl (liftT u hu huZ)).step ex.symm (liftA x hxA)).trans
    hxy).step ey (liftT v hv hvZ)
theorem setting_one_actual_rims_on_fixed_colouring : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let conn := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b; SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → ((G.graph.Adj p z ∧ G.graph.Adj q t) ∨ (G.graph.Adj p t ∧ G.graph.Adj q z)) → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (¬ ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ Disjoint (U.image g) (W.image g) ∧ Set.InjOn g (↑W : Set (Fin G.n))) → ¬ G.graph.Adj z t ∧ ∃ (r : G.graph.Walk p q) (l : G.graph.Walk z t), let R := r.support.toFinset; let L := l.support.toFinset; r.IsPath ∧ l.IsPath ∧ R ∪ L ⊆ D ∧ Disjoint R L ∧ R ∩ T = {p,q} ∧ L ∩ T = {z,t} ∧ conn R ∧ (∀ w ∈ R, f w = 1 ∨ f w = 4) ∧ (∀ w ∈ L, f w = 2 ∨ f w = 3) ∧ Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 5)) p q := by
  classical
  intro G T A B U p q z t f D W proper conn
  intro hcrit hk hsep hT hA hB hn hTW hUW hU hind hmatch hf h0 fp fq fz ft hblocked
  obtain ⟨hpq, hpz, hpt, hqz, hqt, hzt⟩ :
      p ≠ q ∧ p ≠ z ∧ p ≠ t ∧ q ≠ z ∧ q ≠ t ∧ z ≠ t := by
    simpa [List.nodup_cons, not_or, and_assoc] using hn
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have hUT : U ⊆ T := by
    intro w hw
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inl hw)
  have hWT : W ⊆ T := by
    intro w hw
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inr hw)
  have hWcard : W.card = 4 := by
    simp [W, Finset.card_insert_of_notMem, hpq, hpz, hpt, hqz, hqt, hzt]
  have hTcard : T.card = 7 := by
    rw [hTW, Finset.card_union_of_disjoint hUW, hU, hWcard]
  have hforce : ¬ ∃ g, proper g ∧
      (∀ u ∈ U, ∀ x ∈ T, g x = g u ↔ x ∈ U) ∧
      Set.InjOn g (↑W : Set (Fin G.n)) := by
    rintro ⟨g, hg, hclass, hinj⟩
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀⟩ := hUne
    let σ : Equiv.Perm (Fin 6) := Equiv.swap (g u₀) 0
    refine hblocked ⟨σ ∘ g, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb e he
      exact hg a ha b hb e (σ.injective he)
    · intro u hu
      change σ (g u) = 0
      calc
        σ (g u) = σ (g u₀) := congrArg σ ((hclass u₀ hu₀ u (hUT hu)).mpr hu)
        _ = 0 := Equiv.swap_apply_left _ _
    · apply Finset.disjoint_left.mpr
      intro k hkU hkW
      obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hkU
      obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp hkW
      have he : g w = g u := σ.injective (hew.trans heu.symm)
      exact Finset.disjoint_left.mp hUW ((hclass u hu w (hWT hw)).mp he) hw
    · intro a ha b hb he
      exact hinj ha hb (σ.injective he)
  have spare := MarkedPairTwoSparePaths.marked_pair_two_spare_paths
    G A T U p q z t f hn hTW hUW hU hf h0 fp fq fz ft hforce
  obtain ⟨r, hr, hrD, hrT, hrcol⟩ := spare 4 (by simp)
  obtain ⟨s, hs, hsD, hsT, hscol⟩ := spare 5 (by simp)
  let R := r.support.toFinset
  let S := s.support.toFinset
  have hRconn : conn R := by
    intro a ha b hb
    have reach (w : Fin G.n) (hw : w ∈ R) :=
      rims_walk_support_within r w (show w ∈ r.support by simpa [R] using hw)
    exact ((reach a ha).reverse.trans (reach b hb)).mono
      (fun w hw => by simpa [R] using hw)
  have hSlink : Within G.graph (fun w => w ∈ S) p q :=
    (rims_walk_support_within s q (rims_walk_end s)).mono
      (fun w hw => by simpa [S] using hw)
  have hZA : Disjoint A ({z,t} : Finset (Fin G.n)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with he | he
    · exact ((hT z).mp (hWT hzW)).1 (he ▸ hw)
    · exact ((hT t).mp (hWT htW)).1 (he ▸ hw)
  have hUlink : ∀ u ∈ U, Within G.graph (fun w => w ∈ D \ {z,t}) u p := by
    intro u hu
    have huZ : u ∉ ({z,t} : Finset (Fin G.n)) := by
      intro he
      apply Finset.disjoint_left.mp hUW hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with he | he
      · exact he.symm ▸ hzW
      · exact he.symm ▸ htW
    exact rims_terminal_link G A B T {z,t} hk hsep hT hA hB hTcard hZA
      (hUT hu) (hWT hpW) huZ (by simp [hpz, hpt])
  have pairRule :=
    PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
      G T A B U R S p q z t f hcrit hsep hT hA hn hTW hUW hU hind hf h0 fp fq fz ft
      (Finset.union_subset hrD hsD) hrT hRconn hSlink hrcol hscol hUlink
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.not_colorable
    | exact hcrit.notColorable
    | exact?
    | unfold SevenColour.CriticalAt at hcrit
      aesop
  have hzAdj : G.graph.Adj z p ∨ G.graph.Adj z q := by
    rcases hmatch with h | h
    · exact Or.inl h.1.symm
    · exact Or.inr h.2.symm
  have htAdj : G.graph.Adj t p ∨ G.graph.Adj t q := by
    rcases hmatch with h | h
    · exact Or.inr h.2.symm
    · exact Or.inl h.1.symm
  have hnotAdj : ¬ G.graph.Adj z t := by
    intro e
    apply hnc
    apply pairRule
    intro i hi j hj hij hanti
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by simpa using hi
    have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by simpa using hj
    have hc : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
      rcases hi' with hi' | hi' | hi' <;> rcases hj' with hj' | hj' | hj' <;>
        subst i <;> subst j <;> revert hij <;> decide
    exfalso
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hzAdj with e' | e'
      · exact hanti p hpW z hzW fp fz e'.symm
      · exact hanti q hqW z hzW fq fz e'.symm
    · rcases htAdj with e' | e'
      · exact hanti p hpW t htW fp ft e'.symm
      · exact hanti q hqW t htW fq ft e'.symm
    · exact hanti z hzW t htW fz ft e
  have hlink : Within G.graph (fun w => w ∈ D ∧ (f w = 2 ∨ f w = 3)) z t := by
    by_contra hnl
    apply hnc
    apply pairRule
    exact OrderingUnlinkedEndsPairRuleFrame.ordering_unlinked_ends_pair_rule_frame
      G A T U p q z t f hn hTW hUW hf h0 fp fq fz ft hzAdj (Or.inl htAdj) hnl
  obtain ⟨l, hl, hlprop⟩ := rims_path_of_within hlink
  let L := l.support.toFinset
  have hLprop (w : Fin G.n) (hw : w ∈ L) := hlprop w (by simpa [L] using hw)
  have hLD : L ⊆ D := by
    intro w hw
    exact (hLprop w hw).1
  have hLcol : ∀ w ∈ L, f w = 2 ∨ f w = 3 := fun w hw => (hLprop w hw).2
  have hRL : Disjoint R L := by
    apply Finset.disjoint_left.mpr
    intro w hwR hwL
    rcases hrcol w hwR with he | he
    all_goals
      have hc := hLcol w hwL
      rw [he] at hc
      revert hc
      decide
  have hLT : L ∩ T = {z,t} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwL, hwT⟩
      have hncol : f w ≠ 0 ∧ f w ≠ 1 := by
        rcases hLcol w hwL with he | he <;> rw [he] <;> decide
      rw [hTW] at hwT
      rcases Finset.mem_union.mp hwT with hwU | hwW
      · exact (hncol.1 (h0 w hwU)).elim
      · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hwW
        rcases hwW with he | he | he | he
        · exact (hncol.2 ((congrArg f he).trans fp)).elim
        · exact (hncol.2 ((congrArg f he).trans fq)).elim
        · exact Or.inl he
        · exact Or.inr he
    · rintro (he | he)
      · subst w
        exact ⟨by simpa [L] using rims_walk_start l, hWT hzW⟩
      · subst w
        exact ⟨by simpa [L] using rims_walk_end l, hWT htW⟩
  exact ⟨hnotAdj, r, l, hr, hl, Finset.union_subset hrD hLD, hRL, hrT, hLT,
    hRconn, hrcol, hLcol, hSlink.mono (fun w hw => ⟨hsD hw, hscol w hw⟩)⟩

end PaperFour.SettingOneActualRimsOnFixedColouring

#print axioms PaperFour.SettingOneActualRimsOnFixedColouring.setting_one_actual_rims_on_fixed_colouring
