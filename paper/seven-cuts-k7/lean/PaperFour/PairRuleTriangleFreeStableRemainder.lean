import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.MarkedPairTwoSparePaths
import PaperFour.Cuts
import PaperFour.SmallCutOrder
import PaperFour.TriangleFreeFour
import PaperFour.Glue

namespace PaperFour.PairRuleTriangleFreeStableRemainder
open C21 C21.Graph Finset
open scoped Classical
private theorem boundary_spec (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary X ↔ v ∉ X ∧ ∃ x ∈ X, G.graph.Adj x v := by
  classical
  first
  | exact mem_vertexBoundary G.graph X v
  | exact?
  | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] <;> aesop

private theorem full_side (G : Graph) (A B T : Finset (Fin G.n))
    (hk : KConnected 7 G) (hab : G.Separated A B)
    (ht : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty) (ht7 : T.card = 7) :
    ∃ C : Finset (Fin G.n), C ⊆ A ∧ G.boundary C = T ∧
      ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun w => w ∈ C) x y := by
  classical
  obtain ⟨a, ham⟩ := ha
  obtain ⟨b, hbm⟩ := hb
  have hcut : Cut G T := by
    refine ⟨A, ⟨a, ham⟩, Finset.disjoint_left.mpr (fun x hx hxt => (ht x).mp hxt |>.1 hx),
      ?_, b, ?_, fun hbt => (ht b).mp hbt |>.2 hbm⟩
    · intro x hx
      obtain ⟨hxa, y, hya, hey⟩ := (boundary_spec G A x).mp hx
      exact (ht x).mpr ⟨hxa, fun hxb => hab.2 y hya x hxb hey⟩
    · exact fun hba => Finset.disjoint_left.mp hab.1 hba hbm
  have hmin : ∀ S ⊂ T, ¬ Cut G S := by
    intro S hst hs
    obtain ⟨X, hX, _, hbd, y, hyX, hyS⟩ := hs
    have hsep : G.Separated X {y} := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro z hz hzy
        have he : z = y := Finset.mem_singleton.mp hzy
        exact hyX (he ▸ hz)
      · intro x hx z hz e
        have he : z = y := Finset.mem_singleton.mp hz
        exact hyS (hbd ((boundary_spec G X y).mpr ⟨hyX, x, hx, he ▸ e⟩))
    have hsmall := Finset.card_lt_card hst
    have hle := Finset.card_le_card hbd
    have hlarge := hk.2 X {y} hX ⟨y, by simp⟩ hsep
    omega
  obtain ⟨C, hc, hbd⟩ :=
    Cuts.full_boundary G T hcut hmin a (fun hat => (ht a).mp hat |>.1 ham)
  have hside (x : Fin G.n) (p : Within G.graph (fun w => w ∉ T) a x) : x ∈ A := by
    induction p with
    | refl => exact ham
    | step q adj hz ih =>
      by_contra hza
      exact hz ((ht _).mpr ⟨hza, fun hzb => hab.2 _ ih _ hzb adj⟩)
  have hpath (x : Fin G.n) (p : Within G.graph (fun w => w ∉ T) a x) :
      Within G.graph (fun w => w ∈ C) a x := by
    induction p with
    | refl h => exact .refl ((hc a).mpr (.refl h))
    | step q adj hz ih => exact .step ih adj ((hc _).mpr (.step q adj hz))
  refine ⟨C, fun x hx => hside x ((hc x).mp hx), hbd, ?_⟩
  intro x hx y hy
  exact (hpath x ((hc x).mp hx)).reverse.trans (hpath y ((hc y).mp hy))

private abbrev SideProper (G : Graph) (B T : Finset (Fin G.n)) (f : Fin G.n → Fin 6) :=
  ∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y

private abbrev ExactTriple (G : Graph) (T U : Finset (Fin G.n)) (f : Fin G.n → Fin 6) :=
  ∀ u ∈ U, ∀ x ∈ T, f x = f u ↔ x ∈ U

private theorem exact_triple_on_side (G : Graph) (A B T U C : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hab : G.Separated A B)
    (ht : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hu : U ⊆ T) (hun : U.Nonempty)
    (hui : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    (hc : C ⊆ A) (hbd : G.boundary C = T)
    (hcon : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun w => w ∈ C) x y) :
    ∃ f, SideProper G B T f ∧ ExactTriple G T U f := by
  classical
  obtain ⟨u, hum⟩ := hun
  let R : Finset (Fin G.n) := insert u (T \ U)
  let r (x : Fin G.n) := if x ∈ U then u else x
  let M (i : Fin G.n) := if i = u then C ∪ U else {i}
  have hct : ∀ x ∈ C, x ∉ T := fun x hx hxt => (ht x).mp hxt |>.1 (hc hx)
  have hrT : R ⊆ T := by
    intro i hi
    rcases Finset.mem_insert.mp hi with he | hi
    · rw [he]
      exact hu hum
    · exact (Finset.mem_sdiff.mp hi).1
  have hrU : ∀ i ∈ R, i ≠ u → i ∉ U := by
    intro i hi hne
    exact (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hi).resolve_left hne)).2
  have hr : ∀ x ∈ T, r x ∈ R := by
    intro x hx
    by_cases h : x ∈ U
    · simp [r, h, R]
    · simp [r, h, R, hx]
  have hrfix : ∀ i ∈ R, r i = i := by
    intro i hi
    by_cases h : i = u
    · simp [h, r]
    · simp [r, hrU i hi h]
  have htrace : ∀ i ∈ R, ∀ x ∈ T, x ∈ M i ↔ r x = i := by
    intro i hi x hx
    by_cases he : i = u
    · rw [he]
      have hn : x ∉ C := fun h => hct x h hx
      by_cases h : x ∈ U
      · simp [M, r, h]
      · have hxu : x ≠ u := fun e => h (e.symm ▸ hum)
        simp [M, r, h, hn, hxu]
    · by_cases h : x ∈ U
      · have hxi : x ≠ i := fun e => hrU i hi he (e ▸ h)
        simp [M, r, h, he, Ne.symm he, hxi]
      · simp [M, r, h, he]
  have hattach (x : Fin G.n) (hx : x ∈ T) : ∃ y ∈ C, G.graph.Adj y x := by
    have hm : x ∈ G.boundary C := hbd.symm ▸ hx
    exact ((boundary_spec G C x).mp hm).2
  have hM : ∀ i ∈ R, M i ⊆ A ∪ T ∧
      (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧
      (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    refine ⟨?_, htrace i hi, ?_, ?_⟩
    · intro x hx
      by_cases he : i = u
      · rcases Finset.mem_union.mp (by simpa [M, he] using hx : x ∈ C ∪ U) with h | h
        · exact Finset.mem_union_left _ (hc h)
        · exact Finset.mem_union_right _ (hu h)
      · have ex : x = i := by simpa [M, he] using hx
        exact Finset.mem_union_right _ (ex.symm ▸ hrT hi)
    · intro x hx y hy
      by_cases he : i = u
      · have touch (w : Fin G.n) (hw : w ∈ M i) :
            ∃ v ∈ C, Within G.graph (fun z => z ∈ M i) w v := by
          rcases Finset.mem_union.mp (by simpa [M, he] using hw : w ∈ C ∪ U) with h | h
          · exact ⟨w, h, .refl hw⟩
          · obtain ⟨v, hv, e⟩ := hattach w (hu h)
            exact ⟨v, hv, .step (.refl hw) e.symm (by simp [M, he, hv])⟩
        obtain ⟨v, hv, px⟩ := touch x hx
        obtain ⟨w, hw, py⟩ := touch y hy
        have pw := (hcon v hv w hw).mono
          (fun z hz => show z ∈ M i by simp [M, he, hz])
        exact px.trans (pw.trans py.reverse)
      · have ex : x = i := by simpa [M, he] using hx
        have ey : y = i := by simpa [M, he] using hy
        have eyx : y = x := ey.trans ex.symm
        rw [eyx]
        exact .refl hx
    · by_cases he : i = u
      · have hMi : M i = C ∪ U := by simp [M, he]
        have eq : M i ∩ T = U := by
          rw [hMi]
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hxt⟩
            · exact (hct x hx hxt).elim
            · exact hx
          · exact fun hx => ⟨Or.inr hx, hu hx⟩
        rwa [eq]
      · apply TriangleFreeFour.indep_of_card_le_one
        simpa [M, he] using
          (Finset.card_le_card (show {i} ∩ T ⊆ ({i} : Finset (Fin G.n)) from
            fun x hx => (Finset.mem_inter.mp hx).1))
  have hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hx : x ∈ T := by
      by_cases he : i = u
      · have hn : j ≠ u := fun e => hij (he.trans e.symm)
        have ex : x = j := by simpa [M, hn] using hxj
        exact ex.symm ▸ hrT hj
      · have ex : x = i := by simpa [M, he] using hxi
        exact ex.symm ▸ hrT hi
    exact hij (((htrace i hi x hx).mp hxi).symm.trans ((htrace j hj x hx).mp hxj))
  have haBT : Disjoint A (B ∪ T) := Finset.disjoint_left.mpr fun x hx h =>
    (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hab.1 hx)
      (fun hxt => (ht x).mp hxt |>.1 hx)
  have hbT : Disjoint B T := Finset.disjoint_left.mpr fun x hx hxt => (ht x).mp hxt |>.2 hx
  obtain ⟨f, hf, hsame, hdiff⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R r M hcrit haBT hbT ha hrT hr hrfix hM hdis
  refine ⟨f, hf, ?_⟩
  intro v hv x hx
  by_cases hxu : x ∈ U
  · exact iff_of_true (hsame x hx v (hu hv) (by simp [r, hxu, hv])) hxu
  · have hne : x ≠ u := fun e => hxu (e.symm ▸ hum)
    obtain ⟨y, hy, e⟩ := hattach x hx
    have hfx : f v ≠ f x := by
      apply hdiff v (hu hv) x hx (by simp [r, hv, hxu, Ne.symm hne])
      exact ⟨y, by simp [r, M, hv, hy], x, by simp [r, M, hxu, hne], e⟩
    exact iff_of_false hfx.symm hxu
private theorem walk_support_within {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (l : G.Walk a b) :
    ∀ x ∈ l.support.toFinset, Within G (fun w => w ∈ l.support.toFinset) a x := by
  induction l with
  | nil =>
    intro x hx
    simp [SimpleGraph.Walk.support] at hx
    subst x
    exact .refl (by simp [SimpleGraph.Walk.support])
  | @cons a b c e l ih =>
    have hmem (x : V) :
        x ∈ (SimpleGraph.Walk.cons e l).support.toFinset ↔
          x = a ∨ x ∈ l.support.toFinset := by
      simp [SimpleGraph.Walk.support]
    have hsub (x : V) (hx : x ∈ l.support.toFinset) :
        x ∈ (SimpleGraph.Walk.cons e l).support.toFinset :=
      (hmem x).mpr (Or.inr hx)
    have ha : a ∈ (SimpleGraph.Walk.cons e l).support.toFinset :=
      (hmem a).mpr (Or.inl rfl)
    have hb : b ∈ l.support.toFinset := by
      cases l <;> simp [SimpleGraph.Walk.support]
    intro x hx
    rcases (hmem x).mp hx with he | hl
    · rw [he]
      exact .refl ha
    · exact ((Within.refl ha).step e (hsub b hb)).trans ((ih x hl).mono hsub)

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
private theorem triangle_forces_rainbow (G : Graph) (A B T U C : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hnc : ¬ G.graph.Colorable 6)
    (hab : G.Separated A B) (ht : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hu : U ⊆ T) (hu3 : U.card = 3)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hC : C ⊆ A) (hbd : G.boundary C = T)
    (hc : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun w => w ∈ C) x y)
    (f : Fin G.n → Fin 6) (hf : SideProper G A T f) (hex : ExactTriple G T U f)
    (a b c d : Fin G.n) (hw : T \ U = {a, b, c, d})
    (eab : G.graph.Adj a b) (ebc : G.graph.Adj b c) (eca : G.graph.Adj c a)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    ∃ g, SideProper G A T g ∧ ExactTriple G T U g ∧ Set.InjOn g ↑(T \ U) := by
  classical
  by_contra hn
  have htmem (x : Fin G.n) (hx : x ∈ T \ U) : x ∈ A ∪ T :=
    Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1
  have touch (x : Fin G.n) (hx : x ∈ T) : ∃ y ∈ C, G.graph.Adj y x :=
    ((boundary_spec G C x).mp (hbd.symm ▸ hx)).2
  have kill (p z t : Fin G.n) (hW : T \ U = {p, d, z, t})
      (hpz : G.graph.Adj p z) (hpt : G.graph.Adj p t) (hzt : G.graph.Adj z t)
      (hdp : d ≠ p) (hdz : d ≠ z) (hdt : d ≠ t) (heq : f d = f p) : False := by
    let W : Finset (Fin G.n) := {p, d, z, t}
    have hwt : W = T \ U := hW.symm
    have hmem (x : Fin G.n) (hx : x ∈ W) : x ∈ T ∧ x ∉ U :=
      Finset.mem_sdiff.mp (hwt ▸ hx)
    have hp : p ∈ W := by simp [W]
    have hd : d ∈ W := by simp [W]
    have hz : z ∈ W := by simp [W]
    have ht' : t ∈ W := by simp [W]
    have hnodup : [p, d, z, t].Nodup := by
      simp [Ne.symm hdp, hdz, hdt, hpz.ne, hpt.ne, hzt.ne]
    have hdis : Disjoint U W :=
      Finset.disjoint_left.mpr fun x hx hxw => (hmem x hxw).2 hx
    have htw : T = U ∪ W := by
      ext x
      rw [hwt, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases h : x ∈ U
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      · exact fun h => h.elim (fun hx => hu hx) And.left
    obtain ⟨u, hum⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have hfu (x : Fin G.n) (hx : x ∈ W) : f u ≠ f x :=
      fun e => (hmem x hx).2 ((hex u hum x (hmem x hx).1).mp e.symm)
    have hcol (x y : Fin G.n) (hx : x ∈ W) (hy : y ∈ W) (e : G.graph.Adj x y) :
        f x ≠ f y :=
      hf x (Finset.mem_union_right _ (hmem x hx).1)
        y (Finset.mem_union_right _ (hmem y hy).1) e
    obtain ⟨e, eu, ep, ez, et⟩ :=
      normalize_four (f u) (f p) (f z) (f t) (hfu p hp) (hfu z hz) (hfu t ht')
        (hcol p z hp hz hpz) (hcol p t hp ht' hpt) (hcol z t hz ht' hzt)
    let F : Fin G.n → Fin 6 := fun x => e (f x)
    have hF : SideProper G A T F := by
      intro x hx y hy adj eq
      exact hf x hx y hy adj (e.injective eq)
    have hFu : ∀ x ∈ U, F x = 0 := by
      intro x hx
      exact (congrArg e ((hex u hum x (hu hx)).mpr hx)).trans eu
    have hFp : F p = 1 := ep
    have hFd : F d = 1 := (congrArg e heq).trans ep
    have hFz : F z = 2 := ez
    have hFt : F t = 3 := et
    have hnr : ¬ ∃ g, SideProper G A T g ∧ ExactTriple G T U g ∧ Set.InjOn g ↑W := by
      rw [hwt]
      exact hn
    have spare := MarkedPairTwoSparePaths.marked_pair_two_spare_paths
      G A T U p d z t F hnodup htw hdis hu3 hF hFu hFp hFd hFz hFt hnr
    obtain ⟨l, _, hl, hlT, hlF⟩ := spare 4 (by simp)
    obtain ⟨m, _, hm, hmT, hmF⟩ := spare 5 (by simp)
    have hlink : ∀ x ∈ U, Within G.graph (fun w => w ∈ (A ∪ T) \ {z, t}) x p := by
      intro x hx
      obtain ⟨v, hv, ev⟩ := touch x (hu hx)
      obtain ⟨w, hw', ew⟩ := touch p (hmem p hp).1
      have lift (y : Fin G.n) (hy : y ∈ C) : y ∈ (A ∪ T) \ {z, t} := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hC hy), ?_⟩
        intro h
        have hyt : y ∈ T := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact h.elim (fun h => h.symm ▸ (hmem z hz).1) (fun h => h.symm ▸ (hmem t ht').1)
        exact (ht y).mp hyt |>.1 (hC hy)
      have hx' : x ∈ (A ∪ T) \ {z, t} := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hu hx), ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h => h.elim (fun h => (hmem z hz).2 (h ▸ hx)) (fun h => (hmem t ht').2 (h ▸ hx))
      have hp' : p ∈ (A ∪ T) \ {z, t} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hmem p hp).1, by simp [hpz.ne, hpt.ne]⟩
      exact (((Within.refl hx').step ev.symm (lift v hv)).trans
        ((hc v hv w hw').mono lift)).step ew hp'
    have hmp : p ∈ m.support.toFinset := by
      have h : p ∈ m.support.toFinset ∩ T := by rw [hmT]; simp
      exact (Finset.mem_inter.mp h).1
    have hmd : d ∈ m.support.toFinset := by
      have h : d ∈ m.support.toFinset ∩ T := by rw [hmT]; simp
      exact (Finset.mem_inter.mp h).1
    apply hnc
    refine PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
      G T A B U l.support.toFinset m.support.toFinset p d z t F hcrit hab ht ha hnodup htw
      hdis hu3 hind hF hFu hFp hFd hFz hFt (Finset.union_subset hl hm) hlT ?_ ?_
      hlF hmF hlink ?_
    · intro x hx y hy
      exact (walk_support_within l x hx).reverse.trans (walk_support_within l y hy)
    · exact (walk_support_within m p hmp).reverse.trans (walk_support_within m d hmd)
    · intro i hi j hj hij hanti
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
        subst i <;> subst j
      all_goals
        first
        | exact (hanti p hp z hz hFp hFz hpz).elim
        | exact (hanti p hp t ht' hFp hFt hpt).elim
        | exact (hanti z hz t ht' hFz hFt hzt).elim
        | exfalso; revert hij; decide
  have haW : a ∈ T \ U := by rw [hw]; simp
  have hbW : b ∈ T \ U := by rw [hw]; simp
  have hcW : c ∈ T \ U := by rw [hw]; simp
  have hfab := hf a (htmem a haW) b (htmem b hbW) eab
  have hfbc := hf b (htmem b hbW) c (htmem c hcW) ebc
  have hfca := hf c (htmem c hcW) a (htmem a haW) eca
  by_cases h₁ : f d = f a
  · exact kill a b c (by rw [hw]; ext x; simp [or_left_comm, or_comm, or_assoc])
      eab eca.symm ebc hda hdb hdc h₁
  by_cases h₂ : f d = f b
  · exact kill b c a (by rw [hw]; ext x; simp [or_left_comm, or_comm, or_assoc])
      ebc eab.symm eca hdb hdc hda h₂
  by_cases h₃ : f d = f c
  · exact kill c a b (by rw [hw]; ext x; simp [or_left_comm, or_comm, or_assoc])
      eca ebc.symm eab hdc hda hdb h₃
  apply hn
  refine ⟨f, hf, hex, ?_⟩
  intro x hx y hy e
  simp only [Finset.mem_coe, hw, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    subst x <;> subst y <;>
    first
    | rfl
    | exact (hfab e).elim
    | exact (hfab e.symm).elim
    | exact (hfbc e).elim
    | exact (hfbc e.symm).elim
    | exact (hfca e).elim
    | exact (hfca e.symm).elim
    | exact (h₁ e).elim
    | exact (h₁ e.symm).elim
    | exact (h₂ e).elim
    | exact (h₂ e.symm).elim
    | exact (h₃ e).elim
    | exact (h₃ e.symm).elim
theorem pair_rule_triangle_free_stable_remainder : ∀ (G : Graph) (T A B U : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → T.card = 7 → U ⊆ T → U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ a ∈ T \ U, ∀ b ∈ T \ U, ∀ c ∈ T \ U, ¬ (G.graph.Adj a b ∧ G.graph.Adj b c ∧ G.graph.Adj c a)) ∧ ∃ f : Fin G.n → Bool, ∀ a ∈ T \ U, ∀ b ∈ T \ U, G.graph.Adj a b → f a ≠ f b := by
  classical
  intro G T A B U hcrit hk hab ht ha hb ht7 hu hu3 hui hind
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2.1
    | exact hcrit.2
    | exact?
    | unfold SevenColour.CriticalAt at hcrit
      tauto
  have hba : G.Separated B A :=
    ⟨hab.1.symm, fun x hx y hy e => hab.2 y hy x hx e.symm⟩
  have ht' (x : Fin G.n) : x ∈ T ↔ x ∉ B ∧ x ∉ A := (ht x).trans and_comm
  have hun : U.Nonempty := Finset.card_pos.mp (by omega)
  have hw4 : (T \ U).card = 4 := by
    first
    | rw [Finset.card_sdiff hu, ht7, hu3]
    | rw [Finset.card_sdiff_of_subset hu, ht7, hu3]
    | have h := Finset.card_sdiff_add_card_eq_card hu
      omega
  have htri : ∀ a ∈ T \ U, ∀ b ∈ T \ U, ∀ c ∈ T \ U,
      ¬ (G.graph.Adj a b ∧ G.graph.Adj b c ∧ G.graph.Adj c a) := by
    intro a ham b hbm c hcm h
    obtain ⟨eab, ebc, eca⟩ := h
    have hd : ∃ d ∈ T \ U, d ∉ ({a, b, c} : Finset (Fin G.n)) := by
      by_contra! hn
      have hle := Finset.card_le_card
        (show T \ U ⊆ ({a, b, c} : Finset (Fin G.n)) from hn)
      have hcard : ({a, b, c} : Finset (Fin G.n)).card = 3 := by
        simp [Finset.card_insert_of_notMem, eab.ne, ebc.ne, eca.symm.ne]
      omega
    obtain ⟨d, hdm, hdn⟩ := hd
    have hda : d ≠ a := fun e => hdn (by simp [e])
    have hdb : d ≠ b := fun e => hdn (by simp [e])
    have hdc : d ≠ c := fun e => hdn (by simp [e])
    have hw : T \ U = {a, b, c, d} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h
        · exact h.symm ▸ ham
        · exact h.symm ▸ hbm
        · exact h.symm ▸ hcm
        · exact h.symm ▸ hdm
      · rw [hw4]
        simp [Finset.card_insert_of_notMem, eab.ne, ebc.ne, eca.symm.ne,
          Ne.symm hda, Ne.symm hdb, Ne.symm hdc]
    obtain ⟨CA, hCA, hbdA, hconA⟩ := full_side G A B T hk hab ht ha hb ht7
    obtain ⟨CB, hCB, hbdB, hconB⟩ := full_side G B A T hk hba ht' hb ha ht7
    obtain ⟨f₀, hf₀, hfe₀⟩ :=
      exact_triple_on_side G B A T U CB hcrit hba ht' hb hu hun hui hCB hbdB hconB
    obtain ⟨g₀, hg₀, hge₀⟩ :=
      exact_triple_on_side G A B T U CA hcrit hab ht ha hu hun hui hCA hbdA hconA
    obtain ⟨f, hf, hfe, hfi⟩ :=
      triangle_forces_rainbow G A B T U CA hcrit hnc hab ht ha hu hu3 hind
        hCA hbdA hconA f₀ hf₀ hfe₀ a b c d hw eab ebc eca hda hdb hdc
    obtain ⟨g, hg, hge, hgi⟩ :=
      triangle_forces_rainbow G B A T U CB hcrit hnc hba ht' hb hu hu3 hind
        hCB hbdB hconB g₀ hg₀ hge₀ a b c d hw eab ebc eca hda hdb hdc
    have left_mem (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
      by_cases h : x ∈ A
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ ((ht x).mpr ⟨h, hx⟩)
    have right_mem (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
      by_cases h : x ∈ B
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ ((ht x).mpr ⟨hx, h⟩)
    apply hnc
    refine Glue.partition_glue G 6 A B f g hab
      (fun x hx y hy => hf x (left_mem x hx) y (left_mem y hy))
      (fun x hx y hy => hg x (right_mem x hx) y (right_mem y hy)) ?_
    intro x hxa hxb y hya hyb
    have hx := (ht x).mpr ⟨hxa, hxb⟩
    have hy := (ht y).mpr ⟨hya, hyb⟩
    by_cases hxu : x ∈ U
    · calc
        f x = f y ↔ f y = f x := eq_comm
        _ ↔ y ∈ U := hfe x hxu y hy
        _ ↔ g y = g x := (hge x hxu y hy).symm
        _ ↔ g x = g y := eq_comm
    by_cases hyu : y ∈ U
    · exact (hfe y hyu x hx).trans (hge y hyu x hx).symm
    have hxw : x ∈ T \ U := Finset.mem_sdiff.mpr ⟨hx, hxu⟩
    have hyw : y ∈ T \ U := Finset.mem_sdiff.mpr ⟨hy, hyu⟩
    exact ⟨fun e => congrArg g (hfi hxw hyw e), fun e => congrArg f (hgi hxw hyw e)⟩
  refine ⟨htri, ?_⟩
  obtain ⟨P, Q, hpq, _, hp, hq⟩ :=
    TriangleFreeFour.four_bipartite G (T \ U) hw4
      (fun a ha b hb c hc eab ebc eca => htri a ha b hb c hc ⟨eab, ebc, eca⟩)
  refine ⟨fun x => if x ∈ P then true else false, ?_⟩
  intro x hx y hy e
  have hx' : x ∈ P ∪ Q := hpq.symm ▸ hx
  have hy' : y ∈ P ∪ Q := hpq.symm ▸ hy
  by_cases hxp : x ∈ P <;> by_cases hyp : y ∈ P
  · exact (hp hxp hyp e.ne e).elim
  · simp [hxp, hyp]
  · simp [hxp, hyp]
  · exact (hq ((Finset.mem_union.mp hx').resolve_left hxp)
      ((Finset.mem_union.mp hy').resolve_left hyp) e.ne e).elim

end PaperFour.PairRuleTriangleFreeStableRemainder

#print axioms PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
