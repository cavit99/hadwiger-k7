import Section6Pilot.StableEndQuotient
import PaperFour.PairRuleProtectedResidualRepaint
namespace Section6Pilot.StableEnd
open C21 C21.Graph Finset
open scoped Classical
variable {G : Graph} {A B T U R : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f e : Fin G.n → Fin 6}

/- Private palette extension and normalization from
PaperFour.PairRuleReroutedResidualPrescription, needed here with
the same original quotient witness, not merely its normalized image. -/
private theorem extend_colour_names (D : Finset (Fin 6)) (n : Fin 6 → Fin 6)
    (hn : ∀ x ∈ D, ∀ y ∈ D, n x = n y → x = y) :
    ∃ φ : Fin 6 → Fin 6, Function.Injective φ ∧ ∀ x ∈ D, φ x = n x := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      exact ⟨id, fun _ _ h => h, by simp⟩
  | @insert a D ha ih =>
      obtain ⟨ψ, hinj, hψ⟩ := ih (by
        intro x hx y hy h
        exact hn x (by simp [hx]) y (by simp [hy]) h)
      let σ (v : Fin 6) := if v = ψ a then n a else if v = n a then ψ a else v
      have hσ : Function.Involutive σ := by
        intro v
        by_cases h : ψ a = n a
        · have hid (w : Fin 6) : σ w = w := by
            by_cases hw : w = n a <;> simp [σ, h, hw]
          simp only [hid]
        · have hr : n a ≠ ψ a := fun e => h e.symm
          by_cases h₁ : v = ψ a
          · subst v
            simp [σ, hr]
          · by_cases h₂ : v = n a
            · subst v
              simp [σ, hr]
            · simp [σ, h₁, h₂]
      refine ⟨fun v => σ (ψ v), fun _ _ h => hinj (hσ.injective h), ?_⟩
      intro x hx
      rcases mem_insert.mp hx with h | hx
      · subst x
        simp [σ]
      · have hxa : x ≠ a := fun h => ha (h ▸ hx)
        have h₁ : ψ x ≠ ψ a := fun h => hxa (hinj h)
        have h₂ : ψ x ≠ n a := by
          intro h
          apply hxa
          apply hn x (by simp [hx]) a (by simp)
          exact (hψ x hx).symm.trans h
        change σ (ψ x) = n x
        simpa only [σ, ite_eq_right h₁, ite_eq_right h₂] using hψ x hx
private theorem normalize_pair_colours {V : Type*} (U : Finset V)
    (p q z t : V) (c : V → Fin 6)
    (hU : U.Nonempty) (htwo : (U.image c).card ≤ 2)
    (hq : c q = c p) (hzt : ¬ (c z = c p ∧ c t = c p))
    (hu : ∀ u ∈ U, c u ≠ c p) :
    ∃ φ : Fin 6 → Fin 6, Function.Injective φ ∧
      φ (c p) = 1 ∧ φ (c q) = 1 ∧
      ((φ (c z) = 2 ∧ φ (c t) = 3) ∨ (φ (c z) = 1 ∧ φ (c t) = 3) ∨
        (φ (c z) = 2 ∧ φ (c t) = 1) ∨ (φ (c z) = 2 ∧ φ (c t) = 2)) ∧
      (∀ u ∈ U, φ (c u) ≠ 1 ∧
        (φ (c u) = 0 ∨ φ (c u) = 5 ∨ φ (c u) = φ (c z) ∨ φ (c u) = φ (c t))) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU
  let d := c u₀
  let D := insert (c p) (insert (c z) (insert (c t) (U.image c)))
  let name (v : Fin 6) : Fin 6 :=
    if v = c p then 1 else if v = c z then 2 else if v = c t then 3 else
      if v = d then 0 else 5
  have hdU : d ∈ U.image c := mem_image_of_mem c hu₀
  have tail {x y} (hx : x ∈ D) (hy : y ∈ D)
      (hx₁ : x ≠ c p) (hx₂ : x ≠ c z) (hx₃ : x ≠ c t) (hx₄ : x ≠ d)
      (hy₁ : y ≠ c p) (hy₂ : y ≠ c z) (hy₃ : y ≠ c t) (hy₄ : y ≠ d) : x = y := by
    simp only [D, mem_insert, hx₁, hx₂, hx₃, false_or] at hx
    simp only [D, mem_insert, hy₁, hy₂, hy₃, false_or] at hy
    by_contra hxy
    have hsub : ({x,y,d} : Finset (Fin 6)) ⊆ U.image c := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with e | e | e
      · exact e.symm ▸ hx
      · exact e.symm ▸ hy
      · exact e.symm ▸ hdU
    have h₁ : x ∉ ({y,d} : Finset (Fin 6)) := by simp [hxy, hx₄]
    have h₂ : y ∉ ({d} : Finset (Fin 6)) := by simp [hy₄]
    have h₃ : ({x,y,d} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂] <;> simp
    have hle := (card_le_card hsub).trans htwo
    rw [h₃] at hle
    omega
  obtain ⟨φ, hinj, hφ⟩ := extend_colour_names D name (by
    intro x hx y hy he
    dsimp only [name] at he
    split_ifs at he <;> first
      | (exfalso; revert he; decide)
      | (subst x; subst y; rfl)
      | (apply tail hx hy <;> assumption))
  have hp : φ (c p) = 1 := (hφ _ (by simp [D])).trans (by simp [name])
  have hzφ : φ (c z) = name (c z) := hφ _ (by simp [D])
  have htφ : φ (c t) = name (c t) := hφ _ (by simp [D])
  refine ⟨φ, hinj, hp, by simpa only [hq] using hp, ?_, ?_⟩
  · rw [hzφ, htφ]
    by_cases hz : c z = c p
    · have ht : c t ≠ c p := fun h => hzt ⟨hz, h⟩
      have htz : c t ≠ c z := fun h => ht (h.trans hz)
      exact Or.inr (Or.inl ⟨by simp [name, hz], by simp [name, ht, htz]⟩)
    · by_cases ht : c t = c p
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [name, hz], by simp [name, ht]⟩))
      · by_cases htz : c t = c z
        · exact Or.inr (Or.inr (Or.inr ⟨by simp [name, hz], by simp [htz, name, hz]⟩))
        · exact Or.inl ⟨by simp [name, hz], by simp [name, ht, htz]⟩
  · intro u hum
    refine ⟨fun h => hu u hum (hinj (h.trans hp.symm)), ?_⟩
    by_cases huz : c u = c z
    · exact Or.inr (Or.inr (Or.inl (congrArg φ huz)))
    by_cases hut : c u = c t
    · exact Or.inr (Or.inr (Or.inr (congrArg φ hut)))
    have hmem : c u ∈ D := by simp [D, mem_image_of_mem c hum]
    have he : φ (c u) = (if c u = d then 0 else 5) := by
      simpa only [name, ite_eq_right (hu u hum), ite_eq_right huz, ite_eq_right hut]
        using hφ _ hmem
    by_cases h : c u = d
    · exact Or.inl (he.trans (ite_eq_left h))
    · exact Or.inr (Or.inl (he.trans (ite_eq_right h)))

noncomputable abbrev cells (G : Graph) (N : Finset (Fin G.n)) (u : Fin G.n) :=
  N.filter fun w => Within G.graph (fun a => a ∈ N) u w

noncomputable abbrev shield (G : Graph) (D : Finset (Fin G.n)) (z t : Fin G.n)
    (f : Fin G.n → Fin 6) (u : Fin G.n) :=
  (D \ {z,t}).filter fun w => Within G.graph
    (fun a => a ∈ D \ {z,t} ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w

theorem clash (h : Frame G A B T U p q z t f e) {a b : Fin G.n → Fin 6}
    (ha : Good G (A ∪ T) a) (hb : Good G (B ∪ T) b)
    (heq : ∀ x ∈ T, ∀ y ∈ T, a x = a y ↔ b x = b y) : False := by
  apply h.crit.1
  refine PaperFour.Glue.partition_glue G 6 A B a b h.sep ?_ ?_ ?_
  · have l : ∀ x ∉ B, x ∈ A ∪ T := fun x hx =>
      mem_union.mpr (or_iff_not_imp_left.mpr fun hn => (h.cut x).mpr ⟨hn,hx⟩)
    exact fun x hx y hy => ha x (l x hx) y (l y hy)
  · have r : ∀ x ∉ A, x ∈ B ∪ T := fun x hx =>
      mem_union.mpr (or_iff_not_imp_left.mpr fun hn => (h.cut x).mpr ⟨hx,hn⟩)
    exact fun x hx y hy => hb x (r x hx) y (r y hy)
  · exact fun x xa xb y ya yb => heq x ((h.cut x).mpr ⟨xa,xb⟩) y ((h.cut y).mpr ⟨ya,yb⟩)

theorem Frame.sub (h : Frame G A B T U p q z t f e) :
    U ⊆ A ∪ T ∧ ({p,q,z,t} : Finset (Fin G.n)) ⊆ A ∪ T := by
  rw [h.split]
  exact ⟨fun _ hx => mem_union_right _ (mem_union_left _ hx),
    fun _ hx => mem_union_right _ (mem_union_right _ hx)⟩

theorem outside (h : Frame G A B T U p q z t f e) (hr : R ∩ T = {p,q}) :
    U ⊆ (A ∪ T) \ (R ∪ {z,t}) := by
  intro u hu
  refine mem_sdiff.mpr ⟨h.sub.1 hu, ?_⟩
  intro hw
  apply disjoint_left.mp h.dis hu
  rcases mem_union.mp hw with a|a
  · have huT : u ∈ T := h.split.symm ▸ mem_union_left _ hu
    have ha := mem_inter.mpr ⟨a,huT⟩
    rw [hr] at ha
    simp only [mem_insert,mem_singleton] at ha ⊢
    exact ha.imp_right Or.inl
  · exact mem_insert_of_mem (mem_insert_of_mem a)

set_option maxHeartbeats 1000000 in
theorem reroute (h : Frame G A B T U p q z t f e)
    (hr : R ∩ T = {p,q}) (hR : R ⊆ A ∪ T)
    (hcol : ∀ r ∈ R, f r = 1 ∨ f r = 4) :
    let D := A ∪ T
    let N := D \ (R ∪ {z,t})
    let S := shield G D z t f
    Set.InjOn (cells G N) (↑U : Set (Fin G.n)) →
    ∀ X ⊆ D \ (({z,t} : Finset (Fin G.n)) ∪ U.biUnion S), p ∈ X → q ∈ X → Conn G X →
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Within G.graph (fun w => w ∈ D \ ({z,t} ∪ X)) u v →
    ∃ b, ExactEnd G B T U p q z t b ∧ b u = b v := by
  classical
  intro D N S hinj X hX hp hq hc u hu v hv huv hpath
  let L := D \ (X ∪ {z,t})
  rw [union_comm _ X] at hpath
  have hXD : X ⊆ D := fun _ hx => (mem_sdiff.mp (hX hx)).1
  have hSQ (a) (ha : a ∈ U) : a ∈ D \ {z,t} :=
    mem_sdiff.mpr ⟨h.sub.1 ha, fun he => disjoint_left.mp h.dis ha
      (mem_insert_of_mem (mem_insert_of_mem he))⟩
  have hXT : X ∩ T = {p,q} := by
    ext a
    rw [mem_inter, h.split, mem_union]
    constructor
    · rintro ⟨ha,hau|haw⟩
      · have hsa : a ∈ S a := mem_filter.mpr ⟨hSQ a hau,
          .refl ⟨hSQ a hau, Or.inl (h.zero a hau)⟩⟩
        exact ((mem_sdiff.mp (hX ha)).2
          (mem_union_right _ (mem_biUnion.mpr ⟨a,hau,hsa⟩))).elim
      · have hn : a ∉ ({z,t} : Finset (Fin G.n)) :=
          fun hem => (mem_sdiff.mp (hX ha)).2 (mem_union_left _ hem)
        simp only [mem_insert,mem_singleton] at haw hn ⊢
        exact haw.imp_right (fun a => a.resolve_right hn)
    · intro ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [hp,hq]
  obtain ⟨b,hb,hpq,hzt,hdiff,hflat,hprotect,_⟩ := contract h hXD hXT hc
  have heq := hflat u v hpath
  by_cases hz : b p = b z
  · exact ⟨b, ⟨hb,hpq,hz, fun ht => hzt (hz.symm.trans ht),hdiff⟩,heq⟩
  exfalso
  have hsmall : (U.image b).card ≤ 2 := by
    have hn : (U.image b).card ≠ U.card := fun he =>
      huv (card_image_iff.mp he hu hv heq)
    have hle : (U.image b).card ≤ U.card := card_image_le
    have hcard := h.card
    omega
  obtain ⟨φ,hi,hp',hq',hpattern,hpres⟩ := normalize_pair_colours U p q z t b
    (card_pos.mp (by rw [h.card]; decide)) hsmall hpq.symm (fun he => hz he.1.symm) hdiff
  let c := fun a => φ (b a)
  have mode : ∃ g, Good G D g ∧ (∀ a ∈ ({p,q,z,t} : Finset (Fin G.n)), g a = c a) ∧
      (g = f ∨ g = e) := by
    rcases hpattern with ⟨h1,h2⟩|⟨h1,_⟩|⟨h1,h2⟩|⟨h1,h2⟩
    · refine ⟨f,h.orig,?_,Or.inl rfl⟩
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> simp [c,h.fp,h.fq,h.fz,h.ft,hp',hq',h1,h2]
    · exact (hz (hi (hp'.trans h1.symm))).elim
    · refine ⟨e,h.back,?_,Or.inr rfl⟩
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> simp [c,h.ep,h.eq',h.ez,h.et,hp',hq',h1,h2]
    · exact (hzt (hi (h1.trans h2.symm))).elim
  obtain ⟨g,hg,hw,hm⟩ := mode
  have hUN := outside h hr
  have zt : z ≠ t := h.edge.ne
  have hRD : R ∪ {z,t} ⊆ D := union_subset hR
    (fun _ ha => h.sub.2 (mem_insert_of_mem (mem_insert_of_mem ha)))
  obtain ⟨d,hd,hdu,hout⟩ := PaperFour.PairRuleProtectedResidualRepaint.pair_rule_protected_residual_repaint
    G D U R z t f g c zt hRD hUN h.orig hg h.fz h.ft h.zero hcol
    (fun a ha x hx hn he => hn (hinj ha hx he)) (by
      rcases hm with hm|hm
      · exact Or.inl (fun _ _ => congrFun hm _)
      · rw [hm]; exact Or.inr (Or.inr (Or.inl ⟨h.ez,h.et,h.rev⟩)))
    (by
      intro a ha
      rw [hw z (by simp),hw t (by simp)]
      exact hpres a ha)
    (by
      intro a ha s hs he x hx
      rw [hw s (mem_insert_of_mem (mem_insert_of_mem hs))] at he
      apply hprotect a ha x _ s hs (hi he)
      have lift {y} (hy : Within G.graph (fun w => w ∈ D \ {z,t} ∧
          (f w = 0 ∨ f w = 2 ∨ f w = 3)) a y) :
          Within G.graph (fun w => w ∈ L) a y := by
        induction hy with
        | refl _ => exact .refl (outside h hXT ha)
        | @step i j path edge hj ih =>
          have hsj : j ∈ S a := mem_filter.mpr ⟨hj.1,path.step edge hj⟩
          apply ih.step edge
          refine mem_sdiff.mpr ⟨(mem_sdiff.mp hj.1).1, ?_⟩
          intro hn
          rcases mem_union.mp hn with hn|hn
          · exact (mem_sdiff.mp (hX hn)).2 (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hsj⟩))
          · exact (mem_sdiff.mp hj.1).2 hn
      exact lift (mem_filter.mp hx).2)
  have agree (a) (ha : a ∈ T) : d a = c a := by
    have haD : a ∈ D := mem_union_right _ ha
    rw [h.split] at ha
    rcases mem_union.mp ha with hau|haw
    · exact hdu a hau
    rw [← hw a haw]
    apply hout a
    refine mem_sdiff.mpr ⟨haD,?_⟩
    intro hn
    obtain ⟨i,_,hi'⟩ := mem_biUnion.mp hn
    apply (mem_sdiff.mp (mem_filter.mp hi').1).2
    have hr' : {p,q} ⊆ R := hr ▸ inter_subset_left
    simp only [mem_insert,mem_singleton] at haw
    rcases haw with rfl|rfl|rfl|rfl
    · exact mem_union_left _ (hr' (by simp))
    · exact mem_union_left _ (hr' (by simp))
    · simp
    · simp
  apply clash h hd hb
  intro x hx y hy
  rw [agree x hx,agree y hy]
  exact hi.eq_iff

#print axioms reroute
end Section6Pilot.StableEnd
