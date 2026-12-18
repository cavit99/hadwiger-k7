import PaperFour

namespace PaperFour.IntervalMandatoryTwoPaths
open C21 C21.Graph Finset
open scoped Classical
private noncomputable def intervalMandatoryVertices (G : Graph)
    (H Z : Finset (Fin G.n)) (q : Fin G.n) : Finset (Fin G.n) := by
  classical
  exact H.filter (fun v =>
    ¬ ∃ s ∈ Z, Within G.graph (fun w => w ∈ H.erase v) s q)

private theorem interval_mandatory_target_mem (G : Graph)
    (H Z : Finset (Fin G.n)) (q : Fin G.n) (hq : q ∈ H) :
    q ∈ intervalMandatoryVertices G H Z q := by
  classical
  unfold intervalMandatoryVertices
  refine Finset.mem_filter.mpr ⟨hq, ?_⟩
  rintro ⟨s, hs, p⟩
  have hmem : q ∈ H.erase q := p.finish
  exact (Finset.mem_erase.mp hmem).1 rfl

private def IntervalCopy {n : ℕ} (H F : Finset (Fin n)) :=
  {x : Fin n × Bool // x.1 ∈ H ∧ (x.2 = false ∨ x.1 ∈ F)}

private def intervalCopyGraph (G : Graph) (H F : Finset (Fin G.n)) :
    SimpleGraph (IntervalCopy H F) :=
  SimpleGraph.comap (fun x : IntervalCopy H F => x.1.1) G.graph

private theorem interval_copy_lift (G : Graph) (H F : Finset (Fin G.n))
    {P : Fin G.n → Prop} {B : IntervalCopy H F → Prop} {s t : Fin G.n}
    (p : Within G.graph P s t)
    (lift : ∀ v, P v → ∃ x : IntervalCopy H F, x.1.1 = v ∧ B x) :
    ∃ a b : IntervalCopy H F, a.1.1 = s ∧ b.1.1 = t ∧
      Within (intervalCopyGraph G H F) B a b := by
  induction p with
  | refl hs =>
      obtain ⟨a, ha, hBa⟩ := lift _ hs
      exact ⟨a, a, ha, ha, .refl hBa⟩
  | step p adj hz ih =>
      obtain ⟨a, b, ha, hb, hab⟩ := ih
      obtain ⟨c, hc, hBc⟩ := lift _ hz
      have hbc : (intervalCopyGraph G H F).Adj b c := by
        change G.graph.Adj b.1.1 c.1.1
        simpa only [hb, hc] using adj
      exact ⟨a, c, ha, hc, .step hab hbc hBc⟩

private theorem interval_copy_avoids (G : Graph) (H Z : Finset (Fin G.n))
    (q : Fin G.n) (hReach : ∃ s ∈ Z, Within G.graph (fun w => w ∈ H) s q) :
    let F := intervalMandatoryVertices G H Z q
    ∀ x : IntervalCopy H F, ∃ a b : IntervalCopy H F,
      a.1.1 ∈ Z ∧ b.1.1 = q ∧
        Within (intervalCopyGraph G H F) (fun y => y ≠ x) a b := by
  classical
  let F := intervalMandatoryVertices G H Z q
  change ∀ x : IntervalCopy H F, ∃ a b : IntervalCopy H F,
    a.1.1 ∈ Z ∧ b.1.1 = q ∧
      Within (intervalCopyGraph G H F) (fun y => y ≠ x) a b
  intro x
  let P : Fin G.n → Prop := fun v => v ∈ H ∧ (v ≠ x.1.1 ∨ v ∈ F)
  have hPath : ∃ s ∈ Z, Within G.graph P s q := by
    by_cases hxF : x.1.1 ∈ F
    · obtain ⟨s, hs, p⟩ := hReach
      refine ⟨s, hs, p.mono ?_⟩
      intro v hv
      change v ∈ H ∧ (v ≠ x.1.1 ∨ v ∈ F)
      refine ⟨hv, ?_⟩
      by_cases he : v = x.1.1
      · exact Or.inr (by rwa [he])
      · exact Or.inl he
    · have hErase : ∃ s ∈ Z,
          Within G.graph (fun w => w ∈ H.erase (x.1.1)) s q := by
        by_contra h
        apply hxF
        change x.1.1 ∈ H.filter (fun v =>
          ¬ ∃ s ∈ Z, Within G.graph (fun w => w ∈ H.erase v) s q)
        exact Finset.mem_filter.mpr ⟨x.2.1, h⟩
      obtain ⟨s, hs, p⟩ := hErase
      refine ⟨s, hs, p.mono ?_⟩
      intro v hv
      have h := Finset.mem_erase.mp hv
      exact ⟨h.2, Or.inl h.1⟩
  have hLift : ∀ v, P v → ∃ y : IntervalCopy H F, y.1.1 = v ∧ y ≠ x := by
    intro v hv
    change v ∈ H ∧ (v ≠ x.1.1 ∨ v ∈ F) at hv
    rcases hv with ⟨hvH, hne | hvF⟩
    · refine ⟨⟨(v, false), hvH, Or.inl rfl⟩, rfl, ?_⟩
      intro e
      exact hne (congrArg (fun y : IntervalCopy H F => y.1.1) e)
    · refine ⟨⟨(v, Bool.not x.1.2), hvH, Or.inr hvF⟩, rfl, ?_⟩
      intro e
      have he : Bool.not x.1.2 = x.1.2 :=
        congrArg (fun y : IntervalCopy H F => y.1.2) e
      cases h : x.1.2 <;> simp [h] at he
  obtain ⟨s, hs, p⟩ := hPath
  obtain ⟨a, b, ha, hb, hab⟩ := interval_copy_lift G H F p hLift
  exact ⟨a, b, ha.symm ▸ hs, hb, hab⟩
private theorem interval_walk_within {V : Type*} {K : SimpleGraph V}
    {P : V → Prop} {a b : V} (w : K.Walk a b)
    (hw : ∀ v ∈ w.support, P v) : Within K P a b := by
  induction w with
  | nil =>
      exact .refl (hw _ (by simp [SimpleGraph.Walk.support]))
  | cons e w ih =>
      have p := ih (fun v hv => hw v (by simp [SimpleGraph.Walk.support, hv]))
      exact ((Within.refl (hw _ (by simp [SimpleGraph.Walk.support]))).step
        e p.start).trans p

private theorem interval_mandatory_mem_support (G : Graph)
    (H Z : Finset (Fin G.n)) {s q : Fin G.n} (w : G.graph.Walk s q)
    (hs : s ∈ Z) (hw : ∀ v ∈ w.support, v ∈ H) {v : Fin G.n}
    (hv : v ∈ intervalMandatoryVertices G H Z q) : v ∈ w.support := by
  classical
  unfold intervalMandatoryVertices at hv
  by_contra hn
  have hErase : ∀ u ∈ w.support, u ∈ H.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, hw u hu⟩
    intro he
    exact hn (he ▸ hu)
  exact (Finset.mem_filter.mp hv).2 ⟨s, hs, interval_walk_within w hErase⟩

private theorem interval_copy_project (G : Graph) (H F : Finset (Fin G.n))
    {A : Set (IntervalCopy H F)} {a b : IntervalCopy H F}
    (p : Within (intervalCopyGraph G H F) (fun x => x ∈ A) a b) :
    ∃ w : G.graph.Walk a.1.1 b.1.1, w.IsPath ∧
      ∀ v ∈ w.support, v ∈ H ∧ ∃ x ∈ A, x.1.1 = v := by
  classical
  let S : Set (Fin G.n) := {v | v ∈ H ∧ ∃ x ∈ A, x.1.1 = v}
  have hS : ∀ x : IntervalCopy H F, x ∈ A → x.1.1 ∈ S := by
    intro x hx
    exact ⟨x.2.1, x, hx, rfl⟩
  have h : Within G.graph (fun v => v ∈ S) a.1.1 b.1.1 := by
    induction p with
    | refl ha => exact .refl (hS _ ha)
    | step p adj hz ih => exact .step ih adj (hS _ hz)
  obtain ⟨w, hw⟩ := Within.asWalk (S := S) h.reverse
  have hPath : w.bypass.IsPath := by
    first
    | exact w.bypass_isPath
    | exact w.isPath_bypass
    | exact?
  have hSub : w.bypass.support ⊆ w.support := by
    first
    | exact w.support_bypass_subset_support
    | exact w.bypass_support_subset
    | exact w.bypass_support_subset_support
    | exact?
  exact ⟨w.bypass, hPath, fun v hv => hw v (hSub hv)⟩
private theorem interval_paths_of_disjoint_copies (G : Graph)
    (H Z : Finset (Fin G.n)) (q : Fin G.n) :
    let F := intervalMandatoryVertices G H Z q
    ∀ {A B : Set (IntervalCopy H F)} {a b c d : IntervalCopy H F},
      Disjoint A B → a.1.1 ∈ Z → c.1.1 ∈ Z → b.1.1 = q → d.1.1 = q →
      Within (intervalCopyGraph G H F) (fun x => x ∈ A) a b →
      Within (intervalCopyGraph G H F) (fun x => x ∈ B) c d →
      ∃ s ∈ Z, ∃ t ∈ Z, ∃ (l : G.graph.Walk s q) (r : G.graph.Walk t q),
        l.IsPath ∧ r.IsPath ∧ l.support.toFinset ⊆ H ∧ r.support.toFinset ⊆ H ∧
          l.support.toFinset ∩ r.support.toFinset = F := by
  classical
  intro F A B a b c d hAB ha hc hb hd p₁ p₂
  let P (u : Fin G.n) := ∃ l : G.graph.Walk a.1.1 u, l.IsPath ∧
    ∀ v ∈ l.support, v ∈ H ∧ ∃ x ∈ A, x.1.1 = v
  let Q (u : Fin G.n) := ∃ r : G.graph.Walk c.1.1 u, r.IsPath ∧
    ∀ v ∈ r.support, v ∈ H ∧ ∃ x ∈ B, x.1.1 = v
  have h₁ : P q := Eq.mp (congrArg P hb) (interval_copy_project G H F p₁)
  have h₂ : Q q := Eq.mp (congrArg Q hd) (interval_copy_project G H F p₂)
  obtain ⟨l, hl, hlS⟩ := h₁
  obtain ⟨r, hr, hrS⟩ := h₂
  refine ⟨a.1.1, ha, c.1.1, hc, l, r, hl, hr, ?_, ?_, ?_⟩
  · intro v hv
    exact (hlS v (by simpa using hv)).1
  · intro v hv
    exact (hrS v (by simpa using hv)).1
  · ext v
    constructor
    · intro hv
      have hlv : v ∈ l.support := by simpa using (Finset.mem_inter.mp hv).1
      have hrv : v ∈ r.support := by simpa using (Finset.mem_inter.mp hv).2
      obtain ⟨x, hx, hxv⟩ := (hlS v hlv).2
      obtain ⟨y, hy, hyv⟩ := (hrS v hrv).2
      by_contra hn
      have hx0 : x.1.2 = false := x.2.2.resolve_right (fun h => hn (hxv ▸ h))
      have hy0 : y.1.2 = false := y.2.2.resolve_right (fun h => hn (hyv ▸ h))
      have he : x = y :=
        Subtype.ext (Prod.ext (hxv.trans hyv.symm) (hx0.trans hy0.symm))
      exact Set.disjoint_left.mp hAB (he ▸ hx) hy
    · intro hv
      have hlv := interval_mandatory_mem_support G H Z l ha
        (fun u hu => (hlS u hu).1) hv
      have hrv := interval_mandatory_mem_support G H Z r hc
        (fun u hu => (hrS u hu).1) hv
      exact Finset.mem_inter.mpr ⟨by simpa using hlv, by simpa using hrv⟩
private def intervalSide {V : Type*} (J : SimpleGraph V) (S : Set V) (x : V) :
    Set V :=
  {b | ∃ a ∈ S, Within J (fun z => z ≠ x) a b}

private theorem interval_side_disjoint {V : Type*} {J : SimpleGraph V}
    {S T : Set V} {x : V}
    (hCut : ∀ b ∈ T, b ∉ intervalSide J S x) :
    Disjoint (intervalSide J S x) (intervalSide J T x) := by
  apply Set.disjoint_left.mpr
  intro b hbS hbT
  obtain ⟨a, ha, p⟩ := hbS
  obtain ⟨c, hc, r⟩ := hbT
  exact hCut c hc ⟨a, ha, p.trans r.reverse⟩

private theorem interval_side_hits_edge {V : Type*} {K J : SimpleGraph V}
    {S T : Set V} {x u v : V}
    (hEdge : ∀ a b, K.Adj a b →
      J.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (hCut : ∀ b ∈ T, b ∉ intervalSide J S x)
    (hPath : ∃ a ∈ S, ∃ b ∈ T, Within K (fun z => z ≠ x) a b) :
    u ∈ intervalSide J S x ∨ v ∈ intervalSide J S x := by
  classical
  by_contra h
  have hu : u ∉ intervalSide J S x := fun hu => h (Or.inl hu)
  have hv : v ∉ intervalSide J S x := fun hv => h (Or.inr hv)
  have extend : ∀ {a b : V}, Within K (fun z => z ≠ x) a b →
      a ∈ intervalSide J S x → b ∈ intervalSide J S x := by
    intro a b p
    induction p with
    | refl _ => exact id
    | step p adj hz ih =>
        intro ha
        have hb := ih ha
        rcases hEdge _ _ adj with e | ⟨he, _⟩ | ⟨he, _⟩
        · obtain ⟨s, hs, r⟩ := hb
          exact ⟨s, hs, r.step e hz⟩
        · exact (hu (he ▸ hb)).elim
        · exact (hv (he ▸ hb)).elim
  obtain ⟨a, ha, b, hb, p⟩ := hPath
  exact hCut b hb (extend p ⟨a, ha, .refl p.start⟩)

private theorem interval_within_until {V : Type*} {K J : SimpleGraph V}
    {P R U : V → Prop}
    (advance : ∀ y z, R y → K.Adj y z →
      U y ∨ ((R z ∨ U z) ∧ J.Adj y z))
    {a b : V} (p : Within K P a b) :
    (R a ∨ U a) →
      (R b ∧ Within J (fun z => P z ∧ (R z ∨ U z)) a b) ∨
      ∃ z, U z ∧ Within J (fun z => P z ∧ (R z ∨ U z)) a z := by
  induction p with
  | refl hp =>
      intro ha
      rcases ha with ha | ha
      · exact Or.inl ⟨ha, .refl ⟨hp, Or.inl ha⟩⟩
      · exact Or.inr ⟨_, ha, .refl ⟨hp, Or.inr ha⟩⟩
  | step p adj hz ih =>
      intro ha
      rcases ih ha with ⟨hy, q⟩ | hHit
      · rcases advance _ _ hy adj with hu | ⟨hRU, e⟩
        · exact Or.inr ⟨_, hu, q⟩
        · have q' := q.step e ⟨hz, hRU⟩
          rcases hRU with hr | hu
          · exact Or.inl ⟨hr, q'⟩
          · exact Or.inr ⟨_, hu, q'⟩
      · exact Or.inr hHit

private theorem interval_side_avoids {V : Type*} {K J : SimpleGraph V}
    {S T : Set V} {x u v : V}
    (hEdge : ∀ a b, K.Adj a b →
      J.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (hu : u ∈ intervalSide J S x) (hv : v ∉ intervalSide J S x)
    (hCut : ∀ b ∈ T, b ∉ intervalSide J S x) {y : V}
    (hPath : ∃ a ∈ S, ∃ b ∈ T, Within K (fun z => z ≠ y) a b) :
    ∃ a ∈ S, ∃ b, (b = x ∨ b = u) ∧
      Within J (fun z => z ≠ y ∧ (z ∈ intervalSide J S x ∨ z = x)) a b := by
  classical
  let R : V → Prop := fun z => z ∈ intervalSide J S x
  let U : V → Prop := fun z => z = x ∨ z = u
  have advance : ∀ w z, R w → K.Adj w z →
      U w ∨ ((R z ∨ U z) ∧ J.Adj w z) := by
    intro w z hw e
    rcases hEdge w z e with e' | ⟨hwu, _⟩ | ⟨hwv, _⟩
    · by_cases hzx : z = x
      · exact Or.inr ⟨Or.inr (Or.inl hzx), e'⟩
      · obtain ⟨s, hs, p⟩ := hw
        exact Or.inr ⟨Or.inl ⟨s, hs, p.step e' hzx⟩, e'⟩
    · exact Or.inl (Or.inr hwu)
    · exact (hv (hwv ▸ hw)).elim
  obtain ⟨a, ha, b, hb, p⟩ := hPath
  have haRU : R a ∨ U a := by
    by_cases hax : a = x
    · exact Or.inr (Or.inl hax)
    · exact Or.inl ⟨a, ha, .refl hax⟩
  rcases interval_within_until advance p haRU with ⟨hR, _⟩ | ⟨z, hz, r⟩
  · exact (hCut b hb hR).elim
  · refine ⟨a, ha, z, hz, r.mono ?_⟩
    intro w hw
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with hR | hx | he
    · exact Or.inl hR
    · exact Or.inr hx
    · exact Or.inl (he.symm ▸ hu)
private def intervalMask {V : Type*} (K : SimpleGraph V)
    (M : V → V → Prop) (hM : Symmetric M) : SimpleGraph V where
  Adj a b := K.Adj a b ∧ M a b
  symm := by
    constructor
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    first
    | exact hM h.2
    | exact hM.symm h.2
    | letI : Std.Symm M := hM
      exact Std.Symm.symm _ _ h.2
  loopless := by
    first
    | intro a h
      exact (K.ne_of_adj h.1) rfl
    | constructor
      intro a h
      exact (K.ne_of_adj h.1) rfl
private def intervalRestrict {V : Type*} (K : SimpleGraph V) (D : Set V) :
    SimpleGraph V :=
  intervalMask K (fun a b => a ∈ D ∧ b ∈ D) (by
    first
    | intro a b h
      exact ⟨h.2, h.1⟩
    | constructor
      intro a b h
      exact ⟨h.2, h.1⟩)

private theorem interval_within_restrict {V : Type*} {J : SimpleGraph V}
    {D : Set V} {P : V → Prop} {a b : V}
    (p : Within J (fun z => P z ∧ z ∈ D) a b) :
    Within (intervalRestrict J D) P a b := by
  induction p with
  | refl ha => exact .refl ha.1
  | step p e hz ih => exact .step ih ⟨e, p.finish.2, hz.2⟩ hz.1

private theorem interval_within_unrestrict {V : Type*} {K J : SimpleGraph V}
    {D : Set V} {P : V → Prop} {a b : V}
    (hJK : ∀ u v, J.Adj u v → K.Adj u v)
    (p : Within (intervalRestrict J D) P a b) :
    a ∈ D → Within K (fun z => z ∈ D ∧ P z) a b := by
  induction p with
  | refl hp =>
      intro ha
      exact .refl ⟨ha, hp⟩
  | step p e hz ih =>
      intro ha
      exact .step (ih ha) (hJK _ _ e.1) ⟨e.2.2, hz⟩

private def intervalTwo {V : Type*} (K : SimpleGraph V) (S T : Set V) : Prop :=
  ∃ A B : Set V, Disjoint A B ∧
    (∃ a ∈ S, ∃ b ∈ T, Within K (fun z => z ∈ A) a b) ∧
    (∃ a ∈ S, ∃ b ∈ T, Within K (fun z => z ∈ B) a b)

private theorem interval_two_order {V : Type*} {K : SimpleGraph V}
    {S : Set V} {x u : V}
    (h : intervalTwo K S {z | z = x ∨ z = u}) :
    ∃ A B : Set V, Disjoint A B ∧
      (∃ a ∈ S, Within K (fun z => z ∈ A) a x) ∧
      (∃ a ∈ S, Within K (fun z => z ∈ B) a u) := by
  obtain ⟨A, B, hAB, ⟨a, ha, b, hb, p⟩, ⟨c, hc, d, hd, r⟩⟩ := h
  change b = x ∨ b = u at hb
  change d = x ∨ d = u at hd
  rcases hb with hb | hb <;> rcases hd with hd | hd <;> subst b <;> subst d
  · exact (Set.disjoint_left.mp hAB p.finish r.finish).elim
  · exact ⟨A, B, hAB, ⟨a, ha, p⟩, ⟨c, hc, r⟩⟩
  · exact ⟨B, A, hAB.symm, ⟨c, hc, r⟩, ⟨a, ha, p⟩⟩
  · exact (Set.disjoint_left.mp hAB p.finish r.finish).elim

private theorem interval_two_join {V : Type*} {K J : SimpleGraph V}
    {S T L R : Set V} {x u v : V}
    (hJK : ∀ a b, J.Adj a b → K.Adj a b) (huv : K.Adj u v)
    (hSL : S ⊆ L) (hTR : T ⊆ R)
    (hLR : ∀ z, z ∈ L → z ∈ R → z = x)
    (hL : intervalTwo (intervalRestrict J L) S {z | z = x ∨ z = u})
    (hR : intervalTwo (intervalRestrict J R) T {z | z = x ∨ z = v}) :
    intervalTwo K S T := by
  obtain ⟨A, B, hAB, ⟨a, ha, p⟩, ⟨b, hb, q⟩⟩ := interval_two_order hL
  obtain ⟨C, D, hCD, ⟨c, hc, r⟩, ⟨d, hd, s⟩⟩ := interval_two_order hR
  have hxB : x ∉ B := fun hx => Set.disjoint_left.mp hAB p.finish hx
  have hxD : x ∉ D := fun hx => Set.disjoint_left.mp hCD r.finish hx
  let X : Set V := (L ∩ A) ∪ (R ∩ C)
  let Y : Set V := (L ∩ B) ∪ (R ∩ D)
  have hXY : Disjoint X Y := by
    apply Set.disjoint_left.mpr
    intro z hzX hzY
    change (z ∈ L ∧ z ∈ A) ∨ (z ∈ R ∧ z ∈ C) at hzX
    change (z ∈ L ∧ z ∈ B) ∨ (z ∈ R ∧ z ∈ D) at hzY
    rcases hzX with hzX | hzX <;> rcases hzY with hzY | hzY
    · exact Set.disjoint_left.mp hAB hzX.2 hzY.2
    · exact hxD (hLR z hzX.1 hzY.1 ▸ hzY.2)
    · exact hxB (hLR z hzY.1 hzX.1 ▸ hzY.2)
    · exact Set.disjoint_left.mp hCD hzX.2 hzY.2
  have p' : Within K (fun z => z ∈ X) a x :=
    (interval_within_unrestrict hJK p (hSL ha)).mono (fun _ hz => Or.inl hz)
  have r' : Within K (fun z => z ∈ X) c x :=
    (interval_within_unrestrict hJK r (hTR hc)).mono (fun _ hz => Or.inr hz)
  have q' : Within K (fun z => z ∈ Y) b u :=
    (interval_within_unrestrict hJK q (hSL hb)).mono (fun _ hz => Or.inl hz)
  have s' : Within K (fun z => z ∈ Y) d v :=
    (interval_within_unrestrict hJK s (hTR hd)).mono (fun _ hz => Or.inr hz)
  exact ⟨X, Y, hXY, ⟨a, ha, c, hc, p'.trans r'.reverse⟩,
    ⟨b, hb, d, hd, (q'.step huv s'.finish).trans s'.reverse⟩⟩
private def intervalAvoids {V : Type*} (K : SimpleGraph V) (S T : Set V) : Prop :=
  ∀ x : V, ∃ a ∈ S, ∃ b ∈ T, Within K (fun z => z ≠ x) a b

private theorem interval_two_of_cut {V : Type*} {K J : SimpleGraph V}
    {S T : Set V} {x u v : V}
    (hJK : ∀ a b, J.Adj a b → K.Adj a b) (huv : K.Adj u v)
    (hEdge : ∀ a b, K.Adj a b →
      J.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (hCut : ∀ b ∈ T, b ∉ intervalSide J S x)
    (hAvoid : intervalAvoids K S T)
    (solve : ∀ (D S' T' : Set V),
      intervalAvoids (intervalRestrict J D) S' T' →
        intervalTwo (intervalRestrict J D) S' T') :
    intervalTwo K S T := by
  classical
  have hCut' : ∀ a ∈ S, a ∉ intervalSide J T x := by
    intro a ha h
    obtain ⟨b, hb, p⟩ := h
    exact hCut b hb ⟨a, ha, p.reverse⟩
  have hAvoid' : intervalAvoids K T S := by
    intro y
    obtain ⟨a, ha, b, hb, p⟩ := hAvoid y
    exact ⟨b, hb, a, ha, p.reverse⟩
  have hDis := interval_side_disjoint hCut
  let L : Set V := {z | z ∈ intervalSide J S x ∨ z = x}
  let R : Set V := {z | z ∈ intervalSide J T x ∨ z = x}
  have hSL : S ⊆ L := by
    intro a ha
    by_cases h : a = x
    · exact Or.inr h
    · exact Or.inl ⟨a, ha, .refl h⟩
  have hTR : T ⊆ R := by
    intro b hb
    by_cases h : b = x
    · exact Or.inr h
    · exact Or.inl ⟨b, hb, .refl h⟩
  have hLR : ∀ z, z ∈ L → z ∈ R → z = x := by
    intro z hzL hzR
    change z ∈ intervalSide J S x ∨ z = x at hzL
    change z ∈ intervalSide J T x ∨ z = x at hzR
    rcases hzL with hl | hl
    · rcases hzR with hr | hr
      · exact (Set.disjoint_left.mp hDis hl hr).elim
      · exact hr
    · exact hl
  have orient : ∀ a b, K.Adj a b →
      (∀ c d, K.Adj c d →
        J.Adj c d ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a)) →
      a ∈ intervalSide J S x → b ∈ intervalSide J T x → intervalTwo K S T := by
    intro a b e hMiss ha hb
    have hMiss' : ∀ c d, K.Adj c d →
        J.Adj c d ∨ (c = b ∧ d = a) ∨ (c = a ∧ d = b) := by
      intro c d h
      rcases hMiss c d h with hJ | hab | hba
      · exact Or.inl hJ
      · exact Or.inr (Or.inr hab)
      · exact Or.inr (Or.inl hba)
    have hL : intervalAvoids (intervalRestrict J L) S {z | z = x ∨ z = a} := by
      intro y
      obtain ⟨c, hc, d, hd, p⟩ := interval_side_avoids hMiss ha
        (fun h => Set.disjoint_left.mp hDis h hb) hCut (hAvoid y)
      exact ⟨c, hc, d, hd, interval_within_restrict (D := L) p⟩
    have hR : intervalAvoids (intervalRestrict J R) T {z | z = x ∨ z = b} := by
      intro y
      obtain ⟨c, hc, d, hd, p⟩ := interval_side_avoids hMiss' hb
        (fun h => Set.disjoint_left.mp hDis ha h) hCut' (hAvoid' y)
      exact ⟨c, hc, d, hd, interval_within_restrict (D := R) p⟩
    exact interval_two_join hJK e hSL hTR hLR (solve L _ _ hL) (solve R _ _ hR)
  rcases interval_side_hits_edge hEdge hCut (hAvoid x) with hu | hv
  · rcases interval_side_hits_edge hEdge hCut' (hAvoid' x) with hu' | hv'
    · exact (Set.disjoint_left.mp hDis hu hu').elim
    · exact orient u v huv hEdge hu hv'
  · rcases interval_side_hits_edge hEdge hCut' (hAvoid' x) with hu' | hv'
    · refine orient v u huv.symm ?_ hv hu'
      intro a b e
      rcases hEdge a b e with hJ | h₁ | h₂
      · exact Or.inl hJ
      · exact Or.inr (Or.inr h₁)
      · exact Or.inr (Or.inl h₂)
    · exact (Set.disjoint_left.mp hDis hv hv').elim

private noncomputable def intervalEdgeCount {V : Type*} [Fintype V]
    (K : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter (fun e => K.Adj e.1 e.2)).card

private theorem interval_edge_count_lt {V : Type*} [Fintype V]
    {K J : SimpleGraph V} (hJK : ∀ a b, J.Adj a b → K.Adj a b)
    {u v : V} (he : K.Adj u v) (hn : ¬ J.Adj u v) :
    intervalEdgeCount J < intervalEdgeCount K := by
  classical
  unfold intervalEdgeCount
  apply Finset.card_lt_card
  apply lt_of_le_not_ge
  · intro e hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJK _ _ (Finset.mem_filter.mp hm).2⟩
  · intro h
    have hm : (u, v) ∈ (Finset.univ : Finset (V × V)).filter
        (fun e => K.Adj e.1 e.2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    exact hn (Finset.mem_filter.mp (h hm)).2

private theorem interval_two_of_avoids {V : Type*} [Fintype V] (w : V)
    {K : SimpleGraph V} {S T : Set V} (hAvoid : intervalAvoids K S T) :
    intervalTwo K S T := by
  classical
  have aux : ∀ n : ℕ, ∀ (K : SimpleGraph V) (S T : Set V),
      intervalEdgeCount K = n → intervalAvoids K S T → intervalTwo K S T := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih K S T hCount hAvoid
    by_cases hHas : ∃ u v, K.Adj u v
    · obtain ⟨u, v, he⟩ := hHas
      let M : V → V → Prop :=
        fun a b => ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
      have flip : ∀ a b, M a b → M b a := by
        intro a b h h'
        rcases h' with ⟨hb, ha⟩ | ⟨hb, ha⟩
        · exact h (Or.inr ⟨ha, hb⟩)
        · exact h (Or.inl ⟨ha, hb⟩)
      have hM : Symmetric M := by
        first
        | intro a b h
          exact flip a b h
        | constructor
          intro a b h
          exact flip a b h
      let J := intervalMask K M hM
      have hJK : ∀ a b, J.Adj a b → K.Adj a b := fun _ _ h => h.1
      have hn : ¬ J.Adj u v := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
      have hEdge : ∀ a b, K.Adj a b →
          J.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        intro a b e
        by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · exact Or.inr h
        · exact Or.inl ⟨e, h⟩
      by_cases hJ : intervalAvoids J S T
      · have hLt : intervalEdgeCount J < n :=
          hCount ▸ interval_edge_count_lt hJK he hn
        obtain ⟨A, B, hAB, ⟨a, ha, b, hb, p⟩, ⟨c, hc, d, hd, r⟩⟩ :=
          ih _ hLt J S T rfl hJ
        have lift : ∀ {P : V → Prop} {a b : V},
            Within J P a b → Within K P a b := by
          intro P a b p
          induction p with
          | refl hp => exact .refl hp
          | step p adj hz ih => exact .step ih (hJK _ _ adj) hz
        exact ⟨A, B, hAB, ⟨a, ha, b, hb, lift p⟩, ⟨c, hc, d, hd, lift r⟩⟩
      · have hCut : ∃ x, ∀ b ∈ T, b ∉ intervalSide J S x := by
          by_contra h
          apply hJ
          intro x
          by_contra hx
          exact h ⟨x, fun b hb hs => by
            obtain ⟨a, ha, p⟩ := hs
            exact hx ⟨a, ha, b, hb, p⟩⟩
        obtain ⟨x, hx⟩ := hCut
        refine interval_two_of_cut hJK he hEdge hx hAvoid ?_
        intro D S' T' h'
        have hLt : intervalEdgeCount (intervalRestrict J D) < n := by
          rw [← hCount]
          exact interval_edge_count_lt (fun a b h => hJK a b h.1) he
            (fun h => hn h.1)
        exact ih _ hLt (intervalRestrict J D) S' T' rfl h'
    · have eq_end : ∀ {P : V → Prop} {a b : V}, Within K P a b → a = b := by
        intro P a b p
        induction p with
        | refl _ => rfl
        | step p adj hz ih => exact (hHas ⟨_, _, adj⟩).elim
      obtain ⟨a, ha, b, hb, p⟩ := hAvoid w
      obtain ⟨c, hc, d, hd, r⟩ := hAvoid a
      have haT : a ∈ T := (eq_end p).symm ▸ hb
      have hcT : c ∈ T := (eq_end r).symm ▸ hd
      refine ⟨{a}, {c}, ?_, ⟨a, ha, a, haT, .refl (by simp)⟩,
        ⟨c, hc, c, hcT, .refl (by simp)⟩⟩
      apply Set.disjoint_left.mpr
      intro z hz hz'
      have hza : z = a := by simpa using hz
      have hzc : z = c := by simpa using hz'
      exact r.start (hzc.symm.trans hza)
  exact aux _ K S T rfl hAvoid
theorem interval_mandatory_two_paths : ∀ (G : Graph) (H Z : Finset (Fin G.n)) (q : Fin G.n), let F := H.filter (fun v => ¬ ∃ s ∈ Z, Within G.graph (fun w => w ∈ H.erase v) s q); Z ⊆ H → q ∈ H → (∃ s ∈ Z, Within G.graph (fun w => w ∈ H) s q) → ∃ s ∈ Z, ∃ t ∈ Z, ∃ (l : G.graph.Walk s q) (r : G.graph.Walk t q), l.IsPath ∧ r.IsPath ∧ l.support.toFinset ⊆ H ∧ r.support.toFinset ⊆ H ∧ l.support.toFinset ∩ r.support.toFinset = F := by
  classical
  intro G H Z q F _ hq hReach
  let F' := intervalMandatoryVertices G H Z q
  have hF : F' = F := by
    ext v
    simp only [F', F, intervalMandatoryVertices, Finset.mem_filter]
  by_cases hqZ : q ∈ Z
  · let w : G.graph.Walk q q := .nil
    have hw : w.IsPath := by
      first
      | simp [w]
      | simp [w, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support]
    have hSupp : w.support.toFinset = {q} := by
      simp [w, SimpleGraph.Walk.support]
    have hSub : w.support.toFinset ⊆ H := by
      intro v hv
      have he : v = q := by simpa only [hSupp, Finset.mem_singleton] using hv
      exact he.symm ▸ hq
    refine ⟨q, hqZ, q, hqZ, w, w, hw, hw, hSub, hSub, ?_⟩
    ext v
    constructor
    · intro hv
      have he : v = q := by
        simpa only [hSupp, Finset.mem_singleton] using (Finset.mem_inter.mp hv).1
      rw [he, ← hF]
      exact interval_mandatory_target_mem G H Z q hq
    · intro hv
      have hv' : v ∈ F' := by rwa [hF]
      have hm := interval_mandatory_mem_support G H Z w hqZ
        (fun u hu => hSub (by simpa using hu)) hv'
      have hm' : v ∈ w.support.toFinset := by simpa using hm
      exact Finset.mem_inter.mpr ⟨hm', hm'⟩
  · letI : Fintype (IntervalCopy H F') := by
      unfold IntervalCopy
      infer_instance
    let S : Set (IntervalCopy H F') := {a | a.1.1 ∈ Z}
    let T : Set (IntervalCopy H F') := {b | b.1.1 = q}
    let w : IntervalCopy H F' := ⟨(q, false), hq, Or.inl rfl⟩
    have hAvoid : intervalAvoids (intervalCopyGraph G H F') S T := by
      intro x
      obtain ⟨a, b, ha, hb, p⟩ := interval_copy_avoids G H Z q hReach x
      exact ⟨a, ha, b, hb, p⟩
    obtain ⟨A, B, hAB, ⟨a, ha, b, hb, p⟩, ⟨c, hc, d, hd, r⟩⟩ :=
      interval_two_of_avoids w hAvoid
    obtain ⟨s, hs, t, ht, l, r', hl, hr, hlH, hrH, hInter⟩ :=
      interval_paths_of_disjoint_copies G H Z q hAB ha hc hb hd p r
    exact ⟨s, hs, t, ht, l, r', hl, hr, hlH, hrH, hInter.trans hF⟩

end PaperFour.IntervalMandatoryTwoPaths

#print axioms PaperFour.IntervalMandatoryTwoPaths.interval_mandatory_two_paths
