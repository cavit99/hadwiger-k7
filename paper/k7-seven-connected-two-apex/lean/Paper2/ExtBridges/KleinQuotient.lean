module

public import Paper2.ExtBridges.SurfaceEuler
import GraphMinor.Surface.Mobius
import GraphMinor.Surface.WordSpace

@[expose] public section

namespace Paper2.ExtBridges

open GraphMinor.Surface Set Topology

abbrev KleinSquare := unitInterval × unitInterval

/-- The side identification used by the Paper 2 surface drawing. -/
def kleinSide (p q : KleinSquare) : Prop :=
  (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2) ∨
  (p.2 = 0 ∧ q.2 = 1 ∧ q.1 = unitInterval.symm p.1)

abbrev KleinQuotient := Quotient (Relation.EqvGen.setoid kleinSide)

private def kleinWord : List Letter := [(0, true), (1, true), (0, true), (1, false)]

private abbrev KleinPolygon := Dsk (sW kleinWord)

private noncomputable def point (z : ℂ) : KleinSquare := (mobP z).swap

private theorem continuous_point : Continuous point := by
  have hU : Continuous mobU := by
    unfold mobU cylS
    have := continuous_nu
    fun_prop
  have hV : Continuous mobV := by
    unfold mobV
    have := continuous_nu
    fun_prop
  have c : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  exact (c.comp hV).prodMk (c.comp hU)

private theorem polygon_mem (a : ℕ × ℂ) :
    a ∈ KleinPolygon ↔ a.1 = 0 ∧ ‖a.2‖ ≤ 1 := by
  by_cases h : a.1 = 0 <;> simp [KleinPolygon, Dsk, sW, nW, h, kleinWord]

private noncomputable def squareMap (z : KleinPolygon) : KleinSquare := point z.val.2

private theorem bijective_squareMap : Function.Bijective squareMap := by
  constructor
  · intro ⟨a, ha⟩ ⟨b, hb⟩ he
    have ⟨h₁, h₂⟩ := (polygon_mem a).mp ha
    have ⟨h₃, h₄⟩ := (polygon_mem b).mp hb
    have hs : (mobP a.2).1 = (mobP b.2).1 := congrArg Prod.snd he
    have hd : (mobP a.2).2 = (mobP b.2).2 := congrArg Prod.fst he
    have hs' : mobU a.2 = mobU b.2 := by
      have h := congrArg Subtype.val hs
      rwa [mobP_fst h₂, mobP_fst h₄] at h
    have hd' : mobV a.2 = mobV b.2 := by
      have h := congrArg Subtype.val hd
      rwa [mobP_snd h₂, mobP_snd h₄] at h
    apply Subtype.ext
    change a = b
    refine Prod.ext (h₁.trans h₃.symm) (nu_injective (Complex.ext ?_ ?_))
    all_goals
      simp only [mobU, cylS, mobV] at hs' hd'
      linarith
  · rintro ⟨v, u⟩
    let s : ℝ := 1 - 2 * u.val
    let d : ℝ := 2 * v.val - 1
    let w : ℂ := ⟨(s + d) / 2, (s - d) / 2⟩
    have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith [u.2.2], by dsimp [s]; linarith [u.2.1]⟩
    have hd : d ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [d]; linarith [v.2.1], by dsimp [d]; linarith [v.2.2]⟩
    have hw : nn w ≤ 1 := by
      simp only [nn, w]
      rcases abs_cases ((s + d) / 2) with h₁ | h₁ <;> rcases abs_cases ((s - d) / 2) with h₂ | h₂ <;>
        linarith [hs.1, hs.2, hd.1, hd.2]
    have hz : ‖mu w‖ ≤ 1 := (norm_mu w).symm ▸ hw
    refine ⟨⟨(0, mu w), (polygon_mem _).mpr ⟨rfl, hz⟩⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (mobP (mu w)).2.val = v.val
      rw [mobP_snd hz, mobV, nu_mu]
      simp only [w, d]
      ring
    · change (mobP (mu w)).1.val = u.val
      rw [mobP_fst hz, mobU, cylS, nu_mu]
      simp only [w, s]
      ring

private theorem finite_kleinWord : FinW (sW kleinWord) :=
  (finite_singleton (0 : ℕ)).subset (by
    intro i h
    by_contra hne
    exact h (by rw [sW, Function.update_of_ne (show i ≠ 0 from hne)]; rfl))

private noncomputable def squareHomeo : KleinPolygon ≃ₜ KleinSquare := by
  have : CompactSpace KleinPolygon := compactSpace_dsk finite_kleinWord
  have hc : Continuous squareMap := continuous_point.comp (continuous_snd.comp continuous_subtype_val)
  exact (Equiv.ofBijective squareMap bijective_squareMap).toHomeomorphOfContinuousClosed hc hc.isClosedMap

private def turnBack (z : ℂ) : ℂ := ⟨z.im, -z.re⟩

private def swapParts (z : ℂ) : ℂ := ⟨z.im, z.re⟩

private theorem norm_turnBack (z : ℂ) : ‖turnBack z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  simp only [turnBack]
  congr 1
  ring

private theorem nu_turnBack (z : ℂ) : nu (turnBack z) = turnBack (nu z) := by
  have hn : nn (turnBack z) = nn z := by simp [nn, turnBack, add_comm]
  rw [nu, norm_turnBack, hn]
  apply Complex.ext <;> simp [turnBack, nu, Complex.mul_re, Complex.mul_im]

private theorem nu_swapParts (z : ℂ) : nu (swapParts z) = swapParts (nu z) := by
  have hn : nn (swapParts z) = nn z := by simp [nn, swapParts, add_comm]
  have hnorm : ‖swapParts z‖ = ‖z‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    simp [swapParts, add_comm]
  rw [nu, hnorm, hn]
  apply Complex.ext <;> simp [swapParts, nu, Complex.mul_re, Complex.mul_im]

private theorem per_add_one (t : ℝ) : per 4 (1 + t) = Complex.I * per 4 t := by
  rw [← per_mul]
  congr 1
  unfold per cis'
  rw [show 2 * Real.pi * (1 : ℝ) / (4 : ℕ) = Real.pi / 2 by norm_num; ring,
    Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

private theorem turnBack_per (t : ℝ) : turnBack (per 4 (1 + t)) = per 4 t := by
  rw [per_add_one]
  apply Complex.ext <;> simp [turnBack, Complex.mul_re, Complex.mul_im]

private theorem swapParts_per (t : ℝ) : swapParts (per 4 (1 + t)) = per 4 (4 - t) := by
  have h := per_refl (t := 1 + t)
  rw [show 3 - (1 + t) = 2 - t by ring] at h
  rw [show 4 - t = 2 + (2 - t) by ring, per_two, h]
  apply Complex.ext <;> simp [swapParts, refl']

private theorem point_of_swapParts {z : ℂ} (hz : ‖z‖ ≤ 1) :
    point (swapParts z) = (unitInterval.symm (point z).1, (point z).2) := by
  have hz' : ‖swapParts z‖ ≤ 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simpa [swapParts, add_comm, ← Complex.normSq_apply, ← Complex.norm_def] using hz
  apply Prod.ext <;> apply Subtype.ext
  · change (mobP (swapParts z)).2.val = (unitInterval.symm (mobP z).2).val
    rw [unitInterval.coe_symm_eq, mobP_snd hz', mobP_snd hz, mobV, nu_swapParts]
    simp only [mobV, swapParts]
    ring
  · change (mobP (swapParts z)).1.val = (mobP z).1.val
    rw [mobP_fst hz', mobP_fst hz, mobU, cylS, nu_swapParts]
    simp [mobU, cylS, swapParts, add_comm]

private theorem per_horizontal {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    kleinSide (point (per 4 (1 + t))) (point (per 4 (4 - t))) := by
  have hz := (norm_per 4 (1 + t)).le
  obtain ⟨hr, hi⟩ := per_quad ht
  have hS := cylS_quad hr hi
  rw [norm_per4] at hS
  have h₀ : (point (per 4 (1 + t))).1 = 0 := by
    apply Subtype.ext
    change (mobP (per 4 (1 + t))).2.val = _
    rw [mobP_snd hz]
    have hh : cylS (turnBack (per 4 (1 + t))) = 1 := by rwa [turnBack_per]
    rw [cylS, nu_turnBack] at hh
    simp only [mobV, Icc.coe_zero]
    simp only [turnBack] at hh
    linarith
  rw [← swapParts_per, point_of_swapParts hz]
  exact Or.inl ⟨h₀, by simp [h₀], rfl⟩

private theorem horizontal_preimage {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (h₀ : (point z).1 = 0) (h₁ : (point z').1 = 1) (h : (point z).2 = (point z').2) :
    ∃ t ∈ Icc (0 : ℝ) 1, z = per 4 (1 + t) ∧ z' = per 4 (4 - t) := by
  have h₀' := congrArg Subtype.val h₀
  have h₁' := congrArg Subtype.val h₁
  have h' := congrArg Subtype.val h
  change (mobP z).2.val = _ at h₀'
  change (mobP z').2.val = _ at h₁'
  change (mobP z).1.val = (mobP z').1.val at h'
  rw [mobP_snd hz] at h₀'
  rw [mobP_snd hz'] at h₁'
  rw [mobP_fst hz, mobP_fst hz'] at h'
  have hs : cylS (turnBack z) = 1 := by
    rw [cylS, nu_turnBack]
    simp only [turnBack]
    simp only [mobV, Icc.coe_zero] at h₀'
    linarith
  obtain ⟨t, ht, ht'⟩ := exists_side (by rwa [norm_turnBack]) hs
  have hZ : z = per 4 (1 + t) := by
    have e : turnBack z = turnBack (per 4 (1 + t)) := by rwa [turnBack_per]
    exact Complex.ext (by simpa [turnBack] using congrArg Complex.im e)
      (by simpa [turnBack] using congrArg Complex.re e)
  refine ⟨t, ht, hZ, ?_⟩
  rw [← swapParts_per, ← hZ]
  apply nu_injective
  rw [nu_swapParts]
  simp only [mobV, mobU, cylS, Icc.coe_zero, Icc.coe_one] at h₀' h₁' h'
  apply Complex.ext <;> simp only [swapParts] <;> linarith

private theorem twist_pair {z z' : ℂ} (h : mobG z = mobG z') :
    Relation.EqvGen kleinSide (point z) (point z') := by
  rcases mobius_rel (Quotient.exact h) with he | he | he
  · have eq : point z = point z' := congrArg Prod.swap he
    exact eq ▸ .refl _
  · exact .rel _ _ (Or.inr he)
  · exact .symm _ _ (.rel _ _ (Or.inr he))

private theorem step_map {a b : ℕ × ℂ} (s : Stp (sW kleinWord) a b) :
    Relation.EqvGen kleinSide (point a.2) (point b.2) := by
  obtain ⟨i, j, p, q, k, ε, ε', t, hp, hq, hne, ht, rfl, rfl⟩ := s
  obtain ⟨rfl, hp'⟩ := sW_get hp
  obtain ⟨rfl, hq'⟩ := sW_get hq
  have hpl : p < 4 := (List.getElem?_eq_some_iff.mp hp').1
  have hql : q < 4 := (List.getElem?_eq_some_iff.mp hq').1
  interval_cases p <;> interval_cases q <;>
    simp [kleinWord] at hp' hq' hne <;>
    rcases hp' with ⟨rfl, rfl⟩ <;> rcases hq' with ⟨hk, rfl⟩ <;> try contradiction
  · simpa [sW_zero, kleinWord, sdPt] using twist_pair (mobG_side ht)
  · have hh := Relation.EqvGen.rel _ _ (per_horizontal ht)
    convert hh using 2 <;> simp [sW_zero, kleinWord, sdPt, show 3 + (1 - t) = 4 - t by ring]
  · simpa [sW_zero, kleinWord, sdPt] using twist_pair (mobG_side ht).symm
  · have hh := Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (per_horizontal ht))
    convert hh using 2 <;> simp [sW_zero, kleinWord, sdPt, show 3 + (1 - t) = 4 - t by ring]

private theorem polygon_twist {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PRel (sW kleinWord) (0, per 4 t) (0, per 4 (2 + t)) := by
  refine .rel _ _ ⟨0, 0, 0, 2, 0, true, true, t, rfl, rfl, by decide, ht, ?_, ?_⟩ <;>
    simp [sW_zero, kleinWord, sdPt]

private theorem polygon_horizontal {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PRel (sW kleinWord) (0, per 4 (1 + t)) (0, per 4 (4 - t)) := by
  refine .rel _ _ ⟨0, 0, 1, 3, 1, true, false, t, rfl, rfl, by decide, ht, ?_, ?_⟩
  · simp [sW_zero, kleinWord, sdPt]
  · simp only [sW_zero, kleinWord, List.length_cons, List.length_nil, sdPt, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_ofNat, Nat.reduceAdd, Prod.mk.injEq, true_and]
    rw [show 3 + (1 - t) = 4 - t by ring]

private theorem side_lift {a b : KleinPolygon} (h : kleinSide (squareMap a) (squareMap b)) :
    PRel (sW kleinWord) a.val b.val := by
  have ⟨hA, hAz⟩ := (polygon_mem a.val).mp a.property
  have ⟨hB, hBz⟩ := (polygon_mem b.val).mp b.property
  have ea : a.val = (0, a.val.2) := Prod.ext hA rfl
  have eb : b.val = (0, b.val.2) := Prod.ext hB rfl
  rcases h with ⟨ha, hb, he⟩ | h
  · obtain ⟨t, ht, hu, hv⟩ := horizontal_preimage hAz hBz ha hb he
    rw [ea, eb, hu, hv]
    exact polygon_horizontal ht
  · have hm : mobG a.val.2 = mobG b.val.2 := Quotient.sound (.rel _ _ h)
    rcases mobG_fib hAz hBz hm with he | ⟨t, ht, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · rw [ea, eb, he]
      exact .refl _
    · rw [ea, eb, hu, hv]
      exact polygon_twist ht
    · rw [ea, eb, hu, hv]
      exact .symm _ _ (polygon_twist ht)

private theorem relation_squareMap (a b : KleinPolygon) :
    PRel (sW kleinWord) a.val b.val ↔ Relation.EqvGen kleinSide (squareMap a) (squareMap b) := by
  constructor
  · have aux {x y : ℕ × ℂ} (h : PRel (sW kleinWord) x y) :
        Relation.EqvGen kleinSide (point x.2) (point y.2) := by
      induction h with
      | rel _ _ h => exact step_map h
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact aux
  · have aux {x y : KleinSquare} (h : Relation.EqvGen kleinSide x y) :
        PRel (sW kleinWord) (squareHomeo.symm x).val (squareHomeo.symm y).val := by
      induction h with
      | rel x y h =>
        apply side_lift
        change kleinSide (squareHomeo (squareHomeo.symm x)) (squareHomeo (squareHomeo.symm y))
        simpa using h
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    intro h
    have e := aux h
    change PRel (sW kleinWord) (squareHomeo.symm (squareHomeo a)).val
      (squareHomeo.symm (squareHomeo b)).val at e
    simpa using e

private noncomputable def polygonQuotientHomeo : WordSpace (sW kleinWord) ≃ₜ KleinQuotient where
  toEquiv := Quot.congr squareHomeo relation_squareMap
  continuous_toFun := continuous_quot_map
    (fun a b => (relation_squareMap a b).mp) squareHomeo.continuous
  continuous_invFun := continuous_quot_map (f := squareHomeo.symm) (fun a b h => by
    apply (relation_squareMap (squareHomeo.symm a) (squareHomeo.symm b)).mpr
    change Relation.EqvGen kleinSide (squareHomeo (squareHomeo.symm a)) (squareHomeo (squareHomeo.symm b))
    change Relation.EqvGen kleinSide a b at h
    simpa using h) squareHomeo.symm.continuous

private theorem polygon_model : Nonempty (WordSpace (sW kleinWord) ≃ₜ SurfaceModel 0 2 0) := by
  have hP : IsPaired (sW kleinWord) := by
    intro k
    refine (encard_le_encard (t := ({(0, k), (0, k + 2)} : Set (ℕ × ℕ))) ?_).trans ?_
    · rintro ⟨i, p⟩ ⟨ε, he⟩
      obtain ⟨rfl, he⟩ := sW_get he
      have hp : p < 4 := (List.getElem?_eq_some_iff.mp he).1
      interval_cases p <;> simp [kleinWord] at he <;> obtain ⟨hk, _⟩ := he <;> simp [← hk]
    · rw [encard_pair (by simp)]
  have : T2Space (WordSpace (sW kleinWord)) := t2Space_wordSpace finite_kleinWord hP
  have hne : (Dsk (sW kleinWord)).Nonempty :=
    ⟨(0, 0), (polygon_mem _).mpr ⟨rfl, by simp⟩⟩
  have : Nonempty (WordSpace (sW kleinWord)) := ⟨wordMap hne (0, 0)⟩
  have hI : Inv kleinWord [] [] [] 0 0 0 := by
    refine ⟨.nil, .nil, .nil, by simp [DisjL], by simp [DisjL], by simp [DisjL], by simp [DisjL],
      by simp [DisjL], by simp [DisjL], ?_⟩
    intro k
    simp only [kleinWord, cnt_cons, cnt_nil]
    split_ifs <;> omega
  have h₁ := step_cap.{0} (P := []) (x := (0, true)) (Q := [(1, true)]) (S := [(1, false)]) hI rfl
  have h₂ := step_cap.{0} (P := []) (x := (1, false)) (Q := []) (S := []) h₁.1 rfl
  exact homeo_of_nf (presents_wordMap hne) h₂.1.isNF
    (h₁.2.trans h₂.2)

/-- The square with the side identifications in Paper 2 is the closed Klein model. -/
theorem kleinQuotient_model : Nonempty (KleinQuotient ≃ₜ SurfaceModel 0 2 0) := by
  obtain ⟨e⟩ := polygon_model
  exact ⟨polygonQuotientHomeo.symm.trans e⟩

/-- Euler's edge bound for the square-quotient Klein bottle drawing used in Paper 2. -/
theorem kleinEuler {V : Type} [Finite V] {G : SimpleGraph V}
    (D : Drawing KleinQuotient) (vertex : V ≃ D.V) (edge : G.edgeSet ≃ D.E)
    (incident : ∀ v e, (vertex v).val ∈ closure (edge e).val ↔ v ∈ e.val) :
    edgeCount G ≤ 3 * order V := by
  obtain ⟨e⟩ := kleinQuotient_model
  exact kleinEuler_model e D vertex edge incident

end Paper2.ExtBridges
