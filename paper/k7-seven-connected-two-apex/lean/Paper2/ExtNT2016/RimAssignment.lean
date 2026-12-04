module

public import Paper2.ExtNT2016.CutPinwheel

/-! Assigning ordered feet of a free rim cross to distinct branch vertices.
The segment indices are linearised at a gap containing no foot. -/

@[expose] public section

namespace Paper2.ExtNT2016

/-- A foot belongs to its half-open segment, and also to the preceding
closed segment when it is a branch vertex. -/
def RimFootOn (step : Fin 4 → ℕ) (pos : Fin 4 → ℕ) (e : ℕ) (p : Fin 4) : Prop :=
  step p = e ∨ (step p = e + 1 ∧ pos p = 0)

/-- A free cross on a linearised rim has an ordered assignment to its
branch columns. Its four feet alternate along the rim, and the two
feet of either path are forbidden on any single segment. -/
theorem exists_ordered_rim_assignment (step pos : Fin 4 → ℕ)
    (hm : Monotone step)
    (hstart : ∀ ⦃i j⦄, i < j → step i = step j → 0 < pos j)
    (hsep : ∀ (i : Fin 4) (e : ℕ), i.val < 2 →
      ¬ (RimFootOn step pos e i ∧ RimFootOn step pos e (i + 2)))
    (hpair : ∀ e, ¬ ∀ p, RimFootOn step pos e p ∨ RimFootOn step pos (e + 1) p) :
    ∃ c : Fin 4 → ℕ, StrictMono c ∧ ∀ p,
      c p = step p ∨ (c p = step p + 1 ∧ 0 < pos p) := by
  let high (i : Fin 4) := step i + if pos i = 0 then 0 else 1
  have hlast {i j : Fin 4} (hij : i < j) (hz : pos j = 0) : step i < step j :=
    lt_of_le_of_ne (hm hij.le) fun he => (Nat.ne_of_gt (hstart hij he)) hz
  have hdemand (i j : Fin 4) (hij : i ≤ j) : step i + (j.val - i.val) ≤ high j := by
    have hmij := hm hij
    have hi := i.isLt
    have hj := j.isLt
    have hs : j.val ≤ i.val + 3 := by omega
    by_contra! hbad
    have hgap : 2 ≤ j.val - i.val := by
      by_cases hz : pos j = 0
      · have he : high j = step j := by simp [high, hz]
        have hlt : i < j := by
          change i.val < j.val
          omega
        have := hlast hlt hz
        omega
      · have he : high j = step j + 1 := by simp [high, hz]
        omega
    by_cases htwo : j.val - i.val = 2
    · have hival : i.val < 2 := by omega
      have he : i + 2 = j := by
        apply Fin.ext
        simp only [Fin.val_add]
        change (i.val + 2) % 4 = j.val
        omega
      apply hsep i (step i) hival
      refine ⟨Or.inl rfl, ?_⟩
      rw [he]
      by_cases hz : pos j = 0
      · have hh : high j = step j := by simp [high, hz]
        exact (eq_or_lt_of_le hmij).elim (fun he' => Or.inl he'.symm)
          (fun hlt => Or.inr ⟨by omega, hz⟩)
      · have hh : high j = step j + 1 := by simp [high, hz]
        exact Or.inl (by omega)
    · have hi₀ : i = 0 := Fin.ext (by omega)
      have hj₃ : j = 3 := Fin.ext (by omega)
      apply hpair (step i)
      intro p
      have hip : i ≤ p := hi₀.symm ▸ Fin.zero_le p
      have hpj : p ≤ j := by
        rw [hj₃]
        exact Fin.le_last p
      have hlo := hm hip
      have hhi := hm hpj
      by_cases hb : step j ≤ step i + 1
      · by_cases he : step p = step i
        · exact Or.inl (Or.inl he)
        · exact Or.inr (Or.inl (by omega))
      · have hz : pos j = 0 := by
          by_contra hne
          have hh : high j = step j + 1 := by simp [high, hne]
          omega
        have hh : high j = step j := by simp [high, hz]
        rcases eq_or_lt_of_le hpj with rfl | hlt
        · exact Or.inr (Or.inr ⟨by omega, hz⟩)
        · have := hlast hlt hz
          by_cases he : step p = step i
          · exact Or.inl (Or.inl he)
          · exact Or.inr (Or.inl (by omega))
  let earlier (j : Fin 4) := Finset.univ.filter (fun i => i ≤ j)
  let demand (j i : Fin 4) := step i + (j.val - i.val)
  let c (j : Fin 4) := (earlier j).sup (demand j)
  have hmEarlier (i j : Fin 4) : i ∈ earlier j ↔ i ≤ j := by simp [earlier]
  have hcl (j : Fin 4) : step j ≤ c j := by
    simpa [demand] using (Finset.le_sup (s := earlier j) (f := demand j)
      ((hmEarlier j j).mpr le_rfl))
  have hcu (j : Fin 4) : c j ≤ high j :=
    Finset.sup_le fun i hi => hdemand i j ((hmEarlier i j).mp hi)
  refine ⟨c, ?_, ?_⟩
  · intro j k hjk
    obtain ⟨i, hi, hci⟩ := Finset.exists_mem_eq_sup (earlier j)
      ⟨j, (hmEarlier j j).mpr le_rfl⟩ (demand j)
    have hij := (hmEarlier i j).mp hi
    have hik := hij.trans hjk.le
    have hck : demand k i ≤ c k := Finset.le_sup ((hmEarlier i k).mpr hik)
    have hci' : c j = demand j i := hci
    change j.val < k.val at hjk
    change i.val ≤ j.val at hij
    dsimp only [demand] at hci' hck
    omega
  · intro p
    by_cases hc : c p = step p
    · exact Or.inl hc
    · have hclp := hcl p
      have hcup := hcu p
      by_cases hz : pos p = 0
      · have hh : high p = step p := by simp [high, hz]
        omega
      · have hh : high p = step p + 1 := by simp [high, hz]
        exact Or.inr ⟨by omega, Nat.pos_of_ne_zero hz⟩

open Set SimpleGraph OrdinaryPinwheel

/-- Cuts implementing an ordered assignment on a rotated rim. The feet
are still given by their actual positions in the subdivided segments. -/
theorem exists_rimCuts_with_assignment {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}
    {kept : Set (Fin 52)} (s : Fin 2) (a : Fin 104) (step pos c : Fin 4 → ℕ)
    (hstep : ∀ p, step p + 1 < 104) (hmono : StrictMono c)
    (hcoord : ∀ p, c p = step p ∨ (c p = step p + 1 ∧ 0 < pos p))
    (hpos : ∀ ⦃p q⦄, p < q → step p = step q → pos p < pos q)
    (hlen : ∀ p, pos p < (S.path (.rim s (a + ⟨step p, by have := hstep p; omega⟩))).length) :
    ∃ C : SegmentCuts S kept, ∀ p,
      (S.path (.rim s (a + ⟨step p, by have := hstep p; omega⟩))).getVert (pos p) ∈
        cutRailBag C (s, a + ⟨c p, by have h := hstep p; rcases hcoord p with he | ⟨he, _⟩ <;> omega⟩) := by
  let j (p : Fin 4) : Fin 104 := ⟨step p, by have := hstep p; omega⟩
  let e (p : Fin 4) : {e // unmarked kept e} :=
    ⟨.rim s (a + j p), fun _ h => LadderEdge.noConfusion h⟩
  let b (p : Fin 4) : Bool := decide (c p ≠ step p)
  have hfalse {p : Fin 4} (hb : b p = false) : c p = step p := by
    simpa [b] using hb
  have htrue {p : Fin 4} (hb : b p = true) : c p = step p + 1 ∧ 0 < pos p := by
    have hne : c p ≠ step p := by simpa [b] using hb
    exact (hcoord p).resolve_left hne
  have hsame {p q : Fin 4} (he : e p = e q) : step p = step q := by
    have he' : LadderEdge.rim s (a + j p) = .rim s (a + j q) := congrArg Subtype.val he
    exact congrArg Fin.val (add_left_cancel (LadderEdge.rim.inj he').2)
  obtain ⟨C, hC⟩ := exists_segmentCuts_with_feet e pos b
    (fun p hb => (htrue hb).2) (fun p _ => hlen p) (by
      intro p q he hp hq
      have h := hsame he
      have hlt : c p < c q := by rw [hfalse hp, (htrue hq).1, h]; omega
      exact hpos (hmono.lt_iff_lt.mp hlt) h)
  refine ⟨C, fun p => ?_⟩
  have hx := segmentHalf_subset_cutRailBag C (e p) (b p) (hC p)
  let k : Fin 104 := ⟨c p, by have h := hstep p; rcases hcoord p with he | ⟨he, _⟩ <;> omega⟩
  have he : segmentEnd (e p).val (b p) = (s, a + k) := by
    cases hb : b p with
    | false =>
      have hk : j p = k := Fin.ext (hfalse hb).symm
      change (s, a + j p) = (s, a + k)
      rw [hk]
    | true =>
      have hk : j p + 1 = k := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one]
        change (step p + 1) % 104 = c p
        rw [Nat.mod_eq_of_lt (hstep p), (htrue hb).1]
      change (s, (a + j p) + 1) = (s, a + k)
      rw [add_assoc, hk]
  rwa [he] at hx

end Paper2.ExtNT2016
