module

public import Paper2.StabilisedSections
public import Paper2.NormalisedRailDecomp
public import Paper2.RailExclusions
public import Paper2.SectionComponents
public import Paper2.External

@[expose] public section

namespace Paper2

open Set SimpleGraph RailDecomp

private theorem payload_limits {q w : ℕ} (hqw : q ≤ w) :
    23 ≤ sectionPayload w ∧ 5 * q.choose 6 < sectionPayload w := by
  have hg := sectionGroupSize_pos w
  have hg' : 100 ≤ sectionGroupSize w := by
    unfold sectionGroupSize
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hb : badSectionBound w + 1 ≤ groupedSectionCount w := by
    unfold groupedSectionCount
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hbpos : 0 < groupedSectionCount w := (Nat.succ_pos _).trans_le hb
  have hchoose : q.choose 6 ≤ (w + 2) ^ 6 := by
    calc
      _ ≤ q.descFactorial 6 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ q ^ 6 := Nat.descFactorial_le_pow _ _
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hle : 5 * q.choose 6 ≤ badSectionBound w := by
    unfold badSectionBound
    exact Nat.mul_le_mul (by decide) hchoose
  have hg₁ := Nat.le_mul_of_pos_right (sectionGroupSize w) hbpos
  have hg₂ := Nat.le_mul_of_pos_left (groupedSectionCount w) hg
  unfold sectionPayload
  omega

private theorem section_stationary_eq {V : Type} {G : SimpleGraph V} {q n : ℕ}
    (D : RailDecomp G q (n + 1)) (i : Fin n) (r : Fin q) :
    D.advancingSectionStationary i.castSucc_le_succ (fun _ : Fin 1 => r) =
      D.stationaryNeighbours i r := by
  ext x
  exact ⟨fun ⟨s, hs, hx, _, adj⟩ => ⟨s, hs, hx, adj⟩,
    fun ⟨s, hs, hx, adj⟩ => ⟨s, hs, hx, 0, adj⟩⟩

/-- At the exact paper threshold, Lemma 5.4 supplies one common system of
rerouted rails. Every slab of this system has stable moving bridges,
including the ones formed in the second homogenisation and grouping. -/
theorem normalised_rails_of_large_order (input : BoundedTwExternalInputs)
    {n w : ℕ} (G : SimpleGraph (Fin n)) (hconn : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hw : Treewidth G ≤ w) (horder : N₀ w ≤ n) :
    ∃ q, 7 ≤ q ∧ q ≤ w ∧
      ∃ D : RailDecomp G q (homogenisationBound (featureCount w) (sectionPayload w) + 1),
        Nonempty D.Moving ∧
        (∀ r : D.Moving, ∃ s : D.Moving, r ≠ s) ∧
        (∀ r : Fin q, D.Stationary r ∨
          ∀ i : Fin (homogenisationBound (featureCount w) (sectionPayload w)),
            D.contact i.castSucc r ≠ D.contact i.succ r) ∧
        ∀ a b (h : a < b), (D.movingLinkage h).StableBridges := by
  classical
  let length := homogenisationBound (featureCount w) (sectionPayload w)
  have hlength : sectionPayload w ≤ length := by
    unfold length homogenisationBound
    calc
      sectionPayload w ≤ sectionPayload w + 2 := by omega
      _ ≤ (sectionPayload w + 2) ^ (featureCount w + 1) := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  obtain ⟨q, hq, hqw, D, hD⟩ :=
    homogeneous_rails_of_large_order input.KNTWbdtw G hconn hfree hw horder
  obtain ⟨hshort, hchoose⟩ := payload_limits hqw
  have h23 : 23 ≤ length := hshort.trans hlength
  have h2 : 2 ≤ length := by omega
  have hmoving : Nonempty D.Moving := by
    by_contra! hn
    have hstill (r : Fin q) : D.Stationary r := by
      rcases hD.stationary_or_advancing r with h | h
      · exact fun j => h j 0
      · exact (hn.false ⟨r, h⟩).elim
    exact (not_lt_of_ge (D.section_count_le_of_all_stationary hconn hfree h2 hstill)
      (hchoose.trans_le hlength)).elim
  have full_advance {r : Fin q} (hr : ¬ D.Stationary r) :
      ∀ i : Fin length, D.contact i.castSucc r ≠ D.contact i.succ r :=
    fun i => neq_of_not_stationary hD i.castSucc_lt_succ hr
  have hTwo (r : D.Moving) : ∃ s : D.Moving, r ≠ s := by
    let i : Fin length := ⟨0, by omega⟩
    have hr := D.moving_not_stationary i r
    have hstat := stationaryNeighbours_ncard_le_four hD h23 hfree i hr
    rw [← section_stationary_eq] at hstat
    obtain ⟨s, hs, ha⟩ := hD.exists_moving_neighbour hconn hq h2 i hr hstat
    exact ⟨⟨s, full_advance hs⟩, fun he => ha.1 (congrArg Subtype.val he)⟩
  obtain ⟨P, hstable⟩ := D.normalise hD input.KNTWbdtw_2_1 hconn hTwo (by
    intro i r
    exact (Set.ncard_le_ncard (fun _ h => stationaryBridge_of_movingLinkage hD i r h)).trans
      (stationaryNeighbours_ncard_le_four hD h23 hfree i (D.moving_not_stationary i r)))
  have hClass (r : Fin q) : P.stitch.Stationary r ∨
      ∀ i : Fin length, P.stitch.contact i.castSucc r ≠ P.stitch.contact i.succ r := by
    rcases hD.stationary_or_advancing r with h | h
    · exact Or.inl (fun j => h j 0)
    · exact Or.inr h
  exact ⟨q, hq, hqw, P.stitch, hmoving, hTwo, hClass,
    fun _ _ hab => P.stitch.stableBridges_movingLinkage hClass hstable hab⟩

/-- The stabilised fine sections and their coarsening into blocks of size
`g`, on a single set of host rails. -/
structure GroupedRailSections {V : Type} (G : SimpleGraph V) (q m k g : ℕ) where
  fine : RailDecomp G q (m + 1)
  homogeneous : fine.Homogeneous
  two_moving : ∃ r s : fine.Moving, r ≠ s
  stable : ∀ (a b : Fin (m + 1)) (h : a < b), (fine.movingLinkage h).StableBridges
  cuts : Fin (k + 1) → Fin (m + 1)
  increasing : StrictMono cuts
  cut_pos : ∀ j, (cuts j).val = g * j.val

namespace GroupedRailSections

variable {V : Type} {G : SimpleGraph V} {q m k g : ℕ} (D : GroupedRailSections G q m k g)

def grouped : RailDecomp G q (k + 1) :=
  D.fine.select D.cuts D.increasing

theorem grouped_homogeneous : D.grouped.Homogeneous :=
  D.homogeneous.select D.cuts D.increasing

private theorem classification (r : Fin q) :
    D.fine.Stationary r ∨ ∀ j : Fin m, D.fine.contact j.castSucc r ≠ D.fine.contact j.succ r := by
  rcases D.homogeneous.stationary_or_advancing r with h | h
  · exact Or.inl (fun j => h j 0)
  · exact Or.inr h

theorem grouped_stable {a b : Fin (k + 1)} (hab : a < b) :
    (D.grouped.movingLinkage hab).StableBridges :=
  D.fine.stableBridges_select (classification D) D.cuts D.increasing hab (D.stable _ _ _)

theorem grouped_two_moving (hk : 1 ≤ k) : ∃ r s : D.grouped.Moving, r ≠ s := by
  obtain ⟨r, s, hne⟩ := D.two_moving
  let move (t : D.fine.Moving) : D.grouped.Moving :=
    ⟨t.val, (D.fine.advancing_select_iff hk (classification D) D.cuts D.increasing t.val).2 t.2⟩
  exact ⟨move r, move s, fun e => hne (Subtype.ext (congrArg (fun t : D.grouped.Moving => t.val) e))⟩

end GroupedRailSections

/-- Lemma 5.4 and the prescribed grouping at `N₀(w)`, including the two
applications of the record-union theorem. -/
theorem grouped_rail_sections_of_large_order (input : BoundedTwExternalInputs)
    {n w : ℕ} (G : SimpleGraph (Fin n)) (hconn : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hw : Treewidth G ≤ w) (horder : N₀ w ≤ n) :
    ∃ q, 7 ≤ q ∧ q ≤ w ∧ Nonempty (GroupedRailSections G q (sectionPayload w) (groupedSectionCount w) (sectionGroupSize w)) := by
  obtain ⟨q, hq, hqw, D, ⟨r⟩, htwo, hclass, hstable⟩ :=
    normalised_rails_of_large_order input G hconn hfree hw horder
  obtain ⟨e, he, hH⟩ := D.homogenise_for_grouping input.KNTWbdtw hqw
  let H := D.select e he
  obtain ⟨f, hf, hpos, _⟩ := H.group_sections hH
  obtain ⟨s, hne⟩ := htwo r
  let move (t : D.Moving) : H.Moving :=
    ⟨t.val, (D.advancing_select_iff (sectionPayload_pos w) hclass e he t.val).2 t.2⟩
  exact ⟨q, hq, hqw, ⟨{
    fine := H
    homogeneous := hH
    two_moving := ⟨move r, move s, fun e => hne (Subtype.ext (congrArg (fun t : H.Moving => t.val) e))⟩
    stable := fun a b h => D.stableBridges_select hclass e he h (hstable _ _ (he h))
    cuts := f
    increasing := hf
    cut_pos := hpos }⟩⟩

end Paper2
