module

public import Paper2.BoundedWidthSetup
public import Paper2.SectionLocality

/-! Drawing an entire clean interval of grouped sections in one disc or
annulus. The annulus conclusion here has only its two outermost portals
registered, as opposed to a drawn cylindrical portion with all joins. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set SectionRailBoundary

namespace GroupedRailSections

variable {V : Type} {G : SimpleGraph V} {q m n g k : ℕ}
variable (D : GroupedRailSections G q m n g)

theorem grouped_moving {a b : Fin (n + 1)} (hab : a < b) {r : Fin q}
    (hr : ¬ D.fine.Stationary r) : ¬ D.grouped.Stationary r := by
  intro h
  exact RailDecomp.neq_of_not_stationary D.homogeneous (D.increasing hab) hr
    ((h a).trans (h b).symm)

/-- The selected component on the grouped interval and on the underlying
fine interval uses exactly the same graph and the same rail paths. -/
theorem boundary_eq_fine {a b : Fin (n + 1)} (hab : a < b)
    (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hmoving : ∀ i, ¬ D.fine.Stationary (ρ i)) :
    (D.grouped_homogeneous.boundary ρ hρ (fun i => D.grouped_moving hab (hmoving i)) hab) =
      (D.homogeneous.boundary ρ hρ hmoving (D.increasing hab)) := rfl

/-- Three reserve blocks and an adjacent left block fit in the fine
sections of a single preceding group of size at least seven. -/
theorem flanking_intervals {l a : Fin (n + 1)} (hla : l < a) (hg : 7 ≤ g) :
    ∃ lo hi : Fin 4 → Fin (m + 1), (∀ i, D.cuts l ≤ lo i) ∧
      (∀ i, hi i ≤ D.cuts a) ∧ (∀ i, lo i < hi i) ∧
      (∀ i j : Fin 4, i < j → hi i < lo j) ∧ hi 3 = D.cuts a := by
  let start := (D.cuts l).val
  have ha := (D.cuts a).isLt
  have hspace : start + 6 < (D.cuts a).val := by
    unfold start
    rw [D.cut_pos l, D.cut_pos a]
    have h := Nat.mul_le_mul_left g (show l.val + 1 ≤ a.val from hla)
    rw [Nat.mul_succ] at h
    omega
  let lo (i : Fin 4) : Fin (m + 1) := ⟨start + 2 * i.val, by have := i.isLt; omega⟩
  have small (i : Fin 4) (h : i ≠ 3) : i.val < 3 := by
    have hi := i.isLt
    have hn : i.val ≠ 3 := fun he => h (Fin.ext he)
    omega
  let hi (i : Fin 4) : Fin (m + 1) := if h : i = 3 then D.cuts a else
    ⟨start + 2 * i.val + 1, by have := small i h; omega⟩
  refine ⟨lo, hi, ?_, ?_, ?_, ?_, by simp [hi]⟩
  · intro i
    exact show start ≤ start + 2 * i.val by omega
  · intro i
    by_cases h : i = 3
    · simp [hi, h]
    · simp only [hi, h, dite_false]
      exact show start + 2 * i.val + 1 ≤ (D.cuts a).val by have := small i h; omega
  · intro i
    by_cases h : i = 3
    · subst i
      rw [show hi 3 = D.cuts a by simp [hi]]
      exact show start + 6 < (D.cuts a).val from hspace
    · simp only [hi, h, dite_false]
      exact show start + 2 * i.val < start + 2 * i.val + 1 by omega
  · intro i j hij
    have hn : i ≠ 3 := by
      intro he
      subst i
      have := j.isLt
      change 3 < j.val at hij
      omega
    simp only [hi, hn, dite_false]
    change start + 2 * i.val + 1 < start + 2 * j.val
    change i.val < j.val at hij
    omega

/-- Draw the entire trimmed interval at once, retaining only the two
outermost portals as prescribed boundary points. The local path and
component arguments transfer the clean interval's obstruction exclusions
to its union. -/
theorem draw_grouped_interval [Finite V]
    (disc : KNTWbdtw_2_3) (cylinder : KNTWbdtw_2_4)
    (hm : 11 ≤ m) (hg : 7 ≤ g) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hk : 2 ≤ k) {l a b d : Fin (n + 1)} (hla : l < a) (hab : a < b) (hbd : b < d)
    (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hmoving : ∀ i, ¬ D.fine.Stationary (ρ i))
    (J : SimpleGraph (Fin k)) (hJ : J.Connected) (j : Fin m)
    (hJadj : ∀ ⦃r s⦄, J.Adj r s → D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) (ρ s))
    (hclose : ∀ i r, D.grouped.BridgeAdjacent hab.le (ρ i) r →
      r ∈ range ρ ∨ D.fine.Stationary r)
    (htwo : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
      ∀ C : D.grouped.SlabBridge i.castSucc_le_succ, (∃ r, C.attaches (ρ r)) →
        ∃ r s : Fin k, r ≠ s ∧ ∀ t : Fin k, C.attaches (ρ t) → t = r ∨ t = s) :
    let hmove := fun i => D.grouped_moving hab (hmoving i)
    let R := D.homogeneous.boundary ρ hρ hmoving (D.increasing hab)
    ((∀ i j, D.grouped.BridgeAdjacent hab.le (ρ i) (ρ j) →
        railLinearNext i j ∨ railLinearNext j i) →
      (∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
        ¬ (D.grouped_homogeneous.boundary ρ hρ hmove i.castSucc_lt_succ).HasTwist railLinearNext) →
      (∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
        ¬ (D.grouped_homogeneous.boundary ρ hρ hmove i.castSucc_lt_succ).HasTunnel railLinearNext) →
      Nonempty R.DiscDrawing) ∧
    (3 ≤ k → (∀ i j, D.grouped.BridgeAdjacent hab.le (ρ i) (ρ j) →
        railCyclicNext i j ∨ railCyclicNext j i) →
      (∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
        ¬ (D.grouped_homogeneous.boundary ρ hρ hmove i.castSucc_lt_succ).HasTwist railCyclicNext) →
      (∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
        ¬ (D.grouped_homogeneous.boundary ρ hρ hmove i.castSucc_lt_succ).HasTunnel railCyclicNext) →
      Nonempty R.CylinderDrawing) := by
  dsimp only
  let hmove := fun i => D.grouped_moving hab (hmoving i)
  have heq := D.boundary_eq_fine hab ρ hρ hmoving
  have ntwist (next : Fin k → Fin k → Prop)
      (h : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
        ¬ (D.grouped_homogeneous.boundary ρ hρ hmove i.castSucc_lt_succ).HasTwist next) :
      ¬ (D.homogeneous.boundary ρ hρ hmoving (D.increasing hab)).HasTwist next := by
    rw [← heq]
    intro ht
    obtain ⟨i, ha, hb, hn⟩ := D.grouped_homogeneous.twist_local ρ hρ hmove hab next ht
    exact h i ha hb hn
  have ntunnel (next : Fin k → Fin k → Prop)
      (h : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
        ¬ (D.grouped_homogeneous.boundary ρ hρ hmove i.castSucc_lt_succ).HasTunnel next) :
      ¬ (D.homogeneous.boundary ρ hρ hmoving (D.increasing hab)).HasTunnel next := by
    rw [← heq]
    intro ht
    obtain ⟨i, ha, hb, hn⟩ := D.grouped_homogeneous.tunnel_local ρ hρ hmove hab next ht
    exact h i ha hb hn
  obtain ⟨lo, hi, _, _, hlen, hgap, hend⟩ := D.flanking_intervals hla hg
  have draw := D.homogeneous.draw_advancing_section disc cylinder hm hconn hfree hk
    (D.increasing hab) (D.increasing hbd) ρ hρ hmoving J hJ j
    (fun _ _ h => hJadj h) hclose
    (RailDecomp.two_rails_of_local hab ρ htwo) (D.stable _ _ (D.increasing hab))
    lo hi hlen (fun h => hgap _ _ h) hend
  exact ⟨fun horder htw htu => draw.1 horder (ntwist railLinearNext htw) (ntunnel railLinearNext htu),
    fun hk3 horder htw htu => draw.2 hk3 horder (ntwist railCyclicNext htw) (ntunnel railCyclicNext htu)⟩

end GroupedRailSections

end Paper2
