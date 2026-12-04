module

public import Paper2.ExtBridges.PanelArcs
public import Paper2.ExtBridges.RailPanels
import GraphMinor.HP25.Embedding
import GraphMinor.Surface.DiscGrow

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 Metric Set SimpleGraph SectionRailBoundary

variable {V : Type} [Finite V] {G : SimpleGraph V}

omit [Finite V] in
private theorem widthTwo_panel_vertices (R : SectionRailBoundary G 2)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected) :
    railPanel R 1 0 = R.vertices := by
  refine Subset.antisymm (railPanel_subset R 1 0) ?_
  intro v hv
  by_cases h : v ∈ R.rails
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    fin_cases i
    · exact Or.inl (Or.inr hi)
    · exact Or.inl (Or.inl hi)
  · let x : ↥(R.vertices \ R.rails) := ⟨v, hv, h⟩
    let C := (G.induce (R.vertices \ R.rails)).connectedComponentMk x
    have hn : ¬ R.HasJump railLinearNext := by
      rintro ⟨i, j, hne, hij, hji, _⟩
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · exact hij rfl
      · exact hji rfl
      · exact hne rfl
    obtain ⟨i, j, hij, hi, hj, hother⟩ := offRail_linear_pair R hconn stable hn C
    have hi0 : i = 0 := by
      change i.val + 1 = j.val at hij
      exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    have hj1 : j = 1 := by
      change i.val + 1 = j.val at hij
      exact Fin.ext (by have := j.isLt; omega)
    subst i j
    exact Or.inr ⟨C, hj, hi, fun l hl => (hother l hl).symm, x, ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl, rfl⟩

private theorem norm_clockwiseArc {a b : ℝ} : clockwiseArc a b ⊆ {z : ℂ | ‖z‖ = 1} := by
  rintro _ ⟨t, _, rfl⟩
  simp [clockwisePoint, Complex.norm_exp]

private theorem clockwisePoint_sub_turn (t : ℝ) :
    clockwisePoint (t - 2 * Real.pi) = clockwisePoint t := by
  have h := congrArg Subtype.val (Circle.exp_add_two_pi (-t))
  simp only [Circle.coe_exp, Complex.ofReal_neg] at h
  have h' : -(t - 2 * Real.pi : ℝ) = -t + 2 * Real.pi := by ring
  simpa only [clockwisePoint, ← Complex.ofReal_neg, h'] using h

private theorem turn_of_panel_disk (θ : Fin 4 → ℝ)
    (h : θ 1 < θ 2 ∧ θ 2 < θ 3 ∧ θ 3 < θ 0 ∧ θ 0 < θ 1 + 2 * Real.pi) :
    let ψ : Fin 4 → ℝ := ![θ 0 - 2 * Real.pi, θ 1, θ 2, θ 3]
    StrictMono ψ ∧ (∀ i j, ψ i < ψ j + 2 * Real.pi) ∧
      ∀ i, clockwisePoint (ψ i) = clockwisePoint (θ i) := by
  intro ψ
  have hM : StrictMono ψ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · change θ 0 - 2 * Real.pi < θ 1
      linarith [h.2.2.2]
    · change θ 0 - 2 * Real.pi < θ 2
      linarith [h.2.2.2, h.1]
    · change θ 0 - 2 * Real.pi < θ 3
      linarith [h.2.2.2, h.1, h.2.1]
    · exact h.1
    · exact h.1.trans h.2.1
    · exact h.2.1
  refine ⟨hM, ?_, ?_⟩
  · intro i j
    calc
      ψ i ≤ ψ 3 := hM.monotone (Fin.le_last i)
      _ < ψ 0 + 2 * Real.pi := by
        change θ 3 < θ 0 - 2 * Real.pi + 2 * Real.pi
        linarith [h.2.2.1]
      _ ≤ ψ j + 2 * Real.pi := by linarith [hM.monotone (Fin.zero_le j)]
  · intro i
    fin_cases i
    · exact clockwisePoint_sub_turn _
    · rfl
    · rfl
    · rfl

/-- A cross-free width-two section has the required unit-disc drawing,
including both complete long sides. -/
theorem discDrawing_width_two_of_no_panel_cross (R : SectionRailBoundary G 2)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (hcross : ¬ (railPanelSociety R (show (1 : Fin 2) ≠ 0 by decide)).HasCross) :
    Nonempty R.DiscDrawing := by
  let p := R.walk 1
  let q := R.walk 0
  let A := railPanel R 1 0
  let m := (railPanelBoundary R 1 0).length
  let S := railPanelSociety R (show (1 : Fin 2) ≠ 0 by decide)
  have hA : A = R.vertices := widthTwo_panel_vertices R stable hconn
  have hm : m = p.length + 1 + (q.length + 1) := by
    simp [m, p, q, railPanelBoundary]
  have hpos (i : Fin 2) : 0 < (R.walk i).length := by
    by_contra! h
    have he : (R.walk i).getVert ((R.walk i).length) = (R.walk i).getVert 0 := by
      rw [Nat.eq_zero_of_le_zero h]
    exact R.advances i (by simpa using he.symm)
  let θ (i : Fin m) : ℝ := i.val / (m + 1 : ℝ) * (2 * Real.pi)
  have hmono : StrictMono θ := by
    intro i j h
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (m + 1 : ℝ))).mpr
      (by exact_mod_cast (show i.val < j.val from h))
  have hturn (i j : Fin m) : θ i < θ j + 2 * Real.pi := by
    have hi : θ i < 2 * Real.pi := by
      change (i.val : ℝ) / (m + 1 : ℝ) * (2 * Real.pi) < 2 * Real.pi
      have hi : (i.val : ℝ) / (m + 1 : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast (show i.val < m + 1 by omega))
      simpa only [one_mul] using mul_lt_mul_of_pos_right hi (show 0 < 2 * Real.pi by positivity)
    have hj : 0 ≤ θ j := by dsimp [θ]; positivity
    linarith
  obtain ⟨F, hpts, hF, _, harcs, _⟩ := rural_embedding_prescribed_arcs S (by omega)
    (railPanelSociety_fourConnected R hconn (by decide : (1 : Fin 2) ≠ 0)) hcross θ hmono hturn
  obtain ⟨E, hU, hEpt, hEline⟩ := lift_induced_embedding F
  have hEL {i : Fin m} : E.pt (S.boundary i).val = clockwisePoint (θ i) :=
    (hEpt _ (S.boundary i).property).trans (hpts i)
  have hArc (i j : Fin m) (h : i.val + 1 = j.val) :
      E.line (S.boundary i).val (S.boundary j).val ⊆ {z : ℂ | ‖z‖ = 1} := by
    rw [hEline _ _ (S.boundary i).property (S.boundary j).property, harcs i j h]
    exact norm_clockwiseArc
  let forward (n : ℕ) (h : n ≤ p.length) : Fin m := ⟨n, by omega⟩
  let backward (n : ℕ) (h : n ≤ q.length) : Fin m :=
    ⟨p.length + 1 + (q.length - n), by omega⟩
  have firstRail (n : ℕ) (h : n ≤ p.length) :
      (S.boundary (forward n h)).val = p.getVert n := by
    have hn : n < p.support.length := by rw [Walk.length_support]; omega
    have ht : n < ((R.walk 1).support ++ (R.walk 0).support.reverse).length := (forward n h).isLt
    change ((R.walk 1).support ++ (R.walk 0).support.reverse)[n]'ht = (R.walk 1).getVert n
    rw [List.getElem_append_left hn, (R.walk 1).getVert_eq_support_getElem h]
  have lastRail (n : ℕ) (h : n ≤ q.length) :
      (S.boundary (backward n h)).val = q.getVert n := by
    have hn : (R.walk 1).support.length ≤ p.length + 1 + (q.length - n) := by
      change p.support.length ≤ _
      rw [Walk.length_support]
      omega
    change ((R.walk 1).support ++ (R.walk 0).support.reverse)[p.length + 1 + (q.length - n)] =
      (R.walk 0).getVert n
    rw [List.getElem_append_right hn, List.getElem_reverse, (R.walk 0).getVert_eq_support_getElem h]
    apply getElem_congr rfl
    change q.support.length - 1 - (p.length + 1 + (q.length - n) - p.support.length) = n
    simp only [Walk.length_support]
    omega
  have sides (i : Fin 2) :
      E.pt '' R.rail i ∪ ⋃ a : Fin (R.walk i).length,
        E.line ((R.walk i).getVert a.val) ((R.walk i).getVert (a.val + 1)) ⊆ {z : ℂ | ‖z‖ = 1} := by
    rintro z (⟨u, hu, rfl⟩ | hz)
    · change u ∈ (R.walk i).support at hu
      obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp hu
      rw [Walk.length_support] at hn
      rw [← (R.walk i).getVert_eq_support_getElem (by omega)] at he
      subst u
      fin_cases i
      · change E.pt (q.getVert n) ∈ _
        rw [← lastRail n (by simpa [q] using hn), hEL]
        exact norm_clockwiseArc ⟨_, ⟨le_rfl, le_rfl⟩, rfl⟩
      · change E.pt (p.getVert n) ∈ _
        rw [← firstRail n (by simpa [p] using hn), hEL]
        exact norm_clockwiseArc ⟨_, ⟨le_rfl, le_rfl⟩, rfl⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      fin_cases i
      · have ha : n.val ≤ q.length := n.isLt.le
        have hb : n.val + 1 ≤ q.length := n.isLt
        change z ∈ E.line (q.getVert n.val) (q.getVert (n.val + 1)) at hn
        rw [← lastRail _ ha, ← lastRail _ hb, E.line_comm] at hn
        exact hArc (backward (n.val + 1) hb) (backward n.val ha) (by dsimp [backward]; omega) hn
      · have ha : n.val ≤ p.length := n.isLt.le
        have hb : n.val + 1 ≤ p.length := n.isLt
        change z ∈ E.line (p.getVert n.val) (p.getVert (n.val + 1)) at hn
        rw [← firstRail _ ha, ← firstRail _ hb] at hn
        exact hArc (forward n.val ha) (forward (n.val + 1) hb) rfl hn
  let index : Fin 4 → Fin m :=
    ![backward 0 (Nat.zero_le _), forward 0 (Nat.zero_le _),
      forward p.length le_rfl, backward q.length le_rfl]
  have onPortals (i : Fin 4) : (S.boundary (index i)).val = R.discBoundary i := by
    fin_cases i
    · exact (lastRail 0 (Nat.zero_le _)).trans q.getVert_zero
    · exact (firstRail 0 (Nat.zero_le _)).trans p.getVert_zero
    · exact (firstRail p.length le_rfl).trans p.getVert_length
    · exact (lastRail q.length le_rfl).trans q.getVert_length
  have ha : 0 < p.length := hpos 1
  have hb : 0 < q.length := hpos 0
  obtain ⟨hM, hT, hpoint⟩ := turn_of_panel_disk (θ ∘ index) ⟨hmono (by exact ha),
    hmono (by change p.length < p.length + 1 + (q.length - q.length); omega),
    hmono (by change p.length + 1 + (q.length - q.length) < p.length + 1 + (q.length - 0); omega),
    hturn (index 0) (index 1)⟩
  have hord : ClockwiseCircleOrder 1 (E.pt ∘ R.discBoundary) := by
    refine ⟨_, hM, hT, fun i => ?_⟩
    change E.pt (R.discBoundary i) = (1 : ℝ) * _
    rw [← onPortals i, hEL]
    simpa only [Complex.ofReal_one, one_mul, clockwisePoint, Function.comp_apply] using (hpoint i).symm
  have hcont : E.U ⊆ {z : ℂ | ‖z‖ ≤ 1} :=
    fun z hz => mem_closedBall_zero_iff.mp (hF (hU ▸ hz))
  have move {A B : Set V} (h : A = B) (E : PlaneEmbedding G A) :
      (h ▸ E : PlaneEmbedding G B).U = E.U ∧
        (h ▸ E : PlaneEmbedding G B).pt = E.pt ∧ (h ▸ E : PlaneEmbedding G B).line = E.line := by
    subst B
    exact ⟨rfl, rfl, rfl⟩
  have he := move hA E
  refine ⟨hA ▸ E, he.1.symm ▸ hcont, ?_, ?_⟩
  · rw [he.2.1]
    exact hord
  · intro i _
    unfold railImage
    rw [he.2.1, he.2.2]
    exact sides i

private def reverseRailPath {k : ℕ} (R : SectionRailBoundary G k) {i j : Fin k} (P : R.RailPath i j) :
    R.RailPath j i where
  start := P.finish
  finish := P.start
  walk := P.walk.reverse
  path := P.path.reverse
  nontrivial := P.nontrivial.symm
  start_rail := P.finish_rail
  finish_rail := P.start_rail
  in_section := by simpa only [walkVertices, Walk.support_reverse, List.mem_reverse] using P.in_section
  off_rails := by
    intro x h hx hy
    exact P.off_rails (by simpa only [walkVertices, Walk.support_reverse, List.mem_reverse] using h) hy hx

/-- KNTW's disc alternative in width two when every section vertex lies
on a rail. -/
theorem discDrawing_width_two_of_spanning_rails (R : SectionRailBoundary G 2)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (spanning : R.vertices ⊆ R.rails) :
    Nonempty R.DiscDrawing ∨ R.HasTwist railLinearNext := by
  by_cases hTwist : R.HasTwist railLinearNext
  · exact Or.inr hTwist
  apply Or.inl
  apply discDrawing_width_two_of_no_panel_cross R stable hconn
  refine railPanel_no_cross_of_spanning_rails R stable spanning (by decide : (1 : Fin 2) ≠ 0)
    (next := fun i j => railLinearNext j i) rfl ?_
  rintro ⟨i, j, hn, P, Q, hdis, hp, hq⟩
  apply hTwist
  refine ⟨j, i, hn, reverseRailPath R Q, reverseRailPath R P, ?_, ?_, ?_⟩
  · simpa only [reverseRailPath, walkVertices, Walk.support_reverse, List.mem_reverse] using hdis.symm
  · exact hq
  · exact hp

end Paper2.ExtBridges
