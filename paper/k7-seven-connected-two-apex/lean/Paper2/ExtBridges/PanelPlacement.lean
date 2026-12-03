module

public import Paper2.ExtBridges.PanelSquareRail
public import Paper2.ExtBridges.PanelGluing

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private theorem railHeight_zero (R : SectionRailBoundary G k) (i : Fin k) :
    railHeight R i 0 = 1 := by simp [railHeight]

private theorem railHeight_end (R : SectionRailBoundary G k) (i : Fin k) :
    railHeight R i (R.walk i).length = 0 := by
  have h : (R.walk i).length ≠ 0 := by
    intro he
    have he' : (R.walk i).getVert ((R.walk i).length) = (R.walk i).getVert 0 := by rw [he]
    exact R.advances i (by simpa using he'.symm)
  simp [railHeight, h]

private theorem railHeight_cover (R : SectionRailBoundary G k) (i : Fin k)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    y = railHeight R i 0 ∨ ∃ n < (R.walk i).length,
      y ∈ Icc (railHeight R i (n + 1)) (railHeight R i n) := by
  have aux (m : ℕ) (hm : m ≤ (R.walk i).length) (hm' : railHeight R i m ≤ y) :
      y = railHeight R i 0 ∨ ∃ n < m,
        y ∈ Icc (railHeight R i (n + 1)) (railHeight R i n) := by
    induction m with
    | zero => exact Or.inl (le_antisymm (railHeight_zero R i ▸ hy.2) hm')
    | succ m ih =>
      by_cases hs : y ≤ railHeight R i m
      · exact Or.inr ⟨m, Nat.lt_succ_self _, hm', hs⟩
      · rcases ih (Nat.le_of_succ_le hm) (le_of_lt (lt_of_not_ge hs)) with h | ⟨n, hn, hh⟩
        · exact Or.inl h
        · exact Or.inr ⟨n, hn.trans (Nat.lt_succ_self _), hh⟩
  exact aux _ le_rfl (railHeight_end R i ▸ hy.1)

variable (next : Fin k → Fin k → Prop)
abbrev PanelIndex := {p : Fin k × Fin k // next p.1 p.2}

namespace PanelIndex

variable {next}

abbrev first (p : PanelIndex next) : Fin k := p.val.1
abbrev last (p : PanelIndex next) : Fin k := p.val.2
abbrev Incident (p : PanelIndex next) (i : Fin k) : Prop := i = p.first ∨ i = p.last

theorem ne_of_irrefl (p : PanelIndex next) (irrefl : ∀ i, ¬ next i i) : p.first ≠ p.last := by
  intro h
  have hp : next p.first p.last := p.property
  rw [← h] at hp
  exact irrefl _ hp

private theorem eq_or_reversed {p q : PanelIndex next} {i j : Fin k}
    (hne : i ≠ j) (hpi : p.Incident i) (hpj : p.Incident j)
    (hqi : q.Incident i) (hqj : q.Incident j) :
    p = q ∨ (p.first = q.last ∧ p.last = q.first) := by
  rcases hpi with hpi | hpi <;> rcases hpj with hpj | hpj <;>
    rcases hqi with hqi | hqi <;> rcases hqj with hqj | hqj
  all_goals
    first
    | exact (hne (hpi.trans hpj.symm)).elim
    | exact (hne (hqi.trans hqj.symm)).elim
    | exact Or.inl (Subtype.ext (Prod.ext (hpi.symm.trans hqi) (hpj.symm.trans hqj)))
    | exact Or.inl (Subtype.ext (Prod.ext (hpj.symm.trans hqj) (hpi.symm.trans hqi)))
    | exact Or.inr ⟨hpi.symm.trans hqi, hpj.symm.trans hqj⟩
    | exact Or.inr ⟨hpj.symm.trans hqj, hpi.symm.trans hqi⟩

end PanelIndex

/-- Square placements whose only overlaps are sides belonging to a
common rail. All placements use the same parametrisation on such a side. -/
structure PanelPlacement where
  cell : PanelIndex next → ℂ → ℂ
  rail : Fin k → ℝ → ℂ
  continuousOn_cell : ∀ p, ContinuousOn (cell p) unitSq
  injOn_cell : ∀ p, InjOn (cell p) unitSq
  first_side : ∀ p y, cell p ⟨1, y⟩ = rail p.first y
  last_side : ∀ p y, cell p ⟨0, y⟩ = rail p.last y
  overlap : ∀ p q : PanelIndex next, p ≠ q →
    ∀ z ∈ unitSq, ∀ w ∈ unitSq, cell p z = cell q w →
    ∃ i, q.Incident i ∧ ((i = p.first ∧ z.re = 1) ∨ (i = p.last ∧ z.re = 0))

/-- Glue cross-free panels placed in prescribed compatible square images.
The final drawing agrees with the placement along every complete rail. -/
theorem draw_placed_panels [Finite V] (R : SectionRailBoundary G k)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (P : PanelPlacement next)
    (irrefl : ∀ i, ¬ next i i)
    (asymm : ∀ i j, next i j → ¬ next j i)
    (hasNeighbour : ∀ i, ∃ j, next i j ∨ next j i)
    (noJump : ¬ R.HasJump next)
    (assigned : ∀ C : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
      ∃ i j, next i j ∧ R.OffRailAttaches C i ∧ R.OffRailAttaches C j ∧
        ∀ l, R.OffRailAttaches C l → l = i ∨ l = j)
    (crossFree : ∀ p : PanelIndex next,
      ¬ (railPanelSociety R (p.ne_of_irrefl irrefl)).HasCross) :
    ∃ F : PlaneEmbedding G R.vertices,
      F.U ⊆ (⋃ p : PanelIndex next, P.cell p '' unitSq) ∧
      (∀ i n, n ≤ (R.walk i).length →
        F.pt ((R.walk i).getVert n) = P.rail i (railHeight R i n)) ∧
      (∀ i, R.railImage F i ⊆ P.rail i '' Icc (0 : ℝ) 1) := by
  classical
  let A (p : PanelIndex next) := railPanel R p.first p.last
  have hpan (p : PanelIndex next) := exists_square_panel R hconn
    (p.ne_of_irrefl irrefl) (crossFree p)
  choose E hE hpl hpr hll hlr using hpan
  let D (p : PanelIndex next) := mapPlaneEmbedding (E p) (hE p) (P.cell p)
    (P.continuousOn_cell p) (P.injOn_cell p)
  have hD (p : PanelIndex next) : (D p).U = P.cell p '' (E p).U := mapPlaneEmbedding_U ..
  have hmem {p : PanelIndex next} {i : Fin k} (hi : p.Incident i) : R.rail i ⊆ A p :=
    fun _ h => Or.inl (hi.elim (fun he => Or.inl (he ▸ h)) (fun he => Or.inr (he ▸ h)))
  have hget (i : Fin k) {n : ℕ} (_hn : n ≤ (R.walk i).length) :
      (R.walk i).getVert n ∈ R.rail i := by
    change (R.walk i).getVert n ∈ (R.walk i).support
    exact (R.walk i).getVert_mem_support n
  have pt (p : PanelIndex next) {i : Fin k} (hi : p.Incident i) {n : ℕ}
      (hn : n ≤ (R.walk i).length) :
      (D p).pt ((R.walk i).getVert n) = P.rail i (railHeight R i n) := by
    change P.cell p ((E p).pt ((R.walk i).getVert n)) = _
    rcases hi with rfl | rfl
    · rw [hpl p n hn, P.first_side]
    · rw [hpr p n hn, P.last_side]
  have line (p : PanelIndex next) {i : Fin k} (hi : p.Incident i) {n : ℕ}
      (hn : n < (R.walk i).length) :
      (D p).line ((R.walk i).getVert n) ((R.walk i).getVert (n + 1)) =
        P.rail i '' Icc (railHeight R i (n + 1)) (railHeight R i n) := by
    change P.cell p '' (E p).line ((R.walk i).getVert n) ((R.walk i).getVert (n + 1)) = _
    rcases hi with rfl | rfl
    · rw [hll p n hn, verticalSegment, image_image]
      simp only [P.first_side]
    · rw [hlr p n hn, verticalSegment, image_image]
      simp only [P.last_side]
  have noRev (p q : PanelIndex next) : ¬ (p.first = q.last ∧ p.last = q.first) := by
    rintro ⟨h₁, h₂⟩
    have hp : next p.first p.last := p.property
    have hq : next q.first q.last := q.property
    exact asymm _ _ hp (h₁.symm ▸ h₂.symm ▸ hq)
  have common {p q : PanelIndex next} (hpq : p ≠ q) {u : V} (hu : u ∈ A p ∩ A q) :
      ∃ i, p.Incident i ∧ q.Incident i ∧ u ∈ R.rail i := by
    have hp : ¬ (p.first = q.first ∧ p.last = q.last) :=
      fun h => hpq (Subtype.ext (Prod.ext h.1 h.2))
    rw [show A p ∩ A q = _ from railPanel_inter R
      (q.ne_of_irrefl irrefl) ⟨hp, noRev p q⟩] at hu
    obtain ⟨hp', hq'⟩ := hu
    have rail_eq {i j : Fin k} (hi : u ∈ R.rail i) (hj : u ∈ R.rail j) :
        i = j := by
      by_contra h
      exact Set.disjoint_left.mp (R.disjoint h) hi hj
    rcases hp' with h | h
    · exact ⟨p.first, Or.inl rfl, hq'.elim (fun h' => Or.inl (rail_eq h h'))
        (fun h' => Or.inr (rail_eq h h')), h⟩
    · exact ⟨p.last, Or.inr rfl, hq'.elim (fun h' => Or.inl (rail_eq h h'))
        (fun h' => Or.inr (rail_eq h h')), h⟩
  have pointAgree (p q : PanelIndex next) (u : V) (hu : u ∈ A p ∩ A q) :
      (D p).pt u = (D q).pt u := by
    by_cases h : p = q
    · subst q; rfl
    obtain ⟨i, hi, hi', hui⟩ := common h hu
    obtain ⟨hn, he⟩ := getVert_railPosition R hui
    rw [← he, pt p hi hn, pt q hi' hn]
  have lineAgree (p q : PanelIndex next) (u : V) (hu : u ∈ A p ∩ A q)
      (v : V) (hv : v ∈ A p ∩ A q) (adj : G.Adj u v) : (D p).line u v = (D q).line u v := by
    by_cases h : p = q
    · subst q; rfl
    obtain ⟨i, hi, hi', hui⟩ := common h hu
    obtain ⟨j, hj, hj', hvj⟩ := common h hv
    have hij : i = j := by
      by_contra hne
      exact (PanelIndex.eq_or_reversed hne hi hj hi' hj').elim h (noRev p q)
    subst j
    obtain ⟨n, hn, he⟩ := (R.walk i).mk_mem_edges_iff_exists.mp
      (Walk.mem_edgeSet.mp (rail_edge_of_adj R stable i hui hvj adj))
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂, line p hi hn, line q hi' hn]
    · rw [(D p).line_comm u v, (D q).line_comm u v, ← h₁, ← h₂, line p hi hn, line q hi' hn]
  have overlap (p q : PanelIndex next) :
      (D p).U ∩ (D q).U ⊆ sharedDrawing (B := A q) (D p) := by
    rintro z ⟨hzp, hzq⟩
    by_cases he : p = q
    · subst q
      simpa only [sharedDrawing, A, inter_self, PlaneEmbedding.U] using hzp
    obtain ⟨x, hx, hxp⟩ := hD p ▸ hzp
    obtain ⟨y, hy, hyq⟩ := hD q ▸ hzq
    obtain ⟨i, hiq, hcase⟩ := P.overlap p q he x (hE p hx) y (hE q hy) (hxp.trans hyq.symm)
    have hip : p.Incident i := hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hz : z = P.rail i x.im := by
      rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [← hxp, ← P.first_side]
        exact congrArg (P.cell p) (Complex.ext h rfl)
      · rw [← hxp, ← P.last_side]
        exact congrArg (P.cell p) (Complex.ext h rfl)
    have hBoth {v : V} (hv : v ∈ R.rail i) : v ∈ A p ∩ A q := ⟨hmem hip hv, hmem hiq hv⟩
    rcases railHeight_cover R i (hE p hx).2 with h | ⟨n, hn, hb⟩
    · exact Or.inl ⟨_, hBoth (hget i (Nat.zero_le _)), (pt p hip (Nat.zero_le _)).trans
        (by rw [hz, h])⟩
    · right
      refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hBoth (hget i hn.le), mem_iUnion.mpr ⟨_,
        mem_iUnion.mpr ⟨hBoth (hget i (by omega)), mem_iUnion.mpr ⟨(R.walk i).adj_getVert_succ hn, ?_⟩⟩⟩⟩⟩
      rw [line p hip hn, hz]
      exact mem_image_of_mem _ hb
  obtain ⟨F, hF, hpt, hline⟩ := glue_rail_panels R next hasNeighbour noJump assigned D
    pointAgree lineAgree overlap
  have neighbour (i : Fin k) : ∃ p : PanelIndex next, p.Incident i := by
    obtain ⟨j, h | h⟩ := hasNeighbour i
    · exact ⟨⟨(i, j), h⟩, Or.inl rfl⟩
    · exact ⟨⟨(j, i), h⟩, Or.inr rfl⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [hF]
    exact iUnion_mono fun p => hD p ▸ image_mono (hE p)
  · intro i n hn
    obtain ⟨p, hp⟩ := neighbour i
    exact (hpt p _ (hmem hp (hget i hn))).trans (pt p hp hn)
  · intro i
    obtain ⟨p, hp⟩ := neighbour i
    have hh {n : ℕ} (hn : n ≤ (R.walk i).length) : railHeight R i n ∈ Icc (0 : ℝ) 1 := by
      exact ⟨railHeight_end R i ▸ (railHeight_decreases R i).antitone hn,
        railHeight_zero R i ▸ (railHeight_decreases R i).antitone (Nat.zero_le n)⟩
    rintro z (⟨u, hu, rfl⟩ | h)
    · obtain ⟨hn, hu'⟩ := getVert_railPosition R hu
      rw [hpt p _ (hmem hp hu), ← hu', pt p hp hn]
      exact mem_image_of_mem _ (hh hn)
    · obtain ⟨n, hz⟩ := mem_iUnion.mp h
      have hn : n.val + 1 ≤ (R.walk i).length := n.isLt
      rw [hline p _ (hmem hp (hget i n.isLt.le)) _ (hmem hp (hget i hn))
        ((R.walk i).adj_getVert_succ n.isLt), line p hp n.isLt] at hz
      exact image_mono (Icc_subset_Icc (hh hn).1 (hh n.isLt.le).2) hz

end Paper2.ExtBridges
