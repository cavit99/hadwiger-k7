module

public import Paper2.HandoffRouting
public import Paper2.SectionLocality
public import Paper2.BoundedWidthSetup

@[expose] public section

namespace Paper2

open Set SimpleGraph
open SectionRailBoundary (railCyclicNext railLinearNext)

variable {V : Type} {G : SimpleGraph V} {q n k : ℕ}

/-- The cycle in the order of the selected rails. -/
def railCycle (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (railCyclicNext i j ∨ railCyclicNext j i)
  symm := ⟨fun _ _ ⟨h, he⟩ => ⟨h.symm, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace RailDecomp

private def ringEdgeIndex (i j : Fin k) : ℕ :=
  if i.val + 1 = j.val then i.val else k - 1

private theorem ringEdgeIndex_lt (i j : Fin k) : ringEdgeIndex i j < k := by
  unfold ringEdgeIndex
  split
  · exact i.isLt
  · have := i.isLt
    omega

private theorem ringEdgeIndex_injective {i j l s : Fin k}
    (hij : i < j) (hls : l < s) (h₁ : (railCycle k).Adj i j) (h₂ : (railCycle k).Adj l s)
    (h : ringEdgeIndex i j = ringEdgeIndex l s) : i = l ∧ j = s := by
  have huv (u v : Fin k) (huv : u < v) (he : (railCycle k).Adj u v) :
      u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val + 1 = k) := by
    change u.val < v.val at huv
    rcases he.2 with (lin | ⟨h, h'⟩) | (lin | ⟨h, h'⟩)
    · exact Or.inl lin
    · exfalso; omega
    · change v.val + 1 = u.val at lin
      exfalso; omega
    · exact Or.inr ⟨h', h⟩
  have hi := i.isLt
  have hj := j.isLt
  have hl := l.isLt
  have hs := s.isLt
  by_cases h₁' : i.val + 1 = j.val <;> by_cases h₂' : l.val + 1 = s.val
  · simp [ringEdgeIndex, h₁', h₂'] at h
    exact ⟨Fin.ext h, Fin.ext (by omega)⟩
  · simp [ringEdgeIndex, h₁', h₂'] at h
    omega
  · simp [ringEdgeIndex, h₁', h₂'] at h
    omega
  · obtain ⟨e₁, e₂⟩ := (huv i j hij h₁).resolve_left h₁'
    obtain ⟨e₃, e₄⟩ := (huv l s hls h₂).resolve_left h₂'
    exact ⟨Fin.ext (e₁.trans e₃.symm), Fin.ext (by omega)⟩

/-- Use one fine section per cycle edge, separated by a spare section.
A positive initial guard makes every contact avoid the left portal. -/
theorem Homogeneous.rooted_ring_with_guard {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a ≤ b) (guard : ℕ) (hsize : a.val + guard + 2 * k ≤ b.val)
    (ρ : Fin k ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (j : Fin n)
    (recurrent : ∀ ⦃i l⦄, (railCycle k).Adj i l → D.BridgeAdjacent j.castSucc_le_succ (ρ i) (ρ l)) :
    ∃ M : MinorModel (railCycle k) G,
      (∀ i, walkVertices (D.route hab (ρ i)) ⊆ M.bag i) ∧
      (∀ i, M.bag i ⊆ D.advancingSectionVertices hab ρ) ∧
      (0 < guard → ∀ ⦃i l⦄, (railCycle k).Adj i l →
        ∃ x ∈ M.bag i, ∃ y ∈ M.bag l, G.Adj x y ∧
          (x ∉ D.cuts.decomposition.portal a ∨ y ∉ D.cuts.decomposition.portal a)) := by
  classical
  let slot (i l : Fin k) : Fin n := ⟨a.val + guard + 2 * ringEdgeIndex i l, by
    have := ringEdgeIndex_lt i l
    have := b.isLt
    omega⟩
  let region (i : Fin k) := walkVertices (D.route hab (ρ i))
  have left (i l : Fin k) : a ≤ (slot i l).castSucc := by
    change a.val ≤ a.val + guard + 2 * ringEdgeIndex i l
    omega
  have right (i l : Fin k) : (slot i l).succ ≤ b := by
    have := ringEdgeIndex_lt i l
    change a.val + guard + 2 * ringEdgeIndex i l + 1 ≤ b.val
    omega
  have slot_path (i l : Fin k) (h : (railCycle k).Adj i l) :
      ∃ p : ConnectingPath G (region i) (region l),
        walkVertices p.walk ⊆ D.cuts.slab (slot i l).castSucc (slot i l).succ \ D.stationaryVertices ∧
        (∀ t, Disjoint p.interior (region t)) ∧
        walkVertices p.walk ⊆ D.advancingSectionVertices hab ρ := by
    let e := slot i l
    obtain ⟨hne, x, y, p, hp, hx, hy, harea, hoff⟩ :=
      (hD.bridgeAdjacent j e (ρ i) (ρ l)).1 (recurrent h)
    have safe w (hw : w ∈ p.support) : w ∉ D.stationaryVertices := by
      intro hs
      by_cases hx' : w = x
      · exact Set.disjoint_left.1 (D.route_avoids_stationary e.castSucc_le_succ (moving i))
          (hx'.symm ▸ hx) hs
      by_cases hy' : w = y
      · exact Set.disjoint_left.1 (D.route_avoids_stationary e.castSucc_le_succ (moving l))
          (hy'.symm ▸ hy) hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact hoff _ hw hx' hy' t ((ht e.castSucc) ▸ (D.route e.castSucc_le_succ t).start_mem_support)
    let con : ConnectingPath G (region i) (region l) :=
      ⟨x, y, D.route_support_mono hab e.castSucc_le_succ (left i l) (right i l) _ hx,
        D.route_support_mono hab e.castSucc_le_succ (left i l) (right i l) _ hy, p, hp⟩
    have no_rail {z : V} (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) {t : Fin q} :
        z ∉ (D.route hab t).support := by
      intro hrt
      apply hoff z hz hzx hzy t
      change z ∈ ({w | w ∈ (D.route e.castSucc_le_succ t).support} : Set V)
      rw [← D.route_support_restrict hab e.castSucc_le_succ (left i l) (right i l)]
      exact ⟨hrt, harea z hz⟩
    refine ⟨con, fun z hz => ⟨harea z hz, safe z hz⟩,
      fun t => Set.disjoint_left.2 (fun _ ⟨hz, hzx, hzy⟩ hr => no_rail hz hzx hzy hr), ?_⟩
    apply D.support_in_advancing_section ρ hab p hp con.start_mem con.finish_mem
      (fun _ hz => D.cuts.slab_mono (left i l) (right i l) (harea _ hz))
    intro z hz hzx hzy hzrail
    obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hzrail
    exact no_rail hz hzx hzy hzt
  let routes (i l : Fin k) (h : (railCycle k).Adj i l) := (slot_path i l h).choose
  let A : RoutedModel (railCycle k) G := {
    region := region
    connected := fun i => (D.route hab (ρ i)).connected_induce_support
    disjoint := fun _ _ h => D.route_disjoint hab hab (ρ.injective.ne h)
    path := fun {_ _} _ h => routes _ _ h
    clean := fun {i l} _ h => (slot_path i l h).choose_spec.2.1
    independent := by
      intro i l u v hil huv h₁ h₂ hne
      have hs : ringEdgeIndex i l ≠ ringEdgeIndex u v :=
        fun h => hne (ringEdgeIndex_injective hil huv h₁ h₂ h).1
      have disjoint (i l u v : Fin k) (hlt : ringEdgeIndex i l < ringEdgeIndex u v)
          (hi : (railCycle k).Adj i l) (hu : (railCycle k).Adj u v) :
          Disjoint (routes i l hi).interior (routes u v hu).interior := by
        have hgap : (slot i l).succ < (slot u v).castSucc := by
          change a.val + guard + 2 * ringEdgeIndex i l + 1 < a.val + guard + 2 * ringEdgeIndex u v
          omega
        exact (slabs_inter_disjoint_off_stationary hD
          (a := (slot i l).castSucc) (d := (slot u v).succ) hgap).mono
          (fun _ hx => (slot_path i l hi).choose_spec.1 hx.1)
          (fun _ hx => (slot_path u v hu).choose_spec.1 hx.1)
      exact (lt_or_gt_of_ne hs).elim (fun h => disjoint i l u v h h₁ h₂)
        (fun h => (disjoint u v i l h h₂ h₁).symm) }
  refine ⟨A.toMinorModel, fun i _ hx => Or.inl hx, ?_, ?_⟩
  · rintro i x (hx | ⟨l, hil, h, hx⟩)
    · exact D.rail_in_advancingSection hab ρ i hx
    · exact (slot_path i l h).choose_spec.2.2 hx.1
  · intro hguard i l hed
    have forward {i l : Fin k} (hil : i < l) (hed : (railCycle k).Adj i l) :
        ∃ x ∈ A.bag i, ∃ y ∈ A.bag l, G.Adj x y ∧ y ∉ D.cuts.decomposition.portal a := by
      let p := routes i l hed
      have hnil : ¬ p.walk.Nil := by
        intro hn
        exact Set.disjoint_left.mp (A.disjoint hil.ne) p.start_mem (hn.eq.symm ▸ p.finish_mem)
      have he := p.walk.adj_penultimate hnil
      refine ⟨p.walk.penultimate, ?_, p.finish, Or.inl p.finish_mem, he, ?_⟩
      · by_cases hs : p.walk.penultimate = p.start
        · exact Or.inl (hs.symm ▸ p.start_mem)
        · apply Or.inr
          refine ⟨l, hil, hed, ?_, hs, he.ne⟩
          rw [← p.walk.support_dropLast_concat hnil]
          exact List.mem_append_left _ p.walk.dropLast.end_mem_support
      · intro hp
        have hs := (slot_path i l hed).choose_spec.1 p.walk.end_mem_support
        have hgap : a < (slot i l).castSucc := by
          change a.val < a.val + guard + 2 * ringEdgeIndex i l
          omega
        have hd := slabs_inter_disjoint_off_stationary hD (a := a) (d := (slot i l).succ) hgap
        exact Set.disjoint_left.mp hd ⟨D.cuts.portal_subset_slab le_rfl le_rfl hp, hs.2⟩ hs
    rcases lt_or_gt_of_ne hed.ne with h | h
    · obtain ⟨x, hx, y, hy, he, hq⟩ := forward h hed
      exact ⟨x, hx, y, hy, he, Or.inr hq⟩
    · obtain ⟨y, hy, x, hx, he, hq⟩ := forward h hed.symm
      exact ⟨x, hx, y, hy, he.symm, Or.inl hq⟩

/-- A grouped slab with recurrent cyclic adjacencies contains a cycle
minor rooted at both portals. -/
theorem Homogeneous.rooted_ring {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a ≤ b) (hsize : a.val + 2 * k ≤ b.val)
    (ρ : Fin k ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (j : Fin n)
    (recurrent : ∀ ⦃i l⦄, (railCycle k).Adj i l → D.BridgeAdjacent j.castSucc_le_succ (ρ i) (ρ l)) :
    ∃ M : MinorModel (railCycle k) G,
      (∀ i, walkVertices (D.route hab (ρ i)) ⊆ M.bag i) ∧
      ∀ i, M.bag i ⊆ D.advancingSectionVertices hab ρ := by
  obtain ⟨M, hrail, hcarrier, _⟩ := hD.rooted_ring_with_guard hab 0
    (by simpa only [Nat.add_zero] using hsize) ρ moving j recurrent
  exact ⟨M, hrail, hcarrier⟩

end RailDecomp
/-- Restrict a branch-set model to an induced host containing all its
branch vertices. -/
def MinorModel.induceHost {W : Type} {H : SimpleGraph W} (M : MinorModel H G)
    (A : Set V) (hA : ∀ i, M.bag i ⊆ A) : MinorModel H (G.induce A) where
  bag i := Subtype.val ⁻¹' M.bag i
  connected i := by
    let f : G.induce (M.bag i) →g (G.induce A).induce (Subtype.val ⁻¹' M.bag i) :=
      ⟨fun x => ⟨⟨x.val, hA i x.property⟩, x.property⟩, fun h => h⟩
    apply (M.connected i).map f
    rintro ⟨⟨x, hx⟩, hxi⟩
    exact ⟨⟨x, hxi⟩, rfl⟩
  disjoint i j h := Set.disjoint_left.2 (fun _ hx hy => Set.disjoint_left.1 (M.disjoint h) hx hy)
  contact := by
    intro i j h
    obtain ⟨x, hx, y, hy, adj⟩ := M.contact h
    exact ⟨⟨x, hA i hx⟩, hx, ⟨y, hA j hy⟩, hy, adj⟩

/-- In a grouped section, the rooted cycle lives in the induced graph of
the selected component, with both sets of portal roots in their bags. -/
theorem GroupedRailSections.rooted_ring {m g : ℕ} (D : GroupedRailSections G q m n g)
    (hg : 2 * k ≤ g) (i : Fin n) (ρ : Fin k ↪ Fin q)
    (moving : ∀ i, ¬ D.fine.Stationary (ρ i)) (j : Fin m)
    (recurrent : ∀ ⦃r s⦄, (railCycle k).Adj r s →
      D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) (ρ s)) :
    let hab := (D.increasing i.castSucc_lt_succ).le
    let A := D.fine.advancingSectionVertices hab ρ
    ∃ M : MinorModel (railCycle k) (G.induce A),
      ∀ (r : Fin k) (x : A), x.val ∈ (D.fine.route hab (ρ r)).support → x ∈ M.bag r := by
  dsimp only
  have hsize : (D.cuts i.castSucc).val + 2 * k ≤ (D.cuts i.succ).val := by
    rw [D.cut_pos, D.cut_pos]
    change g * i.val + 2 * k ≤ g * (i.val + 1)
    rw [Nat.mul_succ]
    exact Nat.add_le_add_left hg _
  obtain ⟨M, hr, hA⟩ := D.homogeneous.rooted_ring
    (D.increasing i.castSucc_lt_succ).le hsize ρ moving j recurrent
  exact ⟨M.induceHost _ hA, fun r x hx => hr r hx⟩

/-- After dropping the two end sections, the clean interval meets the
drawn-cylinder threshold for every stationary count and width up to `w`. -/
theorem drawnCylinder_length_le_clean {s t w : ℕ} (hs : s ≤ w) (ht : t ≤ w) :
    (1000 * (t + 1) ^ 3) ^ (s + 1) * s.factorial ≤ cleanSectionCount w - 2 := by
  have hb : 1000 * (t + 1) ^ 3 ≤ 1000 * (w + 1) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hbase : 0 < 1000 * (w + 1) ^ 3 := by positivity
  have hpow : (1000 * (t + 1) ^ 3) ^ (s + 1) ≤ (1000 * (w + 1) ^ 3) ^ (w + 1) :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right hbase (by omega))
  have h := Nat.mul_le_mul hpow (Nat.factorial_le hs)
  have hfactor : 2 ≤ 10 ^ 9 * (w + 2) ^ 8 := by
    have he : 0 < (w + 2) ^ 8 := by positivity
    exact (by decide : 2 ≤ 10 ^ 9).trans (Nat.le_mul_of_pos_right _ he)
  have hscale := Nat.mul_le_mul_right (cylinderSectionBound w + 1) hfactor
  unfold cleanSectionCount
  change _ ≤ cylinderSectionBound w at h
  omega

end Paper2
