module

public import Paper2.HandoffRouting
public import Paper2.KNTWSections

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

/-- A grouped slab with recurrent cyclic adjacencies contains a genuine
cycle minor rooted at both portals. Use one fine section per cycle edge,
with a spare fine section between successive choices. -/
theorem Homogeneous.rooted_ring {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a ≤ b) (hsize : a.val + 2 * k ≤ b.val)
    (ρ : Fin k ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (j : Fin n)
    (recurrent : ∀ ⦃i l⦄, (railCycle k).Adj i l → D.BridgeAdjacent j.castSucc_le_succ (ρ i) (ρ l)) :
    ∃ M : MinorModel (railCycle k) G,
      (∀ i, walkVertices (D.route hab (ρ i)) ⊆ M.bag i) ∧
      ∀ i, M.bag i ⊆ D.cuts.slab a b \ D.stationaryVertices := by
  classical
  let slot (i l : Fin k) : Fin n := ⟨a.val + 2 * ringEdgeIndex i l, by
    have := ringEdgeIndex_lt i l
    have := b.isLt
    omega⟩
  let region (i : Fin k) := walkVertices (D.route hab (ρ i))
  have left (i l : Fin k) : a ≤ (slot i l).castSucc := by
    change a.val ≤ a.val + 2 * ringEdgeIndex i l
    omega
  have right (i l : Fin k) : (slot i l).succ ≤ b := by
    have := ringEdgeIndex_lt i l
    change a.val + 2 * ringEdgeIndex i l + 1 ≤ b.val
    omega
  have slot_path (i l : Fin k) (h : (railCycle k).Adj i l) :
      ∃ p : ConnectingPath G (region i) (region l),
        walkVertices p.walk ⊆ D.cuts.slab (slot i l).castSucc (slot i l).succ \ D.stationaryVertices ∧
        ∀ t, Disjoint p.interior (region t) := by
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
    refine ⟨con, fun z hz => ⟨harea z hz, safe z hz⟩, ?_⟩
    intro t
    apply Set.disjoint_left.2
    rintro z ⟨hz, hzx, hzy⟩ hzr
    apply hoff z hz hzx hzy (ρ t)
    change z ∈ ({w | w ∈ (D.route e.castSucc_le_succ (ρ t)).support} : Set V)
    rw [← D.route_support_restrict hab e.castSucc_le_succ (left i l) (right i l)]
    exact ⟨hzr, harea z hz⟩
  let routes (i l : Fin k) (h : (railCycle k).Adj i l) := (slot_path i l h).choose
  let A : RoutedModel (railCycle k) G := {
    region := region
    connected := fun i => (D.route hab (ρ i)).connected_induce_support
    disjoint := fun _ _ h => D.route_disjoint hab hab (ρ.injective.ne h)
    path := fun {_ _} _ h => routes _ _ h
    clean := fun {i l} _ h => (slot_path i l h).choose_spec.2
    independent := by
      intro i l u v hil huv h₁ h₂ hne
      have hs : ringEdgeIndex i l ≠ ringEdgeIndex u v :=
        fun h => hne (ringEdgeIndex_injective hil huv h₁ h₂ h).1
      have disjoint (i l u v : Fin k) (hlt : ringEdgeIndex i l < ringEdgeIndex u v)
          (hi : (railCycle k).Adj i l) (hu : (railCycle k).Adj u v) :
          Disjoint (routes i l hi).interior (routes u v hu).interior := by
        have hgap : (slot i l).succ < (slot u v).castSucc := by
          change a.val + 2 * ringEdgeIndex i l + 1 < a.val + 2 * ringEdgeIndex u v
          omega
        exact (slabs_inter_disjoint_off_stationary hD
          (a := (slot i l).castSucc) (d := (slot u v).succ) hgap).mono
          (fun _ hx => (slot_path i l hi).choose_spec.1 hx.1)
          (fun _ hx => (slot_path u v hu).choose_spec.1 hx.1)
      exact (lt_or_gt_of_ne hs).elim (fun h => disjoint i l u v h h₁ h₂)
        (fun h => (disjoint u v i l h h₂ h₁).symm) }
  refine ⟨A.toMinorModel, fun i _ hx => Or.inl hx, ?_⟩
  rintro i x (hx | ⟨l, hil, h, hx⟩)
  · exact ⟨D.route_in_slab hab (ρ i) hx, fun h =>
      Set.disjoint_left.1 (D.route_avoids_stationary hab (moving i)) hx h⟩
  · obtain ⟨ha, hs⟩ := (slot_path i l h).choose_spec.1 hx.1
    exact ⟨D.cuts.slab_mono (left i l) (right i l) ha, hs⟩

end RailDecomp
end Paper2
