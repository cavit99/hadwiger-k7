module

public import Paper2.HighTangle.RetainedWallNesting
public import Paper2.HighTangle.ReceiverManyShellPlanting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.Surface

variable {n b r : ℕ} {V : Type} {G : SimpleGraph V}

/-- Any subdivision of the common wall yields a clean copy with all its
working rings strictly nested. Every hole starts below the same retained
upper rows. -/
theorem receiver_many_clean_working_discs
    (hole : Fin (b + 1) → WallRectangle n) (working : Fin (b + 1) → Fin (r + 1) → WallRectangle n)
    (low : Fin n) (htop : ∀ c, (hole c).top = low)
    (contains : ∀ c i, (working c i).contains (hole c))
    (space : ∀ c i, low.val + 1 < (working c i).top.val)
    (nest : ∀ c ⦃i j⦄, i < j → (working c i).contains (working c j))
    (columns : ∀ ⦃a b⦄, a < b → ∀ i j, (working a i).right + 1 < (working b j).left)
    [LinearOrder ↥(receiverMultiOutside hole)]
    (S : TemplateSubdivision (receiverMultiShell hole) G) (D : SurfaceGraphDrawing SphereSpace G)
    (F : Set (Set SphereSpace)) (hF : F ⊆ D.drawing.R) (hsize : F.ncard ≤ b) :
    ∃ c : Fin (b + 1), ∃ A : ∀ i, RetainedWallEnclosure (working c i) low S D,
      (∀ ⦃i j⦄, i < j → (A j).disc ⊆ interior (A i).disc) ∧
      ∀ f ∈ F, Disjoint (A 0).disc f := by
  classical
  have upper : {v : WallVertex n | low ≤ v.2} ⊆ receiverMultiOutside hole := by
    intro v hv c h
    exact h.2.2.2.not_ge ((htop c).symm ▸ hv)
  have below (c : Fin (b + 1)) (i : Fin (r + 1)) : (working c i).bottom < low := by
    have hs : (hole c).bottom < (hole c).top := by
      change (hole c).bottom.val < (hole c).top.val
      have := (hole c).inside_height
      omega
    exact htop c ▸ ((contains c i).2.2.1.trans hs)
  have band (c : Fin (b + 1)) (i : Fin (r + 1)) : (working c i).band ⊆ receiverMultiOutside hole := by
    intro v hv d hh
    by_cases he : c = d
    · subst d
      have h := contains c i
      rcases hv.2.2.2.2 with hb | ht | hl | hr
      · exact (h.2.2.1.trans hh.2.2.1).ne' hb
      · exact (hh.2.2.2.trans h.2.2.2).ne ht
      · exact (h.1.trans (Nat.lt_of_succ_lt hh.1)).not_ge hl
      · exact (hh.2.1.trans (Nat.lt_of_succ_lt h.2.1)).not_ge hr
    · rcases lt_or_gt_of_ne he with h | h
      · have hx := columns h i i
        have hy := (contains d i).1
        have hz := hv.2.1
        have hw := hh.1
        omega
      · have hx := columns h i i
        have hy := (contains d i).2.1
        have hz := hv.1
        have hw := hh.2.1
        omega
  have apart : Pairwise fun c d => (working c 0).right + 1 < (working d 0).left ∨
      (working d 0).right + 1 < (working c 0).left := by
    intro c d h
    exact (lt_or_gt_of_ne h).imp (fun h => columns h 0 0) (fun h => columns h 0 0)
  obtain ⟨c, outer, hClean⟩ := some_clean_retained_wall_copy (fun c => working c 0) low
    (fun c => below c 0) (fun c => space c 0) (fun c => band c 0) upper apart S D F hF hsize
  let A : ∀ i, RetainedWallEnclosure (working c i) low S D := Fin.cases outer (fun i =>
    (retained_wall_enclosure (working c i.succ) low (below c i.succ) (space c i.succ)
      (band c i.succ) upper S D).some)
  refine ⟨c, A, ?_, hClean⟩
  intro i j h
  have ht : low ≤ (working c j).top := by
    have := space c j
    change low.val ≤ (working c j).top.val
    omega
  exact (A i).nested (A j) upper ht (nest c h)

end Paper2.HighTangle
