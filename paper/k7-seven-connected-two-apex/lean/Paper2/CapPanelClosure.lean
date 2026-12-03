module

public import Paper2.CapPanelLayouts

/-! Close a cap cross whose four ends lie on the two ordinary portals
and whose left portal carries at most two of the ends. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t r l k κ : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q} {a b : Fin (n + 1)} {hab : a ≤ b}
variable {A : Set V} (hA : A ⊆ D.stationaryVertices)
variable (moving : ∀ i, ¬ D.Stationary (ρ i))
variable (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))

abbrev StripCross [Finite V] :=
  RimCrossIn G (D.stripBoundary (hab := hab) ρ A moving advance hA)
    (D.stripExteriorVertices (hab := hab) ρ A)

/-- Either the full exterior boundary or the two portal blocks alone,
listed in their required order. -/
structure PortalOrder (D : RailDecomp G q (n + 1)) (ρ : Fin t ↪ Fin q)
    (a b : Fin (n + 1)) (κ : ℕ) where
  boundary : Fin (t + t + κ) ↪ V
  left (i : Fin t) : boundary ((i.castAdd t).castAdd κ) = D.contact a (ρ i.rev)
  right (i : Fin t) : boundary ((i.natAdd t).castAdd κ) = D.contact b (ρ i)

namespace PortalOrder

theorem covers (E : PortalOrder D ρ a b κ) : range (D.stripEnd a b ρ) ⊆ range E.boundary := by
  rintro _ ⟨i | i,rfl⟩
  · exact ⟨_,E.left i⟩
  · exact ⟨_,E.right i⟩

noncomputable def literal [Finite V] :
    PortalOrder D ρ a b (D.advancingSectionStationary hab ρ \ A).ncard :=
  ⟨D.stripBoundary (hab := hab) ρ A moving advance hA,
    D.stripBoundary_left ρ A moving advance hA,D.stripBoundary_right ρ A moving advance hA⟩

def ordinary (hab : a ≤ b) (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) :
    PortalOrder D ρ a b 0 where
  boundary := (finSumFinEquiv : Fin t ⊕ Fin t ≃ Fin (t + t)).symm.toEmbedding.trans
    ⟨D.stripEnd a b ρ,D.stripEnd_injective (hab := hab) ρ advance⟩
  left i := by
    change D.stripEnd a b ρ (finSumFinEquiv.symm (i.castAdd t)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  right i := by
    change D.stripEnd a b ρ (finSumFinEquiv.symm (i.natAdd t)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

end PortalOrder

namespace PanelLayout

variable {T : Template r} (L : PanelLayout T l k)
variable (E : PortalOrder D ρ a b κ)
variable (X : RimCrossIn G E.boundary (D.stripExteriorVertices (hab := hab) ρ A))
variable (cutoff : ∀ i, (X.ends i).val < t ↔ i.val < l)
variable (all : ∀ i, (X.ends i).val < t + t)

theorem left_point (i : Fin l) :
    E.boundary (X.ends (portalRank L.count (.inl i))) =
      D.contact a (ρ (RailPortalPositions.left L.count X.ordered cutoff i)) := by
  let e := RailPortalPositions.left L.count X.ordered cutoff i
  have he : X.ends (portalRank L.count (.inl i)) =
      (e.rev.castAdd t).castAdd κ := by
    apply Fin.ext
    change (X.ends (portalRank L.count (.inl i))).val = e.rev.val
    change (X.ends (portalRank L.count (.inl i))).val =
      (Fin.mk (X.ends (portalRank L.count (.inl i))).val _ : Fin t).rev.rev.val
    rw [Fin.rev_rev]
  rw [he, E.left]
  rw [Fin.rev_rev]

theorem right_point (i : Fin k) :
    E.boundary (X.ends (portalRank L.count (.inr i))) =
      D.contact b (ρ (RailPortalPositions.right L.count X.ordered cutoff all i)) := by
  let e := RailPortalPositions.right L.count X.ordered cutoff all i
  have he : X.ends (portalRank L.count (.inr i)) =
      (e.natAdd t).castAdd κ := by
    apply Fin.ext
    change (X.ends (portalRank L.count (.inr i))).val = t + e.val
    have lo : t ≤ (X.ends (portalRank L.count (.inr i))).val := Nat.le_of_not_gt (fun h => by
      have hl := (cutoff (portalRank L.count (.inr i))).mp h
      change l + i.val < l at hl
      omega)
    change (X.ends (portalRank L.count (.inr i))).val =
      t + ((X.ends (portalRank L.count (.inr i))).val - t)
    omega
  rw [he, E.right]

/-- The selected six columns and the published exterior cross give the
minor with the exact four arm owners from the panel. -/
theorem k7_of_marked_exterior (L : PanelLayout T l k) (hA : A ⊆ D.stationaryVertices)
    (E : PortalOrder D ρ a b κ)
    (X : RimCrossIn G E.boundary (D.stripExteriorVertices (hab := hab) ρ A))
    (moving : ∀ i, ¬ D.Stationary (ρ i))
    (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (cutoff : ∀ i, (X.ends i).val < t ↔ i.val < l) (all : ∀ i, (X.ends i).val < t + t)
    (hTemplate : HasK7Minor T.graph) (hr : r ≤ t)
    (hom : D.Homogeneous) (ref : Fin n)
    (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent ref.castSucc_le_succ (ρ i) (ρ j))
    (C : ColumnSections n r) (M : MarkedCells G T)
    (leftSpace : a.val + 6*t^2 ≤ C.start.val)
    (rightSpace : C.finish.val + 6*t^2 ≤ b.val)
    (hleft : a < C.start) (hright : C.finish < b)
    (retained : ∀ c, C.region (D := D) (bottomRows ρ hr) c ⊆ M.cell c)
    (carrier : ∀ c, M.cell c ⊆ D.advancingSectionVertices C.bounds (bottomRows ρ hr))
    (triple : ∀ i, M.stationary i ∈ A) : HasK7Minor G := by
  let lo := RailPortalPositions.left L.count X.ordered cutoff
  let ro := RailPortalPositions.right L.count X.ordered cutoff all
  let li := L.left.trans (Fin.castLEOrderEmb hr)
  let ri := L.right.trans (Fin.castLEOrderEmb hr)
  have hl : l ≤ t := by simpa using Fintype.card_le_of_injective lo lo.injective
  have hk : k ≤ t := by simpa using Fintype.card_le_of_injective ro ro.injective
  obtain ⟨left⟩ := route_collar (s := lo) (d := li) hom moving hl leftSpace ref adjacent
  obtain ⟨right⟩ := route_collar (s := ri) (d := ro) hom moving hk rightSpace ref adjacent
  let P : PortalCollars D ρ a C.start C.finish b l k := ⟨lo,li,ri,ro,left,right⟩
  have huv : C.start < C.finish := (C.positive 0).trans_le (C.right_le_finish 0)
  have gridSupport (c : Cell r) : M.cell c ⊆ D.advancingSectionVertices huv.le ρ := by
    exact (carrier c).trans (component_labels_mono ρ (bottomRows ρ hr) huv.le
      (by rintro _ ⟨j,rfl⟩; exact ⟨j.rev.castLE hr,rfl⟩))
  have assigned (i : Fin 2) (s : Bool) : P.inner (L.arm (i,s)) ∈ M.region (.inl (L.owner i s)) := by
    rw [M.region_cell (L.avoidsReserve i s)]
    apply retained (L.owner i s)
    have he := L.target i s
    cases ha : L.arm (i,s) with
    | inl j =>
      rw [ha] at he
      rw [he]
      have hrow : bottomRows ρ hr (L.left j).rev = ρ (li j) := by
        change ρ ((L.left j).rev.rev.castLE hr) = ρ ((L.left j).castLE hr)
        rw [Fin.rev_rev]
      change D.contact C.start (ρ (li j)) ∈ walkVertices
        (D.route (C.positive 0).le (bottomRows ρ hr (L.left j).rev))
      rw [hrow]
      exact (D.route (C.positive 0).le (ρ (li j))).start_mem_support
    | inr j =>
      rw [ha] at he
      rw [he]
      have hrow : bottomRows ρ hr (L.right j).rev = ρ (ri j) := by
        change ρ ((L.right j).rev.rev.castLE hr) = ρ ((L.right j).castLE hr)
        rw [Fin.rev_rev]
      change D.contact C.finish (ρ (ri j)) ∈ walkVertices
        (D.route (C.positive 5).le (bottomRows ρ hr (L.right j).rev))
      rw [hrow]
      exact (D.route (C.positive 5).le (ρ (ri j))).end_mem_support
  have matched (i : Fin 2) (s : Bool) : X.orientedEnd (L.perm i) (L.reverse i) s = P.outer (L.arm (i,s)) := by
    unfold RimCrossIn.orientedEnd
    rw [← L.alternating]
    cases he : L.arm (i,s) with
    | inl j => exact L.left_point E X cutoff j
    | inr j => exact L.right_point E X cutoff all j
  exact hTemplate.trans (P.attach_to_cross hom hleft huv hright A hA advance
    gridSupport triple L.arm L.owner assigned L.edgeIndex X E.covers L.perm L.reverse matched).toCellCross.model

end PanelLayout

end Paper2.CapModels
