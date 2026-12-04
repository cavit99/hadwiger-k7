module

public import Paper2.CylinderContactCompletion
public import Paper2.PlaneEmbeddingTransport

/-! The middle-portal separation when no path returns through the exterior. -/

@[expose] public section

namespace Paper2.CylindricalPortion

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {t : ℕ}

/-- The two shores of a slice through the middle of a cylinder. -/
structure MiddleShorePair (P : CylindricalPortion G S 2 t) where
  left : G.Subgraph
  right : G.Subgraph
  cover : left ⊔ right = (⊤ : G.Subgraph).induce Sᶜ
  meet : left.verts ∩ right.verts = range (P.portal 1)
  left_end : range (P.portal 0) ⊆ left.verts
  right_end : range (P.portal (Fin.last 2)) ⊆ right.verts
  left_contains : P.layer 0 ≤ left
  right_contains : P.layer 1 ≤ right

namespace MiddleShorePair

variable {P : CylindricalPortion G S 2 t}

theorem exists_of_no_return
    (hP : ¬ Nonempty (PathFromTo P.exterior.coe P.exteriorLeft P.exteriorRight)) :
    Nonempty (MiddleShorePair P) := by
  obtain ⟨C⟩ := P.exterior_shores ∅ (fun p => (hP ⟨p⟩).elim)
  let a := P.layer 0
  let b := P.layer 1
  let L := C.left ⊔ a
  let R := C.right ⊔ b
  have ext_disj : Disjoint C.left.verts C.right.verts := by
    rw [Set.disjoint_iff_inter_eq_empty, C.overlap, Set.image_empty]
  have h0 : C.left ≤ P.exterior := le_sup_left.trans (le_of_eq C.covering)
  have h1 : C.right ≤ P.exterior := le_sup_right.trans (le_of_eq C.covering)
  have meet : a.verts ∩ b.verts = range (P.portal 1) := P.consecutive 0 1 rfl
  have hleft : Disjoint (range (P.portal 0)) b.verts := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    have ha : x ∈ a.verts := P.left_portal 0 hx
    have h : x ∈ a.verts ∩ b.verts := ⟨ha, hb⟩
    rw [meet] at h
    exact Set.disjoint_left.mp (P.disjoint_portals (show (0 : Fin 3) ≠ 1 by decide)) hx h
  have hright : Disjoint (range (P.portal (Fin.last 2))) a.verts := by
    apply Set.disjoint_left.mpr
    intro x hx ha
    have hb : x ∈ b.verts := P.right_portal 1 hx
    have h : x ∈ a.verts ∩ b.verts := ⟨ha, hb⟩
    rw [meet] at h
    exact Set.disjoint_left.mp (P.disjoint_portals (show Fin.last 2 ≠ 1 by decide)) hx h
  have core : P.core = a ⊔ b := by
    apply le_antisymm
    · apply iSup_le
      intro i
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    · exact sup_le (le_iSup P.layer 0) (le_iSup P.layer 1)
  refine ⟨⟨L, R, ?_, ?_, fun _ hx => Or.inl (C.left_rim hx), fun _ hx => Or.inl (C.right_rim hx),
    le_sup_right, le_sup_right⟩⟩
  · rw [← P.union_deleted]
    change L ⊔ R = P.core ⊔ P.exterior
    rw [core, ← C.covering]
    dsimp [L, R]
    ac_rfl
  · ext x
    constructor
    · rintro ⟨hl, hr⟩
      rcases hl with hl | hl <;> rcases hr with hr | hr
      · exact (Set.disjoint_left.mp ext_disj hl hr).elim
      · have he : x ∈ range (P.portal 0) ∪ range (P.portal (Fin.last 2)) := P.exterior_portals ▸
          And.intro (P.vertex_of_layer 1 hr) (h0.1 hl)
        rcases he with he | he
        · exact (Set.disjoint_left.mp hleft he hr).elim
        · exact (Set.disjoint_left.mp ext_disj hl (C.right_rim he)).elim
      · have he : x ∈ range (P.portal 0) ∪ range (P.portal (Fin.last 2)) := P.exterior_portals ▸
          And.intro (P.vertex_of_layer 0 hl) (h1.1 hr)
        rcases he with he | he
        · exact (Set.disjoint_left.mp ext_disj (C.left_rim he) hr).elim
        · exact (Set.disjoint_left.mp hright he hl).elim
      · exact meet ▸ And.intro hl hr
    · intro h
      rw [← meet] at h
      exact ⟨Or.inr h.1, Or.inr h.2⟩

variable (D : MiddleShorePair P)

def leftVertices : Set ↥Sᶜ := {v | v.val ∈ D.left.verts}
def rightVertices : Set ↥Sᶜ := {v | v.val ∈ D.right.verts}

theorem left_le : D.left ≤ (⊤ : G.Subgraph).induce Sᶜ := D.cover ▸ le_sup_left
theorem right_le : D.right ≤ (⊤ : G.Subgraph).induce Sᶜ := D.cover ▸ le_sup_right

def portalVertex (P : CylindricalPortion G S 2 t) (i : Fin t) : ↥Sᶜ :=
  ⟨P.portal 1 i, fun h => Set.disjoint_left.mp P.core_disjoint_deleted (P.portal_subset_core 1 ⟨i, rfl⟩) h⟩

theorem portalVertex_mem_left (i : Fin t) : portalVertex P i ∈ D.leftVertices := by
  change P.portal 1 i ∈ D.left.verts
  have h : P.portal 1 i ∈ range (P.portal 1) := ⟨i, rfl⟩
  rw [← D.meet] at h
  exact h.1

theorem portalVertex_mem_right (i : Fin t) : portalVertex P i ∈ D.rightVertices := by
  change P.portal 1 i ∈ D.right.verts
  have h : P.portal 1 i ∈ range (P.portal 1) := ⟨i, rfl⟩
  rw [← D.meet] at h
  exact h.2

def leftSociety : DiscSociety ((delete G S).induce D.leftVertices) t where
  boundary := ⟨fun i => ⟨portalVertex P i, D.portalVertex_mem_left i⟩, fun _ _ he =>
    (P.portal 1).injective (congrArg (fun x => x.val.val) he)⟩

def rightSociety : DiscSociety ((delete G S).induce D.rightVertices) t where
  boundary := ⟨fun i => ⟨portalVertex P i, D.portalVertex_mem_right i⟩, fun _ _ he =>
    (P.portal 1).injective (congrArg (fun x => x.val.val) he)⟩

theorem left_no_exit {u v : ↥Sᶜ} (hu : u ∈ D.leftVertices)
    (hRim : u.val ∉ range (P.portal 1)) (he : (delete G S).Adj u v) :
    v ∈ D.leftVertices := by
  have h : ((⊤ : G.Subgraph).induce Sᶜ).Adj u.val v.val := ⟨u.property, v.property, he⟩
  rw [← D.cover] at h
  rcases h with h | h
  · exact h.snd_mem
  · exact (hRim (D.meet ▸ And.intro hu h.fst_mem)).elim

theorem right_no_exit {u v : ↥Sᶜ} (hu : u ∈ D.rightVertices)
    (hRim : u.val ∉ range (P.portal 1)) (he : (delete G S).Adj u v) :
    v ∈ D.rightVertices := by
  have h : ((⊤ : G.Subgraph).induce Sᶜ).Adj u.val v.val := ⟨u.property, v.property, he⟩
  rw [← D.cover] at h
  rcases h with h | h
  · exact (hRim (D.meet ▸ And.intro h.fst_mem hu)).elim
  · exact h.snd_mem

theorem circumference_ge_five [Finite V] (D : MiddleShorePair P) (hG : IsSevenConnected G)
    (hS : S.ncard ≤ 2) : 5 ≤ t := by
  let K := delete G S
  let cut : Set ↥Sᶜ := Subtype.val ⁻¹' range (P.portal 1)
  have hkn : IsKConnected 5 K := by
    have h := hG.delete (S := S) (by omega)
    exact ⟨by have := h.1; omega, fun _ _ ha hb hd he => (show 5 ≤ 7 - S.ncard by omega).trans
      (h.2 _ _ ha hb hd he)⟩
  have ht := P.circumference
  let j : Fin t := ⟨0, by omega⟩
  let a : ↥Sᶜ := ⟨P.portal 0 j, D.left_le.1 (D.left_end ⟨j, rfl⟩)⟩
  let b : ↥Sᶜ := ⟨P.portal (Fin.last 2) j, D.right_le.1 (D.right_end ⟨j, rfl⟩)⟩
  have ha : a ∈ D.leftVertices \ cut := ⟨D.left_end ⟨j, rfl⟩, fun he =>
    Set.disjoint_left.mp (P.disjoint_portals (show (0 : Fin 3) ≠ 1 by decide)) ⟨j, rfl⟩ he⟩
  have hb : b ∈ (D.leftVertices ∪ cut)ᶜ := by
    intro h
    have hright : b.val ∈ D.right.verts := D.right_end ⟨j, rfl⟩
    have hcut : b ∈ cut := by
      rcases h with h | h
      · have he : b.val ∈ D.left.verts ∩ D.right.verts := ⟨h, hright⟩
        rw [D.meet] at he
        exact he
      · exact h
    exact Set.disjoint_left.mp (P.disjoint_portals (show Fin.last 2 ≠ 1 by decide)) ⟨j, rfl⟩ hcut
  have hsep := hkn.2 (D.leftVertices \ cut) (D.leftVertices ∪ cut)ᶜ ⟨a, ha⟩ ⟨b, hb⟩
    (Set.disjoint_left.2 (fun _ hx hy => hy (Or.inl hx.1)))
    (fun _ hx _ hy he => hy (Or.inl (D.left_no_exit hx.1 hx.2 he)))
  have hsub : ((D.leftVertices \ cut) ∪ (D.leftVertices ∪ cut)ᶜ)ᶜ ⊆ cut := by
    intro x hx
    by_contra h
    by_cases hL : x ∈ D.leftVertices
    · exact hx (Or.inl ⟨hL, h⟩)
    · exact hx (Or.inr (fun he => he.elim hL h))
  have hc : cut.ncard ≤ t := by
    rw [← Set.ncard_image_of_injective cut Subtype.val_injective]
    have h := Set.ncard_le_ncard (show Subtype.val '' cut ⊆ range (P.portal 1)
      by rintro _ ⟨x, hx, rfl⟩; exact hx)
    rw [Set.ncard_range_of_injective (P.portal 1).injective, Nat.card_fin] at h
    exact h
  exact hsep.trans ((Set.ncard_le_ncard hsub).trans hc)

/-- The middle two societies inherit relative four-connectivity. -/
theorem fourConnected [Finite V] (hG : IsSevenConnected G) (hS : S.ncard ≤ 2) :
    D.leftSociety.FourConnected ∧ D.rightSociety.FourConnected := by
  have h := hG.delete (S := S) (by omega)
  have hK : IsKConnected 4 (delete G S) := ⟨by have := h.1; omega,
    fun _ _ ha hb hd he => (show 4 ≤ 7 - S.ncard by omega).trans (h.2 _ _ ha hb hd he)⟩
  have ht : 4 ≤ t := (by decide : 4 ≤ 5).trans (D.circumference_ge_five hG hS)
  constructor
  · apply DiscSociety.fourConnected_of_exterior hK D.leftSociety ht
    intro x y hx he
    exact D.left_no_exit x.property (fun ⟨i, hi⟩ => hx ⟨i, Subtype.ext (Subtype.ext hi)⟩) he
  · apply DiscSociety.fourConnected_of_exterior hK D.rightSociety ht
    intro x y hx he
    exact D.right_no_exit x.property (fun ⟨i, hi⟩ => hx ⟨i, Subtype.ext (Subtype.ext hi)⟩) he

/-- The two rural middle shores glue directly to a plane drawing of
the graph after the designated vertices are deleted. -/
theorem planar_of_rural [Finite V] (hL : D.leftSociety.Rural) (hR : D.rightSociety.Rural) :
    IsPlanar (delete G S) := by
  let H := delete G S
  let L : H.Subgraph := (⊤ : H.Subgraph).induce D.leftVertices
  let R : H.Subgraph := (⊤ : H.Subgraph).induce D.rightVertices
  let part (i : Bool) : H.Subgraph := if i then R else L
  have ht : 0 < t := by have := P.circumference; omega
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let θ (i : Fin t) := CylinderAngle.turn * (i.val : ℝ) / t
  let p (i : Fin t) := CylinderAngle.polar 1 (θ i)
  have ord : ClockwiseCircleOrder 1 p := by
    refine ⟨θ, ?_, ?_, fun i => rfl⟩
    · intro i j h
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (by exact_mod_cast (show i.val < j.val from h)) CylinderAngle.turn_pos) htR
    · intro i j
      have hi : (i.val : ℝ) < t := by exact_mod_cast i.isLt
      have hi' : θ i < CylinderAngle.turn := (div_lt_iff₀ htR).mpr
        (mul_lt_mul_of_pos_left hi CylinderAngle.turn_pos)
      have hj : 0 ≤ θ j := div_nonneg (mul_nonneg CylinderAngle.turn_pos.le (Nat.cast_nonneg _)) htR.le
      change θ i < θ j + CylinderAngle.turn
      linarith
  obtain ⟨EL, posL, hEL, cuffL⟩ := CapDiscCleanup.place D.leftSociety hL false ht one_pos ord
  obtain ⟨ER, posR, hER, cuffR⟩ := CapDiscCleanup.place D.rightSociety hR true ht one_pos ord
  let dL : HP25.PlaneEmbedding L.spanningCoe L.verts :=
    PlaneEmbeddingTransport.onSupport EL (fun x => x) (fun _ _ he => he)
      (fun _ => mem_univ _) (fun _ _ he => he.2.2)
  let dR : HP25.PlaneEmbedding R.spanningCoe R.verts :=
    PlaneEmbeddingTransport.onSupport ER (fun x => x) (fun _ _ he => he)
      (fun _ => mem_univ _) (fun _ _ he => he.2.2)
  have hDL : dL.U = EL.U := PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
    (fun x _ => ⟨x, rfl⟩) (fun x y he => ⟨x.property, y.property, he⟩)
  have hDR : dR.U = ER.U := PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
    (fun x _ => ⟨x, rfl⟩) (fun x y he => ⟨x.property, y.property, he⟩)
  let drawing : ∀ i, HP25.PlaneEmbedding (part i).spanningCoe (part i).verts :=
    fun i => match i with | false => dL | true => dR
  have atL (j : Fin t) : dL.pt (portalVertex P j) = p j := by
    exact (PlaneEmbeddingTransport.point_eq EL (fun x : L.verts => x) _ (D.portalVertex_mem_left j)).trans
      (congrFun posL j)
  have atR (j : Fin t) : dR.pt (portalVertex P j) = p j := by
    exact (PlaneEmbeddingTransport.point_eq ER (fun x : R.verts => x) _ (D.portalVertex_mem_right j)).trans
      (congrFun posR j)
  have agree (x : ↥Sᶜ) (hl : x ∈ L.verts) (hr : x ∈ R.verts) : dL.pt x = dR.pt x := by
    have hx : x.val ∈ D.left.verts ∩ D.right.verts := ⟨hl, hr⟩
    rw [D.meet] at hx
    obtain ⟨j, hj⟩ := hx
    have he : portalVertex P j = x := Subtype.ext hj
    rw [← he, atL, atR]
  have shared {z : ℂ} (hl : z ∈ dL.U) (hr : z ∈ dR.U) :
      ∃ x : ↥Sᶜ, x ∈ L.verts ∧ x ∈ R.verts ∧ dL.pt x = z ∧ dR.pt x = z := by
    rw [hDL] at hl
    rw [hDR] at hr
    have hz : ‖z‖ = 1 := le_antisymm (hEL hl) (hER hr)
    have h : z ∈ EL.U ∩ {x | ‖x‖ = 1} := ⟨hl, hz⟩
    rw [cuffL] at h
    obtain ⟨j, rfl⟩ := h
    exact ⟨portalVertex P j, D.portalVertex_mem_left j, D.portalVertex_mem_right j, atL j, atR j⟩
  let U : PlanePartUnion part := {
    drawing := drawing
    agreed := by
      intro i j x hi hj
      cases i <;> cases j
      · rfl
      · exact agree x hi hj
      · exact (agree x hj hi).symm
      · rfl
    shared := by
      intro i j hne z hi hj
      cases i <;> cases j
      · exact (hne rfl).elim
      · exact shared hi hj
      · obtain ⟨x, hl, hr, eL, eR⟩ := shared hj hi
        exact ⟨x, hr, hl, eR, eL⟩
      · exact (hne rfl).elim }
  have cover' : (⨆ i, part i) = ⊤ := by
    apply le_antisymm le_top
    constructor
    · intro x _
      have hx : x.val ∈ ((⊤ : G.Subgraph).induce Sᶜ).verts := x.property
      rw [← D.cover] at hx
      rw [Subgraph.verts_iSup]
      exact hx.elim (fun h => Set.mem_iUnion.mpr ⟨false, h⟩) (fun h => Set.mem_iUnion.mpr ⟨true, h⟩)
    · intro x y he
      have hx : ((⊤ : G.Subgraph).induce Sᶜ).Adj x.val y.val := ⟨x.property, y.property, he⟩
      rw [← D.cover] at hx
      exact Subgraph.iSup_adj.mpr (hx.elim (fun h => ⟨false, h.fst_mem, h.snd_mem, he⟩)
        (fun h => ⟨true, h.fst_mem, h.snd_mem, he⟩))
  have E := U.embedding
  rw [cover'] at E
  exact ⟨E⟩

end MiddleShorePair

variable {m : ℕ}

/-- A portion without an exterior return either gives a plane drawing or
a genuine cross in one of the two middle-portal societies. -/
theorem no_return_planar_or_cross [Finite V] (P : CylindricalPortion G S m t) (hm : 2 ≤ m)
    (hG : IsSevenConnected G) (hS : S.ncard ≤ 2) (input : KNTWbdtw_2_5)
    (no : ¬ Nonempty (PathFromTo P.exterior.coe P.exteriorLeft P.exteriorRight)) :
    IsPlanar (delete G S) ∨
      ∃ (C : CylinderCuts m 2) (D : MiddleShorePair (C.grouped P (by decide))),
        C.cut 1 = m / 2 ∧ (D.leftSociety.HasCross ∨ D.rightSociety.HasCross) := by
  let cut (i : Fin 3) := if i.val = 0 then 0 else if i.val = 1 then m / 2 else m
  have hc : StrictMono cut := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [cut] <;> omega
  let C : CylinderCuts m 2 := ⟨cut, hc, rfl, rfl⟩
  let Q := C.grouped P (by decide)
  have lh : Q.exteriorLeft = P.exteriorLeft := by
    have he : C.endpoint 0 = 0 := Fin.ext C.first
    ext x
    change x.val ∈ range (P.portal (C.endpoint 0)) ↔ x.val ∈ range (P.portal 0)
    rw [he]
  have rh : Q.exteriorRight = P.exteriorRight := by
    have he : C.endpoint (Fin.last 2) = Fin.last m := Fin.ext C.last
    ext x
    change x.val ∈ range (P.portal (C.endpoint (Fin.last 2))) ↔ x.val ∈ range (P.portal (Fin.last m))
    rw [he]
  have noQ : ¬ Nonempty (PathFromTo Q.exterior.coe Q.exteriorLeft Q.exteriorRight) := by
    rw [lh, rh]
    exact no
  obtain ⟨D⟩ := MiddleShorePair.exists_of_no_return noQ
  obtain ⟨hL, hR⟩ := D.fourConnected hG hS
  rcases input _ hL with hL | hL
  · rcases input _ hR with hR | hR
    · exact Or.inl (D.planar_of_rural hL hR)
    · exact Or.inr ⟨C, D, rfl, Or.inr hR⟩
  · exact Or.inr ⟨C, D, rfl, Or.inl hL⟩

end Paper2.CylindricalPortion
