module

public import Paper2.HighTangle.FaceTransport
public import GraphMinor.HP25.EdgeFaces
import GraphMinor.Surface.SurfaceGraph

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- An induced graph inherits the literal positions and lines of the plane
drawing. -/
def induced_plane_drawing (d : PlaneEmbedding G univ) (R : Set V) :
    PlaneEmbedding (G.induce R) univ where
  pt v := d.pt v.val
  line u v := d.line u.val v.val
  finite := finite_univ_iff.2 ((d.finite.subset (subset_univ R)).to_subtype)
  injOn := by
    intro u _ v _ he
    exact Subtype.ext (d.injOn (mem_univ u.val) (mem_univ v.val) he)
  line_comm := fun _ _ => d.line_comm _ _
  isLine := fun u _ v _ h => d.isLine u.val (mem_univ _) v.val (mem_univ _) h
  inter := by
    intro u _ v _ u' _ v' _ h h' hne z hz
    obtain ⟨w, ⟨hw, hw'⟩, hzw⟩ := d.inter u.val (mem_univ _) v.val (mem_univ _)
      u'.val (mem_univ _) v'.val (mem_univ _) h h'
      (fun he => hne (Sym2.map.injective Subtype.val_injective he)) hz
    have hwR : w ∈ R := hw.elim (fun h => h.symm ▸ u.property) (fun h => h.symm ▸ v.property)
    exact ⟨⟨w, hwR⟩, ⟨hw.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h)),
      hw'.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩, hzw⟩
  avoid := fun u _ v _ e w _ h =>
    (d.avoid u.val (mem_univ _) v.val (mem_univ _) e w.val (mem_univ _) h).imp Subtype.ext Subtype.ext

private theorem drawn_subset (d : PlaneEmbedding G univ) (R : Set V) :
    (induced_plane_drawing d R).U ⊆ d.U := by
  rintro z (⟨v, _, rfl⟩ | hz)
  · exact d.pt_mem_U (mem_univ v.val)
  · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hz
    obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
    obtain ⟨e, he⟩ := mem_iUnion.1 hv
    exact d.line_subset_U (mem_univ u.val) (mem_univ v.val) e he

private theorem face_frontier_drawn (d : PlaneEmbedding G univ) {q : Set ℂ} (hq : q ∈ d.faces) :
    frontier q ⊆ d.U := by
  intro z hz
  by_contra! h
  obtain ⟨hr, hzr⟩ := d.mem_faces_of_notMem h
  let r := connectedComponentIn (univ \ d.U) z
  obtain ⟨w, hwr, hwq⟩ := mem_closure_iff.1 (frontier_subset_closure hz) r
    (d.isOpen_of_mem_faces hr).1 hzr
  have he := d.eq_of_mem_faces hq hr hwq hwr
  exact hz.2 ((d.isOpen_of_mem_faces hq).1.interior_eq.symm ▸ (he.symm ▸ hzr))

/-- Once the centre has been deleted, the closure of its cavity is exactly
the union of the closed faces incident with the centre. -/
theorem star_closure_of_deleted_face (d : PlaneEmbedding G univ) (x : V)
    (hF : d.faces.Finite) (hx : (G.neighborSet x).Nonempty) :
    ∃ p ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces, d.pt x ∈ p ∧
      (∀ q ∈ d.faces, q ⊆ p ↔ d.pt x ∈ frontier q) ∧
      (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) = closure p := by
  classical
  let R : Set V := {x}ᶜ
  let b := induced_plane_drawing d R
  obtain ⟨p, hp, hxp, _⟩ := face_at_deleted_vertex d b (fun _ => rfl) (fun _ _ _ => rfl)
    (show x ∉ R by simp [R])
  obtain ⟨hpo, hpc, hpU⟩ := b.isOpen_of_mem_faces hp
  have hU := drawn_subset d R
  have locate {z : ℂ} (hz : z ∈ p ∩ d.U) : z = d.pt x ∨
      ∃ v : V, ∃ e : G.Adj x v, z ∈ d.line x v ∧ z ≠ d.pt x ∧ z ≠ d.pt v := by
    by_cases he : z = d.pt x
    · exact Or.inl he
    right
    have kept (v : V) (hv : v ≠ x) : d.pt v ∈ b.U :=
      b.pt_mem_U (u := ⟨v, by simpa [R] using hv⟩) (mem_univ _)
    rcases hz.2 with ⟨v, _, rfl⟩ | hz'
    · exact (hpU hz.1 (kept v (fun h => he (congrArg d.pt h)))).elim
    · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hz'
      obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
      obtain ⟨e, hzuv⟩ := mem_iUnion.1 hv
      by_cases hux : u = x
      · subst u
        exact ⟨v, e, hzuv, he, fun hzv => hpU hz.1 (hzv.symm ▸ kept v e.ne.symm)⟩
      by_cases hvx : v = x
      · subst v
        exact ⟨u, e.symm, d.line_comm u x ▸ hzuv, he, fun hzu => hpU hz.1 (hzu.symm ▸ kept u e.ne)⟩
      let u' : R := ⟨u, by simpa [R] using hux⟩
      let v' : R := ⟨v, by simpa [R] using hvx⟩
      exact (hpU hz.1 (b.line_subset_U (u := u') (v := v') (mem_univ _) (mem_univ _) e hzuv)).elim
  have faceSubset {q : Set ℂ} (hq : q ∈ d.faces) {z : ℂ}
      (hz : z ∈ p) (hzc : z ∈ closure q) : q ⊆ p := by
    obtain ⟨w, hwp, hwq⟩ := mem_closure_iff.1 hzc p hpo hz
    obtain ⟨_, hqc, hqU⟩ := d.isOpen_of_mem_faces hq
    exact b.subset_face hp hqc.isPreconnected (fun _ hq hu => hqU hq (hU hu)) hwq hwp
  have hiff (q : Set ℂ) (hq : q ∈ d.faces) : q ⊆ p ↔ d.pt x ∈ frontier q := by
    constructor
    · intro hqP
      by_contra hxq
      obtain ⟨hqo, hqc, hqU⟩ := d.isOpen_of_mem_faces hq
      have hmeet : (p ∩ q).Nonempty := by
        obtain ⟨w, hw⟩ := hqc.nonempty
        exact ⟨w, hqP hw, hw⟩
      have hnot : ¬ p ⊆ q := fun h => hqU (h hxp) (d.pt_mem_U (mem_univ _))
      obtain ⟨z, ⟨hzcl, hzp⟩, hzq⟩ := not_subset.1
        (fun hs : closure q ∩ p ⊆ q => hnot (hpc.isPreconnected.subset_of_closure_inter_subset hqo hmeet hs))
      have hzf : z ∈ frontier q := ⟨hzcl, fun h => hzq (interior_subset h)⟩
      rcases locate ⟨hzp, face_frontier_drawn d hq hzf⟩ with rfl | ⟨v, e, hzL, hzx, hzv⟩
      · exact hxq hzf
      · obtain ⟨r, _, s, _, hLr, hLs, hfaces, _⟩ := d.edge_faces (mem_univ _) (mem_univ _) e
        rcases hfaces q hq z hzL hzx hzv hzcl with rfl | rfl
        · exact hxq (hLr (d.isLine x (mem_univ _) v (mem_univ _) e).left_mem)
        · exact hxq (hLs (d.isLine x (mem_univ _) v (mem_univ _) e).left_mem)
    · exact fun h => faceSubset hq hxp (frontier_subset_closure h)
  let I := {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}
  let Z : Set ℂ := ⋃ q : I, closure q.val
  let _ : Finite I := (hF.subset (fun _ h => h.1)).to_subtype
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hxpZ : d.pt x ∈ Z := by
    obtain ⟨v, e⟩ := hx
    obtain ⟨q, hq, _, _, hL, _, _, _⟩ := d.edge_faces (mem_univ _) (mem_univ _) e
    have hq' := hL (d.isLine x (mem_univ _) v (mem_univ _) e).left_mem
    exact mem_iUnion.2 ⟨⟨q, hq, hq'⟩, frontier_subset_closure hq'⟩
  have hpZ : p ⊆ Z := by
    intro z hz
    by_cases hzU : z ∈ d.U
    · rcases locate ⟨hz, hzU⟩ with rfl | ⟨v, e, hzL, -, -⟩
      · exact hxpZ
      · obtain ⟨q, hq, _, _, hL, _, _, _⟩ := d.edge_faces (mem_univ _) (mem_univ _) e
        exact mem_iUnion.2 ⟨⟨q, hq, hL (d.isLine x (mem_univ _) v (mem_univ _) e).left_mem⟩,
          frontier_subset_closure (hL hzL)⟩
    · obtain ⟨hq, hzq⟩ := d.mem_faces_of_notMem hzU
      exact mem_iUnion.2 ⟨⟨_, hq, (hiff _ hq).1 (faceSubset hq hz (subset_closure hzq))⟩, subset_closure hzq⟩
  refine ⟨p, hp, hxp, hiff, (iUnion_subset fun q : I => ?_).antisymm (closure_minimal hpZ hZc)⟩
  exact closure_mono ((hiff q.val q.2.1).2 q.2.2)

/-- A bounded cavity with a facial cycle is the strict interior of the
original vertex's closed star. -/
theorem star_disc_with_cavity_of_deleted_facial_cycle (d : PlaneEmbedding G univ) (x : V)
    (hF : d.faces.Finite) (hx : (G.neighborSet x).Nonempty)
    (hbounded : ∀ q ∈ d.faces, d.pt x ∈ frontier q → Bornology.IsBounded q)
    (hrim : ∀ p ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces, d.pt x ∈ p →
      ∃ C : List V, IsCycleList G C ∧ frontier p = d.cycleImage C) :
    ∃ C : List V, IsCycleList G C ∧
      IsClosedDisc (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) ∧
      discBd (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) =
        d.cycleImage C ∧
      inner (d.cycleImage C) ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces ∧
      d.pt x ∈ inner (d.cycleImage C) := by
  obtain ⟨p, hp, hxp, _, hstar⟩ := star_closure_of_deleted_face d x hF hx
  obtain ⟨C, hC, hfrontier⟩ := hrim p hp hxp
  let I := {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}
  let _ : Finite I := (hF.subset (fun _ h => h.1)).to_subtype
  have hbounded' : Bornology.IsBounded (⋃ q : I, closure q.val) :=
    Bornology.isBounded_iUnion.2 fun q => (hbounded q.val q.2.1 q.2.2).closure
  have hbp : Bornology.IsBounded p := ((hstar ▸ hbounded') :
    Bornology.IsBounded (closure p)).subset subset_closure
  have hO := d.isOArc_cycleImage hC (fun _ _ => mem_univ _)
  have hJ := isJordanParts hO.some
  let b := induced_plane_drawing d ({x}ᶜ : Set V)
  have heq := b.eq_inner_of_frontier hJ hp (hfrontier ▸ face_frontier_drawn b hp) hfrontier hbp
  obtain ⟨hD, hDbd⟩ := isClosedDisc_closedInner hO
  have heq' : closure p = closedInner (d.cycleImage C) := by
    rw [heq, hJ.closure_inner]
    rfl
  rw [hstar, heq']
  exact ⟨C, hC, hD, hDbd, heq ▸ hp, heq ▸ hxp⟩

/-- If the incident faces are bounded, a facial cycle of the deleted graph
in the cavity is the rim of the original vertex's closed star. -/
theorem star_disc_of_deleted_facial_cycle (d : PlaneEmbedding G univ) (x : V)
    (hF : d.faces.Finite) (hx : (G.neighborSet x).Nonempty)
    (hbounded : ∀ q ∈ d.faces, d.pt x ∈ frontier q → Bornology.IsBounded q)
    (hrim : ∀ p ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces, d.pt x ∈ p →
      ∃ C : List V, IsCycleList G C ∧ frontier p = d.cycleImage C) :
    ∃ C : List V, IsCycleList G C ∧
      IsClosedDisc (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) ∧
      discBd (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) =
        d.cycleImage C := by
  obtain ⟨C, hC, hD, hbd, _, _⟩ := star_disc_with_cavity_of_deleted_facial_cycle d x hF hx hbounded hrim
  exact ⟨C, hC, hD, hbd⟩

end Paper2.HighTangle
