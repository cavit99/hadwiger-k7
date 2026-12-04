module

public import Paper2.HighTangle.CleanDiscWalks
import GraphMinor.GM11.RadialCorners
import GraphMinor.Surface.SphereDisc
import GraphMinor.Surface.SurfacePull

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface Set Topology SimpleGraph

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

/-- A plane chart omitting exactly a prescribed point of the sphere. -/
theorem exists_plane_chart_omitting (hS : IsSphere S) (p : S) :
    ∃ j : ℂ → S, IsOpenEmbedding j ∧ range j = {p}ᶜ := by
  obtain ⟨e⟩ := hS
  obtain ⟨r, hr⟩ := exists_homeomorph_onePoint (e p)
  let E := e.trans r
  let j : ℂ → S := fun z => E.symm ((complexPlane z : EuclideanPlane) : OnePoint EuclideanPlane)
  refine ⟨j, E.symm.isOpenEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.comp complexPlane.toHomeomorph.isOpenEmbedding), ?_⟩
  have hEp : E p = OnePoint.infty := hr
  ext s
  constructor
  · rintro ⟨z, rfl⟩ h
    have he : j z = p := mem_singleton_iff.1 h
    apply OnePoint.coe_ne_infty (complexPlane z)
    exact (E.apply_symm_apply _).symm.trans ((congrArg E he).trans hEp)
  · intro hs
    have hn : E s ≠ OnePoint.infty := fun h => hs (mem_singleton_iff.2 (E.injective (h.trans hEp.symm)))
    rcases he : E s with _ | z
    · exact (hn he).elim
    · refine ⟨complexPlane.symm z, ?_⟩
      dsimp only [j]
      rw [complexPlane.apply_symm_apply]
      exact E.symm_apply_eq.mpr he.symm

/-- Pull back the given spherical embedding, retaining every vertex point and
edge line. This keeps working discs and faces in the same drawing as the
torso construction. -/
theorem SurfaceGraphDrawing.plane_embedding_in_chart [Finite V] [T2Space S] (D : SurfaceGraphDrawing S G)
    (j : ℂ → S) (hj : IsEmbedding j) (hU : D.drawing.U ⊆ range j) :
    ∃ d : HP25.PlaneEmbedding G univ, (∀ v, j (d.pt v) = D.vertexPoint v) ∧
      ∀ a b (hab : G.Adj a b), d.line a b = j ⁻¹' closure (D.edge ⟨s(a, b), hab⟩).val := by
  classical
  choose pt hpt using fun v : V => hU (D.drawing.V_subset_U (D.vertex v).property)
  let line (a b : V) := j ⁻¹' closure (D.edgePoint s(a, b))
  have hline (a b : V) (hab : G.Adj a b) :
      line a b = j ⁻¹' closure (D.edge ⟨s(a, b), hab⟩).val := by
    simp only [line, SurfaceGraphDrawing.edgePoint, dite_eq_left (G.mem_edgeSet.2 hab)]
  have havoid (a b v : V) (hab : G.Adj a b) (hv : pt v ∈ line a b) : v ∈ ({a, b} : Set V) := by
    rw [hline a b hab] at hv
    change j (pt v) ∈ closure (D.edge ⟨s(a, b), hab⟩).val at hv
    have hv' : (D.vertex v).val ∈ closure (D.edge ⟨s(a, b), hab⟩).val := hpt v ▸ hv
    exact Sym2.mem_iff.1 ((D.incident v ⟨s(a, b), hab⟩).1 hv')
  refine ⟨⟨pt, line, Set.toFinite _, ?_, ?_, ?_, ?_, ?_⟩, hpt, hline⟩
  · intro a _ b _ he
    exact D.vertexPoint_injective ((hpt a).symm.trans ((congrArg j he).trans (hpt b)))
  · intro a b
    dsimp only [line]
    rw [Sym2.eq_swap]
  · intro a _ b _ hab
    rw [hline a b hab]
    let e : G.edgeSet := ⟨s(a, b), hab⟩
    have hL := GM11.isLine_closure (D.edge e).property (D.vertexPoint_injective.ne hab.ne) (D.isLink hab).2.2.2
    have hsub := (D.drawing.closure_subset_U (D.edge e).property).trans hU
    obtain ⟨a', b', ha', hb', hJ⟩ := IsLineWithEnds.pull hj hL hsub
    rwa [hj.injective (ha'.trans (hpt a).symm), hj.injective (hb'.trans (hpt b).symm)] at hJ
  · intro a _ b _ x _ y _ hab hxy hn z hz
    set ab := D.edge ⟨s(a, b), hab⟩
    set xy := D.edge ⟨s(x, y), hxy⟩
    have hne : ab.val ≠ xy.val := fun he => hn (congrArg Subtype.val (D.edge.injective (Subtype.ext he)))
    have hzab : z ∈ j ⁻¹' closure ab.val := hline a b hab ▸ hz.1
    have hzxy : z ∈ j ⁻¹' closure xy.val := hline x y hxy ▸ hz.2
    have hjZ : j z ∈ D.drawing.V := GM11.closure_inter_subset_V ab.property xy.property hne
      ⟨hzab, hzxy⟩
    obtain ⟨v, hv⟩ := D.vertex.surjective ⟨j z, hjZ⟩
    have hz' : pt v = z := hj.injective ((hpt v).trans (congrArg Subtype.val hv))
    exact ⟨v, ⟨havoid a b v hab (hz'.symm ▸ hz.1), havoid x y v hxy (hz'.symm ▸ hz.2)⟩, hz'⟩
  · exact fun a _ b _ hab v _ hv => havoid a b v hab hv

end Paper2.HighTangle
