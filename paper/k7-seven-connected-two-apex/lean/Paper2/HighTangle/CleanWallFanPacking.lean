module

public import Paper2.HighTangle.ShortStarPacking
public import Paper2.HighTangle.CleanDiscGuardGrid
public import Paper2.HighTangle.CleanDiscGuardAvoid
public import Paper2.HighTangle.CleanDiscPlane
import GraphMinor.GM11.Section4c

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph Topology

variable {V : Type} {G : SimpleGraph V}

/-- Transfer an induced plane drawing to a subset written in host labels. -/
private def host_induced_plane_drawing {R W : Set V} (inc : R ⊆ W)
    (d : PlaneEmbedding (G.induce W) univ) : PlaneEmbedding (G.induce R) univ where
  pt v := d.pt ⟨v.val, inc v.2⟩
  line u v := d.line ⟨u.val, inc u.2⟩ ⟨v.val, inc v.2⟩
  finite := by
    let _ : Finite W := finite_univ_iff.1 d.finite
    exact finite_univ_iff.2 (Finite.of_injective (fun v : R => (⟨v.val, inc v.2⟩ : W))
      (fun _ _ e => Subtype.ext (congrArg (fun w : W => w.val) e)))
  injOn := fun u _ v _ e => Subtype.ext (congrArg (fun w : W => w.val)
    (d.injOn (mem_univ (⟨u.val, inc u.2⟩ : W)) (mem_univ (⟨v.val, inc v.2⟩ : W)) e))
  line_comm := fun _ _ => d.line_comm _ _
  isLine := fun u _ v _ e => d.isLine ⟨u.val, inc u.2⟩ (mem_univ _) ⟨v.val, inc v.2⟩ (mem_univ _) e
  inter := by
    intro u _ v _ w _ z _ e e' hne y hy
    let f (u : R) : W := ⟨u.val, inc u.2⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun w : W => w.val) he)
    obtain ⟨a, ⟨ha, ha'⟩, hya⟩ := d.inter (f u) (mem_univ _) (f v) (mem_univ _)
      (f w) (mem_univ _) (f z) (mem_univ _) e e'
      (fun he => hne (Sym2.map.injective hf he)) hy
    have hR : a.val ∈ R := ha.elim
      (fun h => (congrArg (fun w : W => w.val) h).symm ▸ u.2)
      (fun h => (congrArg (fun w : W => w.val) h).symm ▸ v.2)
    exact ⟨⟨a.val, hR⟩, ⟨ha.imp (fun h => Subtype.ext (congrArg (fun w : W => w.val) h))
      (fun h => Subtype.ext (congrArg (fun w : W => w.val) h)),
      ha'.imp (fun h => Subtype.ext (congrArg (fun w : W => w.val) h))
        (fun h => Subtype.ext (congrArg (fun w : W => w.val) h))⟩, hya⟩
  avoid := fun u _ v _ e w _ he =>
    (d.avoid ⟨u.val, inc u.2⟩ (mem_univ _) ⟨v.val, inc v.2⟩ (mem_univ _) e
      ⟨w.val, inc w.2⟩ (mem_univ _) he).imp
        (fun h => Subtype.ext (congrArg (fun w : W => w.val) h))
        (fun h => Subtype.ext (congrArg (fun w : W => w.val) h))

attribute [local instance] wallVertexOrder

variable {a₁ u₁ : ℕ}

/-- The first twenty working circles can serve as buffers. A star centred
at a vertex with an apex neighbour stays outside the first enclosed working
disc after the buffers. -/
theorem SphericalCut.CleanWallSystem.star_avoids_working_disc {n b₁ order b rings guards width : ℕ}
    {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
    {cut : SphericalCut T A₀ a₁ u₁ b₁ order} {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (S : cut.CleanWallSystem C rings guards width) (hrings : 20 ≤ rings)
    {R : Set (Fin n)} (inc : R ⊆ cut.vertices) {d : PlaneEmbedding (G.induce R) univ} {x : R}
    (star : ShortClosedStar d x) (hlabel : ∃ a ∈ cut.apices, G.Adj x.val a) :
    Disjoint star.vertices {v : R | cut.drawing.vertexPoint ⟨v.val, inc v.2⟩ ∈
      (S.workingDisc ⟨20, by omega⟩).disc} := by
  let f (v : R) : cut.vertices := ⟨v.val, inc v.2⟩
  let loc (v : R) := cut.drawing.vertexPoint (f v)
  let idx (i : Fin 17) : Fin (rings + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
  let B (i : Fin 17) := S.workingDisc (idx i)
  let ring (i : Fin 17) := loc ⁻¹' frontier (B i).disc
  let inside (i : Fin 17) := loc ⁻¹' interior (B i).disc
  let D := cut.coreDrawing.restrictDrawing C.subdrawing
  have apart : Pairwise (fun i j => Disjoint (ring i) (ring j)) := by
    have earlier (i j : Fin 17) (hij : i < j) : Disjoint (ring i) (ring j) := by
      have hij' : idx i < idx j := by change i.val + 1 < j.val + 1; exact Nat.add_lt_add_right hij 1
      refine Set.disjoint_left.2 fun v hi hj => ?_
      have hv : loc v ∈ (B j).disc := (B j).isClosedDisc.isClosed.frontier_subset hj
      exact (show loc v ∈ frontier (B i).disc from hi).2 (S.ordered hij' hv)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact earlier i j h
    · exact (earlier j i h).symm
  have guards (i : Fin 17) : Paper2.HighTangle.boundary (G.induce R) (inside i) ⊆ ring i := by
    rintro v ⟨hv, w, hw, e⟩
    have hJ : (S.subdivision.drawnWalk D (B i).circuit).IsSubdrawing cut.drawing.drawing :=
      (GM11.walkDrawing_isSubdrawing D.drawing (D.walk (S.subdivision.liftWalk (B i).circuit))).trans
        (C.subdrawing.trans cut.core_isSubdrawing)
    have hvB : loc v ∈ (B i).disc := by
      by_contra hn
      exact cut.drawing.no_adj_across_frontier hJ (B i).isClosedDisc.isClosed (B i).frontier_eq hw hn e.symm
    exact ⟨subset_closure hvB, hv⟩
  have outside (i : Fin 17) : x ∉ inside i := by
    intro hx
    obtain ⟨a, ha, he⟩ := hlabel
    have hi : (0 : Fin (rings + 1)) < idx i := by change 0 < i.val + 1; omega
    exact S.unlabelled (f x) (S.ordered hi (interior_subset hx)) a ha he
  exact star.avoids_buffers (by decide) ring inside apart guards outside (fun i => by
    intro v hv
    have hi : idx i < (⟨20, by omega⟩ : Fin (rings + 1)) := by
      change i.val + 1 < 20
      have := i.isLt
      omega
    exact S.ordered hi hv)

/-- Packed fans and star cavities on the literal wall component, with a
chart retaining the original spherical vertex and edge positions. -/
abbrev SphericalCut.HasPackedWallFans {n b₁ order b rings guards width : ℕ}
    {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
    (cut : SphericalCut T A₀ a₁ u₁ b₁ order) {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (S : cut.CleanWallSystem C rings guards width) (u : ℕ) : Prop :=
      ∃ (R : Set (Fin n)) (inc : R ⊆ cut.vertices) (d : PlaneEmbedding (G.induce R) univ)
        (chart : ℂ → SphereSpace),
        cut.coreVertices ⊆ R ∧ IsOpenEmbedding chart ∧ (S.workingDisc 0).disc ⊆ range chart ∧
        cut.drawing.drawing.U ⊆ range chart ∧
        (∀ v : R, chart (d.pt v) = cut.drawing.vertexPoint ⟨v.val, inc v.2⟩) ∧
        (∀ x y : R, ∀ e : (G.induce R).Adj x y, d.line x y = chart ⁻¹'
          closure (cut.drawing.edge ⟨s(⟨x.val, inc x.2⟩, ⟨y.val, inc y.2⟩), e⟩).val) ∧
        let Y : Set R := {v | cut.drawing.vertexPoint ⟨v.val, inc v.2⟩ ∈
          interior (S.workingDisc (Fin.last rings)).disc}
        ∃ (center : Fin u → R) (star : ∀ i, ShortClosedStar d (center i))
          (P : ∀ i, Fan (G.induce R) (center i) Y 3) (B : Finset (Fin n)),
          (B : Set (Fin n)) ⊆ cut.apices ∧ B.card = 2 ∧
          (∀ i, {v ∈ cut.apices | G.Adj (center i).val v} = (B : Set (Fin n))) ∧
          Pairwise (fun i j => Disjoint (star i).vertices (star j).vertices) ∧
          Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) ∧
          ∀ i, inner (d.cycleImage (star i).rim) ∈
            (induced_plane_drawing d ({center i}ᶜ : Set R)).faces ∧
            d.pt (center i) ∈ inner (d.cycleImage (star i).rim)

set_option maxHeartbeats 1000000 in
/-- Lemmas 4.6 and 4.7, applied to the literal guarded grids. -/
theorem SphericalCut.pack_clean_wall_fans (lt : LT2019_3_5) (fmw : FMW2013_9) (u : ℕ) :
    ∃ h : ℕ, ∀ {n b₁ order b rings : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
      (cut : SphericalCut T A₀ a₁ u₁ b₁ order) {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
      (S : cut.CleanWallSystem C rings (h + 1) (shortStarGridWidth a₁ u₁ h)),
      IsSevenConnected G → ¬ HasK7Minor G → cut.HasPackedWallFans S u := by
  classical
  obtain ⟨h, pack⟩ := pack_short_stars_from_guarded_grids lt a₁ u₁ u
  refine ⟨h, ?_⟩
  intro n b₁ order b rings G T A₀ cut C S hc hfree
  obtain ⟨R, P, hcore, hR, hcR, _, hP, hout⟩ := cut.connected_core_component
  let A := (Set.toFinite cut.apices).toFinset
  let Sep := (Set.toFinite P).toFinset
  have hA : (A : Set (Fin n)) = cut.apices := (Set.toFinite cut.apices).coe_toFinset
  have hSep : (Sep : Set (Fin n)) = P := (Set.toFinite P).coe_toFinset
  have ha : A.card ≤ a₁ := by
    rw [← ncard_coe_finset, hA]
    exact cut.apex_bound
  have hu : Sep.card ≤ u₁ := by rwa [← ncard_coe_finset, hSep]
  let D := cut.coreDrawing.restrictDrawing C.subdrawing
  let E := S.workingDisc 0
  have hExterior : E.discᶜ.Nonempty := by
    by_contra hn
    have eq : E.disc = univ := univ_subset_iff.1 (fun z _ => by
      by_contra hz
      exact hn ⟨z, hz⟩)
    have hx := S.subdivision.drawnWalk_mem_of_mem_support D E.circuit E.circuit.start_mem_support
    rw [← E.frontier_eq, eq, frontier_univ] at hx
    exact hx
  obtain ⟨p, hp, hpD⟩ := GM11.exists_notMem_U (Γ := cut.drawing.drawing) sphereSpace_isClosedSurface
    E.isClosedDisc.isClosed.isOpen_compl hExterior
  obtain ⟨chart, hchart, hrange⟩ := exists_plane_chart_omitting sphereSpace_isSphere p
  have inRange {Z : Set SphereSpace} (hpZ : p ∉ Z) : Z ⊆ range chart := by
    rw [hrange]
    intro x hx he
    exact hpZ ((mem_singleton_iff.1 he) ▸ hx)
  obtain ⟨d', hpt, hline⟩ := cut.drawing.plane_embedding_in_chart chart hchart.isEmbedding (inRange hpD)
  let d := host_induced_plane_drawing hR d'
  let loc (v : R) := cut.drawing.vertexPoint ⟨v.val, hR v.2⟩
  let Y : Set R := {v | loc v ∈ interior (S.workingDisc (Fin.last rings)).disc}
  have hWorking : (S.workingDisc (Fin.last rings)).disc ⊆ E.disc := by
    rcases (show (0 : Fin (rings + 1)) ≤ Fin.last rings from Fin.zero_le _).lt_or_eq with hlt | he
    · exact (S.ordered hlt).trans interior_subset
    · exact he ▸ Subset.rfl
  have hY (v : R) (hv : v ∈ Y) (z : Fin n) (hz : z ∈ A) : ¬ G.Adj v.val z :=
    S.unlabelled ⟨v.val, hR v.2⟩ (interior_mono hWorking hv) z (hA ▸ hz)
  have guard (H : Finset R) (hH : H.card ≤ h) : ∃ Ω K : Set R, K ⊆ Ω ∧ K ⊆ Y ∧
      (∀ x ∈ K, (G.induce R).neighborSet x ⊆ Ω) ∧
      (∀ x ∈ Ω, ∀ z ∈ A, ¬ G.Adj z x.val) ∧ Disjoint Ω (H : Set R) ∧
      HasBrambleOn (G.induce R) K (shortStarGridWidth a₁ u₁ h) := by
    let f : R ↪ cut.vertices := ⟨fun v => ⟨v.val, hR v.2⟩,
      fun _ _ e => Subtype.ext (congrArg (fun v : cut.vertices => v.val) e)⟩
    let H' := H.map f
    obtain ⟨i, hi, _⟩ := S.guard_avoiding H' (by simpa [H'] using Nat.lt_succ_of_le hH)
    let B := S.guardDisc i
    let Ω : Set R := {v | loc v ∈ B.disc}
    let K : Set R := {v | loc v ∈ interior B.disc}
    have hKΩ : K ⊆ Ω := by
      intro x hx
      change loc x ∈ B.disc
      exact interior_subset (show loc x ∈ interior B.disc from hx)
    have hΩY : Ω ⊆ Y := fun _ hx => S.guardInside (Fin.last rings) i hx
    have hKY : K ⊆ Y := hKΩ.trans hΩY
    have hJ : (S.subdivision.drawnWalk D B.circuit).IsSubdrawing cut.drawing.drawing :=
      (GM11.walkDrawing_isSubdrawing D.drawing (D.walk (S.subdivision.liftWalk B.circuit))).trans
        (C.subdrawing.trans cut.core_isSubdrawing)
    have hneighbour (x : R) (hx : x ∈ K) : (G.induce R).neighborSet x ⊆ Ω := by
      intro y he
      by_contra hy
      exact cut.drawing.no_adj_across_frontier hJ B.isClosedDisc.isClosed B.frontier_eq hx hy he
    have hH' : Disjoint Ω (H : Set R) := Set.disjoint_left.2
      (fun x hx hxH => hi (f x) (Finset.mem_map.2 ⟨x, hxH, rfl⟩) hx)
    obtain ⟨M⟩ := S.guard_grid_minor i
    let K₀ := {v | D.vertexPoint v ∈ interior B.disc}
    let f₀ (x : K₀) : R := ⟨x.val.val.val, hcore x.val.val.2⟩
    have hf₀ : Function.Injective f₀ := fun _ _ e =>
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : R => x.val) e)))
    let F₀ : ((cut.coreDrawing.restrictGraph C.drawing).induce K₀) →g (G.induce R) :=
      ⟨f₀, fun e => cut.core_literal e.1⟩
    have hfK (x : K₀) : f₀ x ∈ K := by
      change cut.drawing.vertexPoint ⟨x.val.val.val, hR (hcore x.val.val.2)⟩ ∈ interior B.disc
      have he : cut.drawing.vertexPoint ⟨x.val.val.val, hR (hcore x.val.val.2)⟩ = D.vertexPoint x.val :=
        cut.same_vertex x.val.val
      exact he.symm ▸ x.2
    let N := M.comp (MinorModel.ofHom F₀ hf₀)
    have hbags : ∀ v, N.bag v ⊆ K := by
      rintro v x ⟨y, _, he⟩
      have eq : x = f₀ y := he
      exact eq.symm ▸ hfK y
    refine ⟨Ω, K, hKΩ, hKY, hneighbour, fun x hx z hz he => hY x (hΩY hx) z hz he.symm,
      hH', bramble_on_square_grid_minor (show 0 < shortStarGridWidth a₁ u₁ h from Nat.zero_lt_succ _) K N hbags⟩
  have outside : ∀ x ∈ R, ∀ y ∉ R ∪ (A : Set (Fin n)), G.Adj x y → x ∈ Sep := by
    intro x hx y hy he
    have hp := hout x hx y (by rwa [← hA]) he
    exact (show x ∈ (Sep : Set (Fin n)) from hSep.symm ▸ hp)
  obtain ⟨center, star, F, B, hB, hcard, hlabel, hstar, hfan, hCavity⟩ := pack hc hfree fmw d hcR A Sep
    (hA.symm ▸ cut.disjoint.mono_right hR) outside ha hu Y hY guard
  have hB' : (B : Set (Fin n)) ⊆ cut.apices := fun z hz => hA ▸ (show z ∈ (A : Set (Fin n)) from hB hz)
  refine ⟨R, hR, d, chart, hcore, hchart, inRange hp, inRange hpD, fun v => hpt ⟨v.val, hR v.2⟩,
    fun x y e => hline ⟨x.val, hR x.2⟩ ⟨y.val, hR y.2⟩ e,
    center, star, F, B, hB', hcard, ?_, hstar, hfan, hCavity⟩
  simpa only [hA] using hlabel

end Paper2.HighTangle
