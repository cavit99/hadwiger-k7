module

public import Paper2.HighTangle.ShortStarAssembly
import Paper2.HighTangle.StarFanBypass

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}

/-- The stars at a fixed centre in a fixed drawing have the same vertex set.
Their facial cycles trace the same frontiers regardless of which enumeration
or cyclic orientation was chosen. -/
theorem ShortClosedStar.vertices_eq {d : PlaneEmbedding F univ} {x : W}
    (S R : ShortClosedStar d x) : S.vertices = R.vertices := by
  have onFace (A : ShortClosedStar d x) (i : Fin 5) (v : W) :
      v ∈ (A.cycle i).support ↔ d.pt v ∈ frontier (A.face i).val := by
    rw [A.boundary i, pt_mem_cycleImage_iff d _ (A.simpleCycle i)]
    refine ⟨fun h => ?_, List.mem_of_mem_dropLast⟩
    rw [← (A.cycle i).dropLast_support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact h
    · rw [← (A.cycle i).support_dropLast (A.simpleCycle i).not_nil]
      exact (A.cycle i).dropLast.start_mem_support
  have incl (A B : ShortClosedStar d x) : A.vertices ⊆ B.vertices := by
    rintro v (hv | hv | hv)
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      let j := B.face.symm (A.face i)
      have hj : (B.face j).val = (A.face i).val := congrArg Subtype.val (B.face.apply_symm_apply _)
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨j, (onFace B j v).2 (hj.symm ▸ (onFace A i v).1 hi)⟩))
  exact le_antisymm (incl S R) (incl R S)

/-- The boundary of the star is carried by its five literal facial
cycles, so each rim vertex belongs to the closed star. -/
theorem ShortClosedStar.rim_subset_vertices {d : PlaneEmbedding F univ} {x : W}
    (S : ShortClosedStar d x) : {v | v ∈ S.rim} ⊆ S.vertices := by
  let Δ := ⋃ i, closure (S.face i).val
  intro v hv
  have hvR : d.pt v ∈ d.cycleImage S.rim := by
    obtain ⟨_, C, hC, h⟩ := cycle_walk_of_list S.rim_cycle
    rw [← h] at hv ⊢
    exact (pt_mem_cycleImage_iff d C hC v).2 hv
  have hvB : d.pt v ∈ discBd Δ := S.rim_boundary.symm ▸ hvR
  obtain ⟨i, hi⟩ := mem_iUnion.1 (discBd_subset Δ hvB)
  have hOut : d.pt v ∉ (S.face i).val := by
    intro hi'
    have hfopen := (d.isOpen_of_mem_faces (S.face i).2.1).1
    have hiΔ : (S.face i).val ⊆ Δ := subset_closure.trans (subset_iUnion (fun j => closure (S.face j).val) i)
    have hvΔ : d.pt v ∈ interior Δ := hfopen.subset_interior_iff.2 hiΔ hi'
    rw [← subBd_eq_discBd_complex S.disc, GraphMinor.Surface.subBd_eq_frontier] at hvB
    exact hvB.2 hvΔ
  have hFront : d.pt v ∈ frontier (S.face i).val :=
    ⟨hi, fun h => hOut (interior_subset h)⟩
  rw [S.boundary i, pt_mem_cycleImage_iff d _ (S.simpleCycle i)] at hFront
  exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, List.mem_of_mem_dropLast hFront⟩))

/-- Clean guarded grids supply the deletion-robust premise of Lemma 4.7,
while retaining the cavity of each selected star in the original drawing. -/
theorem pack_short_stars_from_guarded_grids (lt : LT2019_3_5) (a j u : ℕ) :
    ∃ h : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      (_ : IsSevenConnected G) (_ : ¬ HasK7Minor G) (_ : FMW2013_9)
      {R : Set V} (d : PlaneEmbedding (G.induce R) univ) (_ : (G.induce R).Connected)
      (A Sep : Finset V) (_ : Disjoint (A : Set V) R)
      (_ : ∀ x ∈ R, ∀ y ∉ R ∪ (A : Set V), G.Adj x y → x ∈ Sep)
      (_ : A.card ≤ a) (_ : Sep.card ≤ j) (Y : Set R)
      (_ : ∀ y ∈ Y, ∀ z ∈ A, ¬ G.Adj y.val z)
      (_ : ∀ H : Finset R, H.card ≤ h → ∃ Ω K : Set R, K ⊆ Ω ∧ K ⊆ Y ∧
        (∀ x ∈ K, (G.induce R).neighborSet x ⊆ Ω) ∧
        (∀ x ∈ Ω, ∀ z ∈ A, ¬ G.Adj z x.val) ∧ Disjoint Ω (H : Set R) ∧
        HasBrambleOn (G.induce R) K (shortStarGridWidth a j h)),
      ∃ (center : Fin u → R) (star : ∀ i, ShortClosedStar d (center i))
        (P : ∀ i, Fan (G.induce R) (center i) Y 3) (B : Finset V),
        B ⊆ A ∧ B.card = 2 ∧ (∀ i, {v ∈ (A : Set V) | G.Adj (center i).val v} = (B : Set V)) ∧
        Pairwise (fun i j => Disjoint (star i).vertices (star j).vertices) ∧
        Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) ∧
        ∀ i, inner (d.cycleImage (star i).rim) ∈
          (induced_plane_drawing d ({center i}ᶜ : Set R)).faces ∧
          d.pt (center i) ∈ inner (d.cycleImage (star i).rim) := by
  classical
  obtain ⟨h, hpack⟩ := many_fans_uniform lt a u
  refine ⟨h, ?_⟩
  intro V _ G hc hfree fmw R d hconn A Sep hA hout ha hj Y hY guard
  let X : Set R := {x | {v ∈ (A : Set V) | G.Adj x.val v}.ncard = 2 ∧
    ∃ S : ShortClosedStar d x, inner (d.cycleImage S.rim) ∈
      (induced_plane_drawing d ({x}ᶜ : Set R)).faces ∧ d.pt x ∈ inner (d.cycleImage S.rim)}
  let star (x : X) := (x.2.2).choose
  have apart : Disjoint X Y := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have he : {v ∈ (A : Set V) | G.Adj x.val v} = ∅ :=
      eq_empty_iff_forall_notMem.2 (fun v hv => hY _ hy _ hv.1 hv.2)
    have h := hx.1
    change {v ∈ (A : Set V) | G.Adj x.val v}.ncard = 2 at h
    rw [he, ncard_empty] at h
    omega
  have robust (Z : Set R) (hZ : Z.ncard ≤ h) :
      ∃ x : X, ∃ P : Fan (G.induce R) x.val Y 4,
        Disjoint (star x).vertices Z ∧ Disjoint P.vertices Z := by
    let H := (Set.toFinite Z).toFinset
    have he : (H : Set R) = Z := (Set.toFinite Z).coe_toFinset
    have hH : H.card ≤ h := by rwa [← ncard_coe_finset, he]
    obtain ⟨Ω, K, hKΩ, hKY, hΩ, hclean, hHd, hgrid⟩ := guard H hH
    obtain ⟨x, hlabel, S, hS, hf, hx, P, hP⟩ := short_star_from_clean_guard_bramble
      hc hfree fmw d hconn A Sep hA hout a j h ha hj H hH hKΩ hKY hΩ hclean hHd hgrid
    let c : X := ⟨x, hlabel, S, hf, hx⟩
    rw [he] at hS hP
    exact ⟨c, P, ((star c).vertices_eq S).symm ▸ hS, hP⟩
  obtain ⟨center, P, B, hsub, hcard, hlabel, hstar, hfan⟩ :=
    hpack (G := G) A ha d (⟨Subtype.val, Subtype.val_injective⟩ : R ↪ V) Y X star
      apart (fun x => x.2.1) robust
  exact ⟨fun i => (center i).val, fun i => star (center i), P, B, hsub, hcard, hlabel, hstar, hfan,
    fun i => (center i).2.2.choose_spec⟩

end Paper2.HighTangle
