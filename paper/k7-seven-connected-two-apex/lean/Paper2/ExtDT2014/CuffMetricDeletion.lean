module

public import Paper2.ExtDT2014.CellularDeletion
public import GraphMinor.GM14.Defs
import GraphMinor.GM11.CitedResults
import GraphMinor.GM12.Induced
import GraphMinor.GM12.MetricRadial
import GraphMinor.GM12.Section4PathFacts
import GraphMinor.GM12.Section710
import GraphMinor.GM15.Section4

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM14 GraphMinor.Surface
open GraphMinor.Hypergraph


variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]

/-- An edge and a face that share an incident vertex are at distance at most three. -/
theorem face_edge_distance_le_three {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hS : IsClosedSurface S) (hm : HasTangleMetric H θ T d)
    {r e : Set S} (hr : r ∈ H.R) (he : e ∈ H.E)
    {v : S} (hv : v ∈ H.V) (hvr : v ∈ closure r) (hve : v ∈ closure e) :
    d r e ≤ 3 := by
  have h91 := GM11.gm15_theorem_9_1 H θ T d hS inferInstance hm
  have hrA : r ∈ H.A := Or.inr hr
  have heA : e ∈ H.A := Or.inl (Or.inr he)
  have hvA : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hv, rfl⟩)
  have htri := h91.2.2.2.2.1 r hrA {v} hvA e heA
  rw [h91.2.2.2.1 r hrA {v} hvA] at htri
  have hrbound := h91.2.2.2.2.2.1 ⟨e, he⟩ v hv r hr hvr
  have hebound := h91.2.2.2.2.2.2 v hv e he hve
  omega

omit [T2Space S] [ConnectedSpace S] in
/-- If a subdrawing retains all vertices, every old atom is contained in
an atom of the subdrawing. A deleted edge lies in a region. -/
private theorem exists_containing_atom_of_vertex_preserving_subdrawing {H J : Drawing S}
    (hJ : J.IsSubdrawing H) (hV : J.V = H.V) {a : Set S} (ha : a ∈ H.A) :
    ∃ b ∈ J.A, a ⊆ b := by
  rcases ha with (⟨v, hv, rfl⟩ | he) | hr
  · exact ⟨{v}, Or.inl (Or.inl ⟨v, hV.symm ▸ hv, rfl⟩), subset_rfl⟩
  · by_cases heJ : a ∈ J.E
    · exact ⟨a, Or.inl (Or.inr heJ), subset_rfl⟩
    have hd : Disjoint a J.U := by
      refine disjoint_left.mpr ?_
      intro x hxa hxJ
      have hnx : x ∉ J.V := fun h => (he.2.1 hxa).2 (hV ▸ h)
      obtain ⟨e, heJ', hxe⟩ := J.exists_edge_of_mem hxJ hnx
      exact heJ (H.edge_eq_of_mem he (hJ.2 heJ') hxa hxe ▸ heJ')
    obtain ⟨x, hx⟩ := he.1
    obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem (disjoint_left.mp hd hx)
    exact ⟨r, Or.inr hr, subset_region hr he.2.2.1.isConnected.isPreconnected hd hx hxr⟩
  · obtain ⟨r, hr, hsub⟩ := region_containing_old_region hJ hr
    exact ⟨r, Or.inr hr, hsub⟩

/-- Apply Graph Minors XII (7.10) once to each cuff's deleted edge set.
The radius-three test uses only the initial metric. The resulting tangle
has order θ − 14 n, with the original separation orientations and both
metric bounds on the atoms that contain the original atoms. -/
theorem exists_metric_after_cuff_edge_deletions
    (hS : IsClosedSurface S) (H : ℕ → Drawing S) (r : ℕ → Set S) {n θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hm : HasTangleMetric (H 0) θ T d)
    (hθ : 14 * n + 1 ≤ θ)
    (hSub : ∀ i < n, (H (i + 1)).IsSubdrawing (H i))
    (hV : ∀ i ≤ n, (H i).V = (H 0).V)
    (hCell : ∀ i ≤ n, (PaintingOrDrawing.drawing (H i)).IsTwoCell)
    (hr : ∀ i < n, r i ∈ (H 0).R)
    (hInc : ∀ i < n, ∀ e ∈ (H i).E \ (H (i + 1)).E,
      ∃ v ∈ (H 0).V, v ∈ closure (r i) ∧ v ∈ closure e) :
    ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
      HasTangleMetric (H n) (θ - 14 * n) T' d' ∧
      (∀ A B : Hypergraph S (Set S), (A, B) ∈ T → separationOrder A B < θ - 14 * n →
        (A ∩ (H n).toHypergraph, B ∩ (H n).toHypergraph) ∈ T') ∧
      (∀ a ∈ (H 0).A, ∀ b ∈ (H 0).A, ∀ a' ∈ (H n).A, ∀ b' ∈ (H n).A,
        a ⊆ a' → b ⊆ b' → d a b - 14 * n ≤ d' a' b' ∧ d' a' b' ≤ d a b) := by
  have sub₀ : ∀ i ≤ n, (H i).IsSubdrawing (H 0) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨subset_rfl, subset_rfl⟩
    | succ i ih =>
      intro hi
      exact (hSub i (by omega)).trans (ih (by omega))
  have main : ∀ i ≤ n,
      ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
        HasTangleMetric (H i) (θ - 14 * i) T' d' ∧
        (∀ A B : Hypergraph S (Set S), (A, B) ∈ T → separationOrder A B < θ - 14 * i →
          (A ∩ (H i).toHypergraph, B ∩ (H i).toHypergraph) ∈ T') ∧
        (∀ a ∈ (H 0).A, ∀ b ∈ (H 0).A, ∀ a' ∈ (H i).A, ∀ b' ∈ (H i).A,
          a ⊆ a' → b ⊆ b' → d a b - 14 * i ≤ d' a' b' ∧ d' a' b' ≤ d a b) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨T, d, by simpa, ?_, ?_⟩
      · intro A B hAB _
        have hsep := hm.1.2.1.isSeparation hAB
        rwa [GM12.inter_eq_left_of_le hsep.left_le, GM12.inter_eq_left_of_le hsep.right_le]
      · intro a ha b hb a' ha' b' hb' haa' hbb'
        obtain ⟨x, hx⟩ := GM15.atom_nonempty ha
        obtain ⟨y, hy⟩ := GM15.atom_nonempty hb
        rw [← GM15.atom_eq_of_mem ha ha' hx (haa' hx), ← GM15.atom_eq_of_mem hb hb' hy (hbb' hy)]
        simp
    | succ i ih =>
      intro hi
      obtain ⟨Ti, di, hMi, hConfi, hDisti⟩ := ih (by omega)
      have hstep := hSub i (by omega)
      have hsub := sub₀ i (by omega)
      have hri := hr i (by omega)
      obtain ⟨ri, hriR, hrir⟩ := region_containing_old_region hsub hri
      have hlocal : ∀ e ∈ (H i).E \ (H (i + 1)).E, di ri e ≤ 3 := by
        intro e he
        obtain ⟨v, hv, hvr, hve⟩ := hInc i (by omega) e he
        have he₀ := hsub.2 he.1
        have hdi := (hDisti (r i) (Or.inr hri) e (Or.inl (Or.inr he₀)) ri (Or.inr hriR)
          e (Or.inl (Or.inr he.1)) hrir subset_rfl).2
        exact hdi.trans (face_edge_distance_le_three hS hm hri he₀ hv hvr hve)
      obtain ⟨T', d', ⟨hM', hConf', hDist'⟩, _⟩ :=
        GM12.theorem_7_10_proof hS (k := 3) (by omega) hMi (Or.inr hriR)
          hstep (hCell (i + 1) hi) hlocal (fun _ => by omega)
      have heq : θ - 14 * i - 4 * 3 - 2 = θ - 14 * (i + 1) := by omega
      refine ⟨T', d', heq ▸ hM', ?_, ?_⟩
      · intro A B hAB hord
        have hABi := hConfi A B hAB (by omega)
        have hord' := GM12.separationOrder_inter_subgraph_le A B (H i).toHypergraph
        have hRes := hConf' _ _ hABi (by omega)
        have hle := GM12.subdrawing_toHypergraph_le hstep
        have hEqInter : (H i).toHypergraph ∩ (H (i + 1)).toHypergraph =
            (H (i + 1)).toHypergraph := by
          rw [GM10.inter_comm, GM12.inter_eq_left_of_le hle]
        simpa only [GM10.inter_assoc, hEqInter] using hRes
      · intro a ha b hb a' ha' b' hb' haa' hbb'
        have hVstep : (H (i + 1)).V = (H i).V := (hV (i + 1) hi).trans (hV i (by omega)).symm
        have hatom {x x' : Set S} (hx : x ∈ (H 0).A) (hx' : x' ∈ (H (i + 1)).A) (hxx' : x ⊆ x') :
            ∃ y ∈ (H i).A, x ⊆ y ∧ y ⊆ x' := by
          obtain ⟨y, hy, hxy⟩ := exists_containing_atom_of_vertex_preserving_subdrawing
            hsub (hV i (by omega)) hx
          obtain ⟨y', hy', hyy'⟩ := exists_containing_atom_of_vertex_preserving_subdrawing hstep hVstep hy
          obtain ⟨w, hw⟩ := GM15.atom_nonempty hx
          have hyx := GM15.atom_eq_of_mem hy' hx' (hyy' (hxy hw)) (hxx' hw)
          exact ⟨y, hy, hxy, hyx ▸ hyy'⟩
        obtain ⟨a₀, ha₀, haa₀, ha₀a'⟩ := hatom ha ha' haa'
        obtain ⟨b₀, hb₀, hbb₀, hb₀b'⟩ := hatom hb hb' hbb'
        obtain ⟨hlo, hhi⟩ := hDisti a ha b hb a₀ ha₀ b₀ hb₀ haa₀ hbb₀
        obtain ⟨hlo', hhi'⟩ := hDist' a₀ ha₀ b₀ hb₀ a' ha' b' hb' ha₀a' hb₀b'
        exact ⟨by omega, hhi'.trans hhi⟩
  exact main n le_rfl

end Paper2.ExtDT2014
