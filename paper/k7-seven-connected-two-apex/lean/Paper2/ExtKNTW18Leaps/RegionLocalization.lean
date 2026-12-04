module

public import Paper2.ExtKNTW18Leaps.StableTransaction
public import Paper2.ExtKNTW18.Society
public import GraphMinor.GM09.Section2e
import Paper2.ExtKNTW18Leaps.ExposureContacts
import Paper2.ExtLinkages.SocietyTruncation
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section11a
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Function Topology Metric Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface GraphMinor.GM11
  Paper2.ExtKNTW18

variable {V E : Type}

/-- A region inherits society connectivity if its boundary contains the
host boundary vertices it uses and all incident edges of its interior
vertices are retained. -/
theorem region_connected_of_interior_links {S U : Society V E} {k : ℕ}
    (hc : S.IsKConnected k) (hle : U.G ≤ S.G)
    (hbar : S.Ω.bar ∩ V(U.G) ⊆ U.Ω.bar)
    (hlink : ∀ {e x y}, S.G.IsLink e x y → x ∈ V(U.G) \ U.Ω.bar → U.G.IsLink e x y) :
    U.IsKConnected k := by
  intro j hj A B hsep
  let J := V(A) ∩ V(B)
  have hx : ∃ x ∈ V(U.G), x ∉ V(B) :=
    not_subset.mp (fun h => hsep.2.2 (hsep.1.1.2.1.vertexSet_mono.antisymm h))
  obtain ⟨x, hxU, hxB⟩ := hx
  have hxA : x ∈ V(A) :=
    (show x ∈ V(A) ∪ V(B) from hsep.1.1.2.2.1.symm ▸ hxU).resolve_right hxB
  have hJ : J ⊆ V(S.G) := inter_subset_left.trans (hsep.1.1.1.trans hle).vertexSet_mono
  obtain ⟨y, hy, W, hW⟩ := OrderedLinkage.exists_walk_to_boundary hc hJ
    (hsep.2.1.trans_lt hj) (hle.vertexSet_mono hxU) (fun h => hxB h.2)
  have closed {a b : V} {e : E} (hee : S.G.IsLink e a b)
      (ha : a ∈ V(A) \ V(B)) (hb : b ∉ J) : b ∈ V(A) \ V(B) := by
    have h : U.G.IsLink e a b := hlink hee
      ⟨hsep.1.1.1.vertexSet_mono ha.1, fun hb => ha.2 (hsep.1.2 hb)⟩
    have he : e ∈ E(A) ∪ E(B) := hsep.1.1.2.2.2.1.symm ▸ h.edge_mem
    have heA := he.resolve_right (fun heB => ha.2 ((hsep.1.1.2.1.isLink_iff heB).mpr h).left_mem)
    have hbA := ((hsep.1.1.1.isLink_iff heA).mpr h).right_mem
    exact ⟨hbA, fun h => hb ⟨hbA, h⟩⟩
  have walk_closed {a b : V} (T : GraphWalk S.G a b) (ha : a ∈ V(A) \ V(B))
      (hT : ∀ w ∈ T.support, w ∉ J) : b ∈ V(A) \ V(B) := by
    induction T with
    | nil _ => exact ha
    | @cons a b c e hee T ih =>
      exact ih (closed hee ha (hT b (List.mem_cons_of_mem _ T.start_mem_support)))
        (fun w hw => hT w (List.mem_cons_of_mem _ hw))
  obtain ⟨hyA, hyB⟩ := walk_closed W ⟨hxA, hxB⟩ hW
  exact hyB (hsep.1.2 (hbar ⟨hy, hsep.1.1.1.vertexSet_mono hyA⟩))

namespace OrderedLinkage

variable {G : Graph V E} {A B : Set V} {n : ℕ} {R : OrderedLinkage G A B n}

/-- Each frame vertex belongs to an interval of regions. In the orderly
transaction, the vertices of the i-th bump belong to the two regions
incident with that bump, and the other boundary vertices each belong
to one region. The bridge condition excludes jumps across a bump. -/
structure RegionBounds (R : OrderedLinkage G A B n) where
  lower : V → Fin (n + 1)
  upper : V → Fin (n + 1)
  nonempty : ∀ x ∈ R.frame, lower x ≤ upper x
  bridge : ∀ x ∈ R.frame, ∀ y ∈ R.frame, R.Bridge x y → lower x ≤ upper y ∧ lower y ≤ upper x
  unique : ∀ x ∈ R.frame, ∀ y ∈ R.frame, ¬ R.SameClass x y →
    ∀ i j, i ∈ Icc (lower x) (upper x) → i ∈ Icc (lower y) (upper y) →
      j ∈ Icc (lower x) (upper x) → j ∈ Icc (lower y) (upper y) → i = j

variable (K : R.RegionBounds)

/-- The frame vertices on the boundary of a region. -/
def RegionBounds.rim (i : Fin (n + 1)) : Set V :=
  {x ∈ R.frame | i ∈ Icc (K.lower x) (K.upper x)}

/-- An off-frame vertex belongs to a region containing all of its
component's attachments. -/
def RegionBounds.interior (i : Fin (n + 1)) : Set V :=
  {x ∈ V(G) \ R.frame | ∀ a, R.Attaches x a → a ∈ K.rim i}

/-- The region comprises its frame rim and the attached components. -/
def RegionBounds.graph (i : Fin (n + 1)) : Graph V E :=
  G.induce (K.rim i ∪ K.interior i)

private theorem attaches_of_frame_adj {x a : V}
    (hx : x ∉ R.frame) (ha : a ∈ R.frame) (hadj : G.Adj x a) : R.Attaches x a := by
  obtain ⟨e, he⟩ := hadj
  exact ⟨ha, x, .nil he.left_mem, fun z hz => (show z = x by simpa using hz).symm ▸ hx, ⟨e, he⟩⟩

private theorem attaches_across_off_frame_edge {x y a : V}
    (hx : x ∉ R.frame) (hadj : G.Adj x y) (hy : R.Attaches y a) : R.Attaches x a := by
  obtain ⟨e, he⟩ := hadj
  obtain ⟨ha, z, W, hW, hz⟩ := hy
  refine ⟨ha, z, .cons he W, ?_, hz⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hx
  · exact hW w hw

private theorem RegionBounds.frame_link {x y : V} {e : E}
    (hx : x ∈ R.frame) (hy : y ∈ R.frame) (he : G.IsLink e x y) :
    ∃ i, x ∈ K.rim i ∧ y ∈ K.rim i := by
  by_cases hxy : x = y
  · subst y
    exact ⟨K.lower x, ⟨hx, le_rfl, K.nonempty x hx⟩, ⟨hx, le_rfl, K.nonempty x hx⟩⟩
  have hp := (isGraphPathWithEnds_singleEdgeSubgraph hxy he).mono (singleEdgeSubgraph_le G e)
  have hB : R.Bridge x y := by
    refine ⟨_, hp, fun v hv h₁ h₂ _ => ?_⟩
    rw [vertexSet_singleEdgeSubgraph_eq_pair he] at hv
    exact hv.elim h₁ h₂
  obtain ⟨h₁, h₂⟩ := K.bridge x hx y hy hB
  let i := max (K.lower x) (K.lower y)
  exact ⟨i, ⟨hx, le_max_left .., max_le (K.nonempty x hx) h₂⟩,
    ⟨hy, le_max_right .., max_le h₁ (K.nonempty y hy)⟩⟩

/-- Pairwise intersection of the attachment intervals gives a common
region. A stable pair of attachments makes that region unique. -/
theorem RegionBounds.exists_unique_interior {x : V} (hx : x ∈ V(G))
    (hs : x ∈ R.StableOutside) : ∃! i, x ∈ K.interior i := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := hs
  have hxF : x ∉ R.frame := by
    obtain ⟨_, _, W, hW, _⟩ := ha
    exact hW x W.start_mem_support
  let L := Finset.univ.filter fun i => ∃ a, R.Attaches x a ∧ K.lower a = i
  have hL : L.Nonempty := ⟨K.lower a, by
    simpa only [L, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show ∃ z, R.Attaches x z ∧ K.lower z = K.lower a from ⟨a, ha, rfl⟩)⟩
  let i := L.max' hL
  have hi : ∃ p, R.Attaches x p ∧ K.lower p = i := by
    simpa [L] using Finset.max'_mem L hL
  obtain ⟨p, hp, hp'⟩ := hi
  have hxI : x ∈ K.interior i := by
    refine ⟨⟨hx, hxF⟩, fun z hz => ⟨hz.1, ?_, ?_⟩⟩
    · refine Finset.le_max' L (K.lower z) ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, rfl⟩
    · obtain ⟨P, hP, hPF, _⟩ := R.exists_attachment_path hp hz
      exact hp' ▸ (K.bridge p hp.1 z hz.1 ⟨P, hP, hPF⟩).1
  exact ⟨i, hxI, fun j hj =>
    K.unique a ha.1 b hb.1 hab j i (hj.2 a ha).2 (hj.2 b hb).2 (hxI.2 a ha).2 (hxI.2 b hb).2⟩

private theorem RegionBounds.vertex_subset (hframe : R.frame ⊆ V(G)) (i : Fin (n + 1)) :
    V(K.graph i) ⊆ V(G) := fun _ h => h.elim (fun h => hframe h.1) (fun h => h.1.1)

/-- A region retains every edge incident with one of its interior
vertices, because an off-frame edge lies in a single component. -/
theorem RegionBounds.isLink_of_interior {i : Fin (n + 1)} {x y : V} {e : E}
    (hx : x ∈ K.interior i) (he : G.IsLink e x y) : (K.graph i).IsLink e x y := by
  refine ⟨he, Or.inr hx, ?_⟩
  by_cases hy : y ∈ R.frame
  · exact Or.inl (hx.2 y (attaches_of_frame_adj hx.1.2 hy ⟨e, he⟩))
  · exact Or.inr ⟨⟨he.right_mem, hy⟩, fun a ha =>
      hx.2 a (attaches_across_off_frame_edge hx.1.2 ⟨e, he⟩ ha)⟩

/-- A society on a region, with its rim as boundary, inherits global
society connectivity. This applies to every region of the orderly
transaction after the selected vertex or triangle edges are deleted. -/
theorem RegionBounds.region_connected {S U : Society V E} {k : ℕ}
    (hc : S.IsKConnected k) {R : OrderedLinkage S.G A B n} (K : R.RegionBounds)
    (hframe : R.frame ⊆ V(S.G)) (hbar : S.Ω.bar ⊆ R.frame) {i : Fin (n + 1)}
    (hG : U.G = K.graph i) (hΩ : U.Ω.bar = K.rim i) : U.IsKConnected k := by
  apply region_connected_of_interior_links hc (hG ▸ induce_le (K.vertex_subset hframe i))
  · intro x hx
    rw [hΩ]
    rcases (hG ▸ hx.2 : x ∈ V(K.graph i)) with hx' | hx'
    · exact hx'
    · exact (hx'.1.2 (hbar hx.1)).elim
  · intro e x y he hx
    have hv : x ∈ V(K.graph i) := hG ▸ hx.1
    have hi : x ∈ K.interior i := hv.resolve_left (fun h => hx.2 (hΩ.symm ▸ h))
    exact hG.symm ▸ K.isLink_of_interior hi he

/-- The stable regions cover the vertices and edges of the transaction
graph, and their interiors are pairwise vertex-disjoint. -/
theorem RegionBounds.covers_of_stable
    (hframe : R.frame ⊆ V(G)) (hstable : V(G) \ R.frame ⊆ R.StableOutside) :
    (⋃ i, V(K.graph i)) = V(G) ∧ (⋃ i, E(K.graph i)) = E(G) ∧
      Pairwise (fun i j => Disjoint (K.interior i) (K.interior j)) := by
  refine ⟨subset_antisymm (iUnion_subset (K.vertex_subset hframe)) ?_,
    subset_antisymm (iUnion_subset fun i => (induce_le (K.vertex_subset hframe i)).edgeSet_mono) ?_, ?_⟩
  · intro x hx
    by_cases hxF : x ∈ R.frame
    · exact mem_iUnion.mpr ⟨K.lower x, Or.inl ⟨hxF, le_rfl, K.nonempty x hxF⟩⟩
    · obtain ⟨i, hi, _⟩ := K.exists_unique_interior hx (hstable ⟨hx, hxF⟩)
      exact mem_iUnion.mpr ⟨i, Or.inr hi⟩
  · intro e he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    by_cases hx : x ∈ R.frame
    · by_cases hy : y ∈ R.frame
      · obtain ⟨i, hi, hj⟩ := K.frame_link hx hy hxy
        exact mem_iUnion.mpr ⟨i, (show (K.graph i).IsLink e x y from ⟨hxy, Or.inl hi, Or.inl hj⟩).edge_mem⟩
      · obtain ⟨i, hi, _⟩ := K.exists_unique_interior hxy.right_mem (hstable ⟨hxy.right_mem, hy⟩)
        exact mem_iUnion.mpr ⟨i, (K.isLink_of_interior hi hxy.symm).edge_mem⟩
    · obtain ⟨i, hi, _⟩ := K.exists_unique_interior hxy.left_mem (hstable ⟨hxy.left_mem, hx⟩)
      exact mem_iUnion.mpr ⟨i, (K.isLink_of_interior hi hxy).edge_mem⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨a, _, ha⟩ := K.exists_unique_interior hi.1.1 (hstable hi.1)
    exact hij ((ha i hi).trans (ha j hj).symm)

private theorem inside_interval_mono {S : Society V E} {u v p q : V}
    (h : S.Ω.IsClockwiseSeq [u, p, q, v]) :
    S.Ω.interval p q ⊆ S.Ω.interval u v :=
  (S.Ω.interval_subset_interval_right
    (S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))).trans
    (S.Ω.interval_subset_interval_left
      (S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)))

private noncomputable def boundaryGap {S : Society V E} (u v : Fin n → V) (x : V) : Fin (n + 1) := by
  classical
  let I := Finset.univ.filter fun i => x ∈ S.Ω.interval (u i) (v i)
  exact if h : I.Nonempty then (I.max' h).succ else 0

private theorem lt_boundaryGap_iff {S : Society V E} {u v : Fin n → V}
    (horder : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i, u j, v j, v i])
    (x : V) (i : Fin n) :
    i.castSucc < boundaryGap (S := S) u v x ↔ x ∈ S.Ω.interval (u i) (v i) := by
  classical
  let I := Finset.univ.filter fun j => x ∈ S.Ω.interval (u j) (v j)
  have mem_I (j : Fin n) : j ∈ I ↔ x ∈ S.Ω.interval (u j) (v j) := by simp [I]
  change i.castSucc < (if h : I.Nonempty then (I.max' h).succ else 0) ↔ _
  split
  · rename_i h
    have hm := (mem_I _).mp (Finset.max'_mem I h)
    constructor
    · intro hi
      have hil : i ≤ I.max' h := by
        change i.val < (I.max' h).val + 1 at hi
        exact Nat.lt_succ_iff.mp hi
      rcases hil.lt_or_eq with hlt | rfl
      · exact inside_interval_mono (horder _ _ hlt) hm
      · exact hm
    · intro hi
      have hl := Finset.le_max' I i ((mem_I _).mpr hi)
      change i.val < (I.max' h).val + 1
      exact Nat.lt_succ_of_le hl
  · rename_i h
    exact ⟨fun hn => (Fin.not_lt_zero _ hn).elim, fun hi => (h ⟨i, (mem_I _).mpr hi⟩).elim⟩

/-- No bypass of an ordinary bump gives the region bounds of the
transaction. A bump vertex belongs to both incident regions, while
every other boundary vertex belongs to its one boundary gap. -/
theorem exists_regionBounds_of_no_jump {S : Society V E}
    {R : OrderedLinkage S.G A B n} {P : Fin n → Graph V E} {u v : Fin n → V}
    (hbar : A ∪ B = S.Ω.bar)
    (hR : ∀ i, range (R.vertex i) = V(P i))
    (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (horder : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i, u j, v j, v i])
    (hno : ∀ (i : Fin n) (Q : Graph V E) (a b : V), IsGraphPathWithEnds S.G Q a b →
      Disjoint V(Q) V(P i) → a ∈ S.Ω.interval (v i) (u i) → b ∈ S.Ω.interval (u i) (v i) →
      False) :
    ∃ K : R.RegionBounds,
      (∀ i x, x ∈ V(P i) → K.lower x = i.castSucc ∧ K.upper x = i.succ) ∧
      (∀ x ∈ S.Ω.bar, (∀ i, x ∉ V(P i)) → K.lower x = K.upper x ∧
        ∀ i, i.castSucc < K.lower x ↔ x ∈ S.Ω.interval (u i) (v i)) := by
  classical
  let lower (x : V) : Fin (n + 1) :=
    if h : ∃ i, x ∈ V(P i) then h.choose.castSucc else boundaryGap (S := S) u v x
  let upper (x : V) : Fin (n + 1) :=
    if h : ∃ i, x ∈ V(P i) then h.choose.succ else boundaryGap (S := S) u v x
  have bump_rank (i : Fin n) {x : V} (hx : x ∈ V(P i)) :
      lower x = i.castSucc ∧ upper x = i.succ := by
    have h : ∃ j, x ∈ V(P j) := ⟨i, hx⟩
    have he : h.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) h.choose_spec hx
    simp [lower, upper, h, he]
  have classify {x : V} (hx : x ∈ R.frame) :
      (∃ i, x ∈ V(P i) ∧ lower x = i.castSucc ∧ upper x = i.succ) ∨
      (x ∈ S.Ω.bar ∧ (∀ i, x ∉ V(P i)) ∧
        lower x = boundaryGap (S := S) u v x ∧ upper x = boundaryGap (S := S) u v x) := by
    by_cases h : ∃ i, x ∈ V(P i)
    · exact Or.inl ⟨h.choose, h.choose_spec, bump_rank _ h.choose_spec⟩
    · have hbarx : x ∈ S.Ω.bar := by
        rcases hx with hx | hx
        · exact hbar ▸ hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact (h ⟨i, hR i ▸ hi⟩).elim
      exact Or.inr ⟨hbarx, fun i hi => h ⟨i, hi⟩, by simp [lower, upper, h]⟩
  have stub_from_bump {i j : Fin n} (hij : j ≠ i) {x : V} (hx : x ∈ V(P j)) :
      ∃ Q, IsGraphPathWithEnds S.G Q x (u j) ∧ Disjoint V(Q) V(P i) := by
    obtain ⟨Q, hQP, _, hQ⟩ :=
      (hp j).1.1.exists_subpath hx (hp j).1.1.left_mem
    exact ⟨Q, hQ, (hd hij).mono_left hQP.vertexSet_mono⟩
  have stub_from_boundary {i : Fin n} {x : V} (hx : x ∈ S.Ω.bar) (hxi : x ∉ V(P i)) :
      ∃ Q, IsGraphPathWithEnds S.G Q x x ∧ Disjoint V(Q) V(P i) := by
    let W : GraphWalk S.G x x := .nil (S.bar_subset hx)
    have hs : W.IsSimple := by change [x].Nodup; simp
    refine ⟨walkSubgraph W, isGraphPathWithEnds_walkSubgraph hs, ?_⟩
    rw [vertexSet_walkSubgraph]
    exact Set.disjoint_left.mpr (fun z hz hz' => hxi ((show z = x by simpa [W] using hz) ▸ hz'))
  have outer_stub (i : Fin n) {x : V} (hx : x ∈ R.frame) (hxI : upper x ≤ i.castSucc) :
      ∃ Q a, IsGraphPathWithEnds S.G Q x a ∧ Disjoint V(Q) V(P i) ∧
        a ∈ S.Ω.interval (v i) (u i) := by
    rcases classify hx with ⟨j, hxP, _, hUpper⟩ | ⟨hxB, hxP, _, hUpper⟩
    · have hji : j < i := by
        rw [hUpper] at hxI
        exact Nat.lt_of_succ_le hxI
      obtain ⟨Q, hQ, hD⟩ := stub_from_bump hji.ne hxP
      exact ⟨Q, u j, hQ, hD, S.Ω.mem_interval_rotate_right
        (S.Ω.mem_interval_of_lt (horder j i hji) (i₁ := 0) (i₂ := 1) (i₃ := 2)
          (by decide) (by decide) (by simp))⟩
    · obtain ⟨Q, hQ, hD⟩ := stub_from_boundary hxB (hxP i)
      have hu : x ≠ u i := fun e => hxP i (e.symm ▸ (hp i).1.1.left_mem)
      have hv : x ≠ v i := fun e => hxP i (e.symm ▸ (hp i).1.1.right_mem)
      have hxnot : x ∉ S.Ω.interval (u i) (v i) := fun h =>
        not_lt_of_ge hxI (hUpper.symm ▸ (lt_boundaryGap_iff horder x i).mpr h)
      exact ⟨Q, x, hQ, hD, (S.Ω.mem_interval_or_interval_swap (hp i).1.2.2.1
        (hp i).1.2.2.2 hxB (hp i).1.2.1 hu hv).resolve_left hxnot⟩
  have inner_stub (i : Fin n) {x : V} (hx : x ∈ R.frame) (hxI : i.castSucc < lower x) :
      ∃ Q a, IsGraphPathWithEnds S.G Q x a ∧ Disjoint V(Q) V(P i) ∧
        a ∈ S.Ω.interval (u i) (v i) := by
    rcases classify hx with ⟨j, hxP, hLower, _⟩ | ⟨hxB, hxP, hLower, _⟩
    · have hij : i < j := by
        rw [hLower] at hxI
        exact hxI
      obtain ⟨Q, hQ, hD⟩ := stub_from_bump hij.ne' hxP
      exact ⟨Q, u j, hQ, hD, S.Ω.mem_interval_of_lt (horder i j hij)
        (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)⟩
    · obtain ⟨Q, hQ, hD⟩ := stub_from_boundary hxB (hxP i)
      exact ⟨Q, x, hQ, hD, (lt_boundaryGap_iff horder x i).mp (hLower ▸ hxI)⟩
  have no_bridge {x y : V} (hx : x ∈ R.frame) (hy : y ∈ R.frame)
      (hB : R.Bridge x y) : lower y ≤ upper x := by
    by_contra! hlt
    let i : Fin n := ⟨(upper x).val, (Fin.lt_def.mp hlt).trans_le (Nat.le_of_lt_succ (lower y).isLt)⟩
    obtain ⟨C, a, hC, hCD, ha⟩ := outer_stub i hx (le_of_eq (Fin.ext rfl))
    obtain ⟨D, b, hD, hDD, hb⟩ := inner_stub i hy hlt
    obtain ⟨Q, hQ, hQF⟩ := hB
    have hQD : Disjoint V(Q) V(P i) := by
      refine Set.disjoint_left.mpr fun z hzQ hzP => ?_
      by_cases hzx : z = x
      · exact Set.disjoint_left.mp hCD hC.left_mem (hzx ▸ hzP)
      by_cases hzy : z = y
      · exact Set.disjoint_left.mp hDD hD.left_mem (hzy ▸ hzP)
      exact hQF z hzQ hzx hzy (Or.inr (mem_iUnion.mpr ⟨i, (hR i).symm ▸ hzP⟩))
    obtain ⟨U, hU, hUV⟩ := Society.exists_path_subset_union_of_paths hC.symm hQ
    obtain ⟨W, hW, hWV⟩ := Society.exists_path_subset_union_of_paths hU hD
    exact hno i W a b hW
      ((((hCD.union_left hQD).mono_left hUV).union_left hDD).mono_left hWV) ha hb
  refine ⟨⟨lower, upper, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases classify hx with ⟨i, _, hl, hu⟩ | ⟨_, _, hl, hu⟩
    · rw [hl, hu]
      exact Nat.le_succ i.val
    · rw [hl, hu]
  · intro x hx y hy hQ
    have hQ' : R.Bridge y x := by
      obtain ⟨Q, hQ, hi⟩ := hQ
      exact ⟨Q, hQ.symm, fun z hz hy hx => hi z hz hx hy⟩
    exact ⟨no_bridge hy hx hQ', no_bridge hx hy hQ⟩
  · intro x hx y hy hne r s hrx hry hsx hsy
    rcases classify hx with ⟨i, hxi, hil, hiu⟩ | ⟨_, _, hil, hiu⟩
    · rcases classify hy with ⟨j, hyj, hjl, hju⟩ | ⟨_, _, hjl, hju⟩
      · have hij : i ≠ j := by
          rintro rfl
          exact hne (Or.inr ⟨i, (hR i).symm ▸ hxi, (hR i).symm ▸ hyj⟩)
        have hrx' : i.val ≤ r.val ∧ r.val ≤ i.val + 1 := by simpa [hil, hiu, Fin.le_def] using hrx
        have hsx' : i.val ≤ s.val ∧ s.val ≤ i.val + 1 := by simpa [hil, hiu, Fin.le_def] using hsx
        have hry' : j.val ≤ r.val ∧ r.val ≤ j.val + 1 := by simpa [hjl, hju, Fin.le_def] using hry
        have hsy' : j.val ≤ s.val ∧ s.val ≤ j.val + 1 := by simpa [hjl, hju, Fin.le_def] using hsy
        apply Fin.ext
        have hneq : i.val ≠ j.val := fun e => hij (Fin.ext e)
        omega
      · rw [hjl, hju, mem_Icc] at hry hsy
        exact (le_antisymm hry.2 hry.1).trans (le_antisymm hsy.2 hsy.1).symm
    · rw [hil, hiu, mem_Icc] at hrx hsx
      exact (le_antisymm hrx.2 hrx.1).trans (le_antisymm hsx.2 hsx.1).symm
  · intro i x hx
    exact bump_rank i hx
  · intro x _ hx
    have h : ¬ ∃ i, x ∈ V(P i) := fun ⟨i, hi⟩ => hx i hi
    simp only [lower, upper, dite_eq_right h, true_and]
    exact lt_boundaryGap_iff horder x

end OrderedLinkage

/-- A transaction separator may be placed along a common diameter. A
cross-free 4-connected society on either side can be drawn with the
prescribed vertices matched along that diameter, and the separator
edges then fill the gaps between consecutive vertices. This is the
disc gluing argument from Graph Minors IX, Theorem 2.4, with the
separation given directly. -/
theorem rural_of_cross_free_split {S S₁ S₂ : Society V E} {P : Graph V E} {s t : V}
    (hs₀ : s ∈ S.Ω.bar) (ht₀ : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP₀ : IsGraphPathWithEnds S.G P s t)
    (hP_bar₀ : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hP_bar₂₀ : Disjoint (V(P) \ {t, s}) S.Ω.bar)
    (hsep : IsGraphSeparation (S.G.restrict (E(S.G) \ E(P))) S₁.G S₂.G)
    (hV_inter_P : V(S₁.G) ∩ V(S₂.G) = V(P))
    (hΩ₁ : S₁.Ω = splitCyclicPerm S hs₀ ht₀ hst hP₀ hP_bar₀)
    (hΩ₂ : S₂.Ω = splitCyclicPerm S ht₀ hs₀ hst.symm hP₀.symm hP_bar₂₀)
    (hc₁ : S₁.IsKConnected 4) (hc₂ : S₂.IsKConnected 4)
    (hnc₁ : ¬ ∃ X Y, S₁.IsCross X Y) (hnc₂ : ¬ ∃ X Y, S₂.IsCross X Y) :
    S.IsRuralSociety := by
  classical
  have reduction (U : Society V E) (hc : U.IsKConnected 4)
      (hnc : ¬ ∃ X Y, U.IsCross X Y) : ∃ W, IsSimpleReduction W U := by
    apply exists_isSimpleReduction U (fun i hi => hc i (by omega)) hnc
    rintro ⟨X, Y, Z, ht⟩
    obtain ⟨A, B, hsep, _⟩ := (theorem_2_3_proof U ht).resolve_left hnc
    exact hc 3 (by decide) A B hsep.1
  obtain ⟨U₀, hred₁⟩ := reduction S₁ hc₁ hnc₁
  obtain ⟨W₀, hred₂⟩ := reduction S₂ hc₂ hnc₂
  obtain ⟨L, hL⟩ := S.Ω.exists_isOrbitList_of_mem hs₀
  obtain ⟨θ, hθ⟩ := hL.exists_isValidAngle
  have hsL : s ∈ L := by rwa [← hL.2.2.1] at hs₀
  let i₀ := CyclicPerm.indexOfMem L hsL
  let θ' := shiftedAngle L θ i₀
  obtain ⟨h_st, h_span, h_W1_bounds, h_W1_mono, h_W2_bounds, h_W2_mono⟩ :=
    shiftedAngle_intervalList_props hL hθ hs₀ ht₀ hst
  let L₁ := splitList S hs₀ ht₀ hP₀
  let L₂ := splitList S ht₀ hs₀ hP₀.symm
  let θ₁ := upperSplitAngle hP₀ θ'
  let θ₂ := lowerSplitAngle hP₀ θ'
  have hL₁ : S₁.Ω.IsOrbitList L₁ := hΩ₁.symm ▸ isOrbitList_splitList S hs₀ ht₀ hst hP₀ hP_bar₀
  have hL₂ : S₂.Ω.IsOrbitList L₂ :=
    hΩ₂.symm ▸ isOrbitList_splitList S ht₀ hs₀ hst.symm hP₀.symm hP_bar₂₀
  have hθ₁ : IsValidAngle L₁ θ₁ :=
    isValidAngle_upperSplitAngle S hs₀ ht₀ hst hP₀ hP_bar₀ h_st h_W1_bounds h_W1_mono
  have hθ₂ : IsValidAngle L₂ θ₂ :=
    isValidAngle_lowerSplitAngle S hs₀ ht₀ hst hP₀ hP_bar₀ h_span h_W2_bounds h_W2_mono
  obtain ⟨ν₁, Γ₁, hν₁_inj, hν₁_bar, hU₁_ball, hU₁_sph, hν₁_eq⟩ :=
    exists_disc_drawing_of_isSimpleReduction _ _ _ hred₁ rfl L₁ hL₁ θ₁ hθ₁
  obtain ⟨ν₂, Γ₂, hν₂_inj, hν₂_bar, hU₂_ball, hU₂_sph, hν₂_eq⟩ :=
    exists_disc_drawing_of_isSimpleReduction _ _ _ hred₂ rfl L₂ hL₂ θ₂ hθ₂
  obtain ⟨hS₁_le_base, hS₂_le_base, hV_union_base, hE_union_base, hE_disj_base⟩ := hsep
  let E_P := E(P)
  have hE_union_all : (E(S.G) \ E(P)) ∪ E(P) = E(S.G) := sdiff_union_of_subset hP₀.le.edgeSet_mono
  have hE_disj_all : Disjoint (E(S.G) \ E(P)) E(P) := disjoint_sdiff_left
  have hEP_adj : ∀ e ∈ E(P), ∃ u v, S.G.IsLink e u v ∧ P.Adj u v := by
    intro e he
    obtain ⟨u, v, h⟩ := P.exists_isLink_of_mem_edgeSet he
    exact ⟨u, v, h.mono hP₀.le, ⟨e, h⟩⟩
  have hbar₁_eq : S₁.Ω.bar = S.Ω.interval s t ∪ V(P) :=
    (congrArg CyclicPerm.bar hΩ₁).trans (splitCyclicPerm_bar S hs₀ ht₀ hst hP₀ hP_bar₀)
  have hbar₂_eq : S₂.Ω.bar = S.Ω.interval t s ∪ V(P) :=
    (congrArg CyclicPerm.bar hΩ₂).trans (splitCyclicPerm_bar S ht₀ hs₀ hst.symm hP₀.symm hP_bar₂₀)
  let L_P := (pathWalkTS hP₀).support
  let m := L_P.length
  have hm : 2 ≤ m := two_le_length_support_pathWalkTS hst hP₀
  have hP_val₁ : ∀ k (hk : k < m),
      upperDiscMap m (ν₁ (L_P[k]'hk)) = (pathX m k : ℂ) := by
    intro k hk
    have hvP : L_P[k]'hk ∈ V(P) := by
      rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
    rw [hν₁_bar _ (hbar₁_eq ▸ Or.inr hvP)]
    exact upperDiscMap_exp_upperSplitAngle_of_mem_P hst hP₀ θ' hk
  have hP_val₂ : ∀ k (hk : k < m),
      lowerDiscMap m (ν₂ (L_P[k]'hk)) = (pathX m k : ℂ) := by
    intro k hk
    have hvP : L_P[k]'hk ∈ V(P) := by
      rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
    rw [hν₂_bar _ (hbar₂_eq ▸ Or.inr hvP)]
    exact lowerDiscMap_exp_lowerSplitAngle_of_mem_P hst hP₀ θ' hk
  have hP_agree : ∀ v ∈ V(P), upperDiscMap m (ν₁ v) = lowerDiscMap m (ν₂ v) := by
    intro v hvP
    have hv_LP : v ∈ L_P := by
      change v ∈ {x | x ∈ (pathWalkTS hP₀).support}
      rwa [← vertexSet_eq_support_pathWalkTS hP₀]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_LP
    rw [hP_val₁ k hk, hP_val₂ k hk]
  obtain ⟨Γ₁', hU₁', hV₁', hν₁'_eq⟩ :=
    GraphDrawing.transport Γ₁
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ₁.drawing.isClosed_U hU₁_ball)
      hν₁_eq (continuous_upperDiscMap m) (injOn_upperDiscMap hm |>.mono hU₁_ball)
  obtain ⟨Γ₂', hU₂', hV₂', hν₂'_eq⟩ :=
    GraphDrawing.transport Γ₂
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ₂.drawing.isClosed_U hU₂_ball)
      hν₂_eq (continuous_lowerDiscMap m) (injOn_lowerDiscMap hm |>.mono hU₂_ball)
  let ν_mid (v : V) : ℂ :=
    if v ∈ V(S₁.G) then upperDiscMap m (ν₁ v) else lowerDiscMap m (ν₂ v)
  have hν_mid_1 : ∀ v ∈ V(S₁.G), ν_mid v = upperDiscMap m (ν₁ v) :=
    fun v hv => by simp [ν_mid, hv]
  have hν_mid_2 : ∀ v ∈ V(S₂.G), ν_mid v = lowerDiscMap m (ν₂ v) := by
    intro v hv₂
    dsimp [ν_mid]
    split_ifs with hv₁
    · exact hP_agree v (hV_inter_P ▸ ⟨hv₁, hv₂⟩)
    · rfl
  have hν₁_in_ball : ∀ v ∈ V(S₁.G), ν₁ v ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro v hv
    have : ν₁ v ∈ Γ₁.drawing.V := by
      rw [← hν₁_eq ⟨v, hv⟩]; exact (Γ₁.iso.vertexEquiv ⟨v, hv⟩).2
    exact hU₁_ball (Γ₁.drawing.V_subset_U this)
  have hν₂_in_ball : ∀ v ∈ V(S₂.G), ν₂ v ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro v hv
    have : ν₂ v ∈ Γ₂.drawing.V := by
      rw [← hν₂_eq ⟨v, hv⟩]; exact (Γ₂.iso.vertexEquiv ⟨v, hv⟩).2
    exact hU₂_ball (Γ₂.drawing.V_subset_U this)
  have hU_inter_P :
      (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩
        (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) ⊆
        ν_mid '' V(P) := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := upperDiscMap_inter_lowerDiscMap hm hw
    have hkP : L_P[k]'hk ∈ V(P) := by
      rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
    have hk₁ : L_P[k]'hk ∈ V(S₁.G) := by
      have : V(P) ⊆ V(S₁.G) := hV_inter_P ▸ inter_subset_left
      exact this hkP
    refine ⟨L_P[k]'hk, hkP, ?_⟩
    rw [hν_mid_1 _ hk₁, hP_val₁ k hk]
  have hν_mid_inj : InjOn ν_mid V(S.G) := by
    have hV_S_eq : V(S.G) = V(S₁.G) ∪ V(S₂.G) := by
      have := hV_union_base.symm
      rwa [vertexSet_restrict] at this
    intro u hu v hv heq
    rw [hV_S_eq] at hu hv
    rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
    · rw [hν_mid_1 u hu₁, hν_mid_1 v hv₁] at heq
      exact hν₁_inj hu₁ hv₁ (injOn_upperDiscMap hm (hν₁_in_ball u hu₁) (hν₁_in_ball v hv₁) heq)
    · have hw_in : ν_mid u ∈
          (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩
            (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) := by
        refine ⟨?_, ?_⟩
        · rw [hν_mid_1 u hu₁]; exact ⟨ν₁ u, hν₁_in_ball u hu₁, rfl⟩
        · rw [heq, hν_mid_2 v hv₂]; exact ⟨ν₂ v, hν₂_in_ball v hv₂, rfl⟩
      obtain ⟨p, hpP, hp_eq⟩ := hU_inter_P hw_in
      have hp₁ : p ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hpP
      have hp₂ : p ∈ V(S₂.G) := (hV_inter_P ▸ inter_subset_right) hpP
      have hup : u = p := by
        have heq1 : upperDiscMap m (ν₁ p) = upperDiscMap m (ν₁ u) := by
          rw [← hν_mid_1 p hp₁, ← hν_mid_1 u hu₁, hp_eq]
        exact (hν₁_inj hp₁ hu₁
          (injOn_upperDiscMap hm (hν₁_in_ball p hp₁) (hν₁_in_ball u hu₁) heq1)).symm
      have hvp : v = p := by
        have heq2 : lowerDiscMap m (ν₂ p) = lowerDiscMap m (ν₂ v) := by
          rw [← hν_mid_2 p hp₂, ← hν_mid_2 v hv₂, hp_eq, heq]
        exact (hν₂_inj hp₂ hv₂
          (injOn_lowerDiscMap hm (hν₂_in_ball p hp₂) (hν₂_in_ball v hv₂) heq2)).symm
      exact hup.trans hvp.symm
    · have hw_in : ν_mid v ∈
          (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩
            (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) := by
        refine ⟨?_, ?_⟩
        · rw [hν_mid_1 v hv₁]; exact ⟨ν₁ v, hν₁_in_ball v hv₁, rfl⟩
        · rw [← heq, hν_mid_2 u hu₂]; exact ⟨ν₂ u, hν₂_in_ball u hu₂, rfl⟩
      obtain ⟨p, hpP, hp_eq⟩ := hU_inter_P hw_in
      have hp₁ : p ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hpP
      have hp₂ : p ∈ V(S₂.G) := (hV_inter_P ▸ inter_subset_right) hpP
      have hvp : v = p := by
        have heq1 : upperDiscMap m (ν₁ p) = upperDiscMap m (ν₁ v) := by
          rw [← hν_mid_1 p hp₁, ← hν_mid_1 v hv₁, hp_eq]
        exact (hν₁_inj hp₁ hv₁
          (injOn_upperDiscMap hm (hν₁_in_ball p hp₁) (hν₁_in_ball v hv₁) heq1)).symm
      have hup : u = p := by
        have heq2 : lowerDiscMap m (ν₂ p) = lowerDiscMap m (ν₂ u) := by
          rw [← hν_mid_2 p hp₂, ← hν_mid_2 u hu₂, hp_eq, ← heq]
        exact (hν₂_inj hp₂ hu₂
          (injOn_lowerDiscMap hm (hν₂_in_ball p hp₂) (hν₂_in_ball u hu₂) heq2)).symm
      exact hup.trans hvp.symm
    · rw [hν_mid_2 u hu₂, hν_mid_2 v hv₂] at heq
      exact hν₂_inj hu₂ hv₂ (injOn_lowerDiscMap hm (hν₂_in_ball u hu₂) (hν₂_in_ball v hv₂) heq)
  have hmeet_base : Γ₁'.drawing.U ∩ Γ₂'.drawing.U ⊆ ν_mid '' (V(S₁.G) ∩ V(S₂.G)) := by
    rw [hU₁', hU₂', hV_inter_P]
    exact (inter_subset_inter (image_mono hU₁_ball) (image_mono hU₂_ball)).trans hU_inter_P
  obtain ⟨Γ_base, hU_base, hν_base⟩ :=
    GraphDrawing.glue hS₁_le_base hS₂_le_base hV_union_base hE_union_base hE_disj_base
      (by rw [vertexSet_restrict]; exact hν_mid_inj) Γ₁' Γ₂'
      (fun v => (hν₁'_eq v).trans (hν_mid_1 v.1 v.2).symm)
      (fun v => (hν₂'_eq v).trans (hν_mid_2 v.1 v.2).symm)
      hmeet_base
  have hU_base_sub : Γ_base.drawing.U ⊆
      (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∪
      (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) := by
    rw [hU_base, hU₁', hU₂']
    exact union_subset_union (image_mono hU₁_ball) (image_mono hU₂_ball)
  have hEP_links : ∀ e ∈ E_P, ∃ u v : V, S.G.IsLink e u v ∧
      ∃ k : ℕ, k + 1 < m ∧ ν_mid u = (pathX m k : ℂ) ∧ ν_mid v = (pathX m (k + 1) : ℂ) := by
    intro e heP
    obtain ⟨u, v, huv_link, huv_adj⟩ := hEP_adj e heP
    obtain ⟨k, hk, hpair⟩ := exists_support_index_of_adj_pathWalkTS hP₀ huv_adj
    have hk0 : k < m := Nat.lt_trans (Nat.lt_succ_self k) hk
    have hkP0 : L_P[k]'hk0 ∈ V(P) := by
      rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk0
    have hkP1 : L_P[k + 1]'hk ∈ V(P) := by
      rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
    have hk1_0 : L_P[k]'hk0 ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hkP0
    have hk1_1 : L_P[k + 1]'hk ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hkP1
    have hval0 : ν_mid (L_P[k]'hk0) = (pathX m k : ℂ) := by
      rw [hν_mid_1 _ hk1_0, hP_val₁ k hk0]
    have hval1 : ν_mid (L_P[k + 1]'hk) = (pathX m (k + 1) : ℂ) := by
      rw [hν_mid_1 _ hk1_1, hP_val₁ (k + 1) hk]
    have hu_in : u ∈ ({L_P[k]'hk0, L_P[k + 1]'hk} : Set V) := hpair ▸ by simp
    have hv_in : v ∈ ({L_P[k]'hk0, L_P[k + 1]'hk} : Set V) := hpair ▸ by simp
    have hLP0_in : L_P[k]'hk0 ∈ ({u, v} : Set V) := by
      rw [hpair]; exact Or.inl rfl
    have hLP1_in : L_P[k + 1]'hk ∈ ({u, v} : Set V) := by
      rw [hpair]; exact Or.inr (mem_singleton _)
    have hne_LP : L_P[k]'hk0 ≠ L_P[k + 1]'hk := fun heq => by
      have := (List.Nodup.getElem_inj_iff (isSimple_pathWalkTS hP₀)).mp heq
      omega
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exfalso
      rcases hLP1_in with h1 | h1
      · exact hne_LP h1.symm
      · exact hne_LP (mem_singleton_iff.mp h1).symm
    · exact ⟨_, _, huv_link, k, hk, hval0, hval1⟩
    · exact ⟨_, _, huv_link.symm, k, hk, hval0, hval1⟩
    · exfalso
      rcases hLP0_in with h0 | h0
      · exact hne_LP h0
      · exact hne_LP (mem_singleton_iff.mp h0)
  obtain ⟨Γ_mid, hU_mid_sub₁, hU_mid_sub₂, hν_mid_eq⟩ :=
    exists_drawing_gluing_lensArcs hm S.finite_E hE_union_all hE_disj_all
      hν_mid_inj hEP_links Γ_base hU_base_sub hν_base
  have hU_mid_ball : Γ_mid.drawing.U ⊆ Metric.closedBall (0 : ℂ) 1 := by
    refine hU_mid_sub₂.trans (union_subset ?_ ?_)
    · refine hU_base_sub.trans (union_subset ?_ ?_)
      · rintro w ⟨z, hz, rfl⟩; exact upperDiscMap_mem_closedBall hm hz
      · rintro w ⟨z, hz, rfl⟩; exact lowerDiscMap_mem_closedBall hm hz
    · rintro w ⟨j, k, hk, hw⟩
      have hc0 : (0 : ℝ) < 1 / (4 * ((j : ℝ) + 2)) := by positivity
      have hc1 : 1 / (4 * ((j : ℝ) + 2)) < (1 : ℝ) / 2 := by
        have : (2 : ℝ) < 4 * ((j : ℝ) + 2) := by linarith
        exact one_div_lt_one_div_of_lt (by norm_num) this
      exact lensArc_subset_closedBall hm hk hc0 hc1 hw
  have hν_mid_s : ν_mid s = 1 := by
    have hpos : 0 < m := by omega
    have hs_LP : L_P[m - 1]'(by omega) = s := support_getElem_last (pathWalkTS hP₀)
    have hsP : s ∈ V(P) := hP₀.left_mem
    have hs₁ : s ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hsP
    rw [hν_mid_1 s hs₁, ← hs_LP, hP_val₁ (m - 1) (by omega), pathX_pred hm]
    simp
  have hν_mid_t : ν_mid t = -1 := by
    have hpos : 0 < m := by omega
    have ht_LP : L_P[0]'hpos = t := support_getElem_zero (pathWalkTS hP₀) hpos
    have htP : t ∈ V(P) := hP₀.right_mem
    have ht₁ : t ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) htP
    rw [hν_mid_1 t ht₁, ← ht_LP, hP_val₁ 0 hpos, pathX_zero]
    simp
  have hν_mid_W1 : ∀ v ∈ S.Ω.interval s t,
      ν_mid v = (Circle.exp (2 * Real.pi + Real.pi * (θ' v - θ' s) / (θ' t - θ' s)) : ℂ) := by
    intro v hvW1
    have hv_bar₁ : v ∈ S₁.Ω.bar := hbar₁_eq ▸ Or.inl hvW1
    have hv₁ : v ∈ V(S₁.G) := S₁.bar_subset hv_bar₁
    have hv_not_P : v ∉ V(P) := fun hvP =>
      disjoint_left.mp hP_bar₀ ⟨hvP, hvW1.1.2⟩ hvW1.1.1
    have hv_LW1 : v ∈ S.Ω.intervalList hs₀ ht₀ :=
      (S.Ω.mem_intervalList_iff hs₀ ht₀ hst v).mpr hvW1
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hv_LW1
    obtain ⟨hb1, hb2⟩ := h_W1_bounds a ha
    rw [hν_mid_1 _ hv₁, hν₁_bar _ hv_bar₁]
    exact upperDiscMap_exp_upperSplitAngle_of_not_mem_P hP₀ hv_not_P hb1 hb2
  have hν_mid_W2 : ∀ v ∈ S.Ω.interval t s,
      ν_mid v = (Circle.exp (Real.pi + Real.pi * (θ' v - θ' t) / (θ' s + 2 * Real.pi - θ' t)) : ℂ) := by
    intro v hvW2
    have hv_bar₂ : v ∈ S₂.Ω.bar := hbar₂_eq ▸ Or.inl hvW2
    have hv₂ : v ∈ V(S₂.G) := S₂.bar_subset hv_bar₂
    have hv_not_P : v ∉ V(P) := fun hvP =>
      disjoint_left.mp hP_bar₂₀ ⟨hvP, hvW2.1.2⟩ hvW2.1.1
    have hv_LW2 : v ∈ S.Ω.intervalList ht₀ hs₀ :=
      (S.Ω.mem_intervalList_iff ht₀ hs₀ hst.symm v).mpr hvW2
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hv_LW2
    obtain ⟨hb1, hb2⟩ := h_W2_bounds b hb
    rw [hν_mid_2 _ hv₂, hν₂_bar _ hv_bar₂]
    exact lowerDiscMap_exp_lowerSplitAngle_of_not_mem_P hP₀ hv_not_P hb1 hb2
  have hU_mid_sph : Γ_mid.drawing.U ∩ Metric.sphere (0 : ℂ) 1 = ν_mid '' S.Ω.bar := by
    refine Subset.antisymm ?_ ?_
    · rintro w ⟨hwU, hwS⟩
      rcases hU_mid_sub₂ hwU with hw_base | ⟨j, k, hk, hw_lens⟩
      · rw [hU_base] at hw_base
        rcases hw_base with hw₁' | hw₂'
        · rw [hU₁'] at hw₁'
          obtain ⟨z, hzU₁, rfl⟩ := hw₁'
          have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 :=
            ((upperDiscMap_mem_sphere_iff hm (hU₁_ball hzU₁)).mp hwS).1
          have hz_bar₁ : z ∈ ν₁ '' S₁.Ω.bar := hU₁_sph ▸ ⟨hzU₁, hz_sph⟩
          obtain ⟨v, hv_bar₁, rfl⟩ := hz_bar₁
          have hv₁ : v ∈ V(S₁.G) := S₁.bar_subset hv_bar₁
          rw [← hν_mid_1 v hv₁] at hwS ⊢
          rcases hbar₁_eq ▸ hv_bar₁ with hvW1 | hvP
          · exact ⟨v, hvW1.1.1, rfl⟩
          · have hv_LP : v ∈ L_P := by
              change v ∈ {x | x ∈ (pathWalkTS hP₀).support}
              rwa [← vertexSet_eq_support_pathWalkTS hP₀]
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_LP
            rw [hν_mid_1 _ hv₁, hP_val₁ k hk] at hwS
            have hnorm1 : |pathX m k| = 1 := by
              simpa [Complex.norm_real] using hwS
            have hxk_Icc := pathX_mem_Icc hm hk
            have hk_end : k = 0 ∨ k = m - 1 := by
              rcases eq_or_eq_neg_of_abs_eq hnorm1 with h1 | h1
              · right
                by_contra hne
                have : pathX m k < pathX m (m - 1) := pathX_strictMono hm (by omega)
                rw [pathX_pred hm] at this
                linarith
              · left
                by_contra hne
                have : pathX m 0 < pathX m k := pathX_strictMono hm (by omega)
                rw [pathX_zero] at this
                linarith
            rcases hk_end with rfl | rfl
            · have ht_LP : L_P[0]'hk = t := support_getElem_zero (pathWalkTS hP₀) hk
              rw [ht_LP]
              exact ⟨t, ht₀, rfl⟩
            · have hs_LP : L_P[m - 1]'hk = s := support_getElem_last (pathWalkTS hP₀)
              rw [hs_LP]
              exact ⟨s, hs₀, rfl⟩
        · rw [hU₂'] at hw₂'
          obtain ⟨z, hzU₂, rfl⟩ := hw₂'
          have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 :=
            ((lowerDiscMap_mem_sphere_iff hm (hU₂_ball hzU₂)).mp hwS).1
          have hz_bar₂ : z ∈ ν₂ '' S₂.Ω.bar := hU₂_sph ▸ ⟨hzU₂, hz_sph⟩
          obtain ⟨v, hv_bar₂, rfl⟩ := hz_bar₂
          have hv₂ : v ∈ V(S₂.G) := S₂.bar_subset hv_bar₂
          rw [← hν_mid_2 v hv₂] at hwS ⊢
          rcases hbar₂_eq ▸ hv_bar₂ with hvW2 | hvP
          · exact ⟨v, hvW2.1.1, rfl⟩
          · have hv_LP : v ∈ L_P := by
              change v ∈ {x | x ∈ (pathWalkTS hP₀).support}
              rwa [← vertexSet_eq_support_pathWalkTS hP₀]
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_LP
            rw [hν_mid_2 _ hv₂, hP_val₂ k hk] at hwS
            have hnorm1 : |pathX m k| = 1 := by
              simpa [Complex.norm_real] using hwS
            have hk_end : k = 0 ∨ k = m - 1 := by
              rcases eq_or_eq_neg_of_abs_eq hnorm1 with h1 | h1
              · right
                by_contra hne
                have : pathX m k < pathX m (m - 1) := pathX_strictMono hm (by omega)
                rw [pathX_pred hm] at this
                linarith
              · left
                by_contra hne
                have : pathX m 0 < pathX m k := pathX_strictMono hm (by omega)
                rw [pathX_zero] at this
                linarith
            rcases hk_end with rfl | rfl
            · have ht_LP : L_P[0]'hk = t := support_getElem_zero (pathWalkTS hP₀) hk
              rw [ht_LP]
              exact ⟨t, ht₀, rfl⟩
            · have hs_LP : L_P[m - 1]'hk = s := support_getElem_last (pathWalkTS hP₀)
              rw [hs_LP]
              exact ⟨s, hs₀, rfl⟩
      · have hc0 : (0 : ℝ) < 1 / (4 * ((j : ℝ) + 2)) := by positivity
        have hc1 : 1 / (4 * ((j : ℝ) + 2)) < (1 : ℝ) / 2 := by
          have : (2 : ℝ) < 4 * ((j : ℝ) + 2) := by linarith
          exact one_div_lt_one_div_of_lt (by norm_num) this
        rcases lensArc_inter_sphere hm hk hc0 hc1 ⟨hw_lens, hwS⟩ with rfl | rfl
        · rw [pathX_zero]; exact ⟨t, ht₀, by simpa using hν_mid_t⟩
        · rw [pathX_pred hm]; exact ⟨s, hs₀, by simpa using hν_mid_s⟩
    · rintro w ⟨v, hv_bar, rfl⟩
      have hvG : v ∈ V(S.G) := S.bar_subset hv_bar
      have hvU : ν_mid v ∈ Γ_mid.drawing.U := by
        rw [← hν_mid_eq ⟨v, hvG⟩]
        exact Γ_mid.drawing.V_subset_U (Γ_mid.iso.vertexEquiv ⟨v, hvG⟩).2
      refine ⟨hvU, ?_⟩
      have hv_bar₀ : v ∈ S.Ω.bar := hv_bar
      by_cases hvs : v = s
      · subst hvs; rw [hν_mid_s]; simp
      · by_cases hvt : v = t
        · subst hvt; rw [hν_mid_t]; simp
        · rcases S.Ω.mem_interval_or_interval_swap hs₀ ht₀ hv_bar₀ hst hvs hvt with hv1 | hv2
          · rw [hν_mid_W1 v hv1]; exact (Circle.exp _).2
          · rw [hν_mid_W2 v hv2]; exact (Circle.exp _).2
  let Φ := discAngleMap (θ' s) (θ' t)
  have hΦ_inj : Function.Injective Φ := injective_discAngleMap h_st h_span
  obtain ⟨Γ, hU_Γ, _, hν_Γ⟩ :=
    GraphDrawing.transport Γ_mid
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ_mid.drawing.isClosed_U hU_mid_ball)
      hν_mid_eq (continuous_discAngleMap (θ' s) (θ' t)) hΦ_inj.injOn
  let ν (v : V) : ℂ := Φ (ν_mid v)
  refine isRuralSociety_of_complex_disc_drawing S hL hθ (ν := ν) (Γ := Γ)
    (hΦ_inj.injOn.comp hν_mid_inj (mapsTo_univ _ _)) ?_ ?_ ?_ hν_Γ
  · intro v hv_bar
    have hvL : v ∈ L := by rwa [← hL.2.2.1] at hv_bar
    have hexp_θ' : (Circle.exp (θ' v) : ℂ) = (Circle.exp (θ v) : ℂ) :=
      congrArg Subtype.val (circle_exp_shiftedAngle L θ i₀ hvL)
    rw [← hexp_θ']
    have hv_bar₀ : v ∈ S.Ω.bar := hv_bar
    by_cases hvs : v = s
    · subst hvs
      change discAngleMap (θ' v) (θ' t) (ν_mid v) = (Circle.exp (θ' v) : ℂ)
      rw [hν_mid_s, discAngleMap_one]
    · by_cases hvt : v = t
      · subst hvt
        change discAngleMap (θ' s) (θ' v) (ν_mid v) = (Circle.exp (θ' v) : ℂ)
        rw [hν_mid_t, discAngleMap_neg_one]
      · rcases S.Ω.mem_interval_or_interval_swap hs₀ ht₀ hv_bar₀ hst hvs hvt with hv1 | hv2
        · have hv_LW1 : v ∈ S.Ω.intervalList hs₀ ht₀ :=
            (S.Ω.mem_intervalList_iff hs₀ ht₀ hst v).mpr hv1
          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hv_LW1
          obtain ⟨hb1, hb2⟩ := h_W1_bounds a ha
          change discAngleMap (θ' s) (θ' t) (ν_mid _) = _
          rw [hν_mid_W1 _ hv1]
          exact discAngleMap_upper_exp hb1 hb2
        · have hv_LW2 : v ∈ S.Ω.intervalList ht₀ hs₀ :=
            (S.Ω.mem_intervalList_iff ht₀ hs₀ hst.symm v).mpr hv2
          obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hv_LW2
          obtain ⟨hb1, hb2⟩ := h_W2_bounds b hb
          change discAngleMap (θ' s) (θ' t) (ν_mid _) = _
          rw [hν_mid_W2 _ hv2]
          exact discAngleMap_lower_exp hb1 hb2
  · rw [hU_Γ]
    rintro w ⟨z, hz, rfl⟩
    exact (discAngleMap_mem_closedBall_iff (θ' s) (θ' t) z).mpr (hU_mid_ball hz)
  · rw [hU_Γ]
    ext w
    simp only [mem_inter_iff, mem_image]
    constructor
    · rintro ⟨⟨z, hzU, rfl⟩, hwS⟩
      have hzS : z ∈ Metric.sphere (0 : ℂ) 1 :=
        (discAngleMap_mem_sphere_iff (θ' s) (θ' t) z).mp hwS
      have hz_in : z ∈ ν_mid '' S.Ω.bar := hU_mid_sph ▸ ⟨hzU, hzS⟩
      obtain ⟨v, hv_bar, rfl⟩ := hz_in
      exact ⟨v, hv_bar, rfl⟩
    · rintro ⟨v, hv_bar, rfl⟩
      have hz_in : ν_mid v ∈ Γ_mid.drawing.U ∩ Metric.sphere (0 : ℂ) 1 :=
        hU_mid_sph.symm ▸ ⟨v, hv_bar, rfl⟩
      exact ⟨⟨ν_mid v, hz_in.1, rfl⟩,
        (discAngleMap_mem_sphere_iff (θ' s) (θ' t) (ν_mid v)).mpr hz_in.2⟩

/-- A bump that separates the opposing boundary intervals gives two
split societies, each retaining the ambient society's connectivity.
The edges of the separating bump are set aside for the gluing. -/
theorem exists_split_societies_of_no_jump {S : Society V E} {P : Graph V E} {s t : V} {k : ℕ}
    (hc : S.IsKConnected k) (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hPB' : Disjoint (V(P) \ {t, s}) S.Ω.bar)
    (hno : ∀ (Q : Graph V E) (a b : V), IsGraphPathWithEnds S.G Q a b →
      Disjoint V(Q) V(P) → a ∈ S.Ω.interval s t → b ∈ S.Ω.interval t s → False) :
    ∃ U W : Society V E,
      IsGraphSeparation (S.G.restrict (E(S.G) \ E(P))) U.G W.G ∧
      V(U.G) ∩ V(W.G) = V(P) ∧
      U.Ω = splitCyclicPerm S hs ht hst hP hPB ∧
      W.Ω = splitCyclicPerm S ht hs hst.symm hP.symm hPB' ∧
      U.IsKConnected k ∧ W.IsKConnected k := by
  have hsepW : ∀ a ∈ S.Ω.interval s t, ∀ b ∈ S.Ω.interval t s,
      ∀ W : GraphWalk S.G a b, ∃ x ∈ W.support, x ∈ V(P) := by
    intro a ha b hb W
    by_contra! hW
    obtain ⟨Q, hQ, hV, _⟩ := exists_isGraphPathWithEnds_of_walk W
    exact hno Q a b hQ (Set.disjoint_left.mpr fun _ hw hp => hW _ (hV hw) hp) ha hb
  obtain ⟨L, R, hLR, _, hL, hR, hI⟩ := exists_graphSeparation_of_vertexSeparator
    ((S.Ω.interval_subset_bar s t).trans S.bar_subset)
    ((S.Ω.interval_subset_bar t s).trans S.bar_subset) hP.le.vertexSet_mono hsepW
  let F := E(S.G) \ E(P)
  have mono {A : Graph V E} (hA : A ≤ S.G) : A.restrict F ≤ S.G.restrict F :=
    ⟨hA.vertexSet_mono, fun _ _ _ h => ⟨h.1, h.2.mono hA⟩⟩
  have hsep : IsGraphSeparation (S.G.restrict F) (L.restrict F) (R.restrict F) := by
    refine ⟨mono hLR.1, mono hLR.2.1, hLR.2.2.1, ?_, ?_⟩
    · simp only [edgeSet_restrict, ← union_inter_distrib_right, hLR.2.2.2.1]
    · exact hLR.2.2.2.2.mono inter_subset_left inter_subset_left
  let Ω₁ := splitCyclicPerm S hs ht hst hP hPB
  let Ω₂ := splitCyclicPerm S ht hs hst.symm hP.symm hPB'
  have hΩ₁ : Ω₁.bar = S.Ω.interval s t ∪ V(P) := splitCyclicPerm_bar S hs ht hst hP hPB
  have hΩ₂ : Ω₂.bar = S.Ω.interval t s ∪ V(P) := splitCyclicPerm_bar S ht hs hst.symm hP.symm hPB'
  have hΩL : Ω₁.bar ⊆ V(L) := hΩ₁.symm ▸ union_subset hL (hI ▸ inter_subset_left)
  have hΩR : Ω₂.bar ⊆ V(R) := hΩ₂.symm ▸ union_subset hR (hI ▸ inter_subset_right)
  let U : Society V E := ⟨L.restrict F, Ω₁,
    S.finite_V.subset hLR.1.vertexSet_mono,
    S.finite_E.subset (restrict_le.trans hLR.1).edgeSet_mono, hΩL⟩
  let W : Society V E := ⟨R.restrict F, Ω₂,
    S.finite_V.subset hLR.2.1.vertexSet_mono,
    S.finite_E.subset (restrict_le.trans hLR.2.1).edgeSet_mono, hΩR⟩
  have connected {A B : Graph V E} (hAB : IsGraphSeparation S.G A B)
      (hABP : V(A) ∩ V(B) = V(P)) {T : Society V E} (hTG : T.G = A.restrict F)
      {a b : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hn : a ≠ b)
      (hends : ({a, b} : Set V) ⊆ V(P))
      (hTΩ : T.Ω.bar = S.Ω.interval a b ∪ V(P)) (hB : S.Ω.interval b a ⊆ V(B)) :
      T.IsKConnected k := by
    apply region_connected_of_interior_links hc (hTG ▸ restrict_le.trans hAB.1)
    · rintro x ⟨hx, hxT⟩
      rw [hTΩ]
      by_cases h : x ∈ ({a, b} : Set V)
      · exact Or.inr (hends h)
      rw [hTG, vertexSet_restrict] at hxT
      have hxarc : x ∈ S.Ω.interval a b ∪ S.Ω.interval b a := by
        rw [S.Ω.interval_union_interval_swap ha hb hn]
        exact ⟨hx, h⟩
      exact hxarc.elim Or.inl (fun h => Or.inr (hABP ▸ ⟨hxT, hB h⟩))
    · intro e x y he hx
      have hxA : x ∈ V(A) := by
        change x ∈ V(A.restrict F)
        exact hTG ▸ hx.1
      have hxP : x ∉ V(P) := fun hp => hx.2 (hTΩ.symm ▸ Or.inr hp)
      have heA : e ∈ E(A) := by
        have hmem : e ∈ E(A) ∪ E(B) := hAB.2.2.2.1.symm ▸ he.edge_mem
        exact hmem.resolve_right fun heB => hxP
          (hABP ▸ ⟨hxA, ((hAB.2.1.isLink_iff heB).mpr he).left_mem⟩)
      have heF : e ∈ F := ⟨he.edge_mem, fun heP => hxP ((hP.le.isLink_iff heP).mpr he).left_mem⟩
      exact hTG.symm ▸ (show (A.restrict F).IsLink e x y from ⟨heF, (hAB.1.isLink_iff heA).mpr he⟩)
  exact ⟨U, W, hsep, hI, rfl, rfl,
    connected hLR hI rfl hs ht hst (pair_subset_iff.mpr ⟨hP.left_mem, hP.right_mem⟩) hΩ₁ hR,
    connected (IsGraphSeparation.symm hLR) ((inter_comm _ _).trans hI) rfl ht hs hst.symm
      (pair_subset_iff.mpr ⟨hP.right_mem, hP.left_mem⟩) hΩ₂ hL⟩

private theorem isLink_of_split_interior {G P A B : Graph V E} (hP : P ≤ G)
    (hsep : IsGraphSeparation (G.restrict (E(G) \ E(P))) A B)
    (hI : V(A) ∩ V(B) = V(P)) {e : E} {x y : V}
    (he : G.IsLink e x y) (hx : x ∈ V(A)) (hn : x ∉ V(P)) : A.IsLink e x y := by
  have hr : (G.restrict (E(G) \ E(P))).IsLink e x y :=
    ⟨⟨he.edge_mem, fun h => hn ((hP.isLink_iff h).mpr he).left_mem⟩, he⟩
  have hAB : e ∈ E(A) ∪ E(B) := hsep.2.2.2.1.symm ▸ hr.edge_mem
  exact (hsep.1.isLink_iff (hAB.resolve_right fun h =>
    hn (hI ▸ ⟨hx, ((hsep.2.1.isLink_iff h).mpr hr).left_mem⟩))).mpr hr

/-- Across a separating ordinary bump, a cross that survives globally
forces a cross on at least one of the two sides with its split cyclic
order. -/
theorem exists_cross_in_split_of_not_rural {S S₁ S₂ : Society V E} {P : Graph V E} {s t : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar) (hPB' : Disjoint (V(P) \ {t, s}) S.Ω.bar)
    (hsep : IsGraphSeparation (S.G.restrict (E(S.G) \ E(P))) S₁.G S₂.G)
    (hI : V(S₁.G) ∩ V(S₂.G) = V(P))
    (hΩ₁ : S₁.Ω = splitCyclicPerm S hs ht hst hP hPB)
    (hΩ₂ : S₂.Ω = splitCyclicPerm S ht hs hst.symm hP.symm hPB')
    (hc₁ : S₁.IsKConnected 4) (hc₂ : S₂.IsKConnected 4)
    (hnr : ¬ S.IsRuralSociety) :
    (∃ X Y, S₁.IsCross X Y) ∨ (∃ X Y, S₂.IsCross X Y) := by
  by_contra! h
  exact hnr (rural_of_cross_free_split hs ht hst hP hPB hPB' hsep hI hΩ₁ hΩ₂ hc₁ hc₂
    (fun ⟨X, Y, hX⟩ => h.1 X Y hX) (fun ⟨X, Y, hY⟩ => h.2 X Y hY))

/-- Splitting at a bump preserves every directed interval in the
retained open boundary arc. -/
theorem splitCyclicPerm_interval_eq {S : Society V E} {P : Graph V E} {s t a b : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hc : S.Ω.IsClockwiseSeq [s, a, b, t]) :
    (splitCyclicPerm S hs ht hst hP hPB).interval a b = S.Ω.interval a b := by
  let L := S.Ω.intervalList hs ht
  let F := splitList S hs ht hP
  let m := (pathWalkTS hP).support.length
  have hF : F.length = m + L.length := length_splitList S hs ht hP
  have hc₁ : a ∈ S.Ω.interval s t :=
    S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hc₂ : b ∈ S.Ω.interval s t :=
    S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have hc₃ : a ∈ S.Ω.interval s b :=
    S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ((S.Ω.mem_intervalList_iff hs ht hst a).mpr hc₁)
  obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp ((S.Ω.mem_intervalList_iff hs ht hst b).mpr hc₂)
  change i < L.length at hi
  change j < L.length at hj
  change L[i] = a at hia
  change L[j] = b at hjb
  have rank (k : ℕ) (hk : k < L.length) : L[k]'hk = (S.Ω.toFun^[k + 1]) s :=
    S.Ω.getElem_intervalList hs ht hk
  have hlen : L.length = S.Ω.hitStep hs ht - 1 := S.Ω.length_intervalList hs ht
  have hij : i < j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · exact (S.Ω.not_mem_interval_right s b ((hia.symm.trans hjb) ▸ hc₃)).elim
    · have hh := S.Ω.iterate_mem_interval_of_lt_hitStep hs ht hst
        (j₁ := 0) (j₂ := j + 1) (j₃ := i + 1) (by omega) (by omega) (by omega)
      rw [Function.iterate_zero_apply, ← rank j hj, ← rank i hi, hjb, hia] at hh
      exact (S.Ω.not_mem_interval_right s b (S.Ω.interval_subset_interval_left hc₃ hh)).elim
  have getF (k : ℕ) (hk : k < L.length) : F[m + k]'(by omega) = L[k]'hk := by
    have hkF : m + k < F.length := by omega
    have hh := getElem_splitList_of_le S hs ht hP (i := m + k) (by omega) hkF
    simpa [F, L, m] using hh
  have hfa : F[m + i]'(by omega) = a := (getF i hi).trans hia
  have hfb : F[m + j]'(by omega) = b := (getF j hj).trans hjb
  have hjF : m + j < F.length := by omega
  have nd := nodup_splitList S hs ht hst hP hPB
  have ne := splitList_ne_nil S hs ht hP
  have old_mem (k : ℕ) (hk : k < L.length) :
      L[k]'hk ∈ S.Ω.interval a b ↔ i < k ∧ k < j := by
    have forward (u v w : ℕ) (hu : u < L.length) (hv : v < L.length) (hw : w < L.length)
        (huv : u < v) (hvw : v < w) : L[v]'hv ∈ S.Ω.interval L[u] L[w] := by
      simp only [rank]
      exact S.Ω.iterate_mem_interval_of_lt_hitStep hs ht hst (by omega) (by omega) (by omega)
    constructor
    · intro h
      rw [← hia, ← hjb] at h
      by_contra! hn
      rcases le_or_gt k i with hki | hik
      · rcases hki.lt_or_eq with hlt | rfl
        · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h
            (S.Ω.mem_interval_rotate_right (forward k i j hk hi hj hlt hij))
        · exact S.Ω.not_mem_interval_left _ _ h
      · have hkj : j ≤ k := hn hik
        rcases hkj.lt_or_eq with hlt | rfl
        · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h
            (S.Ω.mem_interval_rotate_left (forward i j k hi hj hk hij hlt))
        · exact S.Ω.not_mem_interval_right _ _ h
    · intro hk'
      simpa only [hia, hjb] using forward i k j hi hk hj hk'.1 hk'.2
  ext x
  constructor
  · intro hx
    have hxF : x ∈ F := hx.1.1
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxF
    rw [← hfa, ← hfb] at hx
    obtain ⟨hik, hkj⟩ := (CyclicPerm.ofNodupList_mem_interval_iff F nd ne (by omega)
      hjF hk).mp hx
    have hkm : k - m < L.length := by omega
    have hgm := getF (k - m) hkm
    have hEq : F[k]'hk = L[k - m]'hkm := by
      calc
        F[k]'hk = F[m + (k - m)]'(by omega) := by
          congr 1
          omega
        _ = _ := hgm
    exact hEq.symm ▸ (old_mem (k - m) hkm).mpr (by omega)
  · intro hx
    have hxr := OrderedLinkage.inside_interval_mono hc hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((S.Ω.mem_intervalList_iff hs ht hst x).mpr hxr)
    obtain ⟨hik, hkj⟩ := (old_mem k hk).mp hx
    rw [← hfa, ← hfb, ← getF k hk]
    exact CyclicPerm.ofNodupList_mem_interval_of_lt F nd ne (by omega) (by omega) hjF

/-- A bump entirely inside the retained open arc remains a bump in
that side of the split. Its actual path and both feet are unchanged. -/
theorem bump_in_inside_split {S U W : Society V E} {P Q : Graph V E} {s t a b : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hsep : IsGraphSeparation (S.G.restrict (E(S.G) \ E(P))) U.G W.G)
    (hI : V(U.G) ∩ V(W.G) = V(P))
    (hΩ : U.Ω = splitCyclicPerm S hs ht hst hP hPB)
    (hQ : IsBump S Q a b) (hDQ : Disjoint V(Q) V(P))
    (hc : S.Ω.IsClockwiseSeq [s, a, b, t]) : IsBump U Q a b := by
  let G := S.G.restrict (E(S.G) \ E(P))
  have hQG : Q ≤ G := by
    refine ⟨hQ.1.1.le.vertexSet_mono, fun e x y h => ⟨⟨?_, ?_⟩, h.mono hQ.1.1.le⟩⟩
    · exact hQ.1.1.le.edgeSet_mono h.edge_mem
    · intro heP
      exact Set.disjoint_left.mp hDQ h.left_mem
        ((hP.le.isLink_iff heP).mpr (h.mono hQ.1.1.le)).left_mem
  have hbar : U.Ω.bar = S.Ω.interval s t ∪ V(P) :=
    (congrArg CyclicPerm.bar hΩ).trans (splitCyclicPerm_bar S hs ht hst hP hPB)
  have ha : a ∈ U.Ω.bar := hbar.symm ▸ Or.inl
    (S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp))
  have hb : b ∈ U.Ω.bar := hbar.symm ▸ Or.inl
    (S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
  have hQW : Disjoint V(Q) V(W.G) := by
    refine Set.disjoint_left.mpr fun x hx hxW => ?_
    obtain ⟨J, hJQ, hJ, _⟩ := hQ.1.1.exists_subpath hQ.1.1.left_mem hx
    obtain ⟨y, hy, hyI⟩ := exists_mem_inter_of_isGraphPathWithEnds hsep
      (hJ.mono hQG) (U.bar_subset ha) hxW
    exact Set.disjoint_left.mp hDQ (hJQ.vertexSet_mono hy) (hI ▸ hyI)
  have hQU : Q ≤ U.G := by
    refine ⟨fun x hx => ?_, fun e x y h => ?_⟩
    · have hm : x ∈ V(U.G) ∪ V(W.G) := hsep.2.2.1.symm ▸ hQG.vertexSet_mono hx
      exact hm.resolve_right (Set.disjoint_left.mp hQW hx)
    · have hh := h.mono hQG
      have he : e ∈ E(U.G) ∪ E(W.G) := hsep.2.2.2.1.symm ▸ hh.edge_mem
      have hU := he.resolve_right fun hE =>
        Set.disjoint_left.mp hQW h.left_mem ((hsep.2.1.isLink_iff hE).mpr hh).left_mem
      exact (hsep.1.isLink_iff hU).mpr hh
  refine ⟨⟨hQ.1.1.of_le hQU, hQ.1.2.1, ha, hb⟩, fun x hx => ?_⟩
  rcases hbar ▸ hx.2 with h | h
  · exact hQ.2 ⟨hx.1, h.1.1⟩
  · exact (Set.disjoint_left.mp hDQ hx.1 h).elim

/-- The inner side retains the no-jump condition for each remaining
ordinary bump. A new boundary contact on the separating bump extends
along that bump to the original boundary. -/
theorem no_jump_in_inside_split {S U : Society V E} {P Q : Graph V E} {s t a b : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hU : U.G ≤ S.G) (hΩ : U.Ω = splitCyclicPerm S hs ht hst hP hPB)
    (hQ : Disjoint V(Q) V(P)) (hc : S.Ω.IsClockwiseSeq [s, a, b, t])
    (hno : ∀ (J : Graph V E) (x y : V), IsGraphPathWithEnds S.G J x y →
      Disjoint V(J) V(Q) → x ∈ S.Ω.interval b a → y ∈ S.Ω.interval a b → False)
    {J : Graph V E} {x y : V} (hJ : IsGraphPathWithEnds U.G J x y) (hJD : Disjoint V(J) V(Q))
    (hx : x ∈ U.Ω.interval b a) (hy : y ∈ U.Ω.interval a b) : False := by
  have hbar : U.Ω.bar = S.Ω.interval s t ∪ V(P) :=
    (congrArg CyclicPerm.bar hΩ).trans (splitCyclicPerm_bar S hs ht hst hP hPB)
  have hi : U.Ω.interval a b = S.Ω.interval a b := by
    rw [hΩ, splitCyclicPerm_interval_eq hs ht hst hP hPB hc]
  rcases hbar ▸ hx.1.1 with hxs | hxP
  · have ha := S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 3)
      (by decide) (by decide) (by simp)
    have hb := S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 2) (i₃ := 3)
      (by decide) (by decide) (by simp)
    have hab : a ≠ b := by
      intro e
      exact S.Ω.not_mem_interval_right s b
        (e ▸ S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 2)
          (by decide) (by decide) (by simp))
    have hx' := (S.Ω.mem_interval_or_interval_swap ha.1.1 hb.1.1 hxs.1.1 hab
      (fun e => U.Ω.not_mem_interval_right _ _ (e ▸ hx))
      (fun e => U.Ω.not_mem_interval_left _ _ (e ▸ hx))).resolve_left
        (fun h => Set.disjoint_left.mp (U.Ω.disjoint_interval_swap a b) (hi.symm ▸ h) hx)
    exact hno J x y (hJ.mono hU) hJD hx' (hi ▸ hy)
  · obtain ⟨D, hDP, _, hD⟩ := hP.exists_subpath hP.left_mem hxP
    obtain ⟨K, hK, hKV⟩ := Society.exists_path_subset_union_of_paths hD (hJ.mono hU)
    have hs' : s ∈ S.Ω.interval b a := S.Ω.mem_interval_rotate_right
      (S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by simp))
    exact hno K s y hK (((hQ.symm.mono_left hDP.vertexSet_mono).union_left hJD).mono_left hKV)
      hs' (hi ▸ hy)

/-- Four points in order on the retained arc have the same cyclic
order in the split society. -/
theorem clockwise_of_inside_split {S U : Society V E} {P : Graph V E} {s t a b c d : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hΩ : U.Ω = splitCyclicPerm S hs ht hst hP hPB)
    (houter : S.Ω.IsClockwiseSeq [s, a, d, t]) (hinner : S.Ω.IsClockwiseSeq [a, b, c, d]) :
    U.Ω.IsClockwiseSeq [a, b, c, d] := by
  have hbar : U.Ω.bar = S.Ω.interval s t ∪ V(P) :=
    (congrArg CyclicPerm.bar hΩ).trans (splitCyclicPerm_bar S hs ht hst hP hPB)
  have h₁ := S.Ω.isClockwise4_iff_interval.mp (show S.Ω.IsClockwise4 s a d t from houter)
  have h₂ := S.Ω.isClockwise4_iff_interval.mp (show S.Ω.IsClockwise4 a b c d from hinner)
  have hac : a ∈ S.Ω.interval s c := S.Ω.mem_interval_left_of_mem_interval_right h₁.1
    (S.Ω.mem_interval_rotate_right h₂.2)
  have hc : c ∈ S.Ω.interval s t := OrderedLinkage.inside_interval_mono houter
    (S.Ω.mem_interval_rotate_right h₂.2)
  have hpos := S.Ω.isClockwise4_iff_interval.mpr ⟨hac, S.Ω.mem_interval_rotate_left hc⟩
  have hi : U.Ω.interval a c = S.Ω.interval a c := by
    rw [hΩ, splitCyclicPerm_interval_eq hs ht hst hP hPB hpos]
  have hb : b ∈ U.Ω.interval a c := hi.symm ▸ h₂.1
  have ha' : a ∈ U.Ω.bar := (U.Ω.isClockwise3_iff.mp hb.2).2.2.2.1
  have hc' : c ∈ U.Ω.bar := hbar.symm ▸ Or.inl hc
  have hd' : d ∈ U.Ω.bar := hbar.symm ▸ Or.inl (S.Ω.mem_interval_rotate_right h₁.2)
  have hneq := S.Ω.isClockwise4_iff.mp hinner
  have hd : d ∈ U.Ω.interval c a :=
    (U.Ω.mem_interval_or_interval_swap ha' hc' hd' hneq.2.1 hneq.2.2.1.symm
      hneq.2.2.2.2.2.1.symm).resolve_left
      (fun h => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap a c) (hi ▸ h) h₂.2)
  exact U.Ω.isClockwise4_iff_interval.mpr ⟨hb, hd⟩

/-- The boundary of the i-th strip of a nested family of bumps consists
of its two boundary arcs and the adjacent bump paths. For an end strip
there is only one adjacent bump path. -/
def stripBoundary {S : Society V E} {n : ℕ} (P : Fin n → Graph V E)
    (u v : Fin n → V) (i : Fin (n + 1)) : Set V :=
  {x ∈ S.Ω.bar | ∀ j, (j.castSucc < i → x ∈ S.Ω.interval (u j) (v j)) ∧
    (i ≤ j.castSucc → x ∈ S.Ω.interval (v j) (u j))} ∪
  {x | ∃ j, (i = j.castSucc ∨ i = j.succ) ∧ x ∈ V(P j)}

private theorem ambient_boundary_in_split {S U W : Society V E} {P : Graph V E} {s t : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hI : V(U.G) ∩ V(W.G) = V(P))
    (hU : U.Ω.bar = S.Ω.interval s t ∪ V(P))
    (hW : W.Ω.bar = S.Ω.interval t s ∪ V(P)) :
    S.Ω.bar ∩ V(U.G) ⊆ U.Ω.bar := by
  rintro x ⟨hxB, hxU⟩
  rw [hU]
  by_cases hx : x ∈ ({s, t} : Set V)
  · rcases hx with rfl | rfl
    · exact Or.inr hP.left_mem
    · exact Or.inr hP.right_mem
  have hm : x ∈ S.Ω.interval s t ∪ S.Ω.interval t s := by
    rw [S.Ω.interval_union_interval_swap hs ht hst]
    exact ⟨hxB, hx⟩
  exact hm.elim Or.inl (fun h => Or.inr (hI ▸ ⟨hxU, W.bar_subset (hW.symm ▸ Or.inl h)⟩))

/-- A cross in a society with a nested family of separating bumps
can be localised in one strip. The local society retains the original
boundary vertices it contains and meets only its adjacent bumps.
The construction repeatedly splits at the first retained bump. -/
theorem exists_cross_in_strip_of_not_rural {n : ℕ} (S : Society V E)
    (P : Fin n → Graph V E) (u v : Fin n → V) (hc : S.IsKConnected 4)
    (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (horder : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i, u j, v j, v i])
    (hno : ∀ i (Q : Graph V E) (a b : V), IsGraphPathWithEnds S.G Q a b →
      Disjoint V(Q) V(P i) → a ∈ S.Ω.interval (v i) (u i) → b ∈ S.Ω.interval (u i) (v i) →
      False)
    (hnr : ¬ S.IsRuralSociety) :
    ∃ (i : Fin (n + 1)) (T : Society V E), T.G ≤ S.G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧ T.Ω.bar = stripBoundary (S := S) P u v i ∧
      (∀ j, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(P j)) ∧ ∃ A B, T.IsCross A B := by
  induction n generalizing S with
  | zero =>
    refine ⟨0, S, le_rfl, hc, inter_subset_left, ?_, fun j => j.elim0, ?_⟩
    · ext x
      simp [stripBoundary]
    · by_contra! h
      apply hnr
      apply S.theorem_2_4_proof (fun i hi => hc i (by omega))
      · exact fun ⟨X, Y, hXY⟩ => h X Y hXY
      · rintro ⟨X, Y, Z, htripod⟩
        obtain ⟨C, D, hsep, _⟩ := (theorem_2_3_proof S htripod).resolve_left
          (fun ⟨A, B, hAB⟩ => h A B hAB)
        exact hc 3 (by decide) C D hsep.1
  | succ n ih =>
    let s := u 0
    let t := v 0
    have hs : s ∈ S.Ω.bar := (hp 0).1.2.2.1
    have ht : t ∈ S.Ω.bar := (hp 0).1.2.2.2
    have hst : s ≠ t := (hp 0).1.2.1
    have hP := (hp 0).1.1
    have hPB : Disjoint (V(P 0) \ {s, t}) S.Ω.bar :=
      Set.disjoint_left.mpr fun _ hw hb => hw.2 ((hp 0).2 ⟨hw.1, hb⟩)
    have hPB' : Disjoint (V(P 0) \ {t, s}) S.Ω.bar := pair_comm s t ▸ hPB
    obtain ⟨U, W, hsep, hI, hΩU, hΩW, hcU, hcW⟩ := exists_split_societies_of_no_jump
      hc hs ht hst hP hPB hPB'
      (fun Q a b hQ hd ha hb => hno 0 Q b a hQ.symm hd hb ha)
    have hleU := hsep.1.trans restrict_le
    have hleW := hsep.2.1.trans restrict_le
    have hUbar : U.Ω.bar = S.Ω.interval s t ∪ V(P 0) :=
      (congrArg CyclicPerm.bar hΩU).trans (splitCyclicPerm_bar S hs ht hst hP hPB)
    have hWbar : W.Ω.bar = S.Ω.interval t s ∪ V(P 0) :=
      (congrArg CyclicPerm.bar hΩW).trans (splitCyclicPerm_bar S ht hs hst.symm hP.symm hPB')
    have hUambient := ambient_boundary_in_split hs ht hst hP hI hUbar hWbar
    have hWambient := ambient_boundary_in_split ht hs hst.symm hP.symm
      ((inter_comm _ _).trans hI) hWbar hUbar
    have ord (j : Fin n) : S.Ω.IsClockwiseSeq [s, u j.succ, v j.succ, t] :=
      horder 0 j.succ (by simp)
    have hpU (j : Fin n) : IsBump U (P j.succ) (u j.succ) (v j.succ) :=
      bump_in_inside_split hs ht hst hP hPB hsep hI hΩU (hp j.succ)
        (hd (Fin.succ_ne_zero j)) (ord j)
    rcases exists_cross_in_split_of_not_rural hs ht hst hP hPB hPB' hsep hI hΩU hΩW hcU hcW hnr
      with hcross | hcross
    · have hnrU : ¬ U.IsRuralSociety := by
        rintro ⟨I, hI, _, hR⟩
        obtain ⟨A, B, hAB⟩ := hcross
        exact not_omegaPathsCross_of_isRural hR hAB
      obtain ⟨r, T, hT, hcT, hTbar, hTr, hTd, hTc⟩ := ih U (P ∘ Fin.succ) (u ∘ Fin.succ)
        (v ∘ Fin.succ) hcU hpU (fun _ _ h => hd ((Fin.succ_injective _).ne h))
        (fun i j hij => clockwise_of_inside_split hs ht hst hP hPB hΩU (ord i)
          (horder i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)))
        (fun i _ _ _ hQ hDQ ha hb =>
          no_jump_in_inside_split hs ht hst hP hPB hleU hΩU (hd (Fin.succ_ne_zero i)) (ord i)
            (hno i.succ) hQ hDQ ha hb) hnrU
      have hIeq (j : Fin n) : U.Ω.interval (u j.succ) (v j.succ) =
          S.Ω.interval (u j.succ) (v j.succ) :=
        hΩU.symm ▸ splitCyclicPerm_interval_eq hs ht hst hP hPB (ord j)
      have hP₁out (j : Fin n) {x : V} (hx : x ∈ V(P 0)) :
          x ∈ U.Ω.interval (v j.succ) (u j.succ) := by
        have hna : x ≠ u j.succ := fun e => Set.disjoint_left.mp
          (hd (Fin.succ_ne_zero j).symm) hx (e.symm ▸ (hp j.succ).1.1.left_mem)
        have hnb : x ≠ v j.succ := fun e => Set.disjoint_left.mp
          (hd (Fin.succ_ne_zero j).symm) hx (e.symm ▸ (hp j.succ).1.1.right_mem)
        have hbc := hUbar.symm ▸ (show x ∈ S.Ω.interval s t ∪ V(P 0) from Or.inr hx)
        refine (U.Ω.mem_interval_or_interval_swap (hpU j).1.2.2.1 (hpU j).1.2.2.2 hbc
          (hpU j).1.2.1 hna hnb).resolve_left ?_
        intro h
        have hstx := OrderedLinkage.inside_interval_mono (ord j) (hIeq j ▸ h)
        exact hstx.1.2 ((hp 0).2 ⟨hx, hstx.1.1⟩)
      have hOutEq (j : Fin n) {x : V} (hx : x ∈ S.Ω.interval s t) :
          x ∈ U.Ω.interval (v j.succ) (u j.succ) ↔ x ∈ S.Ω.interval (v j.succ) (u j.succ) := by
        constructor
        · intro h
          exact (S.Ω.mem_interval_or_interval_swap (hp j.succ).1.2.2.1
            (hp j.succ).1.2.2.2 hx.1.1 (hp j.succ).1.2.1
            (fun e => U.Ω.not_mem_interval_right _ _ (e ▸ h))
            (fun e => U.Ω.not_mem_interval_left _ _ (e ▸ h))).resolve_left
            (fun h' => Set.disjoint_left.mp (U.Ω.disjoint_interval_swap _ _) ((hIeq j).symm ▸ h') h)
        · intro h
          have hxbar := hUbar.symm ▸ (show x ∈ S.Ω.interval s t ∪ V(P 0) from Or.inl hx)
          exact (U.Ω.mem_interval_or_interval_swap (hpU j).1.2.2.1 (hpU j).1.2.2.2 hxbar
            (hpU j).1.2.1
            (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ h))
            (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ h))).resolve_left
            (fun h' => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (hIeq j ▸ h') h)
      have hRim : stripBoundary (S := U) (P ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ) r =
          stripBoundary (S := S) P u v r.succ := by
        ext x
        constructor
        · rintro (⟨hx, hcuts⟩ | ⟨j, hj, hx⟩)
          · rcases hUbar ▸ hx with hstx | hxP
            · left
              refine ⟨hstx.1.1, ?_⟩
              intro i
              refine Fin.cases ⟨fun _ => hstx, fun h => (show ¬ r.succ ≤ (0 : Fin (n + 1)).castSucc by
                simp) h |>.elim⟩ (fun j => ?_) i
              exact ⟨fun h => hIeq j ▸ (hcuts j).1 (Nat.lt_of_succ_lt_succ h),
                fun h => (hOutEq j hstx).mp ((hcuts j).2 (Nat.le_of_succ_le_succ h))⟩
            · by_cases hz : r = 0
              · exact Or.inr ⟨0, Or.inr (by rw [hz]), hxP⟩
              · have hn : 0 < n := by
                  have hr := r.isLt
                  have hval : r.val ≠ 0 := fun e => hz (Fin.ext e)
                  omega
                let j : Fin n := ⟨0, hn⟩
                have hj : j.castSucc < r := by
                  change 0 < r.val
                  exact Nat.pos_of_ne_zero fun e => hz (Fin.ext e)
                exact (Set.disjoint_left.mp (U.Ω.disjoint_interval_swap _ _)
                  ((hcuts j).1 hj) (hP₁out j hxP)).elim
          · exact Or.inr ⟨j.succ, hj.elim (fun h => Or.inl (congrArg Fin.succ h))
                (fun h => Or.inr (congrArg Fin.succ h)), hx⟩
        · rintro (⟨_, hcuts⟩ | ⟨i, hi, hx⟩)
          · have hstx : x ∈ S.Ω.interval s t :=
              (hcuts 0).1 (show 0 < r.val + 1 by omega)
            exact Or.inl ⟨hUbar.symm ▸ Or.inl hstx, fun j =>
              ⟨fun h => (hIeq j).symm ▸ (hcuts j.succ).1 (Nat.succ_lt_succ h),
                fun h => (hOutEq j hstx).mpr ((hcuts j.succ).2 (Nat.succ_le_succ h))⟩⟩
          · revert hi hx
            refine Fin.cases (fun hi hx => ?_) (fun j hi hx => ?_) i
            · have hz : r = 0 := by
                rcases hi with h | h
                · exact (Fin.succ_ne_zero r h).elim
                · exact Fin.succ_injective _ h
              exact Or.inl ⟨hUbar.symm ▸ Or.inr hx, fun j =>
                ⟨fun h => ((show ¬ j.castSucc < r by rw [hz]; exact Fin.not_lt_zero _) h).elim,
                  fun _ => hP₁out j hx⟩⟩
            · exact Or.inr ⟨j, hi.elim (fun h => Or.inl (Fin.succ_injective _ h))
                  (fun h => Or.inr (Fin.succ_injective _ h)), hx⟩
      refine ⟨r.succ, T, hT.trans hleU, hcT,
        fun x hx => hTbar ⟨hUambient ⟨hx.1, hT.vertexSet_mono hx.2⟩, hx.2⟩,
        hTr.trans hRim, ?_, hTc⟩
      intro j
      refine Fin.cases (fun _ hn => ?_) (fun j h₁ h₂ => hTd j
        (fun h => h₁ (congrArg Fin.succ h)) (fun h => h₂ (congrArg Fin.succ h))) j
      refine Set.disjoint_left.mpr fun x hx hxP => ?_
      have hxt := hTbar ⟨hUbar.symm ▸ Or.inr hxP, hx⟩
      rw [hTr] at hxt
      rcases hxt with ⟨_, houts⟩ | ⟨i, _, hxi⟩
      · have hn' : r ≠ 0 := fun h => hn (congrArg Fin.succ h)
        have hlen : 0 < n := by
          have hr := r.isLt
          have hv : r.val ≠ 0 := fun e => hn' (Fin.ext e)
          omega
        let i : Fin n := ⟨0, hlen⟩
        exact Set.disjoint_left.mp (U.Ω.disjoint_interval_swap _ _)
          ((houts i).1 (Nat.pos_of_ne_zero fun e => hn' (Fin.ext e))) (hP₁out i hxP)
      · exact Set.disjoint_left.mp (hd (Fin.succ_ne_zero i).symm) hxP hxi
    · have hRim : W.Ω.bar = stripBoundary (S := S) P u v 0 := by
        rw [hWbar]
        ext x
        constructor
        · rintro (hx | hx)
          · left
            refine ⟨hx.1.1, fun j => ⟨fun h => (Fin.not_lt_zero _ h).elim, fun _ => ?_⟩⟩
            refine Fin.cases hx (fun j => OrderedLinkage.inside_interval_mono (by
              simpa using (ord j).append_comm (L₁ := [s, u j.succ]) (L₂ := [v j.succ, t])) hx) j
          · exact Or.inr ⟨0, Or.inl rfl, hx⟩
        · rintro (⟨_, hcuts⟩ | ⟨j, hj, hx⟩)
          · exact Or.inl ((hcuts 0).2 le_rfl)
          · have e : j = 0 := by
              rcases hj with e | e
              · exact Fin.ext ((congrArg Fin.val e).symm)
              · exact (Fin.succ_ne_zero j e.symm).elim
            exact Or.inr (e ▸ hx)
      refine ⟨0, W, hleW, hcW, hWambient, hRim, ?_, hcross⟩
      intro j
      refine Fin.cases (fun h _ => (h rfl).elim) (fun j _ _ => ?_) j
      refine Set.disjoint_left.mpr fun x hx hxP => ?_
      have hxU := (hpU j).1.1.le.vertexSet_mono hxP
      exact Set.disjoint_left.mp (hd (Fin.succ_ne_zero j)) hxP (hI ▸ ⟨hxU, hx⟩)

private theorem exists_ordered_stubs {S : Society V E} {P : Graph V E} {a b : V}
    (hP : IsBump S P a b) {W : GraphWalk P a b} (hW : W.IsSimple)
    {X : List V} (hX : X <+ W.support) (hcard : X.length ≤ 2) :
    ∃ (D : V → Graph V E) (f : V → V), X.map f <+ [a, b] ∧
      (∀ x ∈ X, IsGraphPathWithEnds P (D x) x (f x) ∧
        V(D x) ∩ S.Ω.bar ⊆ {f x}) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint V(D x) V(D y) := by
  classical
  have hn : 0 < W.support.length := List.length_pos_of_ne_nil W.support_ne_nil
  let last := W.support.length - 1
  have hlast : last < W.support.length := by dsimp [last]; omega
  have he₀ := support_getElem_zero W hn
  have hel := support_getElem_last W
  have initial (i : Fin W.support.length) :
      ∃ D, IsGraphPathWithEnds P D W.support[i.val] a ∧
        V(D) = {x | ∃ j : Fin W.support.length, j ≤ i ∧ W.support[j] = x} := by
    obtain ⟨D, _, hD, hV⟩ := exists_subpath_of_support_indices hW (i := 0) (j := i.val)
      (Nat.zero_le _) i.isLt
    refine ⟨D, ?_, ?_⟩
    · rw [he₀] at hD
      exact hD.symm
    · ext x
      rw [hV]
      constructor
      · rintro ⟨k, hk, _, hki, hx⟩
        exact ⟨⟨k, hk⟩, hki, hx⟩
      · rintro ⟨k, hki, hx⟩
        exact ⟨k.val, k.isLt, Nat.zero_le _, hki, hx⟩
  have terminal (i : Fin W.support.length) :
      ∃ D, IsGraphPathWithEnds P D W.support[i.val] b ∧
        V(D) = {x | ∃ j : Fin W.support.length, i ≤ j ∧ W.support[j] = x} := by
    have hi' : i.val ≤ last := by dsimp [last]; omega
    obtain ⟨D, _, hD, hV⟩ := exists_subpath_of_support_indices hW hi' hlast
    refine ⟨D, ?_, ?_⟩
    · simpa only [last, hel] using hD
    · ext x
      rw [hV]
      constructor
      · rintro ⟨k, hk, hik, _, hx⟩
        exact ⟨⟨k, hk⟩, hik, hx⟩
      · rintro ⟨k, hik, hx⟩
        exact ⟨k.val, k.isLt, hik, by have := k.isLt; dsimp [last]; omega, hx⟩
  have pref_clean {i : Fin W.support.length} {D : Graph V E}
      (hD : D ≤ P) (hi : i.val < last)
      (hV : V(D) = {x | ∃ j : Fin W.support.length, j ≤ i ∧ W.support[j] = x}) :
      V(D) ∩ S.Ω.bar ⊆ {a} := by
    intro x hx
    rcases hP.2 ⟨hD.vertexSet_mono hx.1, hx.2⟩ with ha | hb
    · exact ha
    have ⟨j, hj, hjb⟩ : ∃ j : Fin W.support.length, j ≤ i ∧ W.support[j] = b :=
      hV ▸ (hb ▸ hx.1)
    have hjl := nodup_getElem_inj hW j.isLt hlast (hjb.trans hel.symm)
    exact (Nat.not_lt_of_ge (hjl ▸ hj) hi).elim
  have suff_clean {i : Fin W.support.length} {D : Graph V E}
      (hD : D ≤ P) (hi : 0 < i.val)
      (hV : V(D) = {x | ∃ j : Fin W.support.length, i ≤ j ∧ W.support[j] = x}) :
      V(D) ∩ S.Ω.bar ⊆ {b} := by
    intro x hx
    rcases hP.2 ⟨hD.vertexSet_mono hx.1, hx.2⟩ with ha | hb
    · have ⟨j, hj, hja⟩ : ∃ j : Fin W.support.length, i ≤ j ∧ W.support[j] = a :=
        hV ▸ (ha ▸ hx.1)
      have hj₀ := nodup_getElem_inj hW j.isLt hn (hja.trans he₀.symm)
      exact (not_le_of_gt hi (hj₀ ▸ hj)).elim
    · exact hb
  rcases X with _ | ⟨x, _ | ⟨y, _ | ⟨z, X⟩⟩⟩
  · exact ⟨fun _ => P, id, by simp, by simp, by simp⟩
  · by_cases hxb : x = b
    · subst x
      let J : GraphWalk P b b := .nil hP.1.1.right_mem
      have hJ : J.IsSimple := by change [b].Nodup; simp
      refine ⟨fun _ => walkSubgraph J, fun _ => b, by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst x
        refine ⟨isGraphPathWithEnds_walkSubgraph hJ, ?_⟩
        rw [vertexSet_walkSubgraph]
        exact fun _ h => by simpa [J] using h.1
      · simp
    · have hx : x ∈ W.support := hX.subset (by simp)
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
      have hkl : k < last := by
        by_contra! hn
        have e : k = last := by dsimp [last] at hn ⊢; omega
        subst k
        exact hxb (hkx.symm.trans hel)
      obtain ⟨D, hD, hV⟩ := initial ⟨k, hk⟩
      refine ⟨fun _ => D, fun _ => a, by simp, ?_, by simp⟩
      intro y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact ⟨hkx ▸ hD, pref_clean hD.le hkl hV⟩
  · obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hX
    let i := f ⟨0, by simp⟩
    let j := f ⟨1, by simp⟩
    have hij : i < j := f.lt_iff_lt.mpr (show (0 : ℕ) < 1 by decide)
    have hix : W.support[i] = x := (hf ⟨0, by simp⟩).symm
    have hjy : W.support[j] = y := (hf ⟨1, by simp⟩).symm
    have hi : i.val < last := by have := j.isLt; change i.val < j.val at hij; dsimp [last]; omega
    have hj : 0 < j.val := (Nat.zero_le i.val).trans_lt hij
    have hxy : x ≠ y := (List.Nodup.sublist hX hW |> List.nodup_cons.mp).1.imp (by simp)
    obtain ⟨A, hA, hVA⟩ := initial i
    obtain ⟨B, hB, hVB⟩ := terminal j
    have hAB : Disjoint V(A) V(B) := by
      rw [hVA, hVB, Set.disjoint_left]
      rintro z ⟨k, hki, hk⟩ ⟨l, hjl, hl⟩
      have he := nodup_getElem_inj hW k.isLt l.isLt (hk.trans hl.symm)
      have hkl : k = l := Fin.ext he
      exact not_lt_of_ge (hjl.trans (hkl ▸ hki)) hij
    refine ⟨fun z => if z = x then A else B, fun z => if z = x then a else b, by simp [hxy.symm], ?_, ?_⟩
    · intro z hz
      rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl
      · simpa using And.intro (hix ▸ hA) (pref_clean hA.le hi hVA)
      · simpa [hxy.symm] using And.intro (hjy ▸ hB) (suff_clean hB.le hj hVB)
    · intro p hp q hq hpq
      rcases (by simpa using hp : p = x ∨ p = y) with he | he <;>
        rcases (by simpa using hq : q = x ∨ q = y) with hf | hf <;>
        subst p q
      · exact (hpq rfl).elim
      · simpa [hxy.symm] using hAB
      · simpa [hxy.symm] using hAB.symm
      · exact (hpq rfl).elim
  · simp at hcard

/-- Two disjoint paths whose only rim contacts occur in alternating
order in the displayed rim list. -/
structure RimCross (G : Graph V E) (L : List V) where
  P : Graph V E
  Q : Graph V E
  a : V
  b : V
  c : V
  d : V
  pathP : IsGraphPathWithEnds G P a c
  pathQ : IsGraphPathWithEnds G Q b d
  disjoint : Disjoint V(P) V(Q)
  ordered : [a, b, c, d] <+ L
  cleanP : V(P) ∩ {x | x ∈ L} ⊆ {a, c}
  cleanQ : V(Q) ∩ {x | x ∈ L} ⊆ {b, d}

/-- A path meets a bordering bump only in one subpath that ends at
a common boundary foot, or avoids that bump. -/
def IsCoterminalOn (H R : Graph V E) (p q a b : V) : Prop :=
  Disjoint V(R) V(H) ∨ ∃ K x y, IsGraphPathWithEnds H K x y ∧
    (y = p ∨ y = q) ∧ (y = a ∨ y = b) ∧ K ≤ R ∧ V(R) ∩ V(H) = V(K)

/-- Coterminality is preserved when the path direction is reversed. -/
theorem coterminal_swap {B P : Graph V E} {p q u v : V}
    (h : IsCoterminalOn B P p q u v) : IsCoterminalOn B P p q v u := by
  rcases h with hd | ⟨K, a, b, hK, hf, hends, hKP, hV⟩
  · exact Or.inl hd
  · exact Or.inr ⟨K, a, b, hK, hf, hends.symm, hKP, hV⟩

/-- A vertex off the bordering bump can reach an off-border endpoint of a
coterminal path without using the bordering bump. -/
theorem coterminal_subpath_avoiding_border {G B P : Graph V E} {p q u v w : V}
    (hP : IsGraphPathWithEnds G P u v) (h : IsCoterminalOn B P p q u v)
    (hu : u ∉ V(B)) (hw : w ∈ V(P)) (hwB : w ∉ V(B)) :
    ∃ J, J ≤ P ∧ IsGraphPathWithEnds G J w u ∧ Disjoint V(J) V(B) := by
  rcases h with hd | ⟨K, x, z, hK, _, hends, hKP, hV⟩
  · obtain ⟨J, hJ, _, hJpath⟩ := hP.exists_subpath hw hP.left_mem
    exact ⟨J, hJ, hJpath, hd.mono_left hJ.vertexSet_mono⟩
  have hz : z = v := hends.resolve_left (fun e => hu (e ▸ hK.le.vertexSet_mono hK.right_mem))
  subst z
  have hxB := hK.le.vertexSet_mono hK.left_mem
  obtain ⟨R, N, hRP, hNP, hR, hN, hP', hRN, _⟩ := hP.exists_split_at
    (hKP.vertexSet_mono hK.left_mem)
  have he : N = K := eq_of_isGraphPathWithEnds_le hP (hN.mono hP.le) hNP
    ⟨hKP.trans hP.le, hK.2⟩ hKP
  subst N
  have hwR : w ∈ V(R) := by
    have hw' : w ∈ V(R) ∪ V(K) := by rwa [← vertexSet_subgraphUnion P R K, hP']
    exact hw'.resolve_right (fun h => hwB (hK.le.vertexSet_mono h))
  obtain ⟨J, Z, hJR, _, hJ, hZ, _, hJZ, _⟩ := hR.exists_split_at hwR
  refine ⟨J, hJR.trans hRP, (hJ.mono (hRP.trans hP.le)).symm, disjoint_left.mpr ?_⟩
  intro y hyJ hyB
  have hyR := hJR.vertexSet_mono hyJ
  have hyP := hRP.vertexSet_mono hyR
  have hyK := hV ▸ (show y ∈ V(P) ∩ V(B) from ⟨hyP, hyB⟩)
  have ey : y = x := mem_singleton_iff.mp
    (hRN ▸ (show y ∈ V(R) ∩ V(K) from ⟨hyR, hyK⟩))
  subst y
  have ex : x = w := mem_singleton_iff.mp
    (hJZ ▸ (show x ∈ V(J) ∩ V(Z) from ⟨hyJ, hZ.right_mem⟩))
  exact hwB (ex ▸ hxB)
private theorem occurs_in_middle_block {A B C : List V} {L : List V} (hL : L.Nodup)
    (he : L = A ++ B ++ C) {i : ℕ} (hi : i < L.length) (hx : L[i] ∈ B) :
    A.length ≤ i ∧ i < A.length + B.length := by
  subst L
  obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.mp hx
  have hlen : A.length + j < (A ++ B ++ C).length := by simp; omega
  have hget : (A ++ B ++ C)[A.length + j]'hlen = B[j] := by
    rw [List.getElem_append_left (show A.length + j < (A ++ B).length by simp; omega),
      List.getElem_append_right (show A.length ≤ A.length + j by omega)]
    simp only [Nat.add_sub_cancel_left]
  have e := nodup_getElem_inj hL hlen hi (hget.trans h)
  omega

/-- A bordering bump with at most two cross contacts can be compressed
to its two feet. The selected contacts are extended by ordered disjoint
subpaths of the bump. A cross path uses at most one such subpath. -/
theorem RimCross.compress_bump {S : Society V E} {H : Graph V E} {p q : V}
    (hH : IsBump S H p q) (W : GraphWalk H p q) (hW : W.IsSimple)
    (hWV : V(H) = {x | x ∈ W.support}) {A B : List V}
    (hL : (A ++ W.support ++ B).Nodup) (C : RimCross S.G (A ++ W.support ++ B))
    (hcount : ((V(C.P) ∪ V(C.Q)) ∩ V(H)).ncard ≤ 2) :
    ∃ D : RimCross S.G (A ++ [p, q] ++ B),
      C.P ≤ D.P ∧ V(D.P) ⊆ V(C.P) ∪ V(H) ∧
      C.Q ≤ D.Q ∧ V(D.Q) ⊆ V(C.Q) ∪ V(H) ∧
      IsCoterminalOn H D.P p q D.a D.c ∧ IsCoterminalOn H D.Q p q D.b D.d := by
  classical
  let L := A ++ W.support ++ B
  let L' := A ++ [p, q] ++ B
  let X := [C.a, C.b, C.c, C.d]
  have hX : X.Nodup := hL.sublist C.ordered
  obtain ⟨J, Z, he, hJ, hZ⟩ := List.sublist_append_iff.mp C.ordered
  obtain ⟨I, Y, he', hI, hY⟩ := List.sublist_append_iff.mp hJ
  have hparts : X = I ++ Y ++ Z := he.trans (congrArg (· ++ Z) he')
  have hnd := List.nodup_append.mp hL
  have hAY : Disjoint {x | x ∈ A} V(H) := Set.disjoint_left.mpr fun x hx h =>
    (List.nodup_append.mp hnd.1).2.2 x hx x (show x ∈ {x | x ∈ W.support} from hWV ▸ h) rfl
  have hBY : Disjoint {x | x ∈ B} V(H) := Set.disjoint_left.mpr fun x hx h =>
    hnd.2.2 x (List.mem_append.mpr (Or.inr (show x ∈ {x | x ∈ W.support} from hWV ▸ h))) x hx rfl
  have selP {x : V} (hx : x ∈ Y) : x ∈ V(H) := hWV.symm ▸ hY.subset hx
  have selX {x : V} (hx : x ∈ Y) : x ∈ X :=
    hparts.symm ▸ List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
  have inBlock {x : V} (hx : x ∈ X) (hp : x ∈ V(H)) : x ∈ Y := by
    rw [hparts] at hx
    rcases List.mem_append.mp hx with h | h
    · exact (List.mem_append.mp h).resolve_left (fun h => Set.disjoint_left.mp hAY (hI.subset h) hp)
    · exact (Set.disjoint_left.mp hBY (hZ.subset h) hp).elim
  have hYY : Y.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup (hY.nodup (show W.support.Nodup from hW)), ← Set.ncard_coe_finset]
    refine (ncard_le_ncard ?_ ((S.finite_V.subset hH.1.1.le.vertexSet_mono).subset inter_subset_right)).trans hcount
    intro x hx
    have hy : x ∈ Y := by simpa using hx
    refine ⟨?_, selP hy⟩
    rcases (by simpa [X] using selX hy : x = C.a ∨ x = C.b ∨ x = C.c ∨ x = C.d) with
      rfl | rfl | rfl | rfl
    · exact Or.inl C.pathP.left_mem
    · exact Or.inr C.pathQ.left_mem
    · exact Or.inl C.pathP.right_mem
    · exact Or.inr C.pathQ.right_mem
  have sets : {x | x ∈ L'} ⊆ {x | x ∈ L} := by
    intro x hx
    rcases (by simpa [L'] using hx : x ∈ A ∨ x = p ∨ x = q ∨ x ∈ B) with h | rfl | rfl | h
    · simp [L, h]
    · simp [L, W.start_mem_support]
    · simp [L, W.end_mem_support]
    · simp [L, h]
  have hPmat (x : V) (hx : x ∈ V(H)) : x ∈ L := by
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (show x ∈ {x | x ∈ W.support} from hWV ▸ hx))))
  obtain ⟨K, f, hKs, hK, hKd⟩ := exists_ordered_stubs hH hW hY hYY
  let g (x : V) := if x ∈ Y then f x else x
  let F (x : V) := if x ∈ Y then K x else singleVertexSubgraph S.G x
  have foot (x : V) (hx : x ∈ Y) : g x = p ∨ g x = q := by
    have h : f x ∈ [p, q] := hKs.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simpa [g, hx] using h
  have hmapsI : I.map g = I := by
    calc
      I.map g = I.map id := List.map_congr_left fun x hx => ite_eq_right
        (fun h => Set.disjoint_left.mp hAY (hI.subset hx) (selP h))
      _ = I := I.map_id
  have hmapsY : Y.map g = Y.map f := List.map_congr_left (fun x hx => ite_eq_left hx)
  have hmapsZ : Z.map g = Z := by
    calc
      Z.map g = Z.map id := List.map_congr_left fun x hx => ite_eq_right
        (fun h => Set.disjoint_left.mp hBY (hZ.subset hx) (selP h))
      _ = Z := Z.map_id
  have hordered : [g C.a, g C.b, g C.c, g C.d] <+ L' := by
    change X.map g <+ L'
    rw [hparts, List.map_append, List.map_append, hmapsI, hmapsY, hmapsZ]
    exact (hI.append hKs).append hZ
  have hFvs (x : V) (hx : x ∈ X) : V(F x) ⊆ {w | w ∈ L} := by
    by_cases h : x ∈ Y
    · simp only [F, ite_eq_left h]
      exact fun _ hz => hPmat _ ((hK x h).1.le.vertexSet_mono hz)
    · simp only [F, ite_eq_right h, vertexSet_singleVertexSubgraph, singleton_subset_iff]
      exact C.ordered.subset hx
  have hFpath (x : V) (hxG : x ∈ V(S.G)) : IsGraphPathWithEnds S.G (F x) x (g x) := by
    by_cases h : x ∈ Y
    · simpa [F, g, h] using (hK x h).1.mono hH.1.1.le
    · simpa only [F, g, ite_eq_right h] using
        (show IsGraphPathWithEnds S.G (singleVertexSubgraph S.G x) x x by
          let J : GraphWalk S.G x x := .nil hxG
          have hJ : J.IsSimple := by change [x].Nodup; simp
          have heq : walkSubgraph J = singleVertexSubgraph S.G x := by
            refine (Compatible.of_le_le (walkSubgraph_le J) (singleVertexSubgraph_le hxG)).ext ?_ ?_
            · rw [vertexSet_walkSubgraph, vertexSet_singleVertexSubgraph]
              ext z; simp [J]
            · rw [edgeSet_walkSubgraph, edgeSet_singleVertexSubgraph]
              ext e; simp [J]
          exact heq ▸ isGraphPathWithEnds_walkSubgraph hJ)
  have hFmem (x : V) (hxG : x ∈ V(S.G)) : x ∈ V(F x) := (hFpath x hxG).left_mem
  have hFclean (x : V) : V(F x) ∩ {x | x ∈ L'} ⊆ {g x} := by
    intro z hz
    by_cases h : x ∈ Y
    · have hzK : z ∈ V(K x) := by simpa [F, h] using hz.1
      have hzH := (hK x h).1.le.vertexSet_mono hzK
      have hzL : z ∈ (A ++ [p, q] ++ B) := hz.2
      have hzEnd : z = p ∨ z = q := by
        rcases (by simpa using hzL : z ∈ A ∨ z = p ∨ z = q ∨ z ∈ B) with hA | hp | hq | hB
        · exact (Set.disjoint_left.mp hAY hA hzH).elim
        · exact Or.inl hp
        · exact Or.inr hq
        · exact (Set.disjoint_left.mp hBY hB hzH).elim
      have hzBar := hzEnd.elim (fun e => e.symm ▸ hH.1.2.2.1) (fun e => e.symm ▸ hH.1.2.2.2)
      simpa [g, h] using (hK x h).2 (show z ∈ V(K x) ∩ S.Ω.bar from ⟨hzK, hzBar⟩)
    · simpa [F, g, h] using hz.1
  have hFdis {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
      Disjoint V(F x) V(F y) := by
    by_cases hx' : x ∈ Y <;> by_cases hy' : y ∈ Y
    · simpa [F, hx', hy'] using hKd x hx' y hy' hxy
    · simp only [F, ite_eq_left hx', ite_eq_right hy', vertexSet_singleVertexSubgraph, disjoint_singleton_right]
      exact fun h => hy' (inBlock hy ((hK x hx').1.le.vertexSet_mono h))
    · simp only [F, ite_eq_right hx', ite_eq_left hy', vertexSet_singleVertexSubgraph, disjoint_singleton_left]
      exact fun h => hx' (inBlock hx ((hK y hy').1.le.vertexSet_mono h))
    · simpa [F, hx', hy'] using hxy
  have lift {R : Graph V E} {x y : V} (hR : IsGraphPathWithEnds S.G R x y)
      (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
      (hclean : V(R) ∩ {x | x ∈ L} ⊆ {x, y}) :
      ∃ T, IsGraphPathWithEnds S.G T (g x) (g y) ∧
        V(T) = V(F x) ∪ V(R) ∪ V(F y) ∧ R ≤ T ∧ F x ≤ T ∧ F y ≤ T ∧
        V(T) ∩ {x | x ∈ L'} ⊆ {g x, g y} := by
    have hxG := hR.le.vertexSet_mono hR.left_mem
    have hyG := hR.le.vertexSet_mono hR.right_mem
    have dis := hFdis hx hy hxy
    have hR₁ : V(F x) ∩ V(R) = {x} := by
      refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.mpr ⟨hFmem x hxG, hR.left_mem⟩)
      exact (hclean ⟨hz.2, hFvs x hx hz.1⟩).resolve_right
        (fun e => Set.disjoint_left.mp dis (e ▸ hz.1) (hFmem y hyG))
    let J := subgraphUnion S.G (F x) R
    have hJ : IsGraphPathWithEnds S.G J (g x) y := (hFpath x hxG).symm.subgraphUnion hR hR₁
    have hR₂ : V(J) ∩ V(F y) = {y} := by
      refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.mpr ⟨hJ.right_mem, hFmem y hyG⟩)
      rcases hz.1 with h | h
      · exact (Set.disjoint_left.mp dis h hz.2).elim
      · exact (hclean ⟨h, hFvs y hy hz.2⟩).resolve_left
          (fun e => Set.disjoint_left.mp dis (hFmem x hxG) (e ▸ hz.2))
    let T := subgraphUnion S.G J (F y)
    refine ⟨T, hJ.subgraphUnion (hFpath y hyG) hR₂, rfl,
      (le_subgraphUnion_right (hFpath x hxG).le hR.le).trans
        (le_subgraphUnion_left hJ.le (hFpath y hyG).le),
      (le_subgraphUnion_left (hFpath x hxG).le hR.le).trans
        (le_subgraphUnion_left hJ.le (hFpath y hyG).le),
      le_subgraphUnion_right hJ.le (hFpath y hyG).le, ?_⟩
    rintro z ⟨(hz | hz) | hz, hF⟩
    · exact Or.inl (hFclean x ⟨hz, hF⟩)
    · rcases hclean ⟨hz, sets hF⟩ with e | e
      · subst z
        exact Or.inl (hFclean x ⟨hFmem x hxG, hF⟩)
      · subst z
        exact Or.inr (hFclean y ⟨hFmem y hyG, hF⟩)
    · exact Or.inr (hFclean y ⟨hz, hF⟩)
  have ha : C.a ∈ X := by simp [X]
  have hb : C.b ∈ X := by simp [X]
  have hc : C.c ∈ X := by simp [X]
  have hd : C.d ∈ X := by simp [X]
  have ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ :
      (C.a ≠ C.b ∧ C.a ≠ C.c ∧ C.a ≠ C.d) ∧ (C.b ≠ C.c ∧ C.b ≠ C.d) ∧ C.c ≠ C.d := by
    simpa [X] using hX
  obtain ⟨P, hP, hPV, hPle, hPL, hPR, hPc⟩ := lift C.pathP ha hc hac C.cleanP
  obtain ⟨Q, hQ, hQV, hQle, hQL, hQR, hQc⟩ := lift C.pathQ hb hd hbd C.cleanQ
  have contact_dis {T : Graph V E} {x y z : V}
      (hT : IsGraphPathWithEnds S.G T y z)
      (hclean : V(T) ∩ {x | x ∈ L} ⊆ {y, z})
      (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hxy : x ≠ y) (hxz : x ≠ z) :
      Disjoint V(F x) V(T) := by
    refine Set.disjoint_left.mpr fun w hw hwT => ?_
    rcases hclean ⟨hwT, hFvs x hx hw⟩ with e | e
    · subst w
      exact Set.disjoint_left.mp (hFdis hx hy hxy) hw (hFmem y (hT.le.vertexSet_mono hT.left_mem))
    · subst w
      exact Set.disjoint_left.mp (hFdis hx hz hxz) hw (hFmem z (hT.le.vertexSet_mono hT.right_mem))
  have hPQ : Disjoint V(P) V(Q) := by
    rw [hPV, hQV]
    exact (((hFdis ha hb hab).union_right (contact_dis C.pathQ C.cleanQ ha hb hd hab had) |>.union_right
        (hFdis ha hd had)).union_left
      (((contact_dis C.pathP C.cleanP hb ha hc hab.symm hbc).symm.union_right C.disjoint).union_right
        (contact_dis C.pathP C.cleanP hd ha hc had.symm hcd.symm).symm)).union_left
      (((hFdis hc hb hbc.symm).union_right
        (contact_dis C.pathQ C.cleanQ hc hb hd hbc.symm hcd)).union_right (hFdis hc hd hcd))
  have old_P : ¬ (C.a ∈ Y ∧ C.c ∈ Y) := by
    rintro ⟨ha, hc⟩
    have ha' : X[0]'(by simp [X]) ∈ Y := ha
    have hc' : X[2]'(by simp [X]) ∈ Y := hc
    have hl := occurs_in_middle_block hX hparts (i := 0) (by simp [X]) ha'
    have hr := occurs_in_middle_block hX hparts (i := 2) (by simp [X]) hc'
    omega
  have old_Q : ¬ (C.b ∈ Y ∧ C.d ∈ Y) := by
    rintro ⟨hb, hd⟩
    have hb' : X[1]'(by simp [X]) ∈ Y := hb
    have hd' : X[3]'(by simp [X]) ∈ Y := hd
    have hl := occurs_in_middle_block hX hparts (i := 1) (by simp [X]) hb'
    have hr := occurs_in_middle_block hX hparts (i := 3) (by simp [X]) hd'
    omega
  have contains {R T : Graph V E} {x y : V} (hx : x ∈ X) (hy : y ∈ X)
      (hV : V(T) = V(F x) ∪ V(R) ∪ V(F y)) (hL : F x ≤ T) (hR : F y ≤ T)
      (hclean : V(R) ∩ {x | x ∈ L} ⊆ {x, y}) (hn : ¬ (x ∈ Y ∧ y ∈ Y)) :
      Disjoint V(T) V(H) ∨
        ∃ K a b, IsGraphPathWithEnds H K a b ∧ (b = p ∨ b = q) ∧ (b = g x ∨ b = g y) ∧
          K ≤ T ∧ V(T) ∩ V(H) = V(K) := by
    have included {z : V} (hz : z ∈ Y) : V(F z) ⊆ V(H) := by
      simpa [F, hz] using (hK z hz).1.le.vertexSet_mono
    have excluded {z : V} (hz : z ∈ X) (hn : z ∉ Y) : Disjoint V(F z) V(H) := by
      simpa [F, hn] using fun h => hn (inBlock hz h)
    rw [hV]
    by_cases hx' : x ∈ Y
    · have hy' : y ∉ Y := fun h => hn ⟨hx', h⟩
      refine Or.inr ⟨F x, x, g x, ?_, foot x hx', Or.inl rfl, hL, subset_antisymm ?_ ?_⟩
      · simpa [F, g, hx'] using (hK x hx').1
      · rintro w ⟨(hw | hw) | hw, hwH⟩
        · exact hw
        · rcases hclean ⟨hw, hPmat w hwH⟩ with e | e
          · subst w
            simpa [F, hx'] using (hK x hx').1.left_mem
          · subst w
            exact (hy' (inBlock hy hwH)).elim
        · exact (Set.disjoint_left.mp (excluded hy hy') hw hwH).elim
      · exact fun _ h => ⟨Or.inl (Or.inl h), included hx' h⟩
    · by_cases hy' : y ∈ Y
      · refine Or.inr ⟨F y, y, g y, ?_, foot y hy', Or.inr rfl, hR, subset_antisymm ?_ ?_⟩
        · simpa [F, g, hy'] using (hK y hy').1
        · rintro w ⟨(hw | hw) | hw, hwH⟩
          · exact (Set.disjoint_left.mp (excluded hx hx') hw hwH).elim
          · rcases hclean ⟨hw, hPmat w hwH⟩ with e | e
            · subst w
              exact (hx' (inBlock hx hwH)).elim
            · subst w
              simpa [F, hy'] using (hK y hy').1.left_mem
          · exact hw
        · exact fun _ h => ⟨Or.inr h, included hy' h⟩
      · exact Or.inl (((excluded hx hx').union_left (Set.disjoint_left.mpr fun w hw hwH =>
          (hclean ⟨hw, hPmat w hwH⟩).elim (fun e => hx' (inBlock hx (e ▸ hwH)))
            (fun e => hy' (inBlock hy (e ▸ hwH))))).union_left (excluded hy hy'))
  have bounds {R T : Graph V E} {x y : V} (hR : IsGraphPathWithEnds S.G R x y)
      (hV : V(T) = V(F x) ∪ V(R) ∪ V(F y)) : V(T) ⊆ V(R) ∪ V(H) := by
    rw [hV]
    have stub_bound {z : V} (hz : z ∈ V(R)) : V(F z) ⊆ V(R) ∪ V(H) := by
      by_cases h : z ∈ Y
      · exact ((show F z = K z from ite_eq_left h) ▸ (hK z h).1.le.vertexSet_mono).trans subset_union_right
      · simpa [F, h] using (show z ∈ V(R) ∪ V(H) from Or.inl hz)
    exact union_subset (union_subset (stub_bound hR.left_mem) subset_union_left) (stub_bound hR.right_mem)
  have bp := bounds C.pathP hPV
  have bq := bounds C.pathQ hQV
  exact ⟨⟨P, Q, g C.a, g C.b, g C.c, g C.d, hP, hQ, hPQ, hordered, hPc, hQc⟩,
    hPle, bp, hQle, bq, contains ha hc hPV hPL hPR C.cleanP old_P,
    contains hb hd hQV hQL hQR C.cleanQ old_Q⟩

private theorem fourEntries_sublist {L : List V} {i j k l : Fin L.length}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    [L.get i, L.get j, L.get k, L.get l] <+ L := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let f : Fin 4 → Fin L.length := ![i, j, k, l]
  have hf : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | exact ((by decide : ¬ _ < _) hab).elim
      | exact hij | exact hjk | exact hkl
      | exact hij.trans hjk | exact hjk.trans hkl | exact hij.trans (hjk.trans hkl)
  exact ⟨OrderEmbedding.ofStrictMono f hf, fun a => by fin_cases a <;> rfl⟩

/-- The ends of disjoint frame-clean crossing paths can be listed in
the linear order of an orbit. The underlying paths are preserved. -/
theorem RimCross.of_crossing_paths_in_orbit {Ω : CyclicPerm V} {G : Graph V E}
    {L : List V} (hΩ : Ω.IsOrbitList L)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds G P a c) (hQ : IsGraphPathWithEnds G Q b d)
    (hPc : V(P) ∩ Ω.bar ⊆ {a,c}) (hQc : V(Q) ∩ Ω.bar ⊆ {b,d})
    (hdis : Disjoint V(P) V(Q)) (hcross : Ω.Crosses a c b d) :
    ∃ C : RimCross G L, [C.a, C.b, C.c, C.d].Perm [a, b, c, d] ∧
      ((C.P = P ∧ C.Q = Q) ∨ (C.P = Q ∧ C.Q = P)) := by
  obtain ⟨hnd, hne, hbar', hstep⟩ := hΩ
  have hbar : Ω.bar = {x | x ∈ L} := hbar'.symm
  let W := CyclicPerm.ofNodupList L hnd hne
  have hrest : W.IsRestriction Ω.bar Ω := by
    refine ⟨?_, fun x hx => ?_⟩
    · change Ω.bar = {v | v ∈ L} ∩ Ω.bar
      rw [hbar', inter_self]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hbar ▸ hx)
      refine ⟨1, le_rfl, ?_, Ω.toFun_mem hx, fun _ _ _ => by omega⟩
      rw [Function.iterate_one, CyclicPerm.ofNodupList_toFun_getElem L hnd hne hi, hstep i hi]
  have hcross₀ : W.Crosses a c b d := (hrest.crosses_iff.mp hcross).2.2.2.2
  have hFeet : ∀ x ∈ [a,b,c,d], x ∈ Ω.bar := by
    intro x hx
    rcases hcross with h | h
    · exact h.2.1 x hx
    · apply h.2.1 x
      change x ∈ ([a,b,c,d] : List V).reverse
      exact List.mem_reverse.mpr hx
  have orient {R : Graph V E} {x y : V} (hR : IsGraphPathWithEnds G R x y)
      (hclean : V(R) ∩ Ω.bar ⊆ {x,y}) (hx : x ∈ Ω.bar) (hy : y ∈ Ω.bar)
      (hne : x ≠ y) :
      ∃ (i j : Fin L.length), i < j ∧ IsGraphPathWithEnds G R (L.get i) (L.get j) ∧
        (V(R) ∩ {z | z ∈ L} ⊆ {L.get i,L.get j}) ∧
        ((L.get i = x ∧ L.get j = y) ∨ (L.get i = y ∧ L.get j = x)) := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hbar ▸ hx)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hbar ▸ hy)
    have hn : i ≠ j := fun h => hne (hi.symm.trans (h ▸ hj))
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact ⟨i,j,hlt,hi.symm ▸ hj.symm ▸ hR, hi.symm ▸ hj.symm ▸ hbar ▸ hclean, Or.inl ⟨hi,hj⟩⟩
    · exact ⟨j,i,hgt,hi.symm ▸ hj.symm ▸ hR.symm,
        hi.symm ▸ hj.symm ▸ hbar ▸ hclean.trans (pair_comm x y).subset, Or.inr ⟨hj,hi⟩⟩
  have hcne : a ≠ c ∧ b ≠ d := by
    rcases hcross with h | h
    · have hh := h.1
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
      exact ⟨hh.1.2.1, hh.2.1.2⟩
    · have hh := h.1
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
      exact ⟨fun e => hh.2.1.2 e.symm, fun e => hh.1.2.1 e.symm⟩
  obtain ⟨i, j, hij, hP', hPcl, hPi⟩ :=
    orient hP hPc (hFeet a (by simp)) (hFeet c (by simp)) hcne.1
  obtain ⟨k, l, hkl, hQ', hQcl, hQi⟩ :=
    orient hQ hQc (hFeet b (by simp)) (hFeet d (by simp)) hcne.2
  have hcross' : (CyclicPerm.ofNodupList L hnd hne).Crosses (L.get i) (L.get j) (L.get k) (L.get l) := by
    rcases hPi with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
      rcases hQi with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> rw [hi, hj, hk, hl]
    · exact hcross₀
    · exact hcross₀.swap_right
    · exact hcross₀.swap_left
    · exact hcross₀.swap_left.swap_right
  have hPi' : [L.get i, L.get j].Perm [a, c] := by
    rcases hPi with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj]
    exact List.Perm.swap _ _ _
  have hQi' : [L.get k, L.get l].Perm [b, d] := by
    rcases hQi with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> rw [hk, hl]
    exact List.Perm.swap _ _ _
  rcases (CyclicPerm.ofNodupList_crosses_iff L hnd hne hij j.isLt hkl l.isLt).mp hcross'
    with h | h
  · refine ⟨⟨P, Q, L.get i, L.get k, L.get j, L.get l, hP', hQ',
      hdis, fourEntries_sublist h.1 h.2.1 h.2.2, hPcl, hQcl⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans
      ((hPi'.append hQi').trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  · refine ⟨⟨Q, P, L.get k, L.get i, L.get l, L.get j, hQ', hP',
      hdis.symm, fourEntries_sublist h.1 h.2.1 h.2.2, hQcl, hPcl⟩, ?_, Or.inr ⟨rfl, rfl⟩⟩
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans
      ((hQi'.append hPi').trans (List.perm_append_comm.trans
        (List.Perm.cons _ (List.Perm.swap _ _ _))))

/-- A clean cross in a society with the specified rim cycle can be
listed in the linear order of that rim. The paths and the four feet
are preserved, up to their order and orientation. -/
theorem RimCross.of_clean_cross_in_orbit {T : Society V E} {G : Graph V E} (hle : T.G ≤ G)
    {L : List V} (hΩ : T.Ω.IsOrbitList L)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump T P a c) (hQ : IsBump T Q b d)
    (hdis : Disjoint V(P) V(Q)) (hcross : T.Ω.Crosses a c b d) :
    ∃ C : RimCross G L, [C.a, C.b, C.c, C.d].Perm [a, b, c, d] ∧
      ((C.P = P ∧ C.Q = Q) ∨ (C.P = Q ∧ C.Q = P)) :=
  RimCross.of_crossing_paths_in_orbit hΩ (hP.1.1.mono hle) (hQ.1.1.mono hle) hP.2 hQ.2 hdis hcross

/-- A clean cross in a society with the specified rim cycle can be
listed in the linear order of that rim. -/
theorem RimCross.of_clean_cross {T : Society V E} {G : Graph V E} (hle : T.G ≤ G)
    {L : List V} (hnd : L.Nodup) (hne : L ≠ [])
    (hΩ : T.Ω = CyclicPerm.ofNodupList L hnd hne)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump T P a c) (hQ : IsBump T Q b d)
    (hdis : Disjoint V(P) V(Q)) (hcross : T.Ω.Crosses a c b d) :
    ∃ C : RimCross G L, [C.a, C.b, C.c, C.d].Perm [a, b, c, d] ∧
      ((C.P = P ∧ C.Q = Q) ∨ (C.P = Q ∧ C.Q = P)) :=
  RimCross.of_clean_cross_in_orbit hle (hΩ.symm ▸ CyclicPerm.isOrbitList_ofNodupList L hnd hne)
    hP hQ hdis hcross

/-- Clean and orient a cross in a society whose boundary order is given
by an orbit list. Each new path is contained in one original cross path. -/
theorem RimCross.of_cross_in_orbit {T : Society V E} {G : Graph V E} (hle : T.G ≤ G)
    {L : List V} (hΩ : T.Ω.IsOrbitList L) {P Q : Graph V E} (h : T.IsCross P Q) :
    ∃ C : RimCross G L, (C.P ≤ P ∧ C.Q ≤ Q) ∨ (C.P ≤ Q ∧ C.Q ≤ P) := by
  obtain ⟨hd, a, c, b, d, hP, hQ, hc⟩ := h
  obtain ⟨P', hP', Q', hQ', a', c', b', d', hP'', hQ'', hd', hc'⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hP hQ hd hc
  obtain ⟨C, _, (⟨he₁, he₂⟩ | ⟨he₁, he₂⟩)⟩ := RimCross.of_clean_cross_in_orbit hle hΩ
    (⟨hP''.1, hP''.2.subset⟩ : IsBump T P' a' c') (⟨hQ''.1, hQ''.2.subset⟩ : IsBump T Q' b' d') hd' hc'
  · exact ⟨C, Or.inl ⟨he₁.symm ▸ hP', he₂.symm ▸ hQ'⟩⟩
  · exact ⟨C, Or.inr ⟨he₁.symm ▸ hQ', he₂.symm ▸ hP'⟩⟩

private theorem ends_sublist_support {G : Graph V E} {a b : V}
    (W : GraphWalk G a b) (hab : a ≠ b) : [a, b] <+ W.support := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  have hlen : 1 < W.support.length := by
    have hp := List.length_pos_of_ne_nil W.support_ne_nil
    by_contra! h
    have he : W.support.length - 1 = 0 := by omega
    exact hab ((support_getElem_zero W hp).symm.trans
      (by simpa only [he] using support_getElem_last W))
  let f : Fin 2 → Fin W.support.length := ![⟨0, by omega⟩, ⟨W.support.length - 1, by omega⟩]
  have hf : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ((by decide : ¬ _ < _) hij).elim
      | show 0 < W.support.length - 1
        omega
  refine ⟨OrderEmbedding.ofStrictMono f hf, fun i => ?_⟩
  fin_cases i
  · exact (support_getElem_zero W (by omega)).symm
  · exact (support_getElem_last W).symm

private theorem unchanged_inter_of_extension {R T H K : Graph V E} (hRT : R ≤ T)
    (hT : V(T) ⊆ V(R) ∪ V(K)) (hHK : Disjoint V(H) V(K)) :
    V(T) ∩ V(H) = V(R) ∩ V(H) := by
  refine subset_antisymm (fun _ hz => ⟨(hT hz.1).resolve_right
    (Set.disjoint_left.mp hHK hz.2), hz.2⟩) (inter_subset_inter_left _ hRT.vertexSet_mono)

private theorem RimCross.isBump_of_ambient_order {S : Society V E} {L : List V}
    (C : RimCross S.G L) (hL : S.Ω.IsClockwiseSeq L)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ L}) :
    IsBump S C.P C.a C.c ∧ IsBump S C.Q C.b C.d ∧
      S.Ω.IsClockwiseSeq [C.a, C.b, C.c, C.d] := by
  have hcyc := hL.sublist C.ordered
  have ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ :
      (C.a ≠ C.b ∧ C.a ≠ C.c ∧ C.a ≠ C.d) ∧ (C.b ≠ C.c ∧ C.b ≠ C.d) ∧ C.c ≠ C.d := by
    simpa using hcyc.1
  exact ⟨⟨⟨C.pathP, hac, hcyc.2.1 _ (by simp), hcyc.2.1 _ (by simp)⟩,
    fun _ h => C.cleanP ⟨h.1, hbar ⟨Or.inl h.1, h.2⟩⟩⟩,
    ⟨⟨C.pathQ, hbd, hcyc.2.1 _ (by simp), hcyc.2.1 _ (by simp)⟩,
    fun _ h => C.cleanQ ⟨h.1, hbar ⟨Or.inr h.1, h.2⟩⟩⟩, hcyc⟩

private def RimCross.reindex {G : Graph V E} {L L' : List V} (C : RimCross G L)
    (h : L = L') : RimCross G L' :=
  ⟨C.P, C.Q, C.a, C.b, C.c, C.d, C.pathP, C.pathQ, C.disjoint,
    h ▸ C.ordered, h ▸ C.cleanP, h ▸ C.cleanQ⟩

/-- Compress both bordering bump blocks of a strip cross with at most
two contacts on each. The compressed rim retains the exact four-foot
clockwise order, and each new cross path is coterminal with both bump
paths. -/
theorem RimCross.lift_across_two_borders {S : Society V E} {H K : Graph V E} {p q r s : V}
    (hH : IsBump S H p q) (hK : IsBump S K r s)
    (W : GraphWalk H p q) (J : GraphWalk K r s) (hW : W.IsSimple) (hJ : J.IsSimple)
    (hHV : V(H) = {x | x ∈ W.support}) (hKV : V(K) = {x | x ∈ J.support})
    (hHK : Disjoint V(H) V(K)) {A B : List V}
    (hL : (W.support ++ A ++ J.support ++ B).Nodup)
    (C : RimCross S.G (W.support ++ A ++ J.support ++ B))
    (hC : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ W.support ++ A ++ J.support ++ B})
    (hcountH : ((V(C.P) ∪ V(C.Q)) ∩ V(H)).ncard ≤ 2)
    (hcountK : ((V(C.P) ∪ V(C.Q)) ∩ V(K)).ncard ≤ 2)
    (hclock : S.Ω.IsClockwiseSeq ([p, q] ++ A ++ [r, s] ++ B)) :
    ∃ D : RimCross S.G ([p, q] ++ A ++ [r, s] ++ B),
      IsBump S D.P D.a D.c ∧ IsBump S D.Q D.b D.d ∧ S.Ω.IsClockwiseSeq [D.a, D.b, D.c, D.d] ∧
      IsCoterminalOn H D.P p q D.a D.c ∧ IsCoterminalOn H D.Q p q D.b D.d ∧
      IsCoterminalOn K D.P r s D.a D.c ∧ IsCoterminalOn K D.Q r s D.b D.d ∧
      V(D.P) ∪ V(D.Q) ⊆ V(C.P) ∪ V(C.Q) ∪ V(H) ∪ V(K) := by
  let A' := A ++ J.support ++ B
  have resh : W.support ++ A ++ J.support ++ B = [] ++ W.support ++ A' := by
    simp [A', List.append_assoc]
  let C' := C.reindex resh
  have hP : C'.P = C.P := rfl
  have hQ : C'.Q = C.Q := rfl
  obtain ⟨D, hDP, hDPV, hDQ, hDQV, hDHp, hDHq⟩ :=
    RimCross.compress_bump hH W hW hHV (resh ▸ hL) C' (by simpa only [hP, hQ] using hcountH)
  have hDnd : ([] ++ [p, q] ++ A').Nodup := by
    have hsub : ([] ++ [p, q] ++ A') <+ ([] ++ W.support ++ A') :=
      (List.Sublist.refl []).append (ends_sublist_support W hH.1.2.1) |>.append (List.Sublist.refl _)
    exact (resh ▸ hL).sublist hsub
  have hDcnt : ((V(D.P) ∪ V(D.Q)) ∩ V(K)).ncard ≤ 2 := by
    rw [union_inter_distrib_right, unchanged_inter_of_extension hDP hDPV hHK.symm,
      unchanged_inter_of_extension hDQ hDQV hHK.symm, ← union_inter_distrib_right, hP, hQ]
    exact hcountK
  have resh' : [] ++ [p, q] ++ A' = ([p, q] ++ A) ++ J.support ++ B := by
    simp [A', List.append_assoc]
  let D' := D.reindex resh'
  have hDP' : D'.P = D.P := rfl
  have hDQ' : D'.Q = D.Q := rfl
  obtain ⟨Z, hEP, hEPV, hEQ, hEQV, hEKp, hEKq⟩ :=
    RimCross.compress_bump hK J hJ hKV (resh' ▸ hDnd) D' (by simpa only [hDP', hDQ'] using hDcnt)
  change RimCross S.G ([p, q] ++ A ++ [r, s] ++ B) at Z
  have support : V(Z.P) ∪ V(Z.Q) ⊆ V(C.P) ∪ V(C.Q) ∪ V(H) ∪ V(K) := by
    intro x hx
    have expand {F R T : Graph V E} (hFR : V(F) ⊆ V(R) ∪ V(K))
        (hRT : V(R) ⊆ V(T) ∪ V(H)) (hT : V(T) ⊆ V(C.P) ∪ V(C.Q))
        (h : x ∈ V(F)) : x ∈ (V(C.P) ∪ V(C.Q)) ∪ V(H) ∪ V(K) :=
      (((hFR h).elim
        (fun h => Or.inl ((hRT h).elim (fun h => Or.inl (hT h)) Or.inr)) Or.inr))
    exact hx.elim
      (expand (by simpa only [hDP'] using hEPV) (by simpa only [hP] using hDPV) subset_union_left)
      (expand (by simpa only [hDQ'] using hEQV) (by simpa only [hQ] using hDQV) subset_union_right)
  have hbar : (V(Z.P) ∪ V(Z.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ [p, q] ++ A ++ [r, s] ++ B} := by
    rintro x ⟨hx, hxBar⟩
    have put (hx' : x ∈ (V(C.P) ∪ V(C.Q)) ∪ V(H) ∪ V(K)) :
        x ∈ [p, q] ++ A ++ [r, s] ++ B := by
      have hHV' (hxH : x ∈ V(H)) : x ∈ [p, q] ++ A ++ [r, s] ++ B := by
        rcases hH.2 ⟨hxH, hxBar⟩ with rfl | rfl <;> simp
      have hKV' (hxK : x ∈ V(K)) : x ∈ [p, q] ++ A ++ [r, s] ++ B := by
        rcases hK.2 ⟨hxK, hxBar⟩ with rfl | rfl <;> simp
      rcases hx' with (h | h) | h
      · have hxR : x ∈ W.support ++ A ++ J.support ++ B := hC ⟨h, hxBar⟩
        simp only [List.mem_append] at hxR
        rcases hxR with ((h | h) | h) | h
        · exact hHV' (hHV.symm ▸ (show x ∈ {z | z ∈ W.support} from h))
        · simp [h]
        · exact hKV' (hKV.symm ▸ (show x ∈ {z | z ∈ J.support} from h))
        · simp [h]
      · exact hHV' h
      · exact hKV' h
    exact put (support hx)
  obtain ⟨hEP', hEQ', hcyc⟩ := Z.isBump_of_ambient_order hclock hbar
  have preserve {R T : Graph V E} {x y a b : V}
      (hRT : R ≤ T) (hTV : V(T) ⊆ V(R) ∪ V(K)) (hR : IsCoterminalOn H R p q x y)
      (hTc : V(T) ∩ S.Ω.bar ⊆ {a, b}) :
      IsCoterminalOn H T p q a b := by
    have he := unchanged_inter_of_extension hRT hTV hHK
    rcases hR with h | ⟨F, u, v, hp, hv, _, hFT, hFV⟩
    · exact Or.inl (disjoint_iff_inter_eq_empty.mpr (he.trans (disjoint_iff_inter_eq_empty.mp h)))
    · have hvBar := hv.elim (fun e => e.symm ▸ hH.1.2.2.1) (fun e => e.symm ▸ hH.1.2.2.2)
      exact Or.inr ⟨F, u, v, hp, hv, hTc ⟨(hFT.trans hRT).vertexSet_mono hp.right_mem, hvBar⟩,
        hFT.trans hRT, he.trans hFV⟩
  exact ⟨Z, hEP', hEQ', hcyc,
    preserve (hDP' ▸ hEP) (hDP' ▸ hEPV) hDHp hEP'.2,
    preserve (hDQ' ▸ hEQ) (hDQ' ▸ hEQV) hDHq hEQ'.2,
    hEKp, hEKq, support⟩

/-- An orbit list retains the clockwise order of its cyclic permutation. -/
theorem orbit_clockwise {Ω : CyclicPerm V} {L : List V} (h : Ω.IsOrbitList L) :
    Ω.IsClockwiseSeq L := by
  refine ⟨h.1, fun v hv => h.2.2.1 ▸ hv, fun i hi => ⟨1, le_rfl, ?_, ?_, ?_⟩⟩
  · rw [Function.iterate_one]
    exact h.2.2.2 i hi
  · exact List.getElem_mem _
  · intro j hj hj' _
    omega

private theorem orbit_of_clockwise {Ω : CyclicPerm V} {L : List V}
    (h : Ω.IsClockwiseSeq L) (hL : L ≠ []) (hbar : {x | x ∈ L} = Ω.bar) :
    Ω.IsOrbitList L := by
  refine ⟨h.1, hL, hbar, fun i hi => ?_⟩
  obtain ⟨n, hn, he, _, hmin⟩ := h.2.2 i hi
  have hn₁ : n = 1 := by
    by_contra heb
    apply hmin 1 le_rfl (by omega)
    rw [hbar]
    exact Ω.iterate_mem 1 (h.2.1 _ (List.getElem_mem hi))
  simpa [hn₁] using he

/-- A cyclic shift of the starting point preserves the orbit. -/
theorem orbit_append_comm {Ω : CyclicPerm V} {A B : List V}
    (h : Ω.IsOrbitList (A ++ B)) : Ω.IsOrbitList (B ++ A) := by
  refine orbit_of_clockwise (orbit_clockwise h).append_comm ?_ ?_
  · exact fun he => (h.2.1 (by
      have hZ := List.append_eq_nil_iff.mp he
      rw [hZ.1, hZ.2]
      rfl))
  · rw [← h.2.2.1]
    ext x
    simp [or_comm]

private theorem orbit_iterate_getElem {Ω : CyclicPerm V} {L : List V} (hL : Ω.IsOrbitList L)
    {i : ℕ} (hi : i < L.length) (n : ℕ) :
    (Ω.toFun^[n]) (L[i]) = L[(i + n) % L.length]'(Nat.mod_lt _ (by omega)) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hL.2.2.2]
    congr 1
    rw [Nat.mod_add_mod]
    rw [Nat.add_assoc]

private theorem intervalList_eq_middle_of_orbit {Ω : CyclicPerm V} {a b : V} {A B C : List V}
    (h : Ω.IsOrbitList (A ++ [a] ++ B ++ [b] ++ C)) (ha : a ∈ Ω.bar) (hb : b ∈ Ω.bar) :
    Ω.intervalList ha hb = B := by
  let L := A ++ [a] ++ B ++ [b] ++ C
  let i := A.length
  let j := A.length + 1 + B.length
  have hlen : L.length = j + 1 + C.length := by simp [L, j]; omega
  have hi : i < L.length := by dsimp [i, j] at *; omega
  have hj : j < L.length := by omega
  have hi' : L[i] = a := by simp [L, i, List.getElem_append_right]
  have hj' : L[j] = b := by
    let M := A ++ [a] ++ B
    have hm : M.length = j := by simp [M, j]; omega
    change ((M ++ [b]) ++ C)[j]'hj = b
    rw [List.getElem_append_left (by simp [hm])]
    rw [List.getElem_append_right (by rw [hm])]
    simp only [hm, Nat.sub_self, List.getElem_cons_zero]
  have step (n : ℕ) (hn : n ≤ j - i) :
      (Ω.toFun^[n]) a = L[i + n]'(by omega) := by
    have e := orbit_iterate_getElem (L := L) h hi n
    simpa [hi', Nat.mod_eq_of_lt (show i + n < L.length by omega)] using e
  have hstep : Ω.hitStep ha hb = j - i := by
    have hj₁ : 1 ≤ j - i := by dsimp [i, j]; omega
    rcases lt_trichotomy (Ω.hitStep ha hb) (j - i) with hlt | he | hgt
    · have hp := (step _ hlt.le).symm.trans (Ω.iterate_hitStep ha hb)
      have he := nodup_getElem_inj h.1 (show i + Ω.hitStep ha hb < L.length by omega) hj (hp.trans hj'.symm)
      omega
    · exact he
    · have hh := step (j - i) le_rfl
      have hjk : L[i + (j - i)]'(by omega) = L[j]'hj := by congr 1; omega
      exact (Ω.iterate_ne_of_lt_hitStep ha hb hj₁ hgt ((hh.trans hjk).trans hj')).elim
  have hlen' : (Ω.intervalList ha hb).length = B.length := by
    rw [Ω.length_intervalList, hstep]
    dsimp [i, j]
    omega
  refine List.ext_getElem hlen' fun k hk hkB => ?_
  have hn : k + 1 ≤ j - i := by dsimp [i, j]; omega
  have get : L[i + (k + 1)]'(by omega) = B[k]'hkB := by
    dsimp [L, i]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp)]
    congr 1
    simp only [List.length_append, List.length_singleton]
    omega
  rw [Ω.getElem_intervalList ha hb hk, step (k + 1) hn, get]

private theorem intervalList_decomposition {Ω : CyclicPerm V} {s a b t : V}
    (hs : s ∈ Ω.bar) (ha : a ∈ Ω.bar) (hb : b ∈ Ω.bar) (ht : t ∈ Ω.bar)
    (hc : Ω.IsClockwiseSeq [s, a, b, t]) :
    Ω.intervalList hs ht = Ω.intervalList hs ha ++ [a] ++ Ω.intervalList ha hb ++ [b] ++
      Ω.intervalList hb ht := by
  have hst : s ≠ t := by
    intro e
    have h := hc.1
    simp [e] at h
  have hsb : s ≠ b := by
    intro e
    have h := hc.1
    simp [e] at h
  obtain ⟨L, hL, hstart⟩ := Ω.exists_isOrbitList_starting_at hs
  cases L with
  | nil => exact (hL.2.1 rfl).elim
  | cons x L =>
    have hex : x = s := hstart (Nat.zero_lt_succ _)
    subst x
    have htL : t ∈ L := by
      have hfull : t ∈ ({v | v ∈ s :: L} : Set V) := hL.2.2.1.symm ▸ ht
      exact (List.mem_cons.mp hfull).resolve_left hst.symm
    obtain ⟨D, E, hDE⟩ := List.mem_iff_append.mp htL
    rw [hDE] at hL
    have hD : Ω.intervalList hs ht = D :=
      intervalList_eq_middle_of_orbit (A := []) (C := E) (by simpa [List.append_assoc] using hL) hs ht
    have hbt : b ∈ Ω.interval s t :=
      Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    have hbD : b ∈ D := hD ▸ (Ω.mem_intervalList_iff hs ht hst b).mpr hbt
    obtain ⟨F, H, hFH⟩ := List.mem_iff_append.mp hbD
    rw [hFH] at hD hL
    have hF : Ω.intervalList hs hb = F := intervalList_eq_middle_of_orbit
      (A := []) (C := H ++ [t] ++ E) (by simpa [List.append_assoc] using hL) hs hb
    have hab : a ∈ Ω.interval s b :=
      Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
    have haF : a ∈ F := hF ▸ (Ω.mem_intervalList_iff hs hb hsb a).mpr hab
    obtain ⟨I, J, hIJ⟩ := List.mem_iff_append.mp haF
    rw [hIJ] at hD hL
    have hI : Ω.intervalList hs ha = I :=
      intervalList_eq_middle_of_orbit (A := []) (C := J ++ [b] ++ H ++ [t] ++ E)
        (by simpa [List.append_assoc] using hL) hs ha
    have hJ : Ω.intervalList ha hb = J :=
      intervalList_eq_middle_of_orbit (A := [s] ++ I) (C := H ++ [t] ++ E)
        (by simpa [List.append_assoc] using hL) ha hb
    have hH : Ω.intervalList hb ht = H :=
      intervalList_eq_middle_of_orbit (A := [s] ++ I ++ [a] ++ J) (C := E)
        (by simpa [List.append_assoc] using hL) hb ht
    simpa [hI, hJ, hH, List.append_assoc] using hD

/-- On a retained subarc, splitting a society does not change the
list of vertices between two points in the original clockwise order. -/
theorem splitCyclicPerm_inside_intervalList_eq {S : Society V E} {P : Graph V E} {s t a b : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (ha' : a ∈ (splitCyclicPerm S hs ht hst hP hPB).bar)
    (hb' : b ∈ (splitCyclicPerm S hs ht hst hP hPB).bar)
    (hc : S.Ω.IsClockwiseSeq [s, a, b, t]) :
    (splitCyclicPerm S hs ht hst hP hPB).intervalList ha' hb' = S.Ω.intervalList ha hb := by
  have ho := isOrbitList_splitList S hs ht hst hP hPB
  rw [splitList, intervalList_decomposition hs ha hb ht hc] at ho
  apply intervalList_eq_middle_of_orbit
    (A := (pathWalkTS hP).support ++ S.Ω.intervalList hs ha) (C := S.Ω.intervalList hb ht)
  simpa only [List.append_assoc] using ho

/-- In the split cyclic order, the arc going around the other way
between two points of the retained gap has three successive pieces.
It consists of the two original end arcs with the separating path
between them, taken from the right foot back to the left foot. -/
theorem splitCyclicPerm_outside_intervalList_eq {S : Society V E} {P : Graph V E} {s t a b : V}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hPB : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (ha' : a ∈ (splitCyclicPerm S hs ht hst hP hPB).bar)
    (hb' : b ∈ (splitCyclicPerm S hs ht hst hP hPB).bar)
    (hc : S.Ω.IsClockwiseSeq [s, a, b, t]) :
    (splitCyclicPerm S hs ht hst hP hPB).intervalList hb' ha' =
      S.Ω.intervalList hb ht ++ (pathWalkTS hP).support ++ S.Ω.intervalList hs ha := by
  have ho := isOrbitList_splitList S hs ht hst hP hPB
  rw [splitList, intervalList_decomposition hs ha hb ht hc] at ho
  have ho' : (splitCyclicPerm S hs ht hst hP hPB).IsOrbitList
      (((pathWalkTS hP).support ++ S.Ω.intervalList hs ha ++ [a] ++ S.Ω.intervalList ha hb) ++
        ([b] ++ S.Ω.intervalList hb ht)) := by
    simpa only [List.append_assoc] using ho
  apply intervalList_eq_middle_of_orbit (A := []) (C := S.Ω.intervalList ha hb)
  simpa only [List.nil_append, List.append_assoc] using orbit_append_comm ho'

/-- The cyclic list of the strip outside its only bordering bump. -/
noncomputable def stripOrbitOuter {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i)) (j : Fin n) : List V :=
  (pathWalkTS (hp j).1.1.symm).support ++ S.Ω.intervalList (hp j).1.2.2.2 (hp j).1.2.2.1

/-- The cyclic list of the strip inside its only bordering bump. -/
noncomputable def stripOrbitInner {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i)) (j : Fin n) : List V :=
  (pathWalkTS (hp j).1.1).support ++ S.Ω.intervalList (hp j).1.2.2.1 (hp j).1.2.2.2

/-- The cyclic list of the strip between its two bordering bumps, with the outer bump indexed first. -/
noncomputable def stripOrbitBetween {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i)) (j k : Fin n) : List V :=
  (pathWalkTS (hp k).1.1.symm).support ++ S.Ω.intervalList (hp k).1.2.2.2 (hp j).1.2.2.2 ++
    (pathWalkTS (hp j).1.1).support ++ S.Ω.intervalList (hp j).1.2.2.1 (hp k).1.2.2.1

/-- The strip orbit starts along the inner bordering bump if that
bump is present. Otherwise it starts backwards along the outer bump.
The two arcs between adjacent bordering bumps retain their original
clockwise order. -/
noncomputable def stripOrbit {S : Society V E} {n : ℕ} {P : Fin n → Graph V E}
    {u v : Fin n → V} (hp : ∀ i, IsBump S (P i) (u i) (v i)) (i : Fin (n + 1)) : List V :=
  if h : n = 0 then []
  else if hi : i.val = 0 then
    stripOrbitOuter hp ⟨0, Nat.pos_of_ne_zero h⟩
  else if hj : i.val = n then
    stripOrbitInner hp ⟨n - 1, by omega⟩
  else
    stripOrbitBetween hp ⟨i.val - 1, by have := i.isLt; omega⟩
      ⟨i.val, by have := i.isLt; omega⟩

/-- Insert an entire clockwise interval between consecutive entries. -/
theorem clockwise_refine_interval (Ω : CyclicPerm V)
    {p q : V} {M : List V} (hp : p ∈ Ω.bar) (hq : q ∈ Ω.bar)
    (h : Ω.IsClockwiseSeq (p :: q :: M)) :
    Ω.IsClockwiseSeq ([p] ++ Ω.intervalList hp hq ++ [q] ++ M) := by
  let I := Ω.intervalList hp hq
  have hpq : p ≠ q := fun e => (List.nodup_cons.mp h.1).1 (e.symm ▸ List.mem_cons_self)
  have hlen : I.length = Ω.hitStep hp hq - 1 := Ω.length_intervalList hp hq
  have rank (j : ℕ) (hj : j < I.length) : I[j]'hj = (Ω.toFun^[j + 1]) p :=
    Ω.getElem_intervalList hp hq hj
  have insert : ∀ i (hi : i ≤ I.length),
      Ω.IsClockwiseSeq ([p] ++ I.take i ++ [q] ++ M) := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      intro hi
      have hi' : i < I.length := by omega
      rw [List.take_succ_eq_append_getElem hi']
      cases i with
      | zero =>
        simp only [List.take_zero, List.nil_append, List.append_assoc, List.singleton_append]
        exact clockwise_insert_in_gap Ω h ((Ω.mem_intervalList_iff hp hq hpq _).mp (List.getElem_mem hi'))
      | succ j =>
        have hj : j < I.length := by omega
        have hprev := ih (by omega)
        rw [List.take_succ_eq_append_getElem hj, ← List.append_assoc, List.append_assoc ([p] ++ I.take j)]
          at hprev
        simp only [List.singleton_append] at hprev
        have hinter : I[j + 1] ∈ Ω.interval I[j] q := by
          rw [rank, rank, ← Ω.iterate_hitStep hp hq]
          exact Ω.iterate_mem_interval_of_lt_hitStep hp hq hpq (by omega) (by omega) le_rfl
        have hnext := clockwise_insert_between Ω (L := [p] ++ I.take j) (M := M) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hprev) hinter
        rw [List.take_succ_eq_append_getElem hj]
        simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hnext
  simpa only [List.take_length] using insert I.length le_rfl

/-- Refine a gap anywhere in a clockwise sequence by its interval list. -/
theorem clockwise_refine_interval_between (Ω : CyclicPerm V)
    {p q : V} {A B : List V} (hp : p ∈ Ω.bar) (hq : q ∈ Ω.bar)
    (h : Ω.IsClockwiseSeq (A ++ [p,q] ++ B)) :
    Ω.IsClockwiseSeq (A ++ [p] ++ Ω.intervalList hp hq ++ [q] ++ B) := by
  have hrot : Ω.IsClockwiseSeq (p :: q :: (B ++ A)) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (show Ω.IsClockwiseSeq (A ++ ([p,q] ++ B)) by simpa only [List.append_assoc] using h).append_comm
  have hfull := clockwise_refine_interval Ω hp hq hrot
  have hr : Ω.IsClockwiseSeq (([p] ++ Ω.intervalList hp hq ++ [q] ++ B) ++ A) := by
    simpa only [List.append_assoc] using hfull
  simpa only [List.append_assoc] using hr.append_comm

/-- In four consecutive selected positions of a closed boundary interval,
the middle two are strict interior positions of the interval. -/
theorem middle_feet_of_closed_interval_sublist (Ω : CyclicPerm V)
    {v u a b c d : V} (hv : v ∈ Ω.bar) (hu : u ∈ Ω.bar) (hvu : v ≠ u)
    (h : [a,b,c,d] <+ [v] ++ Ω.intervalList hv hu ++ [u]) :
    b ∈ Ω.interval v u ∧ c ∈ Ω.interval v u := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  let I := Ω.intervalList hv hu
  have inner (i : Fin 4) (hi : 0 < i) (hi' : i < 3) :
      ([v] ++ I ++ [u]).get (f i) ∈ Ω.interval v u := by
    have hl := f.strictMono hi
    have hr := f.strictMono hi'
    have hflen : (f 3).val < ([v] ++ I ++ [u]).length := (f 3).isLt
    have h₀ : 1 ≤ (f i).val := by
      change (f 0).val < (f i).val at hl
      omega
    have hI : (f i).val - 1 < I.length := by
      change (f i).val < (f 3).val at hr
      simp only [List.length_append, List.length_singleton] at hflen
      omega
    apply (Ω.mem_intervalList_iff hv hu hvu _).mp
    have hget : ([v] ++ I ++ [u]).get (f i) = I[(f i).val - 1] := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_singleton]; omega)]
      exact List.getElem_append_right h₀
    rw [hget]
    exact List.getElem_mem hI
  have hb : b = ([v] ++ I ++ [u]).get (f 1) := hf 1
  have hc : c = ([v] ++ I ++ [u]).get (f 2) := hf 2
  exact ⟨hb.symm ▸ inner 1 (by decide) (by decide), hc.symm ▸ inner 2 (by decide) (by decide)⟩

/-- Equal cyclic permutations give equal lists of their open intervals. -/
theorem intervalList_congr {Ω Ω' : CyclicPerm V} (h : Ω = Ω')
    {a b : V} {ha : a ∈ Ω.bar} {hb : b ∈ Ω.bar}
    {ha' : a ∈ Ω'.bar} {hb' : b ∈ Ω'.bar} :
    Ω.intervalList ha hb = Ω'.intervalList ha' hb' := by
  subst Ω'
  rfl

/-- Recursive strip localisation with the exact cyclic order on the boundary contacts. -/
theorem exists_ordered_cross_in_closed_strip_of_not_rural {n : ℕ} (S : Society V E)
    (P : Fin n → Graph V E) (u v : Fin n → V) (hc : S.IsKConnected 4)
    (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (horder : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i, u j, v j, v i])
    (hno : ∀ i (Q : Graph V E) (a b : V), IsGraphPathWithEnds S.G Q a b →
      Disjoint V(Q) V(P i) → a ∈ S.Ω.interval (v i) (u i) → b ∈ S.Ω.interval (u i) (v i) →
      False)
    (hnr : ¬ S.IsRuralSociety) :
    ∃ (i : Fin (n + 1)) (T : Society V E), T.G ≤ S.G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧ (n = 0 → T = S) ∧
      (n ≠ 0 → T.Ω.IsOrbitList (stripOrbit hp i)) ∧
      (∀ j, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(P j)) ∧
      (∀ e x y, S.G.IsLink e x y → x ∈ V(T.G) \ T.Ω.bar → T.G.IsLink e x y) ∧
      ∃ A B, T.IsCross A B := by
  induction n generalizing S with
  | zero =>
    refine ⟨0, S, le_rfl, hc, inter_subset_left, fun _ => rfl, fun h => (h rfl).elim,
      fun j => j.elim0, fun _ _ _ he _ => he, ?_⟩
    by_contra! h
    apply hnr
    apply S.theorem_2_4_proof (fun i hi => hc i (by omega))
    · exact fun ⟨A, B, hAB⟩ => h A B hAB
    · rintro ⟨X, Y, Z, htripod⟩
      obtain ⟨A, B, hsep, _⟩ := (theorem_2_3_proof S htripod).resolve_left
        (fun ⟨C, D, hCD⟩ => h C D hCD)
      exact hc 3 (by decide) A B hsep.1
  | succ n ih =>
    let s := u 0
    let t := v 0
    have hs : s ∈ S.Ω.bar := (hp 0).1.2.2.1
    have ht : t ∈ S.Ω.bar := (hp 0).1.2.2.2
    have hst : s ≠ t := (hp 0).1.2.1
    have hP := (hp 0).1.1
    have hPB : Disjoint (V(P 0) \ {s, t}) S.Ω.bar :=
      Set.disjoint_left.mpr fun _ hw hb => hw.2 ((hp 0).2 ⟨hw.1, hb⟩)
    have hPB' : Disjoint (V(P 0) \ {t, s}) S.Ω.bar := pair_comm s t ▸ hPB
    obtain ⟨U, W, hsep, hI, hΩU, hΩW, hcU, hcW⟩ := exists_split_societies_of_no_jump
      hc hs ht hst hP hPB hPB'
      (fun Q a b hQ hd ha hb => hno 0 Q b a hQ.symm hd hb ha)
    have hleU := hsep.1.trans restrict_le
    have hleW := hsep.2.1.trans restrict_le
    have hUbar : U.Ω.bar = S.Ω.interval s t ∪ V(P 0) :=
      (congrArg CyclicPerm.bar hΩU).trans (splitCyclicPerm_bar S hs ht hst hP hPB)
    have hWbar : W.Ω.bar = S.Ω.interval t s ∪ V(P 0) :=
      (congrArg CyclicPerm.bar hΩW).trans (splitCyclicPerm_bar S ht hs hst.symm hP.symm hPB')
    have hUambient := ambient_boundary_in_split hs ht hst hP hI hUbar hWbar
    have hWambient := ambient_boundary_in_split ht hs hst.symm hP.symm
      ((inter_comm _ _).trans hI) hWbar hUbar
    have ord (j : Fin n) : S.Ω.IsClockwiseSeq [s, u j.succ, v j.succ, t] :=
      horder 0 j.succ (by simp)
    have hpU (j : Fin n) : IsBump U (P j.succ) (u j.succ) (v j.succ) :=
      bump_in_inside_split hs ht hst hP hPB hsep hI hΩU (hp j.succ)
        (hd (Fin.succ_ne_zero j)) (ord j)
    rcases exists_cross_in_split_of_not_rural hs ht hst hP hPB hPB' hsep hI hΩU hΩW hcU hcW hnr
      with hcross | hcross
    · have hnrU : ¬ U.IsRuralSociety := by
        rintro ⟨I, hI, _, hR⟩
        obtain ⟨A, B, hAB⟩ := hcross
        exact not_omegaPathsCross_of_isRural hR hAB
      obtain ⟨r, T, hT, hcT, hTbar, hTzero, hTord, hTdis, hTlink, hTc⟩ := ih U (P ∘ Fin.succ) (u ∘ Fin.succ)
        (v ∘ Fin.succ) hcU hpU (fun _ _ h => hd ((Fin.succ_injective _).ne h))
        (fun i j hij => clockwise_of_inside_split hs ht hst hP hPB hΩU (ord i)
          (horder i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)))
        (fun i _ _ _ hQ hDQ ha hb =>
          no_jump_in_inside_split hs ht hst hP hPB hleU hΩU (hd (Fin.succ_ne_zero i)) (ord i)
            (hno i.succ) hQ hDQ ha hb) hnrU
      refine ⟨r.succ, T, hT.trans hleU, hcT, fun x hx =>
        hTbar ⟨hUambient ⟨hx.1, hT.vertexSet_mono hx.2⟩, hx.2⟩,
        (fun h => (Nat.succ_ne_zero n h).elim), ?_, ?_, ?_, hTc⟩
      · intro _
        by_cases hn : n = 0
        · subst n
          rw [hTzero rfl, hΩU]
          have hr : r = 0 := Fin.eq_zero r
          subst r
          simpa [stripOrbit, stripOrbitInner, splitList] using isOrbitList_splitList S hs ht hst hP hPB
        have hsu (j : Fin n) : u j.succ ∈ (splitCyclicPerm S hs ht hst hP hPB).bar :=
          hΩU ▸ (hpU j).1.2.2.1
        have hsv (j : Fin n) : v j.succ ∈ (splitCyclicPerm S hs ht hst hP hPB).bar :=
          hΩU ▸ (hpU j).1.2.2.2
        have hi (j : Fin n) :
            U.Ω.intervalList (hpU j).1.2.2.1 (hpU j).1.2.2.2 =
              S.Ω.intervalList (hp j.succ).1.2.2.1 (hp j.succ).1.2.2.2 := by
          exact (intervalList_congr hΩU).trans
            (splitCyclicPerm_inside_intervalList_eq hs ht hst hP hPB
              (hp j.succ).1.2.2.1 (hp j.succ).1.2.2.2 (hsu j) (hsv j) (ord j))
        have hout (j : Fin n) :
            U.Ω.intervalList (hpU j).1.2.2.2 (hpU j).1.2.2.1 =
              S.Ω.intervalList (hp j.succ).1.2.2.2 ht ++ (pathWalkTS hP).support ++
                S.Ω.intervalList hs (hp j.succ).1.2.2.1 := by
          exact (intervalList_congr hΩU).trans
            (splitCyclicPerm_outside_intervalList_eq hs ht hst hP hPB
              (hp j.succ).1.2.2.1 (hp j.succ).1.2.2.2 (hsu j) (hsv j) (ord j))
        have hin (j k : Fin n) (hjk : j < k) :
            U.Ω.intervalList (hpU j).1.2.2.1 (hpU k).1.2.2.1 =
              S.Ω.intervalList (hp j.succ).1.2.2.1 (hp k.succ).1.2.2.1 ∧
            U.Ω.intervalList (hpU k).1.2.2.2 (hpU j).1.2.2.2 =
              S.Ω.intervalList (hp k.succ).1.2.2.2 (hp j.succ).1.2.2.2 := by
          -- The endpoints of either arc occur, in the indicated order,
          -- strictly between s and t.
          have hnest := horder j.succ k.succ (Fin.succ_lt_succ_iff.mpr hjk)
          have before {x y z : V} (ho : S.Ω.IsClockwiseSeq [s, x, z, t])
              (hz : y ∈ S.Ω.interval x z) :
              S.Ω.IsClockwiseSeq [s, x, y, t] ∧ S.Ω.IsClockwiseSeq [s, y, z, t] := by
            have hxo := S.Ω.isClockwise4_iff_interval.mp (show S.Ω.IsClockwise4 s x z t from ho)
            have hy := OrderedLinkage.inside_interval_mono ho hz
            have h₁ : S.Ω.IsClockwise4 s x y t := S.Ω.isClockwise4_iff_interval.mpr
              ⟨S.Ω.mem_interval_left_of_mem_interval_right hxo.1 hz, S.Ω.mem_interval_rotate_left hy⟩
            have h₂ : S.Ω.IsClockwise4 s y z t := S.Ω.isClockwise4_iff_interval.mpr
              ⟨S.Ω.interval_subset_interval_right hxo.1 hz, hxo.2⟩
            exact ⟨h₁, h₂⟩
          have hl := (before (ord j) (S.Ω.mem_interval_of_lt hnest (i₁ := 0) (i₂ := 1) (i₃ := 3)
            (by decide) (by decide) (by simp))).1
          have hr := (before (ord j) (S.Ω.mem_interval_of_lt hnest (i₁ := 0) (i₂ := 2) (i₃ := 3)
            (by decide) (by decide) (by simp))).2
          exact ⟨(intervalList_congr hΩU).trans
            (splitCyclicPerm_inside_intervalList_eq hs ht hst hP hPB
              (hp j.succ).1.2.2.1 (hp k.succ).1.2.2.1 (hsu j) (hsu k) hl),
            (intervalList_congr hΩU).trans
              (splitCyclicPerm_inside_intervalList_eq hs ht hst hP hPB
                (hp k.succ).1.2.2.2 (hp j.succ).1.2.2.2 (hsv k) (hsv j) hr)⟩
        have hEq : stripOrbit hpU r = stripOrbit hp r.succ := by
          have hn' : n + 1 ≠ 0 := Nat.succ_ne_zero n
          by_cases hr : r.val = 0
          · have hR : r = 0 := Fin.ext hr
            subst r
            let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
            have hne : 1 ≠ n + 1 := by omega
            simp only [stripOrbit, dite_eq_right hn, dite_eq_right hn', Fin.val_zero, ↓reduceDIte,
              Fin.val_succ, Nat.zero_add, dite_eq_right Nat.one_ne_zero, dite_eq_right hne]
            have h0 : (⟨1 - 1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
            rw [h0]
            change stripOrbitOuter hpU j = stripOrbitBetween hp 0 j.succ
            unfold stripOrbitOuter stripOrbitBetween
            rw [List.append_assoc, List.append_assoc, hout j]
            simp only [List.append_assoc]
            rfl
          · by_cases hrn : r.val = n
            · let j : Fin n := ⟨n - 1, by omega⟩
              have he : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = j.succ := by
                apply Fin.ext
                change n + 1 - 1 = n - 1 + 1
                omega
              have hne : r.val + 1 = n + 1 := by omega
              simp only [stripOrbit, dite_eq_right hn, dite_eq_right hn', dite_eq_right hr, dite_eq_left hrn,
                Fin.val_succ, dite_eq_right (Nat.succ_ne_zero _), dite_eq_left hne]
              rw [he]
              change stripOrbitInner hpU j = stripOrbitInner hp j.succ
              unfold stripOrbitInner
              rw [hi j]
              rfl
            · let j : Fin n := ⟨r.val - 1, by have := r.isLt; omega⟩
              let k : Fin n := ⟨r.val, by have := r.isLt; omega⟩
              have hjk : j < k := by change r.val - 1 < r.val; omega
              have hej : (⟨r.val + 1 - 1, by have := r.succ.isLt; omega⟩ : Fin (n + 1)) = j.succ :=
                Fin.ext (by change r.val + 1 - 1 = r.val - 1 + 1; omega)
              have hek : (⟨r.val + 1, by have := r.isLt; omega⟩ :
                  Fin (n + 1)) = k.succ := rfl
              have ⟨h₁, h₂⟩ := hin j k hjk
              have hne : r.val + 1 ≠ n + 1 := by omega
              simp only [stripOrbit, dite_eq_right hn, dite_eq_right hn', dite_eq_right hr,
                dite_eq_right hrn, Fin.val_succ, dite_eq_right (Nat.succ_ne_zero _), dite_eq_right hne]
              rw [hej, hek]
              change stripOrbitBetween hpU j k = stripOrbitBetween hp j.succ k.succ
              unfold stripOrbitBetween
              rw [h₂, h₁]
              rfl
        exact hEq ▸ hTord hn
      · intro j
        refine Fin.cases (fun _ h₀ => ?_) (fun j h₁ h₂ => hTdis j
          (fun h => h₁ (congrArg Fin.succ h)) (fun h => h₂ (congrArg Fin.succ h))) j
        have hr : r ≠ 0 := fun h => h₀ (congrArg Fin.succ h)
        have hn : n ≠ 0 := fun h => by subst n; exact hr (Fin.eq_zero r)
        refine Set.disjoint_left.mpr fun x hx hxP => ?_
        have hxU := hUbar.symm ▸ (show x ∈ S.Ω.interval s t ∪ V(P 0) from Or.inr hxP)
        have hList : x ∈ ({z | z ∈ stripOrbit hpU r} : Set V) :=
          (hTord hn).2.2.1.symm ▸ hTbar ⟨hxU,hx⟩
        have avoidPath (l : Fin n) {W : List V} (hW : {w | w ∈ W} = V(P l.succ)) (hx : x ∈ W) : False :=
          Set.disjoint_left.mp (hd (Fin.succ_ne_zero l)) (hW ▸ hx) hxP
        have avoidInterval (j : Fin n) (hj : x ∈ U.Ω.interval (u j.succ) (v j.succ)) : False := by
          rw [hΩU, splitCyclicPerm_interval_eq hs ht hst hP hPB (ord j)] at hj
          have hxst := OrderedLinkage.inside_interval_mono (ord j) hj
          exact hxst.1.2 ((hp 0).2 ⟨hxP, hxst.1.1⟩)
        have hr0 : r.val ≠ 0 := fun he => hr (Fin.ext he)
        by_cases hlast : r.val = n
        · let j : Fin n := ⟨n - 1, by omega⟩
          rw [stripOrbit, dite_eq_right hn, dite_eq_right hr0, dite_eq_left hlast] at hList
          change x ∈ (pathWalkTS (hpU j).1.1).support ++ U.Ω.intervalList
            (hpU j).1.2.2.1 (hpU j).1.2.2.2 at hList
          rcases List.mem_append.mp hList with hm | hm
          · exact avoidPath j (vertexSet_eq_support_pathWalkTS _).symm hm
          · exact avoidInterval j ((U.Ω.mem_intervalList_iff _ _ (hpU j).1.2.1 _).mp hm)
        · let j : Fin n := ⟨r.val - 1, by have := r.isLt; omega⟩
          let l : Fin n := ⟨r.val, by have := r.isLt; omega⟩
          have hjl : j < l := by change r.val - 1 < r.val; omega
          have hOrd : U.Ω.IsClockwiseSeq [u j.succ, u l.succ, v l.succ, v j.succ] :=
            clockwise_of_inside_split hs ht hst hP hPB hΩU (ord j)
              (horder j.succ l.succ (Fin.succ_lt_succ_iff.mpr hjl))
          have h₁ : u l.succ ∈ U.Ω.interval (u j.succ) (v j.succ) :=
            U.Ω.mem_interval_of_lt hOrd (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
          have h₂ : v l.succ ∈ U.Ω.interval (u j.succ) (v j.succ) :=
            U.Ω.mem_interval_of_lt hOrd (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
          have hu : u j.succ ≠ u l.succ := fun h => Set.disjoint_left.mp (hd ((Fin.succ_injective _).ne hjl.ne))
            (hp j.succ).1.1.left_mem (h.symm ▸ (hp l.succ).1.1.left_mem)
          have hv : v l.succ ≠ v j.succ := fun h => Set.disjoint_left.mp (hd ((Fin.succ_injective _).ne hjl.ne'))
            (hp l.succ).1.1.right_mem (h.symm ▸ (hp j.succ).1.1.right_mem)
          rw [stripOrbit, dite_eq_right hn, dite_eq_right hr0, dite_eq_right hlast] at hList
          change x ∈ (pathWalkTS (hpU l).1.1.symm).support ++
            U.Ω.intervalList (hpU l).1.2.2.2 (hpU j).1.2.2.2 ++
            (pathWalkTS (hpU j).1.1).support ++
            U.Ω.intervalList (hpU j).1.2.2.1 (hpU l).1.2.2.1 at hList
          simp only [List.mem_append] at hList
          rcases hList with ((hm | hm) | hm) | hm
          · exact avoidPath l (vertexSet_eq_support_pathWalkTS _).symm hm
          · exact avoidInterval j (U.Ω.interval_subset_interval_right h₂
              ((U.Ω.mem_intervalList_iff _ _ hv _).mp hm))
          · exact avoidPath j (vertexSet_eq_support_pathWalkTS _).symm hm
          · exact avoidInterval j (U.Ω.interval_subset_interval_left h₁
              ((U.Ω.mem_intervalList_iff _ _ hu _).mp hm))
      · intro e x y he hx
        apply hTlink e x y _ hx
        exact isLink_of_split_interior hP.le hsep hI he (hT.vertexSet_mono hx.1)
          (fun h => hx.2 (hTbar ⟨hUbar.symm ▸ Or.inr h, hx.1⟩))
    · refine ⟨0, W, hleW, hcW, hWambient, (fun h => (Nat.succ_ne_zero n h).elim), ?_, ?_, ?_, hcross⟩
      · intro _
        rw [hΩW]
        simpa [stripOrbit, stripOrbitOuter, splitList] using isOrbitList_splitList S ht hs hst.symm hP.symm hPB'
      · intro j
        refine Fin.cases (fun h _ => (h rfl).elim) (fun j _ _ => ?_) j
        refine Set.disjoint_left.mpr fun x hx hxP => ?_
        have hxU := (hpU j).1.1.le.vertexSet_mono hxP
        exact Set.disjoint_left.mp (hd (Fin.succ_ne_zero j)) hxP (hI ▸ ⟨hxU, hx⟩)
      · intro e x y he hx
        exact isLink_of_split_interior hP.le (IsGraphSeparation.symm hsep)
          ((inter_comm _ _).trans hI) he hx.1 (fun h => hx.2 (hWbar.symm ▸ Or.inr h))

/-- A nonrural society with no jump has a cross in a strip with its
induced cyclic boundary order. -/
theorem exists_ordered_cross_in_strip_of_not_rural {n : ℕ} (S : Society V E)
    (P : Fin n → Graph V E) (u v : Fin n → V) (hc : S.IsKConnected 4)
    (hp : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (horder : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i, u j, v j, v i])
    (hno : ∀ i (Q : Graph V E) (a b : V), IsGraphPathWithEnds S.G Q a b →
      Disjoint V(Q) V(P i) → a ∈ S.Ω.interval (v i) (u i) → b ∈ S.Ω.interval (u i) (v i) →
      False)
    (hnr : ¬ S.IsRuralSociety) :
    ∃ (i : Fin (n + 1)) (T : Society V E), T.G ≤ S.G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧ (n = 0 → T = S) ∧
      (n ≠ 0 → T.Ω.IsOrbitList (stripOrbit hp i)) ∧
      (∀ j, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(P j)) ∧ ∃ A B, T.IsCross A B := by
  obtain ⟨i, T, hT, hTc, hbar, hzero, horbit, hdis, _, hcross⟩ :=
    exists_ordered_cross_in_closed_strip_of_not_rural S P u v hc hp hd horder hno hnr
  exact ⟨i, T, hT, hTc, hbar, hzero, horbit, hdis, hcross⟩

end Paper2.ExtKNTW18Leaps
