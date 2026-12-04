module

public import Paper2.HighTangle.AnnularPocket
public import Paper2.HighTangle.Fans
public import Paper2.HighTangle.DiscRouting
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set GraphMinor.HP25 GraphMinor.Surface

variable {V W : Type} {F : SimpleGraph W} {G : SimpleGraph V}

/-- The five faces incident with a degree-five vertex bound a disc with a
cycle as its rim. Each face is supplied as a simple cycle based at x. -/
structure ShortClosedStar (d : PlaneEmbedding F univ) (x : W) where
  degree_eq : degree F x = 5
  face : Fin 5 ≃ {f : Set ℂ // f ∈ d.faces ∧ d.pt x ∈ frontier f}
  cycle : Fin 5 → F.Walk x x
  simpleCycle : ∀ i, (cycle i).IsCycle
  short : ∀ i, (cycle i).length ≤ 5
  boundary : ∀ i, frontier (face i).val = d.cycleImage (cycle i).support.dropLast
  disc : IsClosedDisc (⋃ i, closure (face i).val)
  rim : List W
  rim_cycle : IsCycleList F rim
  rim_boundary : discBd (⋃ i, closure (face i).val) = d.cycleImage rim

/-- Vertices on the spokes and on the facial cycles. -/
def ShortClosedStar.vertices {d : PlaneEmbedding F univ} {x : W}
    (S : ShortClosedStar d x) : Set W :=
  insert x (F.neighborSet x ∪ ⋃ i, {v | v ∈ (S.cycle i).support})

private theorem ShortClosedStar.center_mem {d : PlaneEmbedding F univ} {x : W}
    (S : ShortClosedStar d x) : x ∈ S.vertices := mem_insert _ _

private theorem ShortClosedStar.neighbor_subset {d : PlaneEmbedding F univ} {x : W}
    (S : ShortClosedStar d x) : F.neighborSet x ⊆ S.vertices :=
  fun _ h => Or.inr (Or.inl h)

private theorem face_outside_hub_card [Finite W] {x : W} (p : F.Walk x x)
    (hc : p.IsCycle) (hlen : p.length ≤ 5) :
    ({v | v ∈ p.support} \ insert x (F.neighborSet x)).ncard ≤ 2 := by
  let U : Set W := {v | v ∈ p.support}
  let C := insert x (F.neighborSet x)
  let v (i : Fin p.length) := p.getVert i.val
  have hU : range v = U := by
    refine le_antisymm (by rintro _ ⟨i, rfl⟩; exact p.getVert_mem_support i) ?_
    intro w hw
    obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.1 hw
    by_cases hl : j < p.length
    · exact ⟨⟨j, hl⟩, he⟩
    · have hi : j = p.length := by omega
      subst j
      have h := hc.three_le_length
      exact ⟨⟨0, by omega⟩, by simpa [v] using he⟩
  have hcard : U.ncard ≤ 5 := by
    rw [← hU]
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simpa using hlen)
  have h₁ := p.adj_snd hc.not_nil
  have h₂ := p.adj_penultimate hc.not_nil
  have h₃ := hc.snd_ne_penultimate
  have htri : ({x, p.snd, p.penultimate} : Set W) ⊆ U ∩ C := by
    rintro w (rfl | rfl | rfl)
    · exact ⟨p.start_mem_support, mem_insert _ _⟩
    · exact ⟨p.getVert_mem_support 1, Or.inr h₁⟩
    · exact ⟨p.getVert_mem_support (p.length - 1), Or.inr h₂.symm⟩
  have hcard3 : 3 ≤ (U ∩ C).ncard := by
    refine le_trans ?_ (ncard_le_ncard htri)
    rw [ncard_insert_of_notMem (show x ∉ ({p.snd, p.penultimate} : Set W) from by
      simp [h₁.ne, h₂.ne.symm]), ncard_pair h₃]
  have he : U \ (U ∩ C) = U \ C := by ext w; simp
  have hsum := ncard_sdiff_add_ncard_of_subset (show U ∩ C ⊆ U from inter_subset_left)
  rw [he] at hsum
  change (U \ C).ncard ≤ 2
  omega

/-- Each facial cycle contributes at most two vertices beyond the centre
and its five neighbours. -/
theorem ShortClosedStar.card_le [Finite W] {d : PlaneEmbedding F univ} {x : W}
    (S : ShortClosedStar d x) : S.vertices.ncard ≤ 16 := by
  let C := insert x (F.neighborSet x)
  let D (i : Fin 5) : Set W := {v | v ∈ (S.cycle i).support} \ C
  have hC : C.ncard = 6 := by
    rw [ncard_insert_of_notMem (show x ∉ F.neighborSet x from F.irrefl)]
    have hd := S.degree_eq
    change (F.neighborSet x).ncard = 5 at hd
    omega
  have hs : S.vertices ⊆ C ∪ ⋃ i, D i := by
    intro v hv
    by_cases hc : v ∈ C
    · exact Or.inl hc
    · rcases hv with rfl | hv | hv
      · exact (hc (mem_insert _ _)).elim
      · exact (hc (Or.inr hv)).elim
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
        exact Or.inr (mem_iUnion.2 ⟨i, hi, hc⟩)
  have hD : (⋃ i, D i).ncard ≤ 10 := calc
    _ ≤ ∑ i, (D i).ncard := ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : Fin 5, 2 := Finset.sum_le_sum
      (fun i _ => face_outside_hub_card (S.cycle i) (S.simpleCycle i) (S.short i))
    _ = _ := by simp
  have hle := (ncard_le_ncard hs).trans (ncard_union_le _ _)
  omega

/-- The spokes and incident facial circuits of a closed star form a
connected subgraph on its vertices. -/
theorem ShortClosedStar.connected {d : PlaneEmbedding F univ} {x : W}
    (S : ShortClosedStar d x) : (F.induce S.vertices).Connected := by
  apply F.induce_connected_of_patches x S.center_mem
  intro v hv
  rcases hv with h | hv | hv
  · change v = x at h
    subst v
    exact ⟨{x}, singleton_subset_iff.2 S.center_mem, rfl, rfl, Reachable.refl _⟩
  · have hsub : ({x, v} : Set W) ⊆ S.vertices := by
      rintro _ (rfl | rfl)
      · exact S.center_mem
      · exact S.neighbor_subset hv
    exact ⟨{x, v}, hsub, Or.inl rfl, Or.inr rfl, (induce_pair_connected_of_adj hv).preconnected _ _⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    let P := S.cycle i
    have hsub : {v | v ∈ P.support} ⊆ S.vertices :=
      fun v hv => Or.inr (Or.inr (mem_iUnion.2 ⟨i, hv⟩))
    exact ⟨_, hsub, P.start_mem_support, hi, P.connected_induce_support.preconnected _ _⟩

/-- A short star centred outside the working region cannot reach it
across more than sixteen pairwise disjoint buffer cycles. -/
theorem ShortClosedStar.avoids_buffers [Finite W] {d : PlaneEmbedding F univ} {x : W}
    (S : ShortClosedStar d x) {k : ℕ} (hk : 16 < k) (ring inside : Fin k → Set W)
    (apart : Pairwise fun i j => Disjoint (ring i) (ring j))
    (guards : ∀ i, Paper2.HighTangle.boundary F (inside i) ⊆ ring i) (outside : ∀ i, x ∉ inside i)
    {Y : Set W} (hY : ∀ i, Y ⊆ inside i) : Disjoint S.vertices Y := by
  refine Set.disjoint_left.2 ?_
  intro y hy hyY
  obtain ⟨i, hi⟩ := exists_disjoint_member_of_small_set apart (S.card_le.trans_lt hk)
  obtain ⟨v, hV, hR⟩ := boundary_meets_connected_set S.connected
    ⟨y, hy, hY i hyY⟩ ⟨x, S.center_mem, outside i⟩
  exact Set.disjoint_left.1 hi (guards i hR) hV

/-- Lemma 4.7 from a fixed plane drawing and the deletion-robust stars
and four-fans furnished by Lemma 4.6. The selected centres see one
common two-element subset of the exceptional vertices. -/
theorem many_fans_uniform (lt : LT2019_3_5) (a u : ℕ) :
    ∃ h : ℕ, ∀ {V W : Type} [Finite W] {G : SimpleGraph V} {F : SimpleGraph W}
      (A : Finset V) (_ : A.card ≤ a) (d : PlaneEmbedding F univ) (host : W ↪ V) (Y X : Set W)
      (star : ∀ x : X, ShortClosedStar d x.val),
      Disjoint X Y →
      (∀ x : X, {v ∈ (A : Set V) | G.Adj (host x.val) v}.ncard = 2) →
      (∀ Z : Set W, Z.ncard ≤ h →
        ∃ (x : X) (P : Fan F x.val Y 4), Disjoint (star x).vertices Z ∧ Disjoint P.vertices Z) →
      ∃ (center : Fin u → X) (P : ∀ i, Fan F (center i).val Y 3) (B : Finset V),
        B ⊆ A ∧ B.card = 2 ∧
        (∀ i, {v ∈ (A : Set V) | G.Adj (host (center i).val) v} = (B : Set V)) ∧
        Pairwise (fun i j => Disjoint (star (center i)).vertices (star (center j)).vertices) ∧
        Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) := by
  classical
  obtain ⟨h, hh⟩ := pack_fans_same_label_uniform lt u (2 ^ a)
  refine ⟨h, ?_⟩
  intro V W _ G F A hA d host Y X star hXY hpair hrobust
  let L := ↥(A.powersetCard 2)
  have hL : Nat.card L ≤ 2 ^ a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hA)
  let S (x : W) := if hx : x ∈ X then (star ⟨x, hx⟩).vertices else ∅
  let label (x : X) : L :=
    ⟨A.filter (fun v => G.Adj (host x.val) v),
      Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, by
        rw [← ncard_coe_finset, Finset.coe_filter]
        exact hpair x⟩⟩
  obtain ⟨center, P, labelPair, hlabel, hS, hP⟩ := hh hL S label hXY (by
    intro x hx
    simp only [S, hx, dite_true]
    exact ⟨(star ⟨x, hx⟩).center_mem, (star ⟨x, hx⟩).neighbor_subset,
      (star ⟨x, hx⟩).card_le⟩) (by
    intro Z hZ
    obtain ⟨x, P, hx, hP⟩ := hrobust Z hZ
    refine ⟨x.val, x.2, P, ?_, hP⟩
    simpa [S, x.2] using hx)
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 labelPair.2
  refine ⟨center, P, labelPair.val, hsub, hcard, ?_, ?_, hP⟩
  · intro i
    have he : A.filter (fun v => G.Adj (host (center i).val) v) = labelPair.val :=
      congrArg Subtype.val (hlabel i)
    ext v
    rw [← he]
    simp
  · intro i j hij
    simpa [S, (center i).2, (center j).2] using hS hij

theorem many_fans [Finite W] (lt : LT2019_3_5) (A : Finset V) (u : ℕ) :
    ∃ h : ℕ, ∀ (d : PlaneEmbedding F univ) (host : W ↪ V) (Y X : Set W)
      (star : ∀ x : X, ShortClosedStar d x.val),
      Disjoint X Y →
      (∀ x : X, {v ∈ (A : Set V) | G.Adj (host x.val) v}.ncard = 2) →
      (∀ Z : Set W, Z.ncard ≤ h →
        ∃ (x : X) (P : Fan F x.val Y 4), Disjoint (star x).vertices Z ∧ Disjoint P.vertices Z) →
      ∃ (center : Fin u → X) (P : ∀ i, Fan F (center i).val Y 3) (B : Finset V),
        B ⊆ A ∧ B.card = 2 ∧
        (∀ i, {v ∈ (A : Set V) | G.Adj (host (center i).val) v} = (B : Set V)) ∧
        Pairwise (fun i j => Disjoint (star (center i)).vertices (star (center j)).vertices) ∧
        Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) := by
  obtain ⟨h, hh⟩ := many_fans_uniform lt A.card u
  exact ⟨h, hh (G := G) A le_rfl⟩

end Paper2.HighTangle
