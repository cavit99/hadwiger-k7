module

public import Paper2.HighTangle.External
public import Paper2.HandoffLifting
import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W}

/-- Faces whose frontiers contain a given drawn vertex. -/
def incidentFaces (φ : PlaneEmbedding B univ) (v : W) : Set (Set ℂ) :=
  {f ∈ φ.faces | φ.pt v ∈ frontier f}

/-- Reserve two common neighbours for each triple of exceptional vertices,
or reserve all its common neighbours among the candidates if there are fewer.
A candidate outside the reservation then has two private witnesses for each
triple of exceptional vertices it sees. -/
theorem reserve_singleton_triples (A U : Finset V) :
    ∃ R : Finset V, R ⊆ U ∧ R.card ≤ 2 * A.card.choose 3 ∧
      ∀ L ∈ A.powersetCard 3, ∀ v ∈ U, v ∉ R →
        (∀ a ∈ L, G.Adj a v) →
        ∃ e : Fin 2 ↪ V, ∀ i, e i ∈ R ∧ ∀ a ∈ L, G.Adj a (e i) := by
  classical
  let C (L : Finset V) := U.filter (fun v => ∀ a ∈ L, G.Adj a v)
  have hchoose (L : Finset V) : ∃ S ⊆ C L, S.card = min 2 (C L).card :=
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose S hS hcard using hchoose
  let R := (A.powersetCard 3).biUnion S
  have hSR {L : Finset V} (hL : L ∈ A.powersetCard 3) : S L ⊆ R :=
    fun _ hv => Finset.mem_biUnion.2 ⟨L, hL, hv⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨L, _, hvL⟩ := Finset.mem_biUnion.1 hv
    exact (Finset.mem_filter.1 (hS L hvL)).1
  · calc
      R.card ≤ ∑ L ∈ A.powersetCard 3, (S L).card := Finset.card_biUnion_le
      _ ≤ ∑ _L ∈ A.powersetCard 3, 2 := Finset.sum_le_sum (fun L _ => (hcard L).le.trans (min_le_left _ _))
      _ = 2 * A.card.choose 3 := by simp [Nat.mul_comm]
  intro L hL v hv hvR hLv
  have h2 : 2 ≤ (C L).card := by
    by_contra! hn
    have he : S L = C L := by
      apply Finset.eq_of_subset_of_card_le (hS L)
      rw [hcard L, min_eq_right hn.le]
    exact hvR (hSR hL (he.symm ▸ Finset.mem_filter.2 ⟨hv, hLv⟩))
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin 2) ≤ (S L).card by rw [hcard L, min_eq_left h2, Fintype.card_fin])
  exact ⟨e, fun i => ⟨hSR hL (he ⟨i, rfl⟩), (Finset.mem_filter.1 (hS L (he ⟨i, rfl⟩))).2⟩⟩

/-- The singleton-support facial cover used in the degree-five argument.
Two reserved connected supports for the same three apices complete the
missing contacts among their bags whenever four anchored torso vertices
support a rooted clique minor. -/
theorem facial_cover_of_reserved_triple [Finite W] (fmw : FMW2013_9)
    (φ : PlaneEmbedding B univ) (hc : IsKConnected 3 B) (hfree : ¬ HasK7Minor G)
    (M : MinorModel B G) (anchor : W → V) (ha : ∀ v, anchor v ∈ M.bag v)
    (root : Fin 3 ↪ V) (R : Fin 2 → Set V)
    (hR : ∀ i, (G.induce (R i)).Connected)
    (hRd : Pairwise fun i j => Disjoint (R i) (R j))
    (hrootR : ∀ i j, root i ∉ R j)
    (hRM : ∀ i v, Disjoint (R i) (M.bag v))
    (hrootM : ∀ i v, root i ∉ M.bag v)
    (hRcontact : ∀ i j, ∃ x ∈ R j, G.Adj (root i) x)
    (U : Finset W) (d : ℕ)
    (hU : ∀ v ∈ U, ∀ i, G.Adj (root i) (anchor v))
    (hincident : ∀ v ∈ U, (incidentFaces φ v).Finite ∧
      (incidentFaces φ v).Nonempty ∧ (incidentFaces φ v).ncard ≤ d) :
    ∃ P : Finset (Set ℂ), (P : Set (Set ℂ)) ⊆ φ.faces ∧ P.card ≤ 3 * d ∧
      ∀ v ∈ U, ∃ f ∈ P, φ.pt v ∈ frontier f := by
  classical
  let apart (v w : W) := Disjoint (incidentFaces φ v) (incidentFaces φ w)
  let admissible := U.powerset.filter (fun S : Finset W => (S : Set W).Pairwise apart)
  have hzero : (∅ : Finset W) ∈ admissible := by simp [admissible]
  obtain ⟨S, hs, hmax⟩ := admissible.exists_max_image Finset.card ⟨∅, hzero⟩
  have hSU : S ⊆ U := Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1
  have hS : (S : Set W).Pairwise apart := (Finset.mem_filter.1 hs).2
  have hsmall : S.card ≤ 3 := by
    by_contra! hlarge
    obtain ⟨x, hx⟩ := Function.Embedding.exists_of_card_le_finset
      (show Fintype.card (Fin 4) ≤ S.card by rw [Fintype.card_fin]; omega)
    have hxS i : x i ∈ S := hx ⟨i, rfl⟩
    rcases fmw φ x hc with ⟨N, hN⟩ | ⟨f, hf, hfrontier⟩
    · have hmodel : ∀ i j, ∃ w ∈ (N.comp M).bag j, G.Adj (root i) w := by
        intro i j
        exact ⟨anchor (x j), ⟨x j, hN j, ha (x j)⟩, hU (x j) (hSU (hxS j)) i⟩
      apply hfree
      exact clique_minor_of_common_contacts (s := 2) (t := 4) root R (N.comp M)
        hR hRd hrootR
        (fun i j => Set.disjoint_left.2 fun z hz ⟨v, _, hv⟩ =>
          Set.disjoint_left.1 (hRM i v) hz hv)
        (fun i j ⟨v, _, hv⟩ => hrootM i v hv)
        hRcontact hmodel
    · have hne : x 0 ≠ x 1 := x.injective.ne (by decide)
      exact Set.disjoint_left.1 (hS (hxS 0) (hxS 1) hne)
        (show f ∈ incidentFaces φ (x 0) from ⟨hf, hfrontier 0⟩)
        (show f ∈ incidentFaces φ (x 1) from ⟨hf, hfrontier 1⟩)
  let F (v : W) := if hv : v ∈ U then (hincident v hv).1.toFinset else ∅
  let P := S.biUnion F
  have memF (v : W) (hv : v ∈ U) (f : Set ℂ) : f ∈ F v ↔ f ∈ incidentFaces φ v := by
    simp [F, hv]
  have hP : P.card ≤ 3 * d := calc
    P.card ≤ ∑ v ∈ S, (F v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, d := Finset.sum_le_sum (fun v hv => by
      change (F v).card ≤ d
      simpa [F, hSU hv, ← Set.ncard_eq_toFinset_card] using (hincident v (hSU hv)).2.2)
    _ = S.card * d := by simp [Nat.mul_comm]
    _ ≤ 3 * d := Nat.mul_le_mul_right _ hsmall
  refine ⟨P, ?_, hP, ?_⟩
  · intro f hf
    obtain ⟨v, hv, hfv⟩ := Finset.mem_biUnion.1 hf
    exact ((memF v (hSU hv) f).1 hfv).1
  intro v hv
  by_contra hmissing
  have hvS : v ∉ S := by
    intro hvS
    obtain ⟨f, hf⟩ := (hincident v hv).2.1
    exact hmissing ⟨f, Finset.mem_biUnion.2 ⟨v, hvS, (memF v hv f).2 hf⟩, hf.2⟩
  have extended : insert v S ∈ admissible := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hv hSU), ?_⟩
    have hvapart (w : W) (hw : w ∈ S) : apart v w := by
      refine Set.disjoint_left.2 ?_
      intro f hfv hfw
      exact hmissing ⟨f, Finset.mem_biUnion.2 ⟨w, hw, (memF w (hSU hw) f).2 hfw⟩, hfv.2⟩
    intro a haa b hbb hab
    rcases Finset.mem_insert.1 haa with rfl | has <;> rcases Finset.mem_insert.1 hbb with rfl | hbs
    · exact (hab rfl).elim
    · exact hvapart b hbs
    · exact (hvapart a has).symm
    · exact hS has hbs hab
  have hle := hmax _ extended
  rw [Finset.card_insert_of_notMem hvS] at hle
  omega

end Paper2.HighTangle
