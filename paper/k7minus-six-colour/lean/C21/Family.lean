import C21.Attachments
import C21.Reduction

namespace C21

open Finset

private def otherParts (i : Fin 4) : Finset CoreVertex :=
  univ.filter (fun v => i ≠ v.1)

private theorem otherPartsCard : ∀ i, (otherParts i).card = 6 := by decide

private def anchors : Finset CoreVertex := univ.filter (fun v => v.2 = false)

private theorem anchorsCard : anchors.card = 4 := by decide

theorem extensionLeafDegree {k : ℕ} (z : Fin k) : (extension k).degree (.inr z) = 4 := by
  have eq : (extension k).neighborFinset (.inr z) = anchors.disjSum ∅ := by
    ext x
    cases x with
    | inl x => simp only [SimpleGraph.mem_neighborFinset, Finset.inl_mem_disjSum, anchors,
        Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    | inr x => simp only [SimpleGraph.mem_neighborFinset, Finset.inr_mem_disjSum]; change False ↔ _; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, Finset.card_disjSum, anchorsCard]
  simp

theorem extensionCoreDegree {k : ℕ} (x : CoreVertex) :
    (extension k).degree (.inl x) = 6 + (if x.2 = false then k else 0) := by
  let right : Finset (Fin k) := if x.2 = false then univ else ∅
  have eq : (extension k).neighborFinset (.inl x) = (otherParts x.1).disjSum right := by
    ext y
    cases y with
    | inl y => simp only [SimpleGraph.mem_neighborFinset, Finset.inl_mem_disjSum, otherParts,
        Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    | inr y =>
      simp only [SimpleGraph.mem_neighborFinset, Finset.inr_mem_disjSum]
      change x.2 = false ↔ y ∈ right
      by_cases hs : x.2 = false <;> simp [right,hs]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, Finset.card_disjSum, otherPartsCard]
  by_cases hs : x.2 = false <;> simp [right,hs]

theorem extensionEdgeCount (k : ℕ) : (extension k).edgeFinset.card = 24 + 4*k := by
  have h := (extension k).sum_degrees_eq_twice_card_edges
  have cores : (∑ x : CoreVertex, (extension k).degree (.inl x)) = 4*(6+(6+k)) := by
    simp only [extensionCoreDegree, Fintype.sum_prod_type]
    simp [Fintype.sum_bool]
  have leaves : (∑ z : Fin k, (extension k).degree (.inr z)) = k*4 := by simp [extensionLeafDegree]
  rw [Fintype.sum_sum_type, cores, leaves] at h
  omega

theorem incident_le_degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    incidentCount G A ≤ ∑ v ∈ A, G.degree v := by
  classical
  have eq : incidentEdges G A = A.biUnion (fun v => G.incidenceFinset v) := by
    ext e
    simp only [mem_incidentEdges, Finset.mem_filter, Finset.mem_biUnion,
      SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he,v,hv,hm⟩; exact ⟨v,hv,he,hm⟩
    · rintro ⟨v,hv,he,hm⟩; exact ⟨he,v,hv,hm⟩
  unfold incidentCount
  rw [eq]
  exact Finset.card_biUnion_le.trans_eq (by simp only [SimpleGraph.card_incidenceFinset_eq_degree])

private theorem positiveMeetsCore {k : ℕ} {A : Finset (ExtensionVertex k)}
    (positive : 4*A.card < incidentCount (extension k) A) : ∃ a : CoreVertex, Sum.inl a ∈ A := by
  classical
  by_contra no
  have degrees (v : ExtensionVertex k) (hv : v ∈ A) : (extension k).degree v = 4 := by
    cases v with
    | inr v => exact extensionLeafDegree v
    | inl v => exact False.elim (no ⟨v,hv⟩)
  have h := incident_le_degree_sum (extension k) A
  have sum : (∑ v ∈ A, (extension k).degree v) = A.card * 4 := by
    calc _ = ∑ _v ∈ A, 4 := Finset.sum_congr rfl degrees
         _ = _ := by simp
  rw [sum, Nat.mul_comm] at h
  omega

theorem extensionBilight (k : ℕ) : IsBilight (extension k) := by
  classical
  intro A B _ _ sep small _ ha hb
  obtain ⟨a,ha⟩ := positiveMeetsCore ha
  obtain ⟨b,hb⟩ := positiveMeetsCore hb
  have same : a.1 = b.1 := by
    by_contra ne
    exact sep.2 _ ha _ hb ne
  have sub : ((otherParts a.1).disjSum (∅ : Finset (Fin k))) ⊆ vertexBoundary (extension k) A := by
    intro z hz
    cases z with
    | inr y => simp at hz
    | inl y =>
      have different : a.1 ≠ y.1 := by simpa [otherParts] using hz
      have yb : (extension k).Adj (.inl y) (.inl b) := fun e => different (e.trans same.symm).symm
      rw [mem_vertexBoundary]
      exact ⟨fun hy => sep.2 _ hy _ hb yb, Sum.inl a, ha, different⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_disjSum,otherPartsCard] at count
  simp at count
  omega

/-- At every order `8+k` the sharp lower-bound construction is 4-bilight,
has exactly `4(8+k)-8` edges and excludes the target minor. -/
theorem sharpWitness (k : ℕ) :
    Fintype.card (ExtensionVertex k) = 8+k ∧ (extension k).edgeFinset.card + 8 = 4*(8+k) ∧
    IsBilight (extension k) ∧ ¬ IsMinor k7minus (extension k) := by
  refine ⟨by simp [ExtensionVertex, CoreVertex], ?_, extensionBilight k, extensionExcludes k⟩
  rw [extensionEdgeCount]
  omega

end C21
