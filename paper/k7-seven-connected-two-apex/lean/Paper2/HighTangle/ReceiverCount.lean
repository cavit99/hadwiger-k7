module

public import Paper2.HighTangle.DispersedApex

@[expose] public section

namespace Paper2.HighTangle

open Finset SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- Cap a boundary with one vertex joined to its members. -/
def addExteriorVertex (G : SimpleGraph V) (B : Set V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some v | some v, none => v ∈ B
    | none, none => False
  symm := ⟨by rintro (u | _) (v | _) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (v | _) h <;> first | exact h | exact G.irrefl h⟩

private theorem degree_exterior [Finite V] (B : Set V) :
    degree (addExteriorVertex G B) none = B.ncard := by
  rw [degree]
  have he : (addExteriorVertex G B).neighborSet none = some '' B := by
    ext v
    cases v <;> simp [neighborSet, addExteriorVertex]
  rw [he, Set.ncard_image_of_injective _ (Option.some_injective V)]

open Classical in
private theorem degree_original [Finite V] (B : Set V) (v : V) :
    degree (addExteriorVertex G B) (some v) = degree G v +
      (if v ∈ B then 1 else 0) := by
  classical
  let N := some '' G.neighborSet v
  have hN : N.ncard = degree G v := Set.ncard_image_of_injective _ (Option.some_injective V)
  have hn : none ∉ N := by simp [N]
  by_cases hv : v ∈ B
  · have he : (addExteriorVertex G B).neighborSet (some v) = insert none N := by
      ext w
      cases w <;> simp [N, neighborSet, addExteriorVertex, hv]
    rw [degree, he, Set.ncard_insert_of_notMem hn, hN, ite_eq_left hv]
  · have he : (addExteriorVertex G B).neighborSet (some v) = N := by
      ext w
      cases w <;> simp [N, neighborSet, addExteriorVertex, hv]
    rw [degree, he, hN, ite_eq_right hv, Nat.add_zero]

/-- The cosmopolitan count in Proposition 4.3. In a glued disc graph with
boundary `B`, vertices with fewer than two neighbours in the truncation
still have degree at least five. The protected order bound then forces at
least `k` vertices with two such neighbours. -/
theorem receiver_cosmopolitan_count [Fintype V] {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) (d : GraphMinor.HP25.PlaneEmbedding G Set.univ)
    (B U : Set V) (hUB : U ⊆ B) (k P : ℕ)
    (hP : P ≤ order V) (hlarge : (6 * k) ^ 2 + 6 * (6 * k) + 12 < 12 * P)
    (hn : 3 ≤ order V)
    (hd : d.U ⊆ Metric.closedBall (0 : ℂ) 1)
    (hboundary : ∀ y ∈ B, d.pt y ∈ Metric.sphere (0 : ℂ) 1)
    (hin : ∀ v ∉ B, 6 ≤ degree G v)
    (hlow : ∀ v ∈ B, v ∉ U → 5 ≤ degree G v)
    (hcap : IsPlanar (addExteriorVertex G B)) : k ≤ U.ncard := by
  classical
  have hdisc := ext.DS2003 d B hd hboundary hin
  have hB : 6 * k < B.ncard := by
    by_contra! h
    have hs : B.ncard ^ 2 ≤ (6 * k) ^ 2 := Nat.pow_le_pow_left h 2
    omega
  let C := addExteriorVertex G B
  have horder : order (Option V) = order V + 1 := by
    simp [Nat.card_eq_fintype_card]
  have heuler := (ext.Euler C (by omega) hcap).1
  rw [horder] at heuler
  have hlower (v : V) : (if v ∈ U then 1 else 6) ≤ degree C (some v) := by
    rw [show degree C (some v) = _ from degree_original B v]
    by_cases hu : v ∈ U
    · rw [ite_eq_left hu, ite_eq_left (hUB hu)]
      omega
    · rw [ite_eq_right hu]
      by_cases hb : v ∈ B
      · rw [ite_eq_left hb]
        have h := hlow v hb hu
        omega
      · simpa [hb] using hin v hb
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hlower v)
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at hsum
  have huCard : (Finset.univ.filter (fun v : V => v ∈ U)).card = U.ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp
  have hcCard : (Finset.univ.filter (fun v : V => v ∉ U)).card + U.ncard = order V := by
    have hc : (Finset.univ.filter (fun v : V => v ∉ U)).card = (Uᶜ).ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      simp [compl_def]
    rw [hc, ncard_compl]
    exact Nat.sub_add_cancel (ncard_le_card _)
  rw [huCard] at hsum
  have hsum' : U.ncard + (Finset.univ.filter (fun v : V => v ∉ U)).card * 6 ≤
      ∑ v, degree C (some v) := by simpa using hsum
  have htotal := sum_degree C
  rw [Fintype.sum_option, show degree C none = B.ncard from degree_exterior B] at htotal
  omega

/-- The edge-deletion outcome of the society theorem cannot planarise a
graph of minimum degree six by deleting only a triangle. -/
theorem receiver_not_planar_after_triangle_deletion [Finite V] {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) (hn : 3 ≤ order V) (hdeg : MinDegree G 6)
    (edges : Set (Sym2 V)) (hedges : edges.ncard ≤ 3) :
    ¬ IsPlanar (G.deleteEdges edges) := by
  intro hplanar
  have hsum := edges_ge_of_minDegree hdeg
  have hloss : edgeCount G ≤ edgeCount (G.deleteEdges edges) + edges.ncard := by
    simp only [edgeCount, SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_le_ncard_sdiff_add_ncard _ _
  have hupper := (ext.Euler (G.deleteEdges edges) hn hplanar).1
  omega

end Paper2.HighTangle
