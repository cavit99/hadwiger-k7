import C21.ProfileLabels
import C21.Quotient

namespace C21.ProfileEncoding

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open C21.CoverageCheck C21.CoverageData C21.Graph

/-- Relabelling the seven actual neighbours with the possible missed vertex at zero
turns the finite bit classification into literal singleton branch sets in the quotient. -/
theorem profileOnLabels (checked : TablesValid) (mapsOK : MappingsValid) (G : Graph) (v : Fin G.n) (D : Finset (Fin G.n))
    (lab : Fin 7 ≃ {w // w ∈ G.neighbours v})
    (Dfull : ∀ i : Fin 7, i ≠ 0 → (lab i).val ∈ D)
    (R : SimpleGraph (Fin 7)) [DecidableRel R.Adj]
    (degree : ∀ i, 4 ≤ (Finset.univ.filter (R.Adj i)).card)
    (real : ∀ {i j}, R.Adj i j → G.graph.Adj (lab i).val (lab j).val) :
    ∃ r, IsMinor (NineCases.graph r) (G.quotient v D) := by
  obtain ⟨idx,agrees⟩ := exhaustive checked (missing R) (legality R degree)
  let d := profiles[idx]
  have valid : Valid d := mapsOK idx
  have contact (a b : Slot (Fin 7)) (e : templ d a b = true) :
      (G.quotient v D).Adj (mapSlot lab a) (mapSlot lab b) := by
    cases a with
    | root i =>
      cases b with
      | root j =>
        change (decide (i ≠ j) && (edgeMask d).testBit (index i j)) = true at e
        simp only [Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨neq,bit⟩ := e
        apply real
        by_contra no
        have yes := (missing_iff neq).mpr no
        have other := agrees (index i j) bit
        exact Bool.noConfusion (yes.symm.trans other)
      | centre => exact True.intro
      | exterior => exact Dfull i (of_decide_eq_true e)
    | centre => cases b with
      | root _ => exact True.intro
      | centre => change false = true at e; cases e
      | exterior => change false = true at e; cases e
    | exterior => cases b with
      | root j => exact Dfull j (of_decide_eq_true e)
      | centre => change false = true at e; cases e
      | exterior => change false = true at e; cases e
  exact ⟨row d,⟨Model.ofInjectiveHom (fun x => mapSlot lab (mapping d x))
    ((mapSlot_inj lab.injective).comp (fun _ _ e => valid.1 _ _ e))
    (fun {x y} e => contact _ _ (valid.2 x y e))⟩⟩

end C21.ProfileEncoding
