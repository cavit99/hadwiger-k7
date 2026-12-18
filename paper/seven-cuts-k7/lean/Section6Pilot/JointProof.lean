import PaperFour.StarModel
import Section6Pilot.CensusBase
namespace Section6Pilot.Joint
open C21 C21.Graph Finset

def sideEdge (d i a b : Nat) : Bool :=
  if b == 0 then d.testBit a || i.testBit a
  else d.testBit a || !(i.testBit a)

def edge (g d i e j : Nat) (x y : Fin 11) : Bool :=
  let a := min x.val y.val
  let b := max x.val y.val
  if a == b then false
  else if b < 7 then g.testBit (b*(b-1)/2 + a)
  else if a < 7 then
    if b < 9 then sideEdge d i a (b-7) else sideEdge e j a (b-9)
  else (a == 7 && b == 8) || (a == 9 && b == 10)

abbrev Bags := Fin 7 → List (Fin 11)
def valid (adj : Fin 11 → Fin 11 → Bool) (S : Bags) : Bool :=
  (List.finRange 7).all fun i =>
    (S i).any (fun r => (S i).all fun a => a == r || adj r a) &&
    (List.finRange 7).all fun j =>
      i == j || ((S i).all (fun a => !(S j).contains a) &&
        (S i).any fun a => (S j).any (adj a))

theorem lift (G : Graph) (B : Fin 11 → Finset (Fin G.n))
    (hne : ∀ i, (B i).Nonempty)
    (hc : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {adj : Fin 11 → Fin 11 → Bool}
    (touch : ∀ i j, adj i j = true → ∃ a ∈ B i, ∃ b ∈ B j, G.graph.Adj a b)
    (S : Bags) (cert : valid adj S = true) :
    C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  simp only [valid, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at cert
  choose r hr using fun i => (cert i).1
  refine PaperFour.StarModel.star_model G 11 B (fun i => (S i).toFinset) r hne hc hd ?_ ?_ ?_ ?_
  · intro i j hij
    exact disjoint_left.mpr fun {a} ha hb =>
      (by simpa using (((cert i).2 j).resolve_left hij).1 a (List.mem_toFinset.mp ha) : a ∉ S j) (List.mem_toFinset.mp hb)
  · exact fun i => List.mem_toFinset.mpr (hr i).1
  · exact fun i j hj ne => touch _ _ (((hr i).2 j (List.mem_toFinset.mp hj)).resolve_left ne)
  · intro i j hij
    obtain ⟨u,hu,v,hv,h⟩ := (((cert i).2 j).resolve_left hij).2
    exact ⟨u,List.mem_toFinset.mpr hu,v,List.mem_toFinset.mpr hv,touch _ _ h⟩
#print axioms lift
end Section6Pilot.Joint
