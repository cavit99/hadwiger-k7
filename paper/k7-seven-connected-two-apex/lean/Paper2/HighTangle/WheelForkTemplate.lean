module

public import Paper2.HighTangle.SubdivisionMinor
public import Paper2.HighTangle.WheelCross

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

/-- Vertex positions of a rim arm in the inner planted template. -/
def wheelForkRimVertex (i : Fin 4) (j : Fin 7) : Fin 40 := ⟨7 * i.val + j.val, by omega⟩

/-- Vertex positions of the centre and its reserved fork. -/
def wheelForkCentreVertex (i : Fin 12) : Fin 40 := ⟨28 + i.val, by omega⟩

/-- The feet of the four radial paths on the first separating ring. -/
def wheelForkFoot (i : Fin 4) : Fin 40 := wheelForkRimVertex i 6

/-- One leaf for each apex at every rim arm, at the centre, and in the
private fork. Positions 0–3 are the rim arms, 4 is the centre and 5 the fork. -/
def wheelForkLeaf (i : Fin 6) (a : Fin 2) : Fin 40 :=
  if hi : i.val < 4 then wheelForkRimVertex ⟨i.val, hi⟩ ⟨2 + a.val, by omega⟩
  else if i = 4 then wheelForkCentreVertex ⟨6 + a.val, by omega⟩
  else wheelForkCentreVertex ⟨10 + a.val, by omega⟩

def wheelForkEdges : List (Fin 40 × Fin 40) :=
  (List.finRange 4).flatMap (fun i =>
    [(wheelForkRimVertex i 4, wheelForkRimVertex i 5), (wheelForkRimVertex i 5, wheelForkRimVertex (i + 1) 4),
      (wheelForkRimVertex i 5, wheelForkFoot i), (wheelForkRimVertex i 4, wheelForkRimVertex i 1),
      (wheelForkRimVertex i 1, wheelForkRimVertex i 0),
      (wheelForkRimVertex i 0, wheelForkCentreVertex (Fin.castLE (by decide) i)),
      (wheelForkRimVertex i 0, wheelForkRimVertex i 2), (wheelForkRimVertex i 1, wheelForkRimVertex i 3)]) ++
  ([(0, 4), (4, 5), (5, 8), (8, 1), (1, 2), (2, 3), (3, 0), (4, 6), (5, 7),
    (8, 9), (9, 10), (9, 11)] : List (Fin 12 × Fin 12)).map
      (Prod.map wheelForkCentreVertex wheelForkCentreVertex)

/-- The part of the planted gadget up to its four inner-ring feet. It
contains the inner alternating eight-cycle, the four subdivided spokes
with their labelled leaves, and the centre with two more leaves and a fork. -/
def wheelForkTemplate : SimpleGraph (Fin 40) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ wheelForkEdges

instance : DecidableRel wheelForkTemplate.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v => (u, v) ∈ wheelForkEdges).Adj)

theorem wheelForkLeaf_injective : Function.Injective (fun p : Fin 6 × Fin 2 => wheelForkLeaf p.1 p.2) := by
  decide

theorem wheelForkFoot_injective : Function.Injective wheelForkFoot := by
  decide

/-- The selected inner template is subcubic. Every one of its twelve
prescribed root vertices is a leaf. -/
theorem wheelForkTemplate_degrees : (∀ v, degree wheelForkTemplate v ≤ 3) ∧
    ∀ i a, degree wheelForkTemplate (wheelForkLeaf i a) = 1 := by
  have hd (v : Fin 40) : degree wheelForkTemplate v = (wheelForkTemplate.neighborFinset v).card := by
    rw [degree, SimpleGraph.ncard_neighborSet, SimpleGraph.card_neighborFinset_eq_degree]
  refine ⟨fun v => (hd v).trans_le ?_, fun i a => (hd _).trans ?_⟩
  · fin_cases v <;> decide
  · fin_cases i <;> fin_cases a <;> decide

private def wheelBodyAndFork : SimpleGraph (Fin 6) where
  Adj i j := i ≠ 5 ∧ j ≠ 5 ∧ wheelWithApices.Adj i.castSucc j.castSucc
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => wheelWithApices.irrefl h.2.2⟩

private instance : DecidableRel wheelBodyAndFork.Adj := fun i j => by
  change Decidable (i ≠ 5 ∧ j ≠ 5 ∧ i.castSucc ≠ j.castSucc ∧ ¬ isWheelCrossPair i.castSucc j.castSucc)
  unfold isWheelCrossPair
  infer_instance

private def owner (v : Fin 40) : Fin 6 :=
  if v.val < 28 then ⟨v.val / 7, by omega⟩ else if v.val < 37 then 4 else 5

private def home (i : Fin 6) : Fin 40 :=
  if hi : i.val < 4 then wheelForkRimVertex ⟨i.val, hi⟩ 4
  else if i = 4 then wheelForkCentreVertex 0 else wheelForkCentreVertex 9

private def parent (v : Fin 40) : Fin 40 :=
  if hv : v.val < 28 then
    wheelForkRimVertex ⟨v.val / 7, by omega⟩
      (![1, 4, 0, 1, 4, 4, 5] (⟨v.val % 7, by omega⟩ : Fin 7))
  else wheelForkCentreVertex
    (![0, 8, 3, 0, 0, 4, 4, 5, 5, 9, 9, 9] (⟨v.val - 28, by omega⟩ : Fin 12))

private def depth (v : Fin 40) : ℕ :=
  if v.val < 28 then ![2, 1, 3, 2, 0, 1, 2] (⟨v.val % 7, by omega⟩ : Fin 7)
  else ![0, 4, 2, 1, 1, 2, 2, 3, 3, 0, 1, 1] (⟨v.val - 28, by omega⟩ : Fin 12)

private def port (i j : Fin 6) : Fin 40 :=
  if hi : i.val < 4 then
    let k : Fin 4 := ⟨i.val, hi⟩
    if j = 4 then wheelForkRimVertex k 0
    else if j.val = (k + 1).val then wheelForkRimVertex k 5 else wheelForkRimVertex k 4
  else wheelForkCentreVertex (Fin.castLE (by decide) j)

private theorem own_home : ∀ i, owner (home i) = i := by decide

private theorem parent_step (v : Fin 40) : v ≠ home (owner v) →
    owner (parent v) = owner v ∧ wheelForkTemplate.Adj (parent v) v ∧ depth (parent v) < depth v := by
  fin_cases v <;> decide

private theorem port_edge (i j : Fin 6) : wheelBodyAndFork.Adj i j →
    owner (port i j) = i ∧ owner (port j i) = j ∧ wheelForkTemplate.Adj (port i j) (port j i) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem own_leaf : ∀ i a, owner (wheelForkLeaf i a) = i := by decide

private theorem own_foot (i : Fin 4) : owner (wheelForkFoot i) = Fin.castLE (by decide) i := by
  fin_cases i <;> decide

private def wheelForkModel : MinorModel wheelBodyAndFork wheelForkTemplate where
  bag i := {v | owner v = i}
  connected i := by
    let B := {v | owner v = i}
    let a : B := ⟨home i, own_home i⟩
    refine (connected_iff_exists_forall_reachable _).2 ⟨a, ?_⟩
    have reaches (n : ℕ) : ∀ v : B, depth v.val = n → (wheelForkTemplate.induce B).Reachable a v := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro v hn
        by_cases hv : v.val = home i
        · exact (Subtype.ext hv.symm : a = v) ▸ Reachable.rfl
        · have ho : owner v.val = i := v.2
          obtain ⟨hp, he, hd⟩ := parent_step v.val (ho.symm ▸ hv)
          let w : B := ⟨parent v.val, hp.trans ho⟩
          exact (ih (depth w.val) (hn ▸ hd) w rfl).trans
            (show (wheelForkTemplate.induce B).Adj w v from he).reachable
    exact fun v => reaches _ v rfl
  disjoint _ _ hij := Set.disjoint_left.2 fun _ hv hw => hij (hv.symm.trans hw)
  contact {i j} h := by
    obtain ⟨hi, hj, e⟩ := port_edge i j h
    exact ⟨_, hi, _, hj, e⟩

/-- The five wheel bags and the reserved fork, lifted to an observed
subdivision. Their points are in the subdivision support, and the
twelve prescribed root vertices and the four feet stay in their bags. -/
theorem TemplateSubdivision.wheelFork_bags {V : Type} {G : SimpleGraph V}
    (S : TemplateSubdivision wheelForkTemplate G) :
    ∃ (B : Fin 6 → Set V),
      (∀ i, (G.induce (B i)).Connected) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ S.support) ∧
      (∀ i a, S.vertex (wheelForkLeaf i a) ∈ B i) ∧
      (∀ i : Fin 4, S.vertex (wheelForkFoot i) ∈ B (Fin.castLE (by decide) i)) ∧
      (∀ i j : Fin 6, i ≠ 5 → j ≠ 5 → wheelWithApices.Adj i.castSucc j.castSucc →
        ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) := by
  let M := wheelForkModel.comp S.toRoutedModel.toMinorModel
  refine ⟨M.bag, M.connected, M.disjoint, ?_, ?_, ?_, fun _ _ hi hj h => M.contact ⟨hi, hj, h⟩⟩
  · rintro _ _ ⟨u, _, hu⟩
    exact S.routedBag_subset_support u hu
  · intro i a
    refine ⟨wheelForkLeaf i a, ?_, S.vertex_mem_routedBag _⟩
    exact own_leaf i a
  · intro i
    refine ⟨wheelForkFoot i, ?_, S.vertex_mem_routedBag _⟩
    exact own_foot i

end Paper2.HighTangle
