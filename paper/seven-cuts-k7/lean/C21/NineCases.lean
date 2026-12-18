import C21.Model

namespace C21

/-- A directly checkable minor certificate whose bags induce cliques in the host. -/
def CliqueBags {V W : Type*} [DecidableEq V] (H : SimpleGraph W) (G : SimpleGraph V)
    (B : W → Finset V) : Prop :=
  (∀ i, (B i).Nonempty) ∧ (∀ i j x, x ∈ B i → x ∈ B j → i = j) ∧
  (∀ i x y, x ∈ B i → y ∈ B i → x ≠ y → G.Adj x y) ∧
  (∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)

theorem modelOfCliqueBags {V W : Type*} [DecidableEq V] {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Finset V} (h : CliqueBags H G B) : IsMinor H G := by
  rcases h with ⟨nonempty,unique,clique,contacts⟩
  refine ⟨{ bag := fun i x => x ∈ B i, inhabited := nonempty, exclusive := fun hx hy => unique _ _ _ hx hy,
            connected := ?_, contact := ?_ }⟩
  · intro i x y hx hy
    by_cases same : x = y
    · subst y; exact .refl hx
    · exact .step (.refl hx) (clique i x y hx hy same) hy
  · intro i j e
    obtain ⟨x,hx,y,hy,exy⟩ := contacts i j e
    exact ⟨x,y,hx,hy,exy⟩

namespace NineCases

private def cycle7 : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(0,6)]
private def cycles43 : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(0,3),(4,5),(5,6),(4,6)]
private def cycle6 : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]
private def cycles33 : List (ℕ × ℕ) := [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)]
private def cycle5edge : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)]

/-- Complement on the seven neighbours and the single neighbour missed by vertex 8.
Vertex 7 is the centre. The last two vertices are nonadjacent. -/
private def profiles : List (List (ℕ × ℕ) × ℕ) :=
  [(cycle7,0),(cycles43,0),(cycles43,4),(cycle6,0),(cycle6,6),
   (cycles33,0),(cycles33,6),(cycle5edge,0),(cycle5edge,5)]

private def omitted (i : Fin 9) : List (ℕ × ℕ) :=
  let p := profiles.getD i.val ([],0)
  (7,8) :: (p.2,8) :: p.1

def graph (r : Fin 9) : SimpleGraph (Fin 9) where
  Adj x y := x ≠ y ∧ (min x.val y.val,max x.val y.val) ∉ omitted r
  symm := by constructor; intro x y ⟨h,h'⟩; exact ⟨h.symm, by simpa [Nat.min_comm,Nat.max_comm] using h'⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

instance (r : Fin 9) : DecidableRel (graph r).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (min x.val y.val,max x.val y.val) ∉ omitted r))

private def rows : List (List (Finset (Fin 9))) :=
  let a := [{7},{8},{0,3},{1,5},{2},{4},{6}]
  let b := [{7},{8},{0,4},{1},{2,5},{3},{6}]
  let c := [{7},{8},{0,2,4},{1},{3},{5},{6}]
  let d := [{0,2},{1},{3},{4,8},{5},{6},{7}]
  let e := [{7},{8},{0,3},{1,4},{2},{5},{6}]
  let f := [{4},{5},{0,3},{1,8},{2},{6},{7}]
  let g := [{3},{4},{0,5},{1},{2,7},{6},{8}]
  [a,b,b,c,d,e,f,g,g]

private def bags (r : Fin 9) (i : Fin 7) : Finset (Fin 9) := (rows.getD r.val []).getD i.val ∅

private instance : DecidableRel k7minus.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))))

private instance (r : Fin 9) : Decidable (CliqueBags k7minus (graph r) (bags r)) := by
  unfold CliqueBags
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem certificates : ∀ r : Fin 9, CliqueBags k7minus (graph r) (bags r) := by decide

/-- Every one of the nine labelled quotient cases in the manuscript contains the target. -/
theorem verified (r : Fin 9) : IsMinor k7minus (graph r) := modelOfCliqueBags (certificates r)

end NineCases
end C21
