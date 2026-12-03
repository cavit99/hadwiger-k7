module

public import Paper2.ExtBridges.MaderFinite.Codes
public import Paper2.ExtBridges.ShallowVortex
public import Paper2.ExtBridges.MaderDensity

@[expose] public section

namespace Paper2.ExtBridges.MaderFinite

open SimpleGraph Set

/-- The label at a vertex specifies its branch set. Labels outside
`Fin k` leave the vertex unused. -/
def bagList {V : Type} (vertices : List V) (index : V → ℕ) (word : ℕ) {k : ℕ}
    (i : Fin k) : List V :=
  vertices.filter fun x => ((word >>> (4 * index x)) % 16) == i.val

/-- Grow a list from its last vertex, prepending a vertex with a neighbour
already in the list. The checker below validates the resulting order. -/
def orderBag {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → List V → List V → List V
  | 0, _, placed => placed
  | fuel + 1, pending, placed =>
    match pending.find? (fun v => placed.any (fun u => decide (G.Adj v u))) with
    | none => placed
    | some v => orderBag G fuel (pending.erase v) (v :: placed)

def checkBag {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → Bool
  | [] => false
  | v :: rest =>
    let placed := orderBag G rest.length rest [v]
    ((v :: rest).all fun u => placed.contains u) &&
      (placed.all fun u => (v :: rest).contains u) &&
      linkedOrder G placed

theorem connected_of_checkBag {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {bag : List V} (h : checkBag G bag = true) :
    (G.induce {v | v ∈ bag}).Connected := by
  cases bag with
  | nil => contradiction
  | cons v rest =>
    dsimp only [checkBag] at h
    obtain ⟨hm, horder⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hsub, hsup⟩ := Bool.and_eq_true_iff.mp hm
    have hes : {u | u ∈ orderBag G rest.length rest [v]} = ({u | u ∈ v :: rest} : Set V) := by
      ext u
      exact ⟨fun hu => List.contains_iff_mem.mp (List.all_eq_true.mp hsup u hu),
        fun hu => List.contains_iff_mem.mp (List.all_eq_true.mp hsub u hu)⟩
    exact hes ▸ connected_of_linkedOrder G horder

/-- Verify connectivity and pairwise contacts. The input assigns only one
label per vertex, so disjointness does not require a separate search. -/
def checkModel {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (index : V → ℕ) (k word : ℕ) : Bool :=
  let bag := bagList vertices index word (k := k)
  (List.finRange k).all (fun i => checkBag G (bag i)) &&
  (List.finRange k).all fun i => (List.finRange k).all fun j =>
    (i == j) || (bag i).any fun x => (bag j).any fun y => decide (G.Adj x y)

theorem model_of_checkModel {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {vertices : List V} {index : V → ℕ} {k word : ℕ}
    (h : checkModel G vertices index k word = true) : IsMinor (clique k) G := by
  let bag := bagList vertices index word (k := k)
  obtain ⟨hc, he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨⟨fun i => {x | x ∈ bag i}, ?_, ?_, ?_⟩⟩
  · intro i
    exact connected_of_checkBag G (List.all_eq_true.mp hc i (by simp))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hi := beq_iff_eq.mp (List.mem_filter.mp hx).2
    have hj := beq_iff_eq.mp (List.mem_filter.mp hy).2
    exact hij (Fin.ext (hi.symm.trans hj))
  · intro i j hij
    have hpair := List.all_eq_true.mp (List.all_eq_true.mp he i (by simp)) j (by simp)
    have hpair' : (bag i).any (fun x => (bag j).any fun y => decide (G.Adj x y)) = true := by
      simpa [hij.ne] using hpair
    obtain ⟨x, hx, hy⟩ := List.any_eq_true.mp hpair'
    obtain ⟨y, hy, hab⟩ := List.any_eq_true.mp hy
    exact ⟨x, hx, y, hy, of_decide_eq_true hab⟩

/-- Transport a minor model along an injective graph homomorphism. -/
theorem minor_map {V W I : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph I} (f : G →g H) (hf : Function.Injective f) (h : IsMinor K G) :
    IsMinor K H := by
  obtain ⟨M⟩ := h
  refine ⟨⟨fun i => f '' M.bag i, ?_, ?_, ?_⟩⟩
  · intro i
    let f' : G.induce (M.bag i) →g H.induce (f '' M.bag i) :=
      ⟨fun x => ⟨f x.val, mem_image_of_mem f x.property⟩, fun he => f.map_adj he⟩
    apply (M.connected i).map f'
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.mp (M.disjoint hij) hx (hf he ▸ hy)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact hij
    exact ⟨f x, mem_image_of_mem _ hx, f y, mem_image_of_mem _ hy, f.map_adj hxy⟩

def checkSix (n a word : ℕ) : Bool :=
  checkModel (graph n a) (List.finRange n) Fin.val 6 word

theorem six_of_checkSix {n a word : ℕ} (h : checkSix n a word = true) :
    IsMinor (clique 6) (graph n a) := model_of_checkModel _ h

/-- Set of vertices encoded by the bits of a mask. -/
def maskSet (n m : ℕ) : Set (Fin n) := {i | m.testBit i.val = true}

instance attachDecidableAdj {n : ℕ} (a m : ℕ) :
    DecidableRel (addNeighbourhoodAttachments (graph n a) (maskSet n m)).Adj
  | .inl i, .inl j => graphDecidableAdj n a i j
  | .inl i, .inr b | .inr b, .inl i =>
    inferInstanceAs (Decidable (b = false ∨ m.testBit i.val = true))
  | .inr _, .inr _ => isFalse id

def checkSeven (n a m word : ℕ) : Bool :=
  checkModel (addNeighbourhoodAttachments (graph n a) (maskSet n m))
    ((List.finRange n).map Sum.inl ++ [.inr false, .inr true])
    (Sum.elim Fin.val (fun b => n + b.toNat)) 7 word

theorem seven_of_checkSeven {n a m word : ℕ} (h : checkSeven n a m word = true) :
    HasK7Minor (addNeighbourhoodAttachments (graph n a) (maskSet n m)) :=
  model_of_checkModel _ h

end Paper2.ExtBridges.MaderFinite
