import SevenColour.EightDensity

/-! Slots 0,1 are x,y. The two opposite edges use 2,3 and 4,5.
Slots 6 and 7 are the remaining terminals. -/
namespace SevenColour.Eight
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset Kempe

abbrev Slot := Fin 8

def known : List (Slot × Slot) := [(0,1),(0,2),(1,3),(2,3),(0,4),(1,5),(4,5)]

structure Request where
  labels : List Slot
  edges : List (Fin 5 × Fin 5)

def Request.atSlot (p : Request) (i : Fin 5) := p.labels.getD i.val 0
def Request.roots (p : Request) := univ.image p.atSlot
def Request.asks (p : Request) (i j : Slot) : Prop :=
  ∃ e ∈ p.edges, p.atSlot e.1 = i ∧ p.atSlot e.2 = j
instance (p : Request) (i j : Slot) : Decidable (p.asks i j) := by
  unfold Request.asks; infer_instance

structure Plan where
  left : Request
  right : Request
  cost : ℕ

def Plan.Valid (p : Plan) : Prop :=
  (∀ i j, p.left.atSlot i = p.left.atSlot j → i = j) ∧
  (∀ i j, p.right.atSlot i = p.right.atSlot j → i = j) ∧
  p.left.edges.length ≤ p.cost ∧ p.right.edges.length ≤ 8 ∧ (p.cost = 6 ∨ p.cost = 8) ∧
  (p.left.roots ∪ p.right.roots).card = 7 ∧
  ∀ i ∈ p.left.roots ∪ p.right.roots, ∀ j ∈ p.left.roots ∪ p.right.roots,
    i < j → (i,j) ∈ known ∨ p.left.asks i j ∨ p.right.asks i j

set_option synthInstance.maxSize 1024 in
instance (p : Plan) : Decidable p.Valid := by unfold Plan.Valid; infer_instance

variable {G : Graph} {A B D : Finset (Fin G.n)}

structure Layout (G : Graph) (D : Finset (Fin G.n)) where
  t : Slot ↪ Fin G.n
  all : univ.image t = D
  edge : ∀ i j, (i,j) ∈ known → G.graph.Adj (t i) (t j)
  low : Low G (t 0) (t 1)
  absent : ¬G.graph.Adj (t 0) (t 3) ∧ ¬G.graph.Adj (t 0) (t 5) ∧
    ¬G.graph.Adj (t 1) (t 2) ∧ ¬G.graph.Adj (t 1) (t 4)

variable (L : Layout G D)

theorem Layout.mem (i : Slot) : L.t i ∈ D := by
  exact (show univ.image L.t ⊆ D from L.all.le) (mem_image_of_mem _ (mem_univ _))

theorem Layout.sub (S : Finset Slot) : S.image L.t ⊆ D := by
  intro x m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact L.mem i

def Request.map (p : Request) (inj : Function.Injective p.atSlot) (L : Layout G D) :
    Fin 5 ↪ Fin G.n := (⟨p.atSlot,inj⟩ : Fin 5 ↪ Slot).trans L.t

theorem Request.roots_map (p : Request) (inj : Function.Injective p.atSlot) :
    rootSet (G := G) (p.map inj L) = p.roots.image L.t := by
  ext x
  rw [mem_roots,roots,image_image,mem_image]
  simp only [mem_univ,true_and,Function.comp_apply]
  rfl

theorem Request.hit (p : Request) (inj : Function.Injective p.atSlot) {i j : Slot}
    (ne : i ≠ j) (ask : p.asks i j) :
    supplied (p.map inj L) (demand p.edges) (L.t i) (L.t j) := by
  obtain ⟨⟨a,b⟩,m,rfl,rfl⟩ := ask
  exact ⟨a,b,rfl,rfl,fun e => ne (congrArg p.atSlot e),Or.inl m⟩

theorem combine (p : Plan) (ok : p.Valid) (sa : Shore G D A) (sb : Shore G D B)
    (sep : Disjoint A B)
    (a : Supplies G A (p.left.roots.image L.t) p.cost)
    (b : Supplies G B (p.right.roots.image L.t) 8) : IsMinor K7 G.graph := by
  obtain ⟨li,ri,lc,rc,_,seven,cover⟩ := ok
  have l : Function.Injective p.left.atSlot := fun i j => li i j
  have r : Function.Injective p.right.atSlot := fun i j => ri i j
  obtain ⟨M⟩ := a _ (p.left.roots_map L l) _ ((demand_size _).trans lc)
  obtain ⟨N⟩ := b _ (p.right.roots_map L r) _ ((demand_size _).trans rc)
  let S := p.left.roots ∪ p.right.roots
  have give (i j : Slot) (ei : i ∈ S) (ej : j ∈ S) (lt : i < j) :
      G.graph.Adj (L.t i) (L.t j) ∨
      supplied (p.left.map l L) (demand p.left.edges) (L.t i) (L.t j) ∨
      supplied (p.right.map r L) (demand p.right.edges) (L.t i) (L.t j) :=
    (cover i ei j ej lt).imp (L.edge i j) fun h =>
      h.imp (p.left.hit L l lt.ne) (p.right.hit L r lt.ne)
  apply glue_labels (S := S.image L.t) M N (by rw [card_image_of_injective _ L.t.injective]; exact seven)
    sep (sa.apart.mono_right (L.sub S)) (sb.apart.mono_right (L.sub S))
  intro x hx y hy ne
  obtain ⟨i,ei,rfl⟩ := mem_image.mp hx
  obtain ⟨j,ej,rfl⟩ := mem_image.mp hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg L.t e)) with lt | gt
  · exact give i j ei ej lt
  exact (give j i ej ei gt).imp (fun h => h.symm) fun h =>
    h.imp supplied.symm supplied.symm

#print axioms combine
end SevenColour.Eight
