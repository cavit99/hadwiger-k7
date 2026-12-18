import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Finite simple graphs use mathlib's adjacency and colouring. Minor models below
use disjoint, nonempty, connected branch sets, with a contact for each target edge. -/

namespace C21

universe u v w

inductive Within {V : Type u} (G : SimpleGraph V) (B : V → Prop) : V → V → Prop
  | refl {x} : B x → Within G B x x
  | step {x y z} : Within G B x y → G.Adj y z → B z → Within G B x z

namespace Within

variable {V : Type u} {G : SimpleGraph V} {B C : V → Prop} {x y z : V}

theorem finish (h : Within G B x y) : B y := by cases h <;> assumption

theorem start (h : Within G B x y) : B x := by induction h <;> assumption

theorem trans (p : Within G B x y) (q : Within G B y z) : Within G B x z := by
  induction q with
  | refl => exact p
  | step _ e hz ih => exact .step ih e hz

theorem mono (f : ∀ v, B v → C v) (p : Within G B x y) : Within G C x y := by
  induction p with
  | refl h => exact .refl (f _ h)
  | step _ e h ih => exact .step ih e (f _ h)

theorem reverse (p : Within G B x y) : Within G B y x := by
  induction p with
  | refl h => exact .refl h
  | step q e hz ih => exact ((Within.refl hz).step e.symm q.finish).trans ih

theorem inComponent (p : Within G B x y) : Within G (fun z => Within G B x z) x y := by
  induction p with
  | refl h => exact .refl (.refl h)
  | step q e hz ih => exact ih.step e (q.step e hz)

end Within

structure Model {W : Type w} {V : Type v} (H : SimpleGraph W) (G : SimpleGraph V) where
  bag : W → V → Prop
  inhabited : ∀ i, ∃ x, bag i x
  exclusive : ∀ {i j x}, bag i x → bag j x → i = j
  connected : ∀ {i x y}, bag i x → bag i y → Within G (bag i) x y
  contact : ∀ {i j}, H.Adj i j → ∃ x y, bag i x ∧ bag j y ∧ G.Adj x y

def IsMinor {W : Type w} {V : Type v} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Nonempty (Model H G)

namespace Model

def ofInjectiveHom {U : Type u} {V : Type v} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : U → V) (inj : Function.Injective f) (adj : ∀ {i j}, H.Adj i j → G.Adj (f i) (f j)) : Model H G where
  bag i x := x = f i
  inhabited i := ⟨f i,rfl⟩
  exclusive hi hj := inj (hi.symm.trans hj)
  connected := by intro i x y hx hy; exact (hx.trans hy.symm) ▸ Within.refl hx
  contact := by intro i j e; exact ⟨f i,f j,rfl,rfl,adj e⟩

def identity {V : Type v} (G : SimpleGraph V) : Model G G where
  bag i x := x = i
  inhabited i := ⟨i, rfl⟩
  exclusive hi hj := hi.symm.trans hj
  connected := by rintro i x y rfl rfl; exact .refl rfl
  contact := by intro i j e; exact ⟨i, j, rfl, rfl, e⟩

variable {U : Type u} {V : Type v} {W : Type w}
variable {K : SimpleGraph U} {H : SimpleGraph V} {G : SimpleGraph W}

private theorem liftWalk (M : Model H G) {S : V → Prop} {i j : V}
    (path : Within H S i j) {a b : W} (ha : M.bag i a) (hb : M.bag j b) :
    Within G (fun x => ∃ t, S t ∧ M.bag t x) a b := by
  induction path generalizing a b with
  | refl h => exact (M.connected ha hb).mono (fun _ hx => ⟨_, h, hx⟩)
  | step previous edge hlast ih =>
    obtain ⟨x, y, hx, hy, hxy⟩ := M.contact edge
    exact ((ih ha hx).step hxy ⟨_, hlast, hy⟩).trans
      ((M.connected hy hb).mono (fun _ hz => ⟨_, hlast, hz⟩))

/-- Lift each outer bag to the union of all its inner bags. -/
def comp (N : Model K H) (M : Model H G) : Model K G where
  bag i x := ∃ j, N.bag i j ∧ M.bag j x
  inhabited i := by
    obtain ⟨j,hj⟩ := N.inhabited i
    obtain ⟨x,hx⟩ := M.inhabited j
    exact ⟨x, j, hj, hx⟩
  exclusive := by
    rintro i j x ⟨r,hir,hrx⟩ ⟨s,hjs,hsx⟩
    exact N.exclusive hir ((M.exclusive hrx hsx).symm ▸ hjs)
  connected := by
    rintro i x y ⟨r,hir,hrx⟩ ⟨s,his,hsy⟩
    exact M.liftWalk (N.connected hir his) hrx hsy
  contact := by
    intro i j hij
    obtain ⟨r,s,hir,hjs,hrs⟩ := N.contact hij
    obtain ⟨x,y,hrx,hsy,hxy⟩ := M.contact hrs
    exact ⟨x,y,⟨r,hir,hrx⟩,⟨s,hjs,hsy⟩,hxy⟩

end Model

theorem IsMinor.trans {K : SimpleGraph U} {H : SimpleGraph V} {G : SimpleGraph W}
    (h : IsMinor K H) (h' : IsMinor H G) : IsMinor K G := by
  obtain ⟨N⟩ := h
  obtain ⟨M⟩ := h'
  exact ⟨N.comp M⟩

def k7minus : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
  symm := by constructor; intro i j ⟨hne, h⟩; exact ⟨Ne.symm hne, by tauto⟩
  loopless := by constructor; intro i h; exact h.1 rfl

end C21
