import Section6Pilot.RevBridge
import Section6Pilot.Selector

/-! Transport reversible splits to the word table via the equivalence
relation on seven labels. No enumeration of partitions is required. -/
namespace Section6Pilot.RevIndex
open C21 C21.Graph Finset Family IndexBasic RevBridge
open scoped Classical

variable {G : Graph} {A B T : Finset (Fin G.n)} {e : V ≃ ↥T}

def pt (e : V ≃ ↥T) (i : V) : Fin G.n := (e i).val
def side (e : V ≃ ↥T) (X : Finset V) := X.image (pt e)

theorem inj (e : V ≃ ↥T) : Function.Injective (pt e) :=
  fun _ _ h => e.injective (Subtype.ext h)

theorem mem_side {X : Finset V} {i : V} : pt e i ∈ side e X ↔ i ∈ X :=
  by
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact inj e eq ▸ hj
    · exact mem_image_of_mem _
theorem erase_side (e : V ≃ ↥T) (X : Finset V) (i : V) :
    (side e X).erase (pt e i) = side e (X.erase i) := by
  ext x
  simp only [side, mem_erase, mem_image]
  constructor
  · rintro ⟨ne,j,hj,rfl⟩
    exact ⟨j,⟨fun eq => ne (congrArg _ eq),hj⟩,rfl⟩
  · rintro ⟨j,⟨ne,hj⟩,rfl⟩
    exact ⟨(inj e).ne ne,j,hj,rfl⟩

def both (e : V ≃ ↥T) (A : Finset (Fin G.n)) (X Y : Finset V) :=
  Own G e A {side e X,side e Y}

def matchesPair (w : Word) (X Y : Finset V) : Prop :=
  ∀ i j : V, i ≠ j → (IndexBasic.read w i = IndexBasic.read w j ↔
    i ∈ X ∧ j ∈ X ∨ i ∈ Y ∧ j ∈ Y)

private theorem eq_blocks {f g : V → C}
    (eq : ∀ i j, f i = f j ↔ g i = g j) : blocks f = blocks g := by
  have sub : ∀ a b : V → C, (∀ i j, a i = a j ↔ b i = b j) →
      blocks a ⊆ blocks b := by
    intro a b h s hs
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨_,mem_image_of_mem b (mem_univ j),?_⟩
    ext i
    simp [h]
  exact Subset.antisymm (sub _ _ eq) (sub _ _ fun i j => (eq i j).symm)

theorem lookup {ws : List Word} {i : Nat} (hi : i < (decode ws).length)
    (w : Word) (hw : ws[i]? = some w) (X Y : Finset V) (ok : matchesPair w X Y) :
    (decode ws)[i] ∈ family G e A ↔ both e A X Y := by
  have h : (decode ws)[i] = blocks (IndexBasic.read w) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi]
    simp [decode, hw]
  rw [h,both,own_iff]
  have rel (i j : V) (ne : i ≠ j) :
      IndexBasic.read w i = IndexBasic.read w j ↔
      ∃ J ∈ ({side e X,side e Y} : Finset _), pt e i ∈ J ∧ pt e j ∈ J := by
    simp [ok i j ne,mem_side]
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f,hf,?_⟩
    intro x hx y hy ne
    obtain ⟨i,hi'⟩ := e.surjective ⟨x,hx⟩
    obtain ⟨j,hj'⟩ := e.surjective ⟨y,hy⟩
    have xi : pt e i = x := congrArg Subtype.val hi'
    have yj : pt e j = y := congrArg Subtype.val hj'
    rw [← xi,← yj] at ne ⊢
    have eq := same_block (fun k => f (e k)) i j
    rw [he,same_block] at eq
    exact eq.symm.trans (rel i j (fun a => ne (congrArg _ a)))
  · rintro ⟨f,hf,he⟩
    refine ⟨f,hf,eq_blocks ?_⟩
    intro i j
    by_cases ne : i = j
    · simp [ne]
    exact (he _ (e i).property _ (e j).property ((inj e).ne ne)).trans (rel i j ne).symm

/-- Consequences shared by all occurrences of the same nonstable hand. -/
def witness (e : V ≃ ↥T) (A : Finset (Fin G.n)) (X Y : Finset V) (t : V) :=
  both e A X (Y.erase t) ∧ ∀ d ∈ X, both e A (X.erase d) Y

theorem split {m : Nat} (agree : Realizes G e m)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (X Y : Finset V) (z : V)
    (cover : X ∪ Y ∪ {z} = univ) (cx : X.card = 3) (cy : Y.card = 3)
    (dis : Disjoint X Y) (hz : z ∉ X ∪ Y)
    (edge : ∀ t ∈ Y, ∃ u ∈ Y.erase t, Census.bit m z u = true)
    (start : both e A X Y) :
    (∀ t ∈ Y, both e A X (Y.erase t)) ∨
    ∃ t ∈ Y, Census.bit m z t ≠ true ∧ witness e A X Y t := by
  have part : T = side e X ∪ side e Y ∪ {pt e z} := by
    unfold side
    rw [← image_union, ← image_singleton (f := pt e), ← image_union,cover]
    ext x
    constructor
    · intro hx
      obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val h⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).property
  have dj : Disjoint (side e X) (side e Y) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp dis hi (mem_side.mp hy)
  have nz : pt e z ∉ side e X ∪ side e Y := by simpa [mem_side] using hz
  rcases rev_enhanced crit conn sep cut ha hb part
      ((card_image_of_injective _ (inj e)).trans cx)
      ((card_image_of_injective _ (inj e)).trans cy) dj nz alpha start with all|⟨x,hx,hand⟩
  · left
    intro t ht
    unfold both
    rw [← erase_side]
    exact all _ (mem_side.mpr ht)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨st,branch⟩ := hand
  rcases branch with ⟨stable,_⟩|⟨_,nonadj,detach,_⟩
  · obtain ⟨u,hu,adj⟩ := edge t ht
    have hu' : pt e u ∈ (side e Y).erase (pt e t) := by
      rw [erase_side]; exact mem_side.mpr hu
    have a := (agree z u).mp adj
    exact False.elim (stable (mem_insert_self _ _) (mem_insert_of_mem hu') a.ne a)
  · refine .inr ⟨t,ht,fun h => nonadj ((agree _ _).mp h),?_,?_⟩
    · unfold both
      rw [← erase_side]
      exact st
    · intro d hd
      unfold both
      rw [← erase_side]
      exact (detach _ (mem_side.mpr hd)).2

#print axioms lookup
#print axioms split
end Section6Pilot.RevIndex
