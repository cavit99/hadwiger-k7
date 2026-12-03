module

public import Paper2.Surfaces.MetricCore
import Mathlib.Data.Set.Card.Arithmetic

/-! Combine the local common-neighbour cuts into a single retained core,
keeping track of degrees at vertices outside their separators. -/

@[expose] public section

namespace Paper2.Surfaces

open Set SimpleGraph

variable {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V}

/-- Each cut deletes a region in its assigned metric ball. All interactions
with vertices outside the region go through its small boundary. -/
structure CommonNeighbourCut {U : Type} (F : SimpleGraph U) (Y : Set U) where
  region : Set U
  boundary : Set U
  captures : Y ⊆ region ∪ boundary
  small : boundary.ncard ≤ 5
  frontier : ∀ ⦃x y⦄, x ∈ region → y ∉ region → F.Adj x y → y ∈ boundary

namespace CommonNeighbourCut

variable {m : ℕ} {Y : Fin m → Set U} (C : ∀ i, CommonNeighbourCut F (Y i))

def retained : Set U := (⋃ i, (C i).region)ᶜ

def exceptional (T : Set U) : Set (retained C) :=
  Subtype.val ⁻¹' (T ∪ ⋃ i, (C i).boundary)

theorem exceptional_card (T : Set U) :
    (exceptional C T).ncard ≤ T.ncard + 5 * m := by
  classical
  have hImage := Set.ncard_image_of_injective (exceptional C T) Subtype.val_injective
  have hSub : Subtype.val '' exceptional C T ⊆ T ∪ ⋃ i, (C i).boundary := fun _ ⟨_, h, he⟩ =>
    he ▸ h
  have hUnion : (⋃ i, (C i).boundary).ncard ≤ ∑ i, (C i).boundary.ncard :=
    Set.ncard_iUnion_le_of_fintype _
  have hSum : (∑ i, (C i).boundary.ncard) ≤ 5 * m := by
    calc
      _ ≤ ∑ _ : Fin m, 5 := Finset.sum_le_sum (fun i _ => (C i).small)
      _ = 5 * m := by simp [Nat.mul_comm]
  rw [← hImage]
  exact (Set.ncard_le_ncard hSub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (hUnion.trans hSum) _))

omit [Finite U] in
theorem neighbours_retained {T : Set U} (v : retained C) (hv : v ∉ exceptional C T) :
    F.neighborSet v.val ⊆ retained C := by
  intro w hw
  by_contra hn
  have hx : w ∈ ⋃ i, (C i).region := not_not.mp hn
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hvOut : v.val ∉ (C i).region :=
    fun he => v.property (mem_iUnion_of_mem i he)
  exact hv (Or.inr (mem_iUnion_of_mem i ((C i).frontier hi hvOut (show F.Adj v.val w from hw).symm)))

omit [Finite U] in
theorem degree_retained {T : Set U} (v : retained C) (hv : v ∉ exceptional C T) :
    degree (F.induce (retained C)) v = degree F v.val := by
  let f : (F.induce (retained C)).neighborSet v → F.neighborSet v.val :=
    fun w => ⟨w.val.val, w.property⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ hh => Subtype.ext (Subtype.ext (congrArg (fun w : F.neighborSet v.val => w.val) hh)),
      fun w => ⟨⟨⟨w.val, neighbours_retained C v hv w.property⟩, w.property⟩, rfl⟩⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

omit [Finite U] in
theorem avoids_group {T : Set U} (v : retained C) (hv : v ∉ exceptional C T) (i : Fin m) :
    v.val ∉ Y i := by
  intro hx
  rcases (C i).captures hx with hR | hB
  · exact v.property (mem_iUnion_of_mem i hR)
  · exact hv (Or.inr (mem_iUnion_of_mem i hB))

end CommonNeighbourCut

/-- The host-degree estimate uses the actual neighbours of the core vertex.
All neighbours that do not use a literal core edge are among the apices. -/
theorem degree_le_core_add_apex (f : U ↪ V) (A : Set V) (x : U)
    (hout : G.neighborSet (f x) ⊆ f '' F.neighborSet x ∪ (G.neighborSet (f x) ∩ A)) :
    degree G (f x) ≤ degree F x + (G.neighborSet (f x) ∩ A).ncard := by
  have hImage := Set.ncard_image_of_injective (F.neighborSet x) f.injective
  exact (Set.ncard_le_ncard hout).trans
    ((Set.ncard_union_le _ _).trans_eq (by rw [hImage]; rfl))

/-- The local cuts and unchanged incidences supply a retained graph of
minimum degree six away from exceptional contacts. Vertices with no apex
neighbour retain degree at least seven. -/
theorem degrees_after_common_neighbour_cuts (f : U ↪ V) (A : Set V) (T : Set U)
    {m : ℕ} {Y : Fin m → Set U} (C : ∀ i, CommonNeighbourCut F (Y i))
    (hMin : MinDegree G 7)
    (hout : ∀ x ∉ T, G.neighborSet (f x) ⊆
      f '' F.neighborSet x ∪ (G.neighborSet (f x) ∩ A))
    (hCover : ∀ x, 2 ≤ (G.neighborSet (f x) ∩ A).ncard → ∃ i, x ∈ Y i)
    (v : CommonNeighbourCut.retained C) (hv : v ∉ CommonNeighbourCut.exceptional C T) :
    6 ≤ degree (F.induce (CommonNeighbourCut.retained C)) v ∧
    ((G.neighborSet (f v.val) ∩ A) = ∅ →
      7 ≤ degree (F.induce (CommonNeighbourCut.retained C)) v) := by
  have hT : v.val ∉ T := fun hh => hv (Or.inl hh)
  have hd := degree_le_core_add_apex f A v.val (hout _ hT)
  have hBound : (G.neighborSet (f v.val) ∩ A).ncard ≤ 1 := by
    by_contra! hn
    obtain ⟨i, hi⟩ := hCover _ hn
    exact CommonNeighbourCut.avoids_group C v hv i hi
  have hG := hMin (f v.val)
  rw [CommonNeighbourCut.degree_retained C v hv]
  refine ⟨by omega, ?_⟩
  intro h0
  rw [h0, Set.ncard_empty] at hd
  omega

end Paper2.Surfaces
