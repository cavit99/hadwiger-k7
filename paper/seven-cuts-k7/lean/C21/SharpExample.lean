import C21.Model
import Mathlib.Tactic.NormNum

namespace C21

/-- In a model of a seven-vertex graph in at most eight vertices, all bags
except possibly one are singletons. The representative is chosen in each bag. -/
private theorem atMostOneLarge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph (Fin 7)} (M : Model H G) (hV : Fintype.card V ≤ 8)
    (f : Fin 7 → V) (hf : ∀ i, M.bag i (f i)) :
    ∃ a : Fin 7, ∀ i, i ≠ a → ∀ x, M.bag i x → x = f i := by
  classical
  have hinj : Function.Injective f := fun i j e => M.exclusive (hf i) (e ▸ hf j)
  let used := Finset.univ.image f
  have usedCard : used.card = 7 := by simp [used, Finset.card_image_of_injective _ hinj]
  have few : (Finset.univ \ used).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, usedCard]
    omega
  have outside (i : Fin 7) (x : V) (hx : M.bag i x) (hne : x ≠ f i) :
      x ∈ Finset.univ \ used := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    rintro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    have e : i = j := M.exclusive hx (hj ▸ hf j)
    exact hne (e ▸ hj.symm)
  by_cases all : ∀ i x, M.bag i x → x = f i
  · exact ⟨0, fun i _ => all i⟩
  · push_neg at all
    obtain ⟨a,y,hy,hye⟩ := all
    refine ⟨a, ?_⟩
    intro i hia x hx
    by_contra hxe
    have exy := Finset.card_le_one.mp few x (outside i x hx hxe) y (outside a y hy hye)
    exact hia (M.exclusive hx (exy ▸ hy))

/-- A four-colourable graph of order at most eight has no `K₇` minus one edge minor. -/
theorem eightVertexExclusion {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 8) (hcol : G.Colorable 4) : ¬ IsMinor k7minus G := by
  classical
  rintro ⟨M⟩
  obtain ⟨c⟩ := hcol
  choose f hf using M.inhabited
  obtain ⟨a,hs⟩ := atMostOneLarge M hV f hf
  let g (i : Fin 7) : Fin 5 := if i = a then 4 else (c (f i)).castSucc
  have proper {i j : Fin 7} (edge : k7minus.Adj i j) : g i ≠ g j := by
    have ne : i ≠ j := edge.1
    by_cases hi : i = a
    · subst i
      have hj : j ≠ a := Ne.symm ne
      simp only [g, if_pos rfl, if_neg hj]
      intro e
      have := congrArg Fin.val e
      have := (c (f j)).isLt
      simp at *
      omega
    by_cases hj : j = a
    · subst j
      simp only [g, if_pos rfl, if_neg hi]
      intro e
      have := congrArg Fin.val e
      have := (c (f i)).isLt
      simp at *
      omega
    obtain ⟨x,y,hx,hy,exy⟩ := M.contact edge
    rw [hs i hi x hx, hs j hj y hy] at exy
    simpa [g,hi,hj] using c.valid exy
  have six : Function.Injective (fun i : Fin 6 => g i.succ) := by
    intro i j e
    by_contra ne
    apply proper (i := i.succ) (j := j.succ) _ e
    exact ⟨fun h => ne (Fin.succ_inj.mp h), by simp⟩
  have impossible := Fintype.card_le_of_injective _ six
  norm_num at impossible

def crossPolytope : SimpleGraph (Fin 4 × Bool) where
  Adj x y := x.1 ≠ y.1
  symm := by constructor; exact fun _ _ h => Ne.symm h
  loopless := by constructor; exact fun _ h => h rfl

instance : DecidableRel crossPolytope.Adj := fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))

theorem crossPolytopeExcludes : ¬ IsMinor k7minus crossPolytope := by
  apply eightVertexExclusion
  · decide
  · exact ⟨SimpleGraph.Coloring.mk Prod.fst (fun h => h)⟩

theorem crossPolytopeEdgeCount : crossPolytope.edgeFinset.card = 24 := by decide

end C21
