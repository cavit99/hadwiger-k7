import Section6Pilot.Census
import PaperFour.PairRuleTriangleFreeStableRemainder
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
open scoped Classical

variable {G : Graph} {T A B : Finset (Fin G.n)}

theorem classify (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ Census.masks, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  classical
  let e : Fin 7 ≃ ↥T := Fintype.equivOfCardEq (by simp [card])
  let f : Fin 7 → Fin G.n := fun i => e i
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let R := fun i j => G.graph.Adj (f i) (f j)
  have bound : ∀ I ⊆ T, G.graph.IsIndepSet ↑I → I.card ≤ 3 := by
    intro I hI h
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit cut card.le hI h
    omega
  have lab (X : Finset (Fin G.n)) (sub : X ⊆ T) (hx : X.card = 3)
      (st : G.graph.IsIndepSet ↑X) :
      ∃ u : Finset (Fin 7), u.card = 3 ∧ Census.Stable R u ∧ ∀ i ∈ u, f i ∈ X := by
    let u := univ.filter fun i => f i ∈ X
    have eq : u.image f = X := by
      ext x
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro h
        obtain ⟨i,hi⟩ := e.surjective ⟨x,sub h⟩
        have he : f i = x := congrArg Subtype.val hi
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩,he⟩
    refine ⟨u, by rw [← card_image_of_injective _ inj, eq, hx], ?_, fun i h => (mem_filter.mp h).2⟩
    intro i hi j hj a
    exact st (mem_filter.mp hi).2 (mem_filter.mp hj).2 a.ne a
  obtain ⟨u,uu,us,ul⟩ := lab U hu cu su
  obtain ⟨v,vv,vs,vl⟩ := lab V hv cv sv
  have sub (x : Finset (Fin 7)) : x.image f ⊆ T := by
    intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (e i).property
  have stable (x : Finset (Fin 7)) (st : Census.Stable R x) :
      G.graph.IsIndepSet ↑(x.image f) := by
    intro i hi j hj _
    obtain ⟨a,h1,rfl⟩ := mem_image.mp hi
    obtain ⟨b,h2,rfl⟩ := mem_image.mp hj
    exact st a h1 b h2
  have no4 : ∀ x : Finset (Fin 7), x.card = 4 → ¬ Census.Stable R x := by
    intro x h st
    have k := bound _ (sub x) (stable x st)
    rw [card_image_of_injective _ inj, h] at k
    omega
  have no3 : ∀ x y : Finset (Fin 7), x.card = 3 → y.card = 3 → Disjoint x y →
      Census.Stable R x → ¬ Census.Clique R y := by
    intro x y cx cy hxy st cl
    have tri := (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
      G T A B (x.image f) crit conn sep outside ha hb card (sub x)
      (by rwa [card_image_of_injective _ inj]) (stable x st) bound).1
    have rem (i) (hi : i ∈ y) : f i ∈ T \ x.image f := by
      refine mem_sdiff.mpr ⟨(e i).property, fun h => ?_⟩
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact disjoint_left.mp hxy hj (inj he ▸ hi)
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp cy
    have ai : i ∈ ({i,j,k} : Finset _) := by simp
    have aj : j ∈ ({i,j,k} : Finset _) := by simp
    have ak : k ∈ ({i,j,k} : Finset _) := by simp
    exact tri _ (rem _ ai) _ (rem _ aj) _ (rem _ ak)
      ⟨cl i ai j aj ij, cl j aj k ak jk, cl k ak i ai ik.symm⟩
  obtain ⟨m,hm,p,hp⟩ := Census.complete R (fun _ _ h => h.symm)
    (fun i h => h.ne rfl) u v uu vv
    (disjoint_left.mpr fun {i} hi hj => disjoint_left.mp dis (ul i hi) (vl i hj)) us vs no4 no3
  exact ⟨m,hm,p.trans e,hp⟩

#print axioms classify
end Section6Pilot.CutCensus
