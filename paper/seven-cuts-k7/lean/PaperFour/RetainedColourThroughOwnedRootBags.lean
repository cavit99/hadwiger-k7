import PaperFour.RootSupport
import PaperFour.TwoBlockRetainedColour

namespace PaperFour.RetainedColourThroughOwnedRootBags
open C21 C21.Graph Finset
open scoped Classical
theorem owned_root_bag_minor_data
    (G : Graph) (A B T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n))
    (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (hd : Disjoint B (A ∪ T)) (hB : B.Nonempty)
    (hP : ∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hconn : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i,
      Within G.graph (fun z => z ∈ P i) x y) :
    let I := {x : Fin G.n // x ∈ A ∪ T}
    ∃ Q : I → Finset (Fin G.n),
      (∀ i, i.val ∈ Q i) ∧
      (∀ i, ∀ z ∈ Q i, z ∈ A ∪ T → z = i.val) ∧
      Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
      (∀ i, (G.graph.induce (↑(Q i) : Set (Fin G.n))).Connected) ∧
      (∀ (j : Fin 7) (hj : t j ∈ A ∪ T), Q ⟨t j, hj⟩ = P j) ∧
      Fintype.card I < G.n := by
  classical
  let I := {x : Fin G.n // x ∈ A ∪ T}
  let r (i : I) (hi : i.val ∈ T) : Fin 7 :=
    Classical.choose ((hT i.val).mp hi)
  have hr (i : I) (hi : i.val ∈ T) : t (r i hi) = i.val :=
    Classical.choose_spec ((hT i.val).mp hi)
  let Q (i : I) : Finset (Fin G.n) :=
    if hi : i.val ∈ T then P (r i hi) else {i.val}
  have hroot (i : I) (hi : i.val ∈ T) : Q i = P (r i hi) := by
    simp [Q, hi]
  have hsingle (i : I) (hi : i.val ∉ T) : Q i = {i.val} := by
    simp [Q, hi]
  have hmem (i : I) : i.val ∈ Q i := by
    by_cases hi : i.val ∈ T
    · rw [hroot i hi, ← hr i hi]
      exact (hP (r i hi)).1
    · rw [hsingle i hi]
      exact Finset.mem_singleton_self _
  have howner (i : I) (z : Fin G.n) (hz : z ∈ Q i)
      (hzR : z ∈ A ∪ T) : z = i.val := by
    by_cases hi : i.val ∈ T
    · rw [hroot i hi] at hz
      rcases Finset.mem_insert.mp ((hP (r i hi)).2 hz) with he | hb
      · exact he.trans (hr i hi)
      · exact ((Finset.disjoint_left.mp hd) hb hzR).elim
    · rw [hsingle i hi] at hz
      exact Finset.mem_singleton.mp hz
  refine ⟨Q, hmem, howner, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val ∈ T
    · by_cases hj : j.val ∈ T
      · rw [hroot i hi, hroot j hj]
        apply hdis
        intro he
        apply hij
        exact Subtype.ext
          ((hr i hi).symm.trans ((congrArg t he).trans (hr j hj)))
      · apply Finset.disjoint_left.mpr
        intro z hzi hzj
        rw [hsingle j hj] at hzj
        have he : z = j.val := Finset.mem_singleton.mp hzj
        have hzR : z ∈ A ∪ T := he.symm ▸ j.property
        exact hij (Subtype.ext ((howner i z hzi hzR).symm.trans he))
    · apply Finset.disjoint_left.mpr
      intro z hzi hzj
      rw [hsingle i hi] at hzi
      have he : z = i.val := Finset.mem_singleton.mp hzi
      have hzR : z ∈ A ∪ T := he.symm ▸ i.property
      exact hij (Subtype.ext (he.symm.trans (howner j z hzj hzR)))
  · intro i
    have inside (x : Fin G.n) (hx : x ∈ Q i)
        (y : Fin G.n) (hy : y ∈ Q i) :
        Within G.graph (fun z => z ∈ Q i) x y := by
      by_cases hi : i.val ∈ T
      · rw [hroot i hi] at hx hy ⊢
        exact hconn (r i hi) x hx y hy
      · rw [hsingle i hi] at hx hy ⊢
        have he : x = y :=
          (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
        rw [← he]
        exact .refl hx
    have finish {x y : Fin G.n}
        (p : Within G.graph (fun z => z ∈ Q i) x y) : y ∈ Q i := by
      cases p <;> assumption
    have lift {x y : Fin G.n}
        (p : Within G.graph (fun z => z ∈ Q i) x y) :
        ∀ (hx : x ∈ Q i) (hy : y ∈ Q i),
          (G.graph.induce (↑(Q i) : Set (Fin G.n))).Reachable
            ⟨x, hx⟩ ⟨y, hy⟩ := by
      induction p with
      | refl h =>
          intro hx hy
          exact ⟨.nil⟩
      | step q adj hz ih =>
          intro hx hy
          have e : (G.graph.induce (↑(Q i) : Set (Fin G.n))).Adj
              ⟨_, finish q⟩ ⟨_, hy⟩ := by
            exact adj
          have s : (G.graph.induce (↑(Q i) : Set (Fin G.n))).Reachable
              ⟨_, finish q⟩ ⟨_, hy⟩ := ⟨.cons e .nil⟩
          exact (ih hx (finish q)).trans s
    have hn : Nonempty (↑(Q i) : Set (Fin G.n)) :=
      ⟨⟨i.val, hmem i⟩⟩
    letI : Nonempty (↑(Q i) : Set (Fin G.n)) := hn
    have hp : (G.graph.induce (↑(Q i) : Set (Fin G.n))).Preconnected := by
      intro x y
      exact lift (inside x.val x.property y.val y.property) x.property y.property
    first
    | exact hp
    | exact ⟨hp⟩
    | exact ⟨hp, hn⟩
    | exact ⟨hn, hp⟩
    | constructor <;> assumption
  · intro j hj
    let i : I := ⟨t j, hj⟩
    have hi : i.val ∈ T := (hT (t j)).mpr ⟨j, rfl⟩
    have he : r i hi = j := ht (hr i hi)
    change Q i = P j
    rw [hroot i hi, he]
  · obtain ⟨b, hb⟩ := hB
    have hns : ¬ Function.Surjective (fun i : I => i.val) := by
      intro hs
      obtain ⟨i, hi⟩ := hs b
      exact (Finset.disjoint_left.mp hd) hb (hi ▸ i.property)
    have hinj : Function.Injective (fun i : I => i.val) :=
      fun _ _ he => Subtype.ext he
    simpa only [Fintype.card_fin] using
      (Fintype.card_lt_of_injective_not_surjective
        (fun i : I => i.val) hinj hns)
theorem owned_root_bag_contact_data
    (G : Graph) (A B T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n))
    (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (hd : Disjoint B (A ∪ T)) (hB : B.Nonempty)
    (hP : ∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hconn : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i,
      Within G.graph (fun z => z ∈ P i) x y) :
    let I := {x : Fin G.n // x ∈ A ∪ T}
    ∃ (H : SimpleGraph I) (Q : I → Finset (Fin G.n)),
      (∀ i, i.val ∈ Q i) ∧
      Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
      (∀ i, (G.graph.induce (↑(Q i) : Set (Fin G.n))).Connected) ∧
      Fintype.card I < G.n ∧
      (∀ i j, H.Adj i j ↔
        i ≠ j ∧ ∃ x ∈ Q i, ∃ y ∈ Q j, G.graph.Adj x y) ∧
      (H.Colorable 6 →
        ∃ f : Fin G.n → Fin 6,
          (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
          (∀ i j, i ≠ j → (∃ x ∈ P i, ∃ y ∈ P j, G.graph.Adj x y) →
            f (t i) ≠ f (t j))) := by
  classical
  let I := {x : Fin G.n // x ∈ A ∪ T}
  obtain ⟨Q, hmem, _, hpair, hclosed, hroot, hcard⟩ :=
    owned_root_bag_minor_data G A B T t P ht hT hd hB hP hdis hconn
  let H : SimpleGraph I :=
    { Adj := fun i j => i ≠ j ∧ ∃ x ∈ Q i, ∃ y ∈ Q j, G.graph.Adj x y
      symm := by
        try constructor
        intro i j e
        rcases e with ⟨hij, x, hx, y, hy, hxy⟩
        exact ⟨Ne.symm hij, y, hy, x, hx, hxy.symm⟩
      loopless := by
        try constructor
        intro i e
        exact e.1 rfl }
  refine ⟨H, Q, hmem, hpair, hclosed, hcard, ?_, ?_⟩
  · intro i j
    rfl
  · rintro ⟨c⟩
    have hc {i j : I} (e : H.Adj i j) : c i ≠ c j := by
      first
      | exact c.valid e
      | exact c.map_adj e
      | exact c.map_rel e
    let f (x : Fin G.n) : Fin 6 :=
      if hx : x ∈ A ∪ T then c (⟨x, hx⟩ : I) else 0
    have hf (i : I) : f i.val = c i := by
      change (if hx : i.val ∈ A ∪ T then c (⟨i.val, hx⟩ : I) else 0) = c i
      rw [dif_pos i.property]
    refine ⟨f, ?_, ?_⟩
    · intro x hx y hy hxy
      let i : I := ⟨x, hx⟩
      let j : I := ⟨y, hy⟩
      have hij : i ≠ j := by
        intro he
        exact hxy.ne (congrArg (fun k : I => k.val) he)
      have e : H.Adj i j := ⟨hij, x, hmem i, y, hmem j, hxy⟩
      change f i.val ≠ f j.val
      rw [hf i, hf j]
      exact hc e
    · intro i j hij hcontact
      obtain ⟨x, hx, y, hy, hxy⟩ := hcontact
      have hi : t i ∈ A ∪ T := Finset.mem_union.mpr (Or.inr ((hT _).mpr ⟨i, rfl⟩))
      have hj : t j ∈ A ∪ T := Finset.mem_union.mpr (Or.inr ((hT _).mpr ⟨j, rfl⟩))
      let u : I := ⟨t i, hi⟩
      let v : I := ⟨t j, hj⟩
      have huv : u ≠ v := by
        intro he
        exact hij (ht (congrArg (fun k : I => k.val) he))
      have hxu : x ∈ Q u := by
        change x ∈ Q ⟨t i, hi⟩
        exact (hroot i hi).symm ▸ hx
      have hyv : y ∈ Q v := by
        change y ∈ Q ⟨t j, hj⟩
        exact (hroot j hj).symm ▸ hy
      have e : H.Adj u v := ⟨huv, x, hxu, y, hyv, hxy⟩
      change f u.val ≠ f v.val
      rw [hf u, hf v]
      exact hc e
theorem retained_colour_through_owned_root_bags : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)), SevenColour.CriticalAt 6 G → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint B (A ∪ T) → B.Nonempty → (∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y) → ∃ f : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j, i ≠ j → (∃ x ∈ P i, ∃ y ∈ P j, G.graph.Adj x y) → f (t i) ≠ f (t j)) := by
  classical
  intro G A B T t P hcrit ht hT hd hB hP hdis hconn
  let I := {x : Fin G.n // x ∈ A ∪ T}
  obtain ⟨H, Q, _, hpair, hclosed, hcard, hAdj, hcol⟩ :=
    owned_root_bag_contact_data G A B T t P ht hT hd hB hP hdis hconn
  apply hcol
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let H' : C21.Graph :=
    { n := Fintype.card I
      graph :=
        { Adj := fun u v => H.Adj (e.symm u) (e.symm v)
          symm := by
            try constructor
            intro u v h
            exact H.symm.symm _ _ h
          loopless := by
            try constructor
            intro u h
            exact H.loopless.irrefl (e.symm u) h } }
  let M2 : Paper2.MinorModel H'.graph G.graph :=
    { bag := fun u => (↑(Q (e.symm u)) : Set (Fin G.n))
      connected := fun u => hclosed (e.symm u)
      disjoint := by
        intro u v huv
        exact Finset.disjoint_coe.mpr (hpair (fun he => huv (e.symm.injective he)))
      contact := by
        intro u v huv
        rcases (hAdj (e.symm u) (e.symm v)).mp huv with ⟨_, x, hx, y, hy, hxy⟩
        exact ⟨x, hx, y, hy, hxy⟩ }
  have hminor : H'.Minor G := ⟨C21.Model.ofPaper2 M2⟩
  have hproper : H'.ProperMinor G := by
    refine ⟨hminor, ?_⟩
    rintro ⟨iso⟩
    have hcardeq : Fintype.card I = G.n := by
      simpa only [Fintype.card_fin] using Fintype.card_congr iso.toEquiv
    exact hcard.ne hcardeq
  obtain ⟨c'⟩ := hcrit.2 H' hproper
  refine ⟨SimpleGraph.Coloring.mk (fun i => c' (e i)) ?_⟩
  intro i j hij
  apply c'.valid
  change H.Adj (e.symm (e i)) (e.symm (e j))
  simpa only [Equiv.symm_apply_apply] using hij

end PaperFour.RetainedColourThroughOwnedRootBags

#print axioms PaperFour.RetainedColourThroughOwnedRootBags.retained_colour_through_owned_root_bags
