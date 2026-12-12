import SevenColour.TripleMinor

namespace SevenColour.Triple
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

variable {G : Graph} {A W : Finset (Fin G.n)} {x y z : Fin G.n}

theorem cross_total (h : Witness G x y z W) (B : Finset (Fin G.n)) :
    (∑ b ∈ B, (G.neighbours b ∩ {x,y,z}).card) =
      (G.neighbours x ∩ B).card + (G.neighbours y ∩ B).card + (G.neighbours z ∩ B).card := by
  classical
  have eq (v : Fin G.n) (S : Finset (Fin G.n)) :
      G.neighbours v ∩ S = nbr G.graph S v := by
    ext a
    rw [mem_inter,mem_neighbours,nbr,mem_filter,and_comm]
  simp_rw [eq]
  rw [swap_count,sum_insert (by simp [h.xy.ne,h.xz.ne]),sum_insert (by simp [h.yz]),
    sum_singleton,add_assoc]

theorem retained_size (h : Witness G x y z W)
    (sub : ({x,y,z} : Finset (Fin G.n)) ⊆ G.boundary A)
    (four : (G.boundary A \ {x,y,z}).card = 4) :
    let D : Finset (Fin G.n) := {x,y,z}
    let B := opposite G A
    let U := (D ∪ A)ᶜ
    let P := retained G A x y z
    Supported P (insert x (insert z U)) ∧
    (insert x (insert z U)).card = U.card + 2 ∧
    P.edges + ((G.neighbours x ∩ G.neighbours y) ∩ B).card =
      (restrictTo (completeAt G D A) U).edges + 5 +
      (∑ b ∈ B, (G.neighbours b ∩ D).card) := by
  let D : Finset (Fin G.n) := {x,y,z}
  let B := opposite G A
  let U := (D ∪ A)ᶜ
  let R := G.boundary A \ D
  let H := restrictTo (completeAt G D A) U
  let Z := G.neighbours z ∩ B
  let T := (G.neighbours x ∪ G.neighbours y) ∩ B
  obtain ⟨eq,dis⟩ := split_survivors sub
  change U = B ∪ R at eq
  change Disjoint B R at dis
  have bu : B ⊆ U := eq.symm ▸ subset_union_left
  have ru : R ⊆ U := eq.symm ▸ subset_union_right
  have zu : z ∉ U := by simp [U,D]
  have xu : x ∉ insert z U := by simp [U,D,h.xz.ne]
  have hs : Supported H U := fun _ _ e => e.2.1
  have tb : T ⊆ B := inter_subset_right
  have tu : R ∪ T ⊆ U := union_subset ru (tb.trans bu)
  obtain ⟨zs,zc⟩ := star_size (H := H) (S := Z) hs (inter_subset_right.trans bu) zu
  obtain ⟨xs,xc⟩ := star_size zs (insert_subset_insert z tu) xu
  refine ⟨xs,?_,?_⟩
  · rw [card_insert_of_not_mem xu,card_insert_of_not_mem zu]
  have zt : z ∉ R ∪ T := fun a => zu (tu a)
  rw [card_insert_of_not_mem zt,card_union_of_disjoint (dis.symm.mono_right tb),zc] at xc
  change R.card = 4 at four
  rw [four] at xc
  have count := card_union_add_card_inter (G.neighbours x ∩ B) (G.neighbours y ∩ B)
  have a : (G.neighbours x ∩ B) ∪ (G.neighbours y ∩ B) = T := by
    ext u; simp only [T,mem_union,mem_inter]; tauto
  have b : (G.neighbours x ∩ B) ∩ (G.neighbours y ∩ B) =
      (G.neighbours x ∩ G.neighbours y) ∩ B := by
    ext u; simp only [mem_inter]; tauto
  rw [a,b] at count
  change (star (star H z Z) x (insert z (R ∪ T))).edges + ((G.neighbours x ∩ G.neighbours y) ∩ B).card =
    H.edges + 5 + (∑ v ∈ B, (G.neighbours v ∩ {x,y,z}).card)
  rw [cross_total h B]
  rw [xc]
  unfold Z
  omega

#print axioms retained_size

theorem equality_case (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬ IsMinor K7 G.graph)
    (critical : CriticalAt 7 G) (h : Witness G x y z W)
    (p : MaximalPiece G {x,y,z} W A) :
    let R := G.boundary A \ {x,y,z}
    let B := opposite G A
    let P := retained G A x y z
    (∑ u ∈ R, (G.neighbours u ∩ B).card) + (R ∩ W).card = 8 ∧
    ∀ a b, P.graph.Adj a b → 4 ≤ (P.neighbours a ∩ P.neighbours b).card := by
  have facts := section_two mc me rst dv G free critical
  obtain ⟨side,sub,four⟩ := p.toPiece.seven facts.conn h.three h.order h.away
  obtain ⟨light,clique⟩ := single mc me rst dv free critical h p
  obtain ⟨r,labels,⟨M⟩⟩ := clique y (by simp)
  have no := retained_free h free sub r labels M
  obtain ⟨supp,size,count⟩ := retained_size h sub four
  have large := side_size facts.localBounds (opposite_side facts.conn side).1
  have len := congrArg card (split_survivors sub).1
  rw [card_union_of_disjoint (split_survivors sub).2,four] at len
  have order : 8 ≤ (insert x (insert z (({x,y,z} : Finset (Fin G.n)) ∪ A)ᶜ)).card := by
    rw [size,len]; omega
  have bound := supp.bound me no (by omega)
  obtain ⟨low,high⟩ := h.counts facts p
  have degrees := degree_count facts.initial sub four
  have est := Nat.add_le_add_right bound ((G.neighbours x ∩ G.neighbours y) ∩ opposite G A).card
  rw [add_right_comm,count,size] at est
  obtain ⟨_,eq,_,tight⟩ := rigid light low high est degrees
  refine ⟨eq,fun a b e => supp.triangles me no order ?_ e⟩
  rw [size]
  rw [← count,add_right_comm] at tight
  exact Nat.add_right_cancel tight

#print axioms equality_case

end SevenColour.Triple
