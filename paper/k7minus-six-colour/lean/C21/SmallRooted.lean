import C21.CutFan

/-! Rooted cliques at small separators. For three roots, saturating a fan
from one interior vertex gives two adjacent branches in the component
of a second interior vertex. The remaining branch absorbs the fan centre. -/

namespace C21.Graph.SmallRooted

open FanBags RootedSeparation

variable {G : Graph} {k : ℕ} {A : Finset (Fin G.n)}

private def rootLabel (e : Fin k ≃ ↥(G.boundary A)) : Fin k ↪ Fin G.n :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem labels (e : Fin k ≃ ↥(G.boundary A)) :
    Finset.univ.image (rootLabel e) = G.boundary A := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (e i).property
  · intro h
    obtain ⟨i,eq⟩ := e.surjective ⟨x,h⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val eq⟩

/-- Absorb the fan centre into one branch when all remaining branches touch
one another. -/
private theorem absorb (e : Fin k ≃ ↥(G.boundary A)) {v : Fin G.n} (hv : v ∈ A)
    (P : Bags G ((A ∪ G.boundary A).erase v) (rootLabel e) v) (c : Fin k)
    (contacts : ∀ {i j}, i ≠ j → i ≠ c → j ≠ c → P.contact i j) :
    Nonempty (BoundaryModel (⊤ : SimpleGraph ↥(G.boundary A)) G A id) := by
  classical
  let bag (i : Fin k) (x : Fin G.n) := x ∈ P.bag i ∨ (i = c ∧ x = v)
  have absent {i x} (hx : x ∈ P.bag i) : x ≠ v := (Finset.mem_erase.mp (P.support i hx)).1
  have root (s : ↥(G.boundary A)) : bag (e.symm s) s.val := by
    left
    have h := P.rooted (e.symm s)
    simpa [rootLabel] using h
  have fromRoot (i) (x) (hx : bag i x) : Within G.graph (bag i) (e i).val x := by
    rcases hx with old|⟨rfl,rfl⟩
    · exact (P.connected (P.rooted i) old).mono (fun _ h => Or.inl h)
    · obtain ⟨u,hu,vu⟩ := P.touch i
      exact ((P.connected (P.rooted i) hu).mono (fun _ h => Or.inl h)).step vu.symm (Or.inr ⟨rfl,rfl⟩)
  refine ⟨{ toModel := { bag := fun s => bag (e.symm s), inhabited := fun s => ⟨s.val,root s⟩,
                          exclusive := ?_, connected := ?_, contact := ?_ }
            rooted := root
            support := ?_ }⟩
  · intro s t x sx tx
    apply e.symm.injective
    rcases sx with hs|⟨is,xv⟩ <;> rcases tx with ht|⟨it,yv⟩
    · exact P.exclusive hs ht
    · exact (absent hs yv).elim
    · exact (absent ht xv).elim
    · exact is.trans it.symm
  · intro s x y hx hy
    exact (fromRoot _ x hx).reverse.trans (fromRoot _ y hy)
  · intro s t st
    have diff : e.symm s ≠ e.symm t := e.symm.injective.ne st
    by_cases sc : e.symm s = c
    · obtain ⟨x,hx,adj⟩ := P.touch (e.symm t)
      exact ⟨v,x,.inr ⟨sc,rfl⟩,.inl hx,adj⟩
    by_cases tc : e.symm t = c
    · obtain ⟨x,hx,adj⟩ := P.touch (e.symm s)
      exact ⟨x,v,.inl hx,.inr ⟨tc,rfl⟩,adj.symm⟩
    obtain ⟨_,x,hx,y,hy,adj⟩ := contacts diff sc tc
    exact ⟨x,y,.inl hx,.inl hy,adj⟩
  · rintro s x (hx|⟨_,rfl⟩)
    · exact (Finset.mem_erase.mp (P.support _ hx)).2
    · exact Finset.mem_union_left _ hv

private theorem third_label : ∀ i j : Fin 3, i ≠ j →
    ∃ c : Fin 3, ∀ a b : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by decide

/-- Internally three-connected shores of interior minimum degree four have
a triangle model at the three specified boundary vertices. -/
theorem rootedTriangle (roots : (G.boundary A).card = 3) (inh : A.Nonempty)
    (localConn : ∀ Z ⊆ A, Z.Nonempty → 3 ≤ (G.boundary Z).card)
    (mind : ∀ x ∈ A, 4 ≤ G.deg x) :
    Nonempty (BoundaryModel (⊤ : SimpleGraph ↥(G.boundary A)) G A id) := by
  classical
  let e : Fin 3 ≃ ↥(G.boundary A) := Fintype.equivOfCardEq (by simp [roots])
  obtain ⟨v,hv⟩ := inh
  obtain ⟨w,hw,wv⟩ : ∃ w ∈ A, w ≠ v := by
    by_contra! single
    have sub : G.neighbours v ⊆ G.boundary A := by
      intro w hn
      have adj := (mem_neighbours _ _ _).mp hn
      exact (mem_vertexBoundary _ _ _).mpr ⟨fun wa => adj.ne.symm (single w wa),v,hv,adj⟩
    have le := Finset.card_le_card sub
    rw [card_neighbours,roots] at le
    have := mind v hv
    omega
  obtain ⟨P⟩ := initial localConn _ (labels e) hv
  obtain ⟨Q,all⟩ := cover P (labels e).symm hv (by decide) localConn
  obtain ⟨i,hi⟩ := all w (Finset.mem_erase.mpr ⟨wv,Finset.mem_union_left _ hw⟩)
  obtain ⟨j,adj⟩ : ∃ j, Q.contact i j := by
    by_contra! none
    have bound := component_size localConn (labels e) Q all hw wv i hi {i}
      (Finset.mem_singleton_self _) (by
        rintro t ht j h
        exact (none j (Finset.mem_singleton.mp ht ▸ h)).elim)
    simp at bound
  obtain ⟨c,others⟩ := third_label i j adj.1
  apply absorb e hv Q c
  intro a b ab ac bc
  rcases others a b ab ac bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact adj
  · exact Q.contact_symm adj

/-- At up to two roots any fan suffices for the rooted clique. -/
theorem rootedAtMostTwo (small : (G.boundary A).card ≤ 2) (inh : A.Nonempty)
    (internal : ∀ Z ⊆ A, Z.Nonempty → (G.boundary A).card ≤ (G.boundary Z).card) :
    Nonempty (BoundaryModel (⊤ : SimpleGraph ↥(G.boundary A)) G A id) := by
  classical
  let k := (G.boundary A).card
  let e : Fin k ≃ ↥(G.boundary A) := Fintype.equivOfCardEq (by simp [k])
  by_cases zero : k = 0
  · have no (s : ↥(G.boundary A)) := Finset.not_mem_empty s.val
      (show s.val ∈ (∅ : Finset (Fin G.n)) from Finset.card_eq_zero.mp zero ▸ s.property)
    exact ⟨{ toModel := { bag := fun _ _ => False, inhabited := fun s => (no s).elim,
                          exclusive := nofun, connected := nofun, contact := fun {s _} _ => (no s).elim }
             rooted := fun s => (no s).elim
             support := nofun }⟩
  obtain ⟨v,hv⟩ := inh
  obtain ⟨P⟩ := initial internal _ (labels e) hv
  let c : Fin k := ⟨0,by omega⟩
  apply absorb e hv P c
  intro i j diff ic jc
  have iv : i.val ≠ 0 := fun h => ic (Fin.ext h)
  have jv : j.val ≠ 0 := fun h => jc (Fin.ext h)
  change k ≤ 2 at small
  exact (diff (Fin.ext (by omega))).elim

end C21.Graph.SmallRooted
