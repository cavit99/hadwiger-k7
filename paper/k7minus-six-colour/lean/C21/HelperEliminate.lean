import C21.HelperContractionQuasi
import C21.SplitOff

/-! Elimination of the degree-five case after splitting two nonadjacent
neighbours of the vertex. -/

namespace C21.Graph.HelperEliminate

open RootedSeparation HelperReductions HelperContraction

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

theorem ordinary {u w : Fin G.n} (hu : u ∉ rootSet r) :
    (rootCompletion G r).graph.Adj u w ↔ G.graph.Adj u w :=
  ⟨fun h => h.elim id (fun z => (hu z.1).elim),Or.inl⟩

theorem sameBoundary {U : Finset (Fin G.n)} (free : Disjoint U (rootSet r)) :
    (rootCompletion G r).boundary U = G.boundary U := by
  ext w
  rw [mem_vertexBoundary,mem_vertexBoundary]
  constructor
  · rintro ⟨out,v,hv,edge⟩
    exact ⟨out,v,hv,(ordinary (Finset.disjoint_left.mp free hv)).mp edge⟩
  · rintro ⟨out,v,hv,edge⟩
    exact ⟨out,v,hv,.inl edge⟩

/-- Internal connectivity of a closed five-rooted graph becomes ordinary
five-connectivity upon completing the roots to a clique. -/
theorem completionConnected (closed : A = (rootSet r)ᶜ) (ha : A.Nonempty)
    (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card) :
    KConnected 5 (rootCompletion G r) := by
  classical
  let Q := rootCompletion G r
  have free : Disjoint A (rootSet r) := closed ▸ disjoint_compl_left
  have complete {u w : Fin G.n} (hu : u ∈ rootSet r) (hw : w ∈ rootSet r) (ne : u ≠ w) :
      Q.graph.Adj u w := .inr ⟨hu,hw,ne⟩
  have bound {U : Finset (Fin G.n)} (sub : U ⊆ A) (ne : U.Nonempty) : 5 ≤ (Q.boundary U).card :=
    sameBoundary (free.mono_left sub) ▸ internal U sub ne
  constructor
  · have count := Finset.card_compl (rootSet r)
    have pos := Finset.card_pos.mpr ha
    rw [closed] at pos
    simp only [Fintype.card_fin,roots_card] at count
    change 5 < G.n
    omega
  · intro U W nu nw sep
    by_cases sub : U ⊆ A
    · exact bound sub nu
    obtain ⟨u,hu,notA⟩ := Finset.not_subset.mp sub
    have ur : u ∈ rootSet r := by simpa [closed] using notA
    let V := (U ∪ Q.boundary U)ᶜ
    have mem (z : Fin G.n) : z ∈ V ↔ z ∉ U ∧ z ∉ Q.boundary U := by simp [V]
    have wv : W ⊆ V := by
      intro w hw
      apply (mem _).mpr
      refine ⟨fun h => Finset.disjoint_left.mp sep.1 h hw,?_⟩
      intro h
      obtain ⟨_,a,hU,edge⟩ := (mem_vertexBoundary _ _ _).mp h
      exact sep.2 a hU w hw edge
    have va : V ⊆ A := by
      intro z hz
      obtain ⟨out,far⟩ := (mem _).mp hz
      rw [closed,Finset.mem_compl]
      intro zr
      exact far ((mem_vertexBoundary _ _ _).mpr ⟨out,u,hu,complete ur zr (fun eq => out (eq ▸ hu))⟩)
    refine (bound va (nw.mono wv)).trans (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨out,t,ht,edge⟩ := (mem_vertexBoundary _ _ _).mp hz
    by_contra far
    have zU : z ∈ U := by by_contra no; exact out ((mem _).mpr ⟨no,far⟩)
    obtain ⟨tu,tb⟩ := (mem _).mp ht
    exact tb ((mem_vertexBoundary _ _ _).mpr ⟨tu,z,zU,edge.symm⟩)

/-- The degree and density equations on a two-vertex shore force two
adjacent vertices of degree five with precisely three common neighbours. -/
theorem pairFromDensity {Y : Finset (Fin G.n)} (two : Y.card = 2)
    (five : (G.boundary Y).card = 5) (rho : density G Y = 1)
    (degree : ∀ z ∈ Y, 5 ≤ G.deg z) :
    ∃ p ∈ Y, ∃ q ∈ Y, G.graph.Adj p q ∧ G.deg p = 5 ∧ G.deg q = 5 ∧
      G.trianglesOn p q = 3 := by
  classical
  have count : G.incident Y = 9 := by unfold density at rho; omega
  obtain ⟨p,q,ne,pair⟩ := Finset.card_eq_two.mp two
  have hp : p ∈ Y := pair ▸ (by simp)
  have hq : q ∈ Y := pair ▸ (by simp)
  have lo₁ := degree p hp
  have lo₂ := degree q hq
  have dbl := LowSide.double_incident G Y
  rw [count,pair] at dbl
  simp only [Finset.mem_singleton,ne,not_false_eq_true,Finset.sum_insert,Finset.sum_singleton] at dbl
  let S := ({p,q} : Finset (Fin G.n))
  have sp := Finset.card_sdiff_add_card_inter (G.neighbours p) S
  have sq := Finset.card_sdiff_add_card_inter (G.neighbours q) S
  rw [card_neighbours] at sp sq
  change G.deg p + (G.neighbours p \ S).card + (G.deg q + (G.neighbours q \ S).card) = 18 at dbl
  have member {t} : t ∈ S ↔ t = p ∨ t = q := by simp [S]
  have pbound : G.neighbours p ∩ S ⊆ {q} := by
    rintro w hw
    obtain ⟨hn,hs⟩ := Finset.mem_inter.mp hw
    obtain e | e := member.mp hs
    · exact (((mem_neighbours _ _ _).mp hn).ne e.symm).elim
    · exact Finset.mem_singleton.mpr e
  have qbound : G.neighbours q ∩ S ⊆ {p} := by
    rintro w hw
    obtain ⟨hn,hs⟩ := Finset.mem_inter.mp hw
    obtain e | e := member.mp hs
    · exact Finset.mem_singleton.mpr e
    · exact (((mem_neighbours _ _ _).mp hn).ne e.symm).elim
  have l := Finset.card_le_card pbound
  have s := Finset.card_le_card qbound
  simp only [Finset.card_singleton] at l s
  have pd : G.deg p = 5 := by omega
  have qd : G.deg q = 5 := by omega
  have exactP := Finset.eq_of_subset_of_card_le pbound
    (show ({q} : Finset _).card ≤ (G.neighbours p ∩ S).card by rw [Finset.card_singleton]; omega)
  have eq : G.graph.Adj p q := (mem_neighbours _ _ _).mp (Finset.mem_inter.mp
    (exactP ▸ Finset.mem_singleton_self q)).1
  have union : G.neighbours p ∪ G.neighbours q = Y ∪ G.boundary Y := by
    ext z
    constructor
    · intro h
      by_cases zy : z ∈ Y
      · exact Finset.mem_union_left _ zy
      apply Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨zy,?_⟩)
      rcases Finset.mem_union.mp h with n | n
      · exact ⟨p,hp,(mem_neighbours _ _ _).mp n⟩
      · exact ⟨q,hq,(mem_neighbours _ _ _).mp n⟩
    · intro h
      rcases Finset.mem_union.mp h with zy | bd
      · rcases member.mp (pair ▸ zy) with rfl | rfl
        · exact Finset.mem_union_right _ ((mem_neighbours _ _ _).mpr eq.symm)
        · exact Finset.mem_union_left _ ((mem_neighbours _ _ _).mpr eq)
      · obtain ⟨_,t,ht,tz⟩ := (mem_vertexBoundary _ _ _).mp bd
        rcases member.mp (pair ▸ ht) with rfl | rfl
        · exact Finset.mem_union_left _ ((mem_neighbours _ _ _).mpr tz)
        · exact Finset.mem_union_right _ ((mem_neighbours _ _ _).mpr tz)
  have dis : Disjoint Y (G.boundary Y) :=
    Finset.disjoint_left.mpr fun _ hy hz => ((mem_vertexBoundary _ _ _).mp hz).1 hy
  have sum := Finset.card_union_add_card_inter (G.neighbours p) (G.neighbours q)
  rw [union,Finset.card_union_of_disjoint dis,two,five,card_neighbours,card_neighbours,pd,qd] at sum
  have inter : Finset.univ.filter (fun z => G.graph.Adj p z ∧ G.graph.Adj q z) =
      G.neighbours p ∩ G.neighbours q := by ext z; simp [mem_neighbours]
  refine ⟨p,hp,q,hq,eq,pd,qd,?_⟩
  unfold trianglesOn
  rw [inter]
  omega

/-- At a five-boundary containing a nonroot, one root survives on the
opposite shore. Its four other roots and two nonroot neighbours guarantee
a second vertex there, since at most five can lie on the boundary. -/
private theorem oppositeTwo (side : Side G r A)
    (rootDegree : ∀ z ∈ rootSet r, 2 ≤ (G.neighbours z ∩ A).card)
    {Y : Finset (Fin G.n)} (sub : Y ⊆ A) (order : (G.boundary Y).card = 5)
    {v : Fin G.n} (hv : v ∈ A) (vb : v ∈ G.boundary Y) :
    ∃ W : Finset (Fin G.n), 2 ≤ W.card ∧ (rootCompletion G r).Separated Y W := by
  classical
  let Q := rootCompletion G r
  have bd : Q.boundary Y = G.boundary Y := sameBoundary (side.disjoint.mono_left sub)
  have miss : ¬rootSet r ⊆ G.boundary Y := by
    intro h
    have eq := Finset.eq_of_subset_of_card_le h (by rw [order,roots_card])
    exact Finset.disjoint_left.mp side.disjoint hv (eq ▸ vb)
  obtain ⟨z,zr,zo⟩ := Finset.not_subset.mp miss
  have zy : z ∉ Y := fun h => Finset.disjoint_left.mp side.disjoint (sub h) zr
  let N := (rootSet r).erase z ∪ (G.neighbours z ∩ A)
  have rootNeighbours := rootDegree z zr
  have large : 6 ≤ N.card := by
    have dis : Disjoint ((rootSet r).erase z) (G.neighbours z ∩ A) :=
      side.disjoint.symm.mono (Finset.erase_subset _ _) Finset.inter_subset_right
    have count := Finset.card_erase_add_one zr
    rw [roots_card] at count
    dsimp only [N]
    rw [Finset.card_union_of_disjoint dis]
    omega
  obtain ⟨w,wn,wo⟩ := Finset.not_subset.mp
    (show ¬N ⊆ G.boundary Y from fun h => by have := Finset.card_le_card h; omega)
  have zw : Q.graph.Adj z w := by
    rcases Finset.mem_union.mp wn with h | h
    · exact .inr ⟨zr,(Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1.symm⟩
    · exact .inl ((mem_neighbours _ _ _).mp (Finset.mem_inter.mp h).1)
  have wy : w ∉ Y := fun h => zo (bd ▸ (mem_vertexBoundary Q.graph Y _).mpr ⟨zy,w,h,zw.symm⟩)
  refine ⟨{z,w},by simp [zw.ne],Finset.disjoint_left.mpr ?_,?_⟩
  · intro t ht hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact zy ht
    · exact wy ht
  · intro t ht u hu edge
    have adj := (ordinary (Finset.disjoint_left.mp side.disjoint (sub ht))).mp edge
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact zo ((mem_vertexBoundary _ _ _).mpr ⟨zy,t,ht,adj⟩)
    · exact wo ((mem_vertexBoundary _ _ _).mpr ⟨wy,t,ht,adj⟩)

/-- A density-one split-off witness at v cannot have two vertices by the
degree-five pair lemma. With at least three vertices, the prescribed edge
from v to its only neighbour inside the shore is quasi-contractible. -/
theorem splitImpossible (min : Minimal G r A) (conn : KConnected 5 (rootCompletion G r))
    (degree : ∀ z ∈ A, 5 ≤ G.deg z)
    (rootDegree : ∀ z ∈ rootSet r, 2 ≤ (G.neighbours z ∩ A).card)
    (noPair : ∀ p ∈ A, ∀ q ∈ A, G.graph.Adj p q → G.deg p = 5 → G.deg q = 5 →
      G.trianglesOn p q = 3 → False)
    {v a b : Fin G.n} (hv : v ∈ A) (deg : G.deg v = 5)
    (va : G.graph.Adj v a) (vb : G.graph.Adj v b) (ab : a ≠ b)
    (miss : ¬(rootCompletion G r).graph.Adj a b)
    {Y : Finset (Fin G.n)} (sub : Y ⊆ A) (sz : 2 ≤ Y.card)
    (bd : (G.boundary Y).card = 5) (rho : density G Y = 1) (vbd : v ∈ G.boundary Y)
    (inA : a ∈ Y) (unique : ∀ w ∈ Y, G.graph.Adj v w → w = a) : False := by
  classical
  have side := min.1.1
  have large : 3 ≤ Y.card := by
    by_contra no
    obtain ⟨p,hp,q,hq,pq,pd,qd,three⟩ := pairFromDensity (by omega) bd rho (fun z hz => degree z (sub hz))
    exact noPair p (sub hp) q (sub hq) pq pd qd three
  have nr := Finset.disjoint_left.mp side.disjoint hv
  let Q := rootCompletion G r
  have left : Q.boundary Y = G.boundary Y := sameBoundary (side.disjoint.mono_left sub)
  obtain ⟨W,big,sep⟩ := oppositeTwo side rootDegree sub bd hv vbd
  have e : Q.graph.Adj v a := .inl va
  obtain ⟨_,_,quasi,_,_⟩ := LocalRooted.quasiFiveContraction conn large big sep (left ▸ bd)
    (left ▸ vbd) inA e (fun w hw edge => unique w hw ((ordinary nr).mp edge))
  have dg : Q.deg v = 5 := by
    have eq : Q.neighbours v = G.neighbours v := by ext z; simp only [mem_neighbours]; exact ordinary nr
    simpa only [card_neighbours,deg] using congrArg Finset.card eq
  have few := DegreeFive.few_at_nonedge dg e (show Q.graph.Adj v b from .inl vb) ab miss
  apply notLightContraction va min hv few
  apply quasiLight va side hv (sub inA) _ quasi
  intro z zr
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (G.neighbours z ∩ A).card by have := rootDegree z zr; omega)
  obtain ⟨zw,wa⟩ := Finset.mem_inter.mp hw
  exact ⟨w,Finset.disjoint_left.mp side.disjoint wa,(mem_neighbours _ _ _).mp zw⟩

end C21.Graph.HelperEliminate

#print axioms C21.Graph.HelperEliminate.completionConnected
#print axioms C21.Graph.HelperEliminate.splitImpossible
