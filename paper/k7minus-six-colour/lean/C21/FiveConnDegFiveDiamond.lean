import C21.FiveConnBase
import C21.FiveConnDegFiveCount
import C21.FiveConnCutDiamond
import C21.FiveConnCliqueBags

/-! The seven clique branch sets supplied by the four-vertex diamond. -/

namespace C21.Graph.FiveConn

open DegreeFive RootedSeparation FragmentEnd

variable {G : Graph}

/-- Two distinct boundary vertices of a minimum cut cannot both have the
same unique neighbour on an open side of size at least two. -/
theorem duplicateContact {U V : Finset (Fin G.n)} (five : KConnected 5 G)
    (su : 2 ≤ U.card) (nv : V.Nonempty) (sep : G.Separated U V)
    (bd : (G.boundary U).card = 5) {i j t : Fin G.n} (ij : i ≠ j)
    (iu : i ∈ G.boundary U) (ju : j ∈ G.boundary U) (tu : t ∈ U)
    (hi : ∀ w ∈ U, G.graph.Adj i w → w = t)
    (hj : ∀ w ∈ U, G.graph.Adj j w → w = t) : False := by
  classical
  have n := Finset.card_erase_add_one tu
  have sep' : G.Separated (U.erase t) V := ⟨sep.1.mono_left (Finset.erase_subset _ _),
    fun u hu => sep.2 u (Finset.mem_of_mem_erase hu)⟩
  have bound := five.2 _ V (Finset.card_pos.mp (by omega)) nv sep'
  have sub : G.boundary (U.erase t) ⊆ insert t (((G.boundary U).erase i).erase j) := by
    intro w hw
    obtain ⟨outside,z,hz,edge⟩ := (mem_vertexBoundary _ _ _).mp hw
    obtain ⟨zt,zu⟩ := Finset.mem_erase.mp hz
    by_cases eq : w = t
    · simp [eq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => zt (hj z zu (e ▸ edge.symm)),
      Finset.mem_erase.mpr ⟨fun e => zt (hi z zu (e ▸ edge.symm)),(mem_vertexBoundary _ _ _).mpr
        ⟨fun h => outside (Finset.mem_erase.mpr ⟨eq,h⟩), z,zu,edge⟩⟩⟩)
  have h₁ := Finset.card_erase_add_one iu
  have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ij.symm,ju⟩ : j ∈ (G.boundary U).erase i)
  have upper := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  omega

/-- The two adjacent pairs of the diamond give disjoint connected branch
sets. Every boundary root meets each pair. The opposite side supplies five
rooted clique bags, giving a model of the complete graph on seven vertices. -/
theorem diamondClique (targets : RootedTargets) (h : Minimal G) {a c v x r : Fin G.n}
    (F : PairFrame G a c v x) (E : PairFrame G r x a v) (rR : r ∈ F.R) (cR : c ∈ E.R) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  let T := F.R.erase r
  let Z := E.R.erase c
  have ts : T.card = 2 := by
    dsimp [T]; have h₁ := Finset.card_erase_add_one rR; have h₂ := F.card; omega
  have zs : Z.card = 2 := by
    dsimp [Z]; have h₁ := Finset.card_erase_add_one cR; have h₂ := E.card; omega
  have inT {w} (hr : w ∈ F.R) (d : w ≠ r) : w ∈ T := Finset.mem_erase.mpr ⟨d,hr⟩
  have inZ {w} (hr : w ∈ E.R) (d : w ≠ c) : w ∈ Z := Finset.mem_erase.mpr ⟨d,hr⟩
  let D : Finset (Fin G.n) := {a,c,r,x}
  let S := insert v (T ∪ Z)
  have dsize : D.card = 4 := by
    obtain ⟨ac,_,_,ax,_,cx⟩ := F.distinct
    obtain ⟨ra,rc,_,rx⟩ := F.free _ rR
    simp [D,ac,ax,cx,ra.symm,rc.symm,rx]
  have boundary : G.boundary D ⊆ S := by
    intro w hw
    obtain ⟨out,z,hz,ed⟩ := (mem_vertexBoundary _ _ _).mp hw
    change w ∈ insert v (T ∪ Z)
    simp only [D,Finset.mem_insert,Finset.mem_singleton,not_or] at out hz
    simp only [Finset.mem_insert,Finset.mem_union]
    rcases hz with rfl|rfl|rfl|rfl
    · rcases (F.atA _).mp ed with q | q | q
      · exact (out.2.1 q).elim
      · exact .inl q
      · exact .inr (.inl (inT q out.2.2.1))
    · rcases (F.atC _).mp ed with q | q | q
      · exact (out.1 q).elim
      · exact (out.2.2.2 q).elim
      · exact .inr (.inl (inT q out.2.2.1))
    · rcases (E.atA _).mp ed with q | q | q
      · exact (out.2.2.2 q).elim
      · exact (out.1 q).elim
      · exact .inr (.inr (inZ q out.2.1))
    · rcases (E.atC _).mp ed with q | q | q
      · exact (out.2.2.1 q).elim
      · exact .inl q
      · exact .inr (.inr (inZ q out.2.1))
  have small : (G.boundary D).card ≤ 5 := by
    have cap := (Finset.card_le_card boundary).trans (Finset.card_insert_le _ _)
    have union := Finset.card_union_le T Z
    omega
  obtain ⟨P,side,roots,⟨K⟩⟩ := diamondOppositeClique h targets D dsize
    (diamondIncident F E rR cR) small
  have ar := (F.atA r).mpr (.inr (.inr rR))
  have cx := (F.atC x).mpr (.inr (.inl rfl))
  have ac := (F.atA c).mpr (.inl rfl)
  have dis : Disjoint ({a,r} : Finset _) {c,x} := by
    have ax := F.distinct.2.2.2.1
    obtain ⟨_,rc,_,rx⟩ := F.free _ rR
    simp [ac.ne,ac.ne.symm,ax,ax.symm,rc,rc.symm,rx,rx.symm]
  have join (i : Fin 5) : P.roots i ∈ S :=
    boundary (roots ▸ (mem_roots _ _).mpr ⟨i,rfl⟩)
  refine cliqueWithPairs K ar cx ac ?_ dis ?_ ?_
  · intro w hw
    have wd : w ∈ D := by
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hw ⊢
      exact hw.elim Or.inl (fun q => q.elim (fun e => .inr (.inr (.inl e)))
        (fun q => q.elim (fun e => .inr (.inl e)) (fun e => .inr (.inr (.inr e)))))
    intro inside
    rcases Finset.mem_union.mp inside with wb | wr
    · exact Finset.disjoint_left.mp (opposite_separated P false).1 (side ▸ wd) wb
    · exact ((mem_vertexBoundary _ _ _).mp (roots ▸ wr)).1 wd
  · intro i
    rcases Finset.mem_insert.mp (join i) with eq | both
    · exact .inl (eq ▸ ((F.atA v).mpr (.inr (.inl rfl))).symm)
    rcases Finset.mem_union.mp both with ft | ez
    · exact .inl ((F.atA _).mpr (.inr (.inr (Finset.mem_of_mem_erase ft)))).symm
    · exact .inr ((E.atA _).mpr (.inr (.inr (Finset.mem_of_mem_erase ez)))).symm
  · intro i
    rcases Finset.mem_insert.mp (join i) with eq | both
    · exact .inr (eq ▸ ((E.atC v).mpr (.inr (.inl rfl))).symm)
    rcases Finset.mem_union.mp both with ft | ez
    · exact .inl ((F.atC _).mpr (.inr (.inr (Finset.mem_of_mem_erase ft)))).symm
    · exact .inr ((E.atC _).mpr (.inr (.inr (Finset.mem_of_mem_erase ez)))).symm

end C21.Graph.FiveConn
