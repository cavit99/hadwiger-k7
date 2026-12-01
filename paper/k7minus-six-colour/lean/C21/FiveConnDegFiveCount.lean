import C21.FiveConnDegFive

/-! The four-vertex diamond has at most fifteen incident edges. -/

namespace C21.Graph.FiveConn

open DegreeFive

variable {G : Graph}

private theorem frameDegrees {a c v x : Fin G.n} (F : PairFrame G a c v x) :
    G.deg a ≤ 5 ∧ G.deg c ≤ 5 := by
  have bound (u p q : Fin G.n)
      (atU : ∀ w, G.graph.Adj u w ↔ w = p ∨ w = q ∨ w ∈ F.R) :
      G.deg u ≤ 5 := by
    have sub : G.neighbours u ⊆ insert p (insert q F.R) := by
      intro w hw
      simpa only [Finset.mem_insert] using (atU w).mp ((mem_neighbours _ _ _).mp hw)
    have n := Finset.card_le_card sub
    rw [card_neighbours] at n
    have := Finset.card_insert_le p (insert q F.R)
    have := Finset.card_insert_le q F.R
    have := F.card
    omega
  exact ⟨bound a c v F.atA,bound c a x F.atC⟩

/-- The two adjacent pairs have at most nine incident edges each. The
three edges ar, cr and cx are counted in both pairs. -/
theorem diamondIncident {a c r x v : Fin G.n} (F : PairFrame G a c v x)
    (E : PairFrame G r x a v) (rR : r ∈ F.R) (cR : c ∈ E.R) :
    G.incident {a,c,r,x} ≤ 15 := by
  classical
  let D : Finset (Fin G.n) := {a,c}
  let T : Finset (Fin G.n) := {r,x}
  let I := incidentEdges G.graph D
  let J := incidentEdges G.graph T
  have countPair {p q u w : Fin G.n} (K : PairFrame G p q u w) :
      (incidentEdges G.graph {p,q}).card ≤ 9 := by
    have adj : G.graph.Adj p q := (K.atA q).mpr (.inl rfl)
    have cnt := pairIncident (G := G) p q adj.ne
    rw [if_pos adj] at cnt
    obtain ⟨left,right⟩ := frameDegrees K
    change G.incident {p,q} ≤ 9
    omega
  have left : I.card ≤ 9 := countPair F
  have right : J.card ≤ 9 := countPair E
  have joint {u w : Fin G.n} (ud : u ∈ D) (wt : w ∈ T) (edge : G.graph.Adj u w) :
      s(u,w) ∈ I ∩ J := Finset.mem_inter.mpr
    ⟨(mem_incidentEdges _ _ _).mpr ⟨edge,u,ud,Sym2.mem_mk_left _ _⟩,
     (mem_incidentEdges _ _ _).mpr ⟨edge,w,wt,Sym2.mem_mk_right _ _⟩⟩
  let common : Finset (Sym2 (Fin G.n)) := {s(a,r),s(c,r),s(c,x)}
  have sub : common ⊆ I ∩ J := by
    simp only [common,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨joint (by simp [D]) (by simp [T]) ((F.atA _).mpr (.inr (.inr rR))),
      joint (by simp [D]) (by simp [T]) ((E.atA _).mpr (.inr (.inr cR))).symm,
      joint (by simp [D]) (by simp [T]) ((F.atC _).mpr (.inr (.inl rfl)))⟩
  have commonSize : common.card = 3 := by
    obtain ⟨ac,_,_,ax,_,cx⟩ := F.distinct
    obtain ⟨ra,rc,_,rx⟩ := F.free _ rR
    simp [common,Sym2.eq_iff,ac,ax,cx,ra,rc,ra.symm,rc.symm,rx]
  have cover : incidentEdges G.graph {a,c,r,x} = I ∪ J := by
    ext e
    simp only [I,J,D,T,mem_incidentEdges,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,or_and_right,exists_or,exists_eq_left]
    tauto
  have sum := Finset.card_union_add_card_inter I J
  have shared := Finset.card_le_card sub
  change (incidentEdges G.graph {a,c,r,x}).card ≤ 15
  rw [cover]
  omega

end C21.Graph.FiveConn
