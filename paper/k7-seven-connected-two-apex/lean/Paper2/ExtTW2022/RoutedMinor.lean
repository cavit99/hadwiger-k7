module

public import Paper2.Surfaces.TWRendition

public section

namespace Paper2.ExtTW2022

open Paper2.Surfaces Set SimpleGraph

/-- Join disjoint connected vertex sets by internally disjoint paths.
The path interiors are assigned to one end of each edge of the minor. -/
theorem exists_model_of_connected_sets_and_paths {V W : Type} [LinearOrder W]
    {G : SimpleGraph V} {H : SimpleGraph W} (branch : W → Set V)
    (hConn : ∀ u, (G.induce (branch u)).Connected)
    (hDis : Pairwise fun u v => Disjoint (branch u) (branch v))
    (first last : W → W → V)
    (p : ∀ u v, u < v → H.Adj u v → G.Walk (first u v) (last u v))
    (hPath : ∀ u v (h : u < v) (a : H.Adj u v), (p u v h a).IsPath)
    (hEnds : ∀ u v, u < v → H.Adj u v → first u v ∈ branch u ∧ last u v ∈ branch v)
    (hBranch : ∀ u v (h : u < v) (a : H.Adj u v) w,
      twWalkVertices (p u v h a) ∩ branch w ⊆ {first u v, last u v})
    (hPaths : ∀ u v (h : u < v) (a : H.Adj u v) x y (h' : x < y) (a' : H.Adj x y),
      (u, v) ≠ (x, y) →
      twWalkVertices (p u v h a) ∩ twWalkVertices (p x y h' a') ⊆ ⋃ w, branch w)
    (U : Set V) (hU : ∀ u, branch u ⊆ U)
    (hPU : ∀ u v (h : u < v) (a : H.Adj u v), twWalkVertices (p u v h a) ⊆ U) :
    ∃ B : MinorModel H G, (∀ u, branch u ⊆ B.bag u) ∧ ∀ u, B.bag u ⊆ U := by
  let bag (u : W) : Set V := branch u ∪
    {z | ∃ v, ∃ h : u < v, ∃ a : H.Adj u v, z ∈ (p u v h a).dropLast.support}
  have hPrefix {u v : W} (h : u < v) (a : H.Adj u v) :
      ∀ z ∈ (p u v h a).dropLast.support, z ∈ (p u v h a).support ∧ z ≠ last u v := by
    intro z hz
    have hNe : first u v ≠ last u v := fun he =>
      Set.disjoint_left.mp (hDis h.ne) (hEnds u v h a).1 (he.symm ▸ (hEnds u v h a).2)
    have hNil : ¬ (p u v h a).Nil := fun e => hNe e.eq
    have hs := Walk.support_dropLast_concat hNil
    have hn := (hPath u v h a).support_nodup
    rw [← hs] at hn
    exact ⟨hs ▸ List.mem_append_left _ hz, fun he =>
      (List.nodup_append.mp hn).2.2 _ hz _ (by simp) he⟩
  have hOnly {u v w : W} (h : u < v) (a : H.Adj u v)
      {z : V} (hz : z ∈ (p u v h a).dropLast.support) (hw : z ∈ branch w) : w = u := by
    have hz' := hBranch u v h a w ⟨(hPrefix h a _ hz).1,hw⟩
    rcases hz' with he | he
    · by_contra hn
      exact Set.disjoint_left.mp (hDis hn) hw (he ▸ (hEnds u v h a).1)
    · exact ((hPrefix h a _ hz).2 he).elim
  have hBagDis : Pairwise fun u v => Disjoint (bag u) (bag v) := by
    intro u v h
    refine Set.disjoint_left.mpr fun z hu hv => ?_
    rcases hu with hu | ⟨x,hux,a,hu⟩ <;> rcases hv with hv | ⟨y,hvy,b,hv⟩
    · exact Set.disjoint_left.mp (hDis h) hu hv
    · exact h (hOnly hvy b hv hu)
    · exact h (hOnly hux a hu hv).symm
    · have hz := hPaths u x hux a v y hvy b (fun h' => h (congrArg Prod.fst h'))
        ⟨(hPrefix hux a _ hu).1,(hPrefix hvy b _ hv).1⟩
      obtain ⟨w,hw⟩ := mem_iUnion.mp hz
      exact h ((hOnly hux a hu hw).symm.trans (hOnly hvy b hv hw))
  have hContact {u v : W} (a : H.Adj u v) (h : u < v) :
      ∃ x ∈ bag u, ∃ y ∈ bag v, G.Adj x y := by
    have hNe : first u v ≠ last u v := fun he =>
      Set.disjoint_left.mp (hDis h.ne) (hEnds u v h a).1 (he.symm ▸ (hEnds u v h a).2)
    have hn : ¬ (p u v h a).Nil := fun e => hNe e.eq
    exact ⟨(p u v h a).penultimate,Or.inr ⟨v,h,a,(p u v h a).dropLast.end_mem_support⟩,
      last u v,Or.inl (hEnds u v h a).2,(p u v h a).adj_penultimate hn⟩
  refine ⟨{ bag := bag, connected := ?_, disjoint := hBagDis, contact := ?_ }, fun _ => subset_union_left, ?_⟩
  · intro u
    obtain ⟨r,hReach⟩ := (connected_iff_exists_forall_reachable _).mp (hConn u)
    let f := G.induceHomOfLE (show branch u ⊆ bag u from subset_union_left)
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨f r,?_⟩
    rintro ⟨z,hz | ⟨v,h,a,hz⟩⟩
    · exact (hReach ⟨z,hz⟩).map f.toHom
    · let q := (p u v h a).dropLast
      have hq : twWalkVertices q ⊆ bag u := fun _ hz => Or.inr ⟨v,h,a,hz⟩
      have hFirst := (hReach ⟨first u v,(hEnds u v h a).1⟩).map f.toHom
      exact hFirst.trans ((q.connected_induce_support.preconnected ⟨_,q.start_mem_support⟩
        ⟨z,hz⟩).map (G.induceHomOfLE hq).toHom)
  · intro u v a
    rcases lt_or_gt_of_ne a.ne with h | h
    · exact hContact a h
    · obtain ⟨x,hx,y,hy,hxy⟩ := hContact a.symm h
      exact ⟨y,hy,x,hx,hxy.symm⟩
  · intro u z hz
    rcases hz with hz | ⟨v, h, a, hz⟩
    · exact hU u hz
    · exact hPU u v h a (hPrefix h a z hz).1

/-- Join disjoint connected vertex sets using internally disjoint paths
to obtain a minor. -/
theorem isMinor_of_connected_sets_and_paths {V W : Type} [LinearOrder W]
    {G : SimpleGraph V} {H : SimpleGraph W} (branch : W → Set V)
    (hConn : ∀ u, (G.induce (branch u)).Connected)
    (hDis : Pairwise fun u v => Disjoint (branch u) (branch v))
    (first last : W → W → V)
    (p : ∀ u v, u < v → H.Adj u v → G.Walk (first u v) (last u v))
    (hPath : ∀ u v (h : u < v) (a : H.Adj u v), (p u v h a).IsPath)
    (hEnds : ∀ u v, u < v → H.Adj u v → first u v ∈ branch u ∧ last u v ∈ branch v)
    (hBranch : ∀ u v (h : u < v) (a : H.Adj u v) w,
      twWalkVertices (p u v h a) ∩ branch w ⊆ {first u v, last u v})
    (hPaths : ∀ u v (h : u < v) (a : H.Adj u v) x y (h' : x < y) (a' : H.Adj x y),
      (u, v) ≠ (x, y) →
      twWalkVertices (p u v h a) ∩ twWalkVertices (p x y h' a') ⊆ ⋃ w, branch w) :
    IsMinor H G := by
  obtain ⟨B, _, _⟩ := exists_model_of_connected_sets_and_paths branch hConn hDis first last p
    hPath hEnds hBranch hPaths univ (fun _ => subset_univ _) (fun _ _ _ _ => subset_univ _)
  exact ⟨B⟩

/-- Extend a minor model by paths realising additional edges. Each added
path meets the model only at its two prescribed endpoints. -/
theorem isMinor_of_model_and_disjoint_added_paths {V W I : Type}
    {G : SimpleGraph V} {H H₀ : SimpleGraph W} (B : MinorModel H₀ G)
    {a b : I → W} {x y : I → V} (Q : ∀ i, G.Walk (x i) (y i))
    (hQ : ∀ i, (Q i).IsPath) (hEnds : ∀ i, x i ∈ B.bag (a i) ∧ y i ∈ B.bag (b i))
    (hNe : ∀ i, a i ≠ b i)
    (hDis : Pairwise fun i j => Disjoint (twWalkVertices (Q i)) (twWalkVertices (Q j)))
    (hTouch : ∀ i w, twWalkVertices (Q i) ∩ B.bag w ⊆ {x i, y i})
    (hAdj : ∀ ⦃u v⦄, H.Adj u v → H₀.Adj u v ∨ ∃ i, s(u, v) = s(a i, b i)) : IsMinor H G := by
  let bag (w : W) := B.bag w ∪ {z | ∃ i, a i = w ∧ z ∈ (Q i).dropLast.support}
  have hNil (i : I) : ¬ (Q i).Nil := by
    intro h
    exact Set.disjoint_left.mp (B.disjoint (hNe i)) (hEnds i).1 (h.eq.symm ▸ (hEnds i).2)
  have hPrefix (i : I) {z : V} (hz : z ∈ (Q i).dropLast.support) : z ∈ (Q i).support ∧ z ≠ y i := by
    have h := (Q i).support_dropLast_concat (hNil i)
    have hn := (hQ i).support_nodup
    rw [← h] at hn
    exact ⟨h ▸ List.mem_append_left _ hz, fun he => (List.nodup_append.mp hn).2.2 _ hz _ (by simp) he⟩
  have hOnly (i : I) (w : W) {z : V} (hz : z ∈ (Q i).dropLast.support) (hw : z ∈ B.bag w) :
      w = a i := by
    rcases hTouch i w ⟨(hPrefix i hz).1, hw⟩ with h | h
    · by_contra hn
      exact Set.disjoint_left.mp (B.disjoint hn) hw (h ▸ (hEnds i).1)
    · exact ((hPrefix i hz).2 h).elim
  refine ⟨{ bag := bag, connected := ?_, disjoint := ?_, contact := ?_ }⟩
  · intro w
    obtain ⟨r, hReach⟩ := (connected_iff_exists_forall_reachable _).mp (B.connected w)
    let f := G.induceHomOfLE (show B.bag w ⊆ bag w from subset_union_left)
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨f r, ?_⟩
    rintro ⟨z, hz | ⟨i, hi, hz⟩⟩
    · exact (hReach ⟨z, hz⟩).map f.toHom
    · let q := (Q i).dropLast
      have hSub : twWalkVertices q ⊆ bag w := fun _ h => Or.inr ⟨i, hi, h⟩
      exact ((hReach ⟨x i, hi ▸ (hEnds i).1⟩).map f.toHom).trans
        ((q.connected_induce_support.preconnected ⟨_, q.start_mem_support⟩ ⟨z, hz⟩).map
          (G.induceHomOfLE hSub).toHom)
  · intro u v huv
    refine Set.disjoint_left.mpr ?_
    rintro z (hu | ⟨i, hi, hu⟩) (hv | ⟨j, hj, hv⟩)
    · exact Set.disjoint_left.mp (B.disjoint huv) hu hv
    · exact huv ((hOnly j u hv hu).trans hj)
    · exact huv (hi.symm.trans (hOnly i v hu hv).symm)
    · exact Set.disjoint_left.mp (hDis (fun he => huv (hi.symm.trans ((congrArg a he).trans hj))))
        (hPrefix i hu).1 (hPrefix j hv).1
  · intro u v h
    rcases hAdj h with h | ⟨i, hi⟩
    · obtain ⟨z, hz, w, hw, ha⟩ := B.contact h
      exact ⟨z, Or.inl hz, w, Or.inl hw, ha⟩
    · have hRoute : ∃ z ∈ bag (a i), ∃ w ∈ bag (b i), G.Adj z w :=
        ⟨_, Or.inr ⟨i, rfl, (Q i).dropLast.end_mem_support⟩, y i, Or.inl (hEnds i).2,
          (Q i).adj_penultimate (hNil i)⟩
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hRoute
      · obtain ⟨z, hz, w, hw, ha⟩ := hRoute
        exact ⟨w, hw, z, hz, ha.symm⟩

end Paper2.ExtTW2022
