module

public import Paper2.Surfaces.TWRendition

public section

namespace Paper2.ExtTW2022

open Paper2.Surfaces Set SimpleGraph

/-- Join disjoint connected vertex sets by internally disjoint paths.
The path interiors are assigned to one end of each edge of the minor. -/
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
  refine ⟨{ bag := bag, connected := ?_, disjoint := hBagDis, contact := ?_ }⟩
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

end Paper2.ExtTW2022
