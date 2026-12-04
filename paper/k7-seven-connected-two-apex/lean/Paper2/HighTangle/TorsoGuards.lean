module

public import Paper2.HighTangle.AnnularPocket

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- An intact connected guard allows paths between retained vertices on its
inside to stay in the guarded region after a small deletion. -/
theorem reachable_within_intact_guard [Finite V] {k : ℕ} (hc : IsKConnected k G)
    {I C Z : Set V} (hZ : Z.ncard < k) (hg : (G.induce C).Connected)
    (hCZ : Disjoint C Z) (hcut : boundary G I ⊆ C)
    {x y : V} (hx : x ∈ I \ Z) (hy : y ∈ I \ Z) :
    (G.induce ((I ∪ C) \ Z)).Reachable ⟨x, Or.inl hx.1, hx.2⟩ ⟨y, Or.inl hy.1, hy.2⟩ := by
  classical
  let W := (I ∪ C) \ Z
  let K := G.induce W
  have hCW : C ⊆ W := fun c hc => ⟨Or.inr hc, fun hz => Set.disjoint_left.1 hCZ hc hz⟩
  have meet (v : W) : ∃ c : W, c.val ∈ C ∧ K.Reachable v c := by
    let D := K.connectedComponentMk v
    let U : Set V := Subtype.val '' D.supp
    by_contra! hn
    have hUI : U ⊆ I := by
      rintro _ ⟨u, hu, rfl⟩
      obtain hi | hcc := u.2.1
      · exact hi
      · exact (hn u hcc (ConnectedComponent.exact hu.symm)).elim
    have hUb : boundary G U ⊆ Z := by
      rintro z ⟨hz, w, ⟨w', hw', rfl⟩, he⟩
      by_contra hz'
      have hzIC : z ∈ I ∪ C := by
        by_cases hi : z ∈ I
        · exact Or.inl hi
        · exact Or.inr (hcut ⟨hi, w'.val, hUI ⟨w', hw', rfl⟩, he⟩)
      let z' : W := ⟨z, hzIC, hz'⟩
      have hm := D.mem_supp_of_adj_mem_supp hw' (show K.Adj w' z' from he.symm)
      exact hz ⟨z', hm, rfl⟩
    obtain ⟨c⟩ := hg.nonempty
    let X := (U ∪ Z)ᶜ
    have hX : X.Nonempty := ⟨c.val, fun hz => hz.elim
      (fun h => by
        obtain ⟨u, hu, he⟩ := h
        exact hn u (he.symm ▸ c.2) (ConnectedComponent.exact hu.symm))
      (fun hz' => Set.disjoint_left.1 hCZ c.2 hz')⟩
    have hsc : (U ∪ X)ᶜ ⊆ Z := by
      intro z hz
      by_contra hnz
      exact hz (Or.inr (fun h => h.elim (fun h => hz (Or.inl h)) hnz))
    have hge := hc.2 U X ⟨v.val, v, rfl, rfl⟩ hX
      (Set.disjoint_left.2 fun _ hu hw => hw (Or.inl hu))
      (fun _ hu _ hw e => hw (Or.inr (hUb ⟨fun h => hw (Or.inl h), _, hu, e.symm⟩)))
    exact (not_le_of_gt hZ) (hge.trans (ncard_le_ncard hsc))
  obtain ⟨a, ha, hxa⟩ := meet ⟨x, Or.inl hx.1, hx.2⟩
  obtain ⟨b, hb, hyb⟩ := meet ⟨y, Or.inl hy.1, hy.2⟩
  let incl := G.induceHomOfLE hCW
  have hab : K.Reachable a b := (hg.preconnected ⟨a.val, ha⟩ ⟨b.val, hb⟩).map incl.toHom
  exact hxa.trans (hab.trans hyb.symm)

/-- Four disjoint guards certify that the interior marks remain inseparable
by up to three vertices. The paths stay in the protected region, so prior
deletions outside that region do not affect this property. -/
theorem guarded_marks_avoid_three_vertices [Finite V] (hc : IsSevenConnected G)
    (C I : Fin 4 → Set V) (region marks : Set V)
    (hC : ∀ i, (G.induce (C i)).Connected) (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hcut : ∀ i, boundary G (I i) ⊆ C i) (hmarks : ∀ i, marks ⊆ I i)
    (hprotect : ∀ i, I i ∪ C i ⊆ region) (Z : Set V) (hZ : Z.ncard ≤ 3)
    {x y : V} (hx : x ∈ marks \ Z) (hy : y ∈ marks \ Z) :
    (G.induce (region \ Z)).Reachable
      ⟨x, hprotect 0 (Or.inl (hmarks 0 hx.1)), hx.2⟩
      ⟨y, hprotect 0 (Or.inl (hmarks 0 hy.1)), hy.2⟩ := by
  have h := show Z.ncard < Fintype.card (Fin 4) by simpa using Nat.lt_succ_of_le hZ
  obtain ⟨i, hi⟩ := exists_disjoint_member_of_small_set hCd h
  have hp := reachable_within_intact_guard hc (show Z.ncard < 7 by omega) (hC i) hi (hcut i)
    ⟨hmarks i hx.1, hx.2⟩ ⟨hmarks i hy.1, hy.2⟩
  exact hp.map (G.induceHomOfLE (sdiff_subset_sdiff_left (hprotect i))).toHom

end Paper2.HighTangle
