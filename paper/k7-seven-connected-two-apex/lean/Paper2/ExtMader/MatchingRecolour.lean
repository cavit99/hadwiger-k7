module

public import Paper2.ExtMader.Kempe

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set

variable {V W : Type} {G : SimpleGraph V} {k : ℕ}

/-- Retain just the edges whose endpoints have one of the two given colours. -/
def twoColourGraph (c : G.Coloring (Fin k)) (i j : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ∈ ({i,j} : Set (Fin k)) ∧ c v ∈ ({i,j} : Set (Fin k))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem twoColourGraph_comm (c : G.Coloring (Fin k)) (i j : Fin k) :
    twoColourGraph c i j = twoColourGraph c j i := by
  ext u v
  simp only [twoColourGraph, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm (a := c u = i),
    or_comm (a := c v = i)]

theorem twoColourReachable_comm (c : G.Coloring (Fin k)) (x y : V) :
    (twoColourGraph c (c x) (c y)).Reachable x y ↔
      (twoColourGraph c (c y) (c x)).Reachable y x := by
  rw [twoColourGraph_comm c (c x) (c y)]
  exact ⟨Reachable.symm,Reachable.symm⟩

theorem in_palette_of_reachable (c : G.Coloring (Fin k)) {i j : Fin k} {x y : V}
    (hx : c x ∈ ({i,j} : Set (Fin k))) (h : (twoColourGraph c i j).Reachable x y) :
    c y ∈ ({i,j} : Set (Fin k)) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih e.2.2

set_option maxHeartbeats 500000 in
/-- A coarsening into classes of size at most two can be realised by Kempe
exchanges whenever no newly paired roots are joined by a two-colour walk. -/
theorem recolour_to_matching_partition (c : G.Coloring (Fin k)) (S : Set V) (f : V → W)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → f x = f y → f x = f z → z = x ∨ z = y)
    (hrefine : ∀ x ∈ S, ∀ y ∈ S, c x = c y → f x = f y)
    (hnoreach : ∀ x ∈ S, ∀ y ∈ S, f x = f y → c x ≠ c y →
      ¬ (twoColourGraph c (c x) (c y)).Reachable x y) :
    ∃ d : G.Coloring (Fin k), ∀ x ∈ S, ∀ y ∈ S, d x = d y ↔ f x = f y := by
  classical
  generalize hn : (c '' S).ncard = n
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hall : ∀ x ∈ S, ∀ y ∈ S, f x = f y → c x = c y
    · exact ⟨c,fun x hx y hy => ⟨hrefine x hx y hy,hall x hx y hy⟩⟩
    push Not at hall
    obtain ⟨x,hx,y,hy,hf,hne⟩ := hall
    let i := c x
    let j := c y
    have hxy : x ≠ y := fun he => hne (congrArg c he)
    have hi (z : V) (hz : z ∈ S) (hzi : c z = i) : z = x := by
      rcases hpair x hx y hy z hz hxy hf (hrefine x hx z hz hzi.symm) with he | he
      · exact he
      · exact (hne (he ▸ hzi).symm).elim
    have hj (z : V) (hz : z ∈ S) (hzj : c z = j) : z = y := by
      rcases hpair y hy x hx z hz hxy.symm hf.symm (hrefine y hy z hz hzj.symm) with he | he
      · exact he
      · exact (hne (he ▸ hzj)).elim
    let C : Set V := {z | (twoColourGraph c i j).Reachable x z}
    have hxC : x ∈ C := Reachable.rfl
    have hyC : y ∉ C := hnoreach x hx y hy hf hne
    have hC (z : V) (hz : z ∈ C) : c z ∈ ({i,j} : Set (Fin k)) :=
      in_palette_of_reachable c (Or.inl rfl) hz
    have hclosed : ∀ ⦃a b⦄, a ∈ C → b ∉ C → G.Adj a b →
        c a ∈ ({i,j} : Set (Fin k)) → c b ∉ ({i,j} : Set (Fin k)) := by
      intro a b ha hb he hpa hpb
      exact hb (ha.trans (show (twoColourGraph c i j).Adj a b from ⟨he,hpa,hpb⟩).reachable)
    let c' := swapOn c i j C hclosed
    have hsx : c' x = j := by
      rw [swapOn_of_mem c i j hclosed hxC]
      exact Equiv.swap_apply_left _ _
    have hs (z : V) (hz : z ∈ S) (hne : z ≠ x) : c' z = c z := by
      apply swapOn_of_notMem
      intro hzC
      rcases hC z hzC with h | h
      · exact hne (hi z hz h)
      · exact hyC (hj z hz h ▸ hzC)
    have hpal (z : V) (hz : c' z ∉ ({i,j} : Set (Fin k))) : c' z = c z := by
      by_cases hzC : z ∈ C
      · apply False.elim
        apply hz
        rw [swapOn_of_mem c i j hclosed hzC]
        rcases hC z hzC with h | h
        · exact Or.inr (h ▸ Equiv.swap_apply_left i j)
        · exact Or.inl (h ▸ Equiv.swap_apply_right i j)
      · exact swapOn_of_notMem c i j hclosed hzC
    have hcard : (c' '' S).ncard < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard (ht := Set.toFinite _)
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · rintro _ ⟨z,hz,rfl⟩
        by_cases hzx : z = x
        · exact ⟨y,hy,by rw [hzx,hsx]⟩
        · exact ⟨z,hz,(hs z hz hzx).symm⟩
      · intro h
        obtain ⟨z,hz,hze⟩ : i ∈ c' '' S := h.symm ▸ (show i ∈ c '' S from ⟨x,hx,rfl⟩)
        by_cases hzx : z = x
        · exact hne (by rw [hzx,hsx] at hze; exact hze.symm)
        · exact hzx (hi z hz ((hs z hz hzx).symm.trans hze))
    have hsame (a : V) (ha : a ∈ S) (he : c' a = j) : f a = f y := by
      by_cases hax : a = x
      · exact hax ▸ hf
      · exact hrefine a ha y hy ((hs a ha hax).symm.trans he)
    have hrefine' (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) (he : c' a = c' b) : f a = f b := by
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact congrArg f (hax.trans hbx.symm)
      · exact (hsame a ha (hax ▸ hsx)).trans (hsame b hb (he.symm.trans (hax ▸ hsx))).symm
      · exact (hsame a ha (he.trans (hbx ▸ hsx))).trans (hsame b hb (hbx ▸ hsx)).symm
      · exact hrefine a ha b hb ((hs a ha hax).symm.trans (he.trans (hs b hb hbx)))
    have hnoreach' (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) (he : f a = f b)
        (hne' : c' a ≠ c' b) : ¬ (twoColourGraph c' (c' a) (c' b)).Reachable a b := by
      have hsab (z : V) (hz : z ∈ S) (hzf : f z = f a) : z ≠ x ∧ z ≠ y := by
        have hza : f x = f a → False := by
          intro hxa
          have h₁ := hpair x hx y hy a ha hxy hf hxa
          have h₂ := hpair x hx y hy b hb hxy hf (hxa.trans he)
          have hcolors (v : V) : v = x ∨ v = y → c' v = j := fun hv => hv.elim
            (fun e => e ▸ hsx) (fun e => e ▸ hs y hy hxy.symm)
          exact hne' ((hcolors a h₁).trans (hcolors b h₂).symm)
        exact ⟨fun h => hza (h ▸ hzf), fun h => hza (hf.trans (h ▸ hzf))⟩
      obtain ⟨hax,hay⟩ := hsab a ha rfl
      obtain ⟨hbx,hby⟩ := hsab b hb he.symm
      rw [hs a ha hax, hs b hb hbx]
      have palette (z : V) (hz : c' z ∈ ({c a,c b} : Set (Fin k))) : c z ∈ ({c a,c b} : Set (Fin k)) := by
        have hn : c' z ∉ ({i,j} : Set (Fin k)) := by
          intro hp
          rcases hz with e | e <;> rcases hp with h | h
          · exact hax (hi a ha (e.symm.trans h))
          · exact hay (hj a ha (e.symm.trans h))
          · exact hbx (hi b hb (e.symm.trans h))
          · exact hby (hj b hb (e.symm.trans h))
        exact (hpal z hn) ▸ hz
      let inc : twoColourGraph c' (c a) (c b) →g twoColourGraph c (c a) (c b) :=
        ⟨id, fun {v w} hd => ⟨hd.1,palette v hd.2.1,palette w hd.2.2⟩⟩
      exact fun h => hnoreach a ha b hb he
        (fun e => hne' ((hs a ha hax).trans (e.trans (hs b hb hbx).symm))) (h.map inc)
    exact ih _ hcard c' hrefine' hnoreach' rfl

end Paper2.ExtMader
