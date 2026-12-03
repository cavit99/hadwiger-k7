module

public import Paper2.Surfaces.GraphArguments

/-! The four-connectivity argument for a triangular lattice quotient with
chordless six-cycle links. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

/-- Consecutive positions on a link of length six. -/
def LinkAdj (i j : Fin 6) : Prop := i + 1 = j ∨ j + 1 = i

private instance : DecidableRel LinkAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private theorem six_cycle_separator (colour : Fin 6 → Fin 3)
    (h0 : ∃ i, colour i = 0) (h1 : ∃ i, colour i = 1)
    (hsep : ∀ i j, colour i = 0 → colour j = 1 → ¬ LinkAdj i j) :
    ∃ i j, colour i = 2 ∧ colour j = 2 ∧ i ≠ j ∧ ¬ LinkAdj i j :=
  (show ∀ c : Fin 6 → Fin 3, (∃ i, c i = 0) → (∃ i, c i = 1) →
    (∀ i j, c i = 0 → c j = 1 → ¬ LinkAdj i j) →
    ∃ i j, c i = 2 ∧ c j = 2 ∧ i ≠ j ∧ ¬ LinkAdj i j by decide) colour h0 h1 hsep

private theorem separation_has_separator {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : Disjoint A B) (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    (A ∪ B)ᶜ.Nonempty := by
  by_contra hn
  have hc : ∀ v, v ∈ A ∨ v ∈ B := fun v =>
    not_not.mp (fun h => hn ⟨v, h⟩)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨p⟩ := hconn.preconnected a b
  have stays {x y : V} (w : G.Walk x y) (hx : x ∈ A) : y ∈ A := by
    induction w with
    | nil => exact hx
    | @cons v w z h _ ih =>
      rcases hc w with hw | hw
      · exact ih hw
      · exact (hsep v hx w hw h).elim
  exact Set.disjoint_left.mp hd (stays p ha) hb

/-- The connectivity step for the Klein mesh. Every minimal separator must
split the cyclic link of each of its vertices. A separator of size at most
three would therefore consist of three pairwise adjacent vertices whose
two other vertices are nonconsecutive in each link. -/
theorem fourConnected_of_chordless_six_links {V : Type} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hOrder : 4 < order V)
    (links : ∀ v, ∃ c : Fin 6 ≃ G.neighborSet v,
      ∀ i j, G.Adj (c i).val (c j).val ↔ LinkAdj i j) : IsKConnected 4 G := by
  classical
  refine ⟨hOrder, ?_⟩
  intro A B hA hB hd hsep
  by_contra hLarge
  let Sep (n : ℕ) := ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧ (A ∪ B)ᶜ.ncard = n
  have existsSep : ∃ n, Sep n := ⟨_, A, B, hA, hB, hd, hsep, rfl⟩
  obtain ⟨L, R, hL, hR, hLR, hNo, hmin⟩ := Nat.find_spec existsSep
  let S := (L ∪ R)ᶜ
  have small : S.ncard ≤ 3 := by
    have hle := Nat.find_min' existsSep (show Sep (A ∪ B)ᶜ.ncard from ⟨A, B, hA, hB, hd, hsep, rfl⟩)
    change S.ncard = _ at hmin
    omega
  have both {s : V} (hs : s ∈ S) :
      (∃ l ∈ L, G.Adj s l) ∧ (∃ r ∈ R, G.Adj s r) := by
    have hleft : s ∉ L := fun h => hs (Or.inl h)
    have hright : s ∉ R := fun h => hs (Or.inr h)
    have hsmaller : (S \ {s}).ncard < Nat.find existsSep := by
      rw [← hmin]
      exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨Set.sdiff_subset, fun h =>
        (show s ∉ S \ {s} from fun hh => hh.2 rfl) (h.symm ▸ hs)⟩)
    constructor
    · by_contra hn
      have hd' : Disjoint L (insert s R) := by
        refine Set.disjoint_left.2 ?_
        rintro u hu (rfl | hv)
        · exact hleft hu
        · exact Set.disjoint_left.mp hLR hu hv
      have hno' : ∀ l ∈ L, ∀ r ∈ insert s R, ¬ G.Adj l r := by
        rintro l hl r (rfl | hr) h
        · exact hn ⟨l, hl, h.symm⟩
        · exact hNo l hl r hr h
      have eqS : (L ∪ insert s R)ᶜ = S \ {s} := by
        ext x
        simp only [S, mem_compl_iff, mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        tauto
      have hex := Nat.find_min' existsSep (show Sep (S \ {s}).ncard from
        ⟨L, insert s R, hL, insert_nonempty _ _, hd', hno', congrArg Set.ncard eqS⟩)
      exact (not_lt_of_ge hex) hsmaller
    · by_contra hn
      have hd' : Disjoint (insert s L) R := by
        refine Set.disjoint_left.2 ?_
        rintro u (rfl | hu) hv
        · exact hright hv
        · exact Set.disjoint_left.mp hLR hu hv
      have hno' : ∀ l ∈ insert s L, ∀ r ∈ R, ¬ G.Adj l r := by
        rintro l (rfl | hl) r hr h
        · exact hn ⟨r, hr, h⟩
        · exact hNo l hl r hr h
      have eqS : (insert s L ∪ R)ᶜ = S \ {s} := by
        ext x
        simp only [S, mem_compl_iff, mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        tauto
      have hex := Nat.find_min' existsSep (show Sep (S \ {s}).ncard from
        ⟨insert s L, R, insert_nonempty _ _, hR, hd', hno', congrArg Set.ncard eqS⟩)
      exact (not_lt_of_ge hex) hsmaller
  have split {s : V} (hs : s ∈ S) : ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
      G.Adj s x ∧ G.Adj s y ∧ ¬ G.Adj x y := by
    obtain ⟨c, hc⟩ := links s
    let colour (i : Fin 6) : Fin 3 :=
      if (c i).val ∈ L then 0 else if (c i).val ∈ R then 1 else 2
    have left (i : Fin 6) : colour i = 0 ↔ (c i).val ∈ L := by
      by_cases h : (c i).val ∈ L <;> by_cases h' : (c i).val ∈ R <;> simp [colour, h, h']
    have right (i : Fin 6) : colour i = 1 ↔ (c i).val ∈ R := by
      by_cases h : (c i).val ∈ L
      · have h' : (c i).val ∉ R := fun hr => Set.disjoint_left.mp hLR h hr
        simp [colour, h, h']
      · by_cases h' : (c i).val ∈ R <;> simp [colour, h, h']
    have removed (i : Fin 6) : colour i = 2 ↔ (c i).val ∈ S := by
      by_cases h : (c i).val ∈ L <;> by_cases h' : (c i).val ∈ R <;> simp [colour, S, h, h']
    obtain ⟨⟨l, hl, hsl⟩, ⟨r, hr, hsr⟩⟩ := both hs
    obtain ⟨i, hi⟩ := c.surjective ⟨l, hsl⟩
    obtain ⟨j, hj⟩ := c.surjective ⟨r, hsr⟩
    have h0 : ∃ i, colour i = 0 := ⟨i, (left i).2 (hi.symm ▸ hl)⟩
    have h1 : ∃ j, colour j = 1 := ⟨j, (right j).2 (hj.symm ▸ hr)⟩
    obtain ⟨x, y, hx, hy, hxy, hnon⟩ := six_cycle_separator colour h0 h1
      (fun i j hi hj hadj => hNo _ ((left i).1 hi) _ ((right j).1 hj) ((hc i j).2 hadj))
    refine ⟨(c x).val, (c y).val, (removed x).1 hx, (removed y).1 hy,
      fun h => hxy (c.injective (Subtype.ext h)), (c x).property, (c y).property, ?_⟩
    exact fun h => hnon ((hc x y).1 h)
  obtain ⟨s, hs⟩ := separation_has_separator hconn hL hR hLR hNo
  obtain ⟨x, y, hx, hy, hxy, hsx, hsy, hnxy⟩ := split hs
  have hS : ({s, x, y} : Set V) = S := by
    apply Set.eq_of_subset_of_ncard_le (ht := S.toFinite)
    · rintro z (rfl | rfl | hz)
      · exact hs
      · exact hx
      · exact (Set.mem_singleton_iff.mp hz).symm ▸ hy
    have hsx' := hsx.ne
    have hsy' := hsy.ne
    simpa [Set.ncard_insert_of_notMem, hsx', hsy', hxy] using small
  obtain ⟨p, q, hp, hq, hpq, hxp, hxq, _⟩ := split hx
  rw [← hS] at hp hq
  rcases hp with rfl | rfl | hp <;> rcases hq with rfl | rfl | hq
  all_goals first
    | exact hpq rfl
    | exact hxp.ne rfl
    | exact hxq.ne rfl
    | exact hnxy (hp ▸ hxp)
    | exact hnxy (hq ▸ hxq)

end Paper2.Surfaces
