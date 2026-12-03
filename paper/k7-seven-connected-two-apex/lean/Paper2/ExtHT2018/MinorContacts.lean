module

public import Paper2.ExtHT2018.Subdivision

/-! Choosing and retaining the ends of the host edges in a minor model. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- The two ordered terminal values of an edge name the ends of the
same host edge. -/
structure MinorContacts (M : MinorModel F G) where
  terminal : ∀ ⦃u v⦄, F.Adj u v → V
  mem_bag : ∀ ⦃u v⦄ (h : F.Adj u v), terminal h ∈ M.bag u
  adj : ∀ ⦃u v⦄ (h : F.Adj u v), G.Adj (terminal h) (terminal h.symm)

theorem exists_minorContacts [Finite U] (M : MinorModel F G) : Nonempty (MinorContacts M) := by
  classical
  let num := Finite.equivFin U
  have hc (u v : U) (h : F.Adj u v) := M.contact h
  choose a ha b hb hab using hc
  let port {u v : U} (h : F.Adj u v) : V :=
    if num u < num v then a u v h else b v u h.symm
  refine ⟨⟨@port, ?_, ?_⟩⟩
  · intro u v h
    by_cases hlt : num u < num v
    · simpa [port, hlt] using ha u v h
    · simpa [port, hlt] using hb v u h.symm
  · intro u v h
    have hne : num u ≠ num v := num.injective.ne h.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simpa [port, hlt, not_lt_of_ge hlt.le] using hab u v h
    · simpa [port, hgt, not_lt_of_ge hgt.le] using (hab v u h.symm).symm

namespace MinorContacts

variable {M : MinorModel F G} (P : MinorContacts M)

def terminalSide (v : U) (A : Set V) : Set U :=
  {u | ∃ h : F.Adj v u, P.terminal h ∈ A}

theorem terminalSide_subset (v : U) (A : Set V) :
    P.terminalSide v A ⊆ F.neighborSet v :=
  fun _ ⟨h, _⟩ => h

/-- Split a bag along a connected bipartition and keep each of its marked
contacts on its assigned side. -/
theorem exists_split_minorModel (v : U) {A B : Set V}
    (hd : Disjoint A B) (hcover : A ∪ B = M.bag v)
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (hlink : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (ha : 2 ≤ (P.terminalSide v A).ncard) (hb : 2 ≤ (P.terminalSide v B).ncard) :
    ∃ (S : Split F v) (N : MinorModel S.graph G),
      S.first = P.terminalSide v A ∧ N.bag none = B ∧ N.bag (some v) = A ∧
        ∀ u, u ≠ v → N.bag (some u) = M.bag u := by
  classical
  have hsecond : F.neighborSet v \ P.terminalSide v A = P.terminalSide v B := by
    ext u
    constructor
    · rintro ⟨h, hn⟩
      have hm : P.terminal h ∈ A ∪ B := hcover.symm ▸ P.mem_bag h
      exact ⟨h, hm.resolve_left (fun he => hn ⟨h, he⟩)⟩
    · rintro ⟨h, hm⟩
      exact ⟨h, fun ⟨_, hl⟩ => (Set.disjoint_left.mp hd) hl hm⟩
  let S : Split F v := ⟨P.terminalSide v A, P.terminalSide_subset v A, ha, hsecond.symm ▸ hb⟩
  let bag : Option U → Set V
    | none => B
    | some u => if u = v then A else M.bag u
  have hbal (i : Option U) : bag i ⊆ M.bag (i.getD v) := by
    cases i with
    | none => exact fun _ h => hcover ▸ Or.inr h
    | some u =>
      by_cases hu : u = v
      · subst u
        intro x hx
        exact hcover ▸ Or.inl (by simpa [bag] using hx)
      · simp [bag, hu]
  have hconnect (i : Option U) : (G.induce (bag i)).Connected := by
    cases i with
    | none => exact hB
    | some u =>
      by_cases hu : u = v
      · subst u
        rw [show bag (some v) = A by simp [bag]]
        exact hA
      · rw [show bag (some u) = M.bag u by simp [bag, hu]]
        exact M.connected u
  have hdisj : Pairwise (fun i j => Disjoint (bag i) (bag j)) := by
    intro i j hij
    by_cases he : i.getD v = j.getD v
    · cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some y =>
          change v = y at he
          subst y
          simpa [bag] using hd.symm
      | some x =>
        cases j with
        | none =>
          change x = v at he
          subst x
          simpa [bag] using hd
        | some y =>
          change x = y at he
          exact (hij (congrArg some he)).elim
    · exact (M.disjoint he).mono (hbal i) (hbal j)
  have hterminal {a b : U} (h : F.Adj a b) : P.terminal h ∈ bag (S.endpoint a b) := by
    by_cases h₁ : a = v
    · subst a
      by_cases h₂ : b ∈ S.first
      · rw [S.endpoint_of_first h₂]
        obtain ⟨_, ht⟩ := h₂
        simpa [bag] using ht
      · have ht : P.terminal h ∈ A ∪ B := hcover.symm ▸ P.mem_bag h
        have hr := ht.resolve_left (fun hA' => h₂ ⟨h, hA'⟩)
        simpa [Split.endpoint, h₂, bag] using hr
    · simpa [S.endpoint_of_ne h₁, bag, h₁] using P.mem_bag h
  have hsplit : ∃ a ∈ bag (some v), ∃ b ∈ bag none, G.Adj a b := by
    simpa [bag] using hlink
  refine ⟨S, ⟨bag, hconnect, hdisj, ?_⟩, rfl, rfl, by simp [bag], ?_⟩
  · intro i j hij
    rcases hij with (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) | ⟨_, ⟨a,b,h,rfl,rfl⟩ | ⟨a,b,h,rfl,rfl⟩⟩
    · exact h.elim
    · exact hsplit
    · obtain ⟨a, ha, b, hb, he⟩ := hsplit
      exact ⟨b, hb, a, ha, he.symm⟩
    · exact ⟨P.terminal h, hterminal h, P.terminal h.symm, hterminal h.symm, P.adj h⟩
    · exact ⟨P.terminal h.symm, hterminal h.symm, P.terminal h, hterminal h, (P.adj h).symm⟩
  · intro u hu
    simp [bag,hu]

theorem exists_split_minor (v : U) {A B : Set V}
    (hd : Disjoint A B) (hcover : A ∪ B = M.bag v)
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    (hlink : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (ha : 2 ≤ (P.terminalSide v A).ncard) (hb : 2 ≤ (P.terminalSide v B).ncard) :
    ∃ S : Split F v, S.first = P.terminalSide v A ∧ IsMinor S.graph G := by
  obtain ⟨S,N,hS,_,_,_⟩ := P.exists_split_minorModel v hd hcover hA hB hlink ha hb
  exact ⟨S,hS,⟨N⟩⟩

end MinorContacts

end Paper2.Surfaces.HegdeThomas
