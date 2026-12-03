import BipartiteContractibility.Defs
import BipartiteContractibility.MatchingCover

namespace BipartiteContractibility

open SimpleGraph

variable {T V : Type*} {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}

private theorem short_walk {u v : V} (p : G.Walk u v) (hne : u ≠ v)
    (hlen : p.length ≤ 3) :
    G.Adj u v ∨
    (∃ x ∈ p.support, G.Adj u x ∧ G.Adj x v) ∨
    (∃ x ∈ p.support, ∃ y ∈ p.support, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v) := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons u x v hux p =>
    cases p with
    | nil => exact Or.inl hux
    | @cons x y v hxy p =>
      cases p with
      | nil => exact Or.inr (Or.inl ⟨x, by simp, hux, hxy⟩)
      | @cons y z v hyz p =>
        cases p with
        | nil => exact Or.inr (Or.inr ⟨x, by simp, y, by simp, hux, hxy, hyz⟩)
        | cons h p => simp at hlen

/-- Endpoint labels suffice for the short-path theorem. First use the
monochromatic walks to the roots. A matching of the remaining alternating
path interiors then supplies the additional pairs for the branch sets. -/
private theorem radius_two_of_labels [Finite V] (side : T → Bool)
    (cross : Bipartition H side) (f : V → T) (hf : ∀ i, f (r i) = i)
    (paths : ∀ ⦃i j⦄, H.Adj i j → ∃ p : G.Walk (r i) (r j),
      p.length ≤ 3 ∧ ∀ x ∈ p.support, f x = i ∨ f x = j) :
    ∃ model : RootedModel H G r, ∀ i, IntrinsicRadiusLE G (model.bag i) (r i) 2 := by
  classical
  let initial (i : T) : Set V := {v | f v = i ∧
    (v = r i ∨ G.Adj (r i) v ∨ ∃ u, f u = i ∧ G.Adj (r i) u ∧ G.Adj u v)}
  have label {i : T} {v : V} (h : v ∈ initial i) : f v = i := h.1
  have init_root (i : T) : r i ∈ initial i := ⟨hf i, Or.inl rfl⟩
  have init_one {i : T} {x : V} (h : f x = i) (e : G.Adj (r i) x) :
      x ∈ initial i := ⟨h, Or.inr (Or.inl e)⟩
  have init_two {i : T} {x y : V} (hx : f x = i) (hy : f y = i)
      (e : G.Adj (r i) x) (d : G.Adj x y) : y ∈ initial i :=
    ⟨hy, Or.inr (Or.inr ⟨x, hx, e, d⟩)⟩
  let PairOK (x y : V) := x ∉ initial (f x) ∧ y ∉ initial (f y) ∧
    side (f x) ≠ side (f y) ∧ G.Adj x y ∧ G.Adj (r (f x)) y ∧ G.Adj (r (f y)) x
  let J : SimpleGraph V := {
    Adj := PairOK
    symm := by
      rintro x y ⟨hx, hy, hc, hxy, hleft, hright⟩
      exact ⟨hy, hx, hc.symm, hxy.symm, hright, hleft⟩
    loopless := by
      intro x hx
      exact hx.2.2.1 rfl }
  obtain ⟨C, cover, m, m_inj, m_spec⟩ :=
    exists_matched_cover J (side ∘ f) (by intro x y h; exact h.2.2.1)
  let bag (i : T) : Set V := initial i ∪
    {v | ∃ x : {x // x ∈ C}, f x = i ∧ (v = x ∨ v = m x)}
  have root_mem (i : T) : r i ∈ bag i := Or.inl (init_root i)
  have matched_mem (x : {x // x ∈ C}) : (x : V) ∈ bag (f x) :=
    Or.inr ⟨x, rfl, Or.inl rfl⟩
  have paired_outside {v : V} (x : {x // x ∈ C}) (hv : v = x ∨ v = m x) :
      ∀ i, v ∉ initial i := by
    intro i hi
    have hi' : v ∈ initial (f v) := (label hi).symm ▸ hi
    have hx := (m_spec x).2
    rcases hv with h | h <;> subst v
    · exact hx.1 hi'
    · exact hx.2.1 hi'
  have pair_unique {v : V} {x y : {x // x ∈ C}}
      (hx : v = x ∨ v = m x) (hy : v = y ∨ v = m y) : x = y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Subtype.ext (hx.symm.trans hy)
    · exact False.elim ((m_spec y).1 (hx.symm.trans hy ▸ x.property))
    · exact False.elim ((m_spec x).1 (hy.symm.trans hx ▸ y.property))
    · exact m_inj (hx.symm.trans hy)
  have disjoint : Pairwise fun i j => Disjoint (bag i) (bag j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro v hi hj
    rcases hi with hi | ⟨x, hxi, hvx⟩ <;> rcases hj with hj | ⟨y, hyj, hvy⟩
    · exact hij ((label hi).symm.trans (label hj))
    · exact paired_outside y hvy i hi
    · exact paired_outside x hvx j hj
    · have h := pair_unique hvx hvy
      exact hij (hxi.symm.trans (h ▸ hyj))
  have radius (i : T) : IntrinsicRadiusLE G (bag i) (r i) 2 := by
    intro v hv
    rcases hv with h | ⟨x, hxi, hv⟩
    · have hv : v ∈ bag i := Or.inl h
      rcases h.2 with h | h | ⟨u, hu, e, d⟩
      · subst v
        exact ⟨.nil, by simp, by simpa using root_mem i⟩
      · refine ⟨h.toWalk, by simp [Adj.toWalk], ?_⟩
        intro z hz
        simp [Adj.toWalk] at hz
        rcases hz with rfl | rfl
        · exact root_mem i
        · exact hv
      · refine ⟨.cons e (.cons d .nil), by simp [Adj.toWalk], ?_⟩
        intro z hz
        simp at hz
        rcases hz with rfl | rfl | rfl
        · exact root_mem i
        · exact Or.inl (init_one hu e)
        · exact hv
    · have hmate : m x ∈ bag i := Or.inr ⟨x, hxi, Or.inr rfl⟩
      have hmember : (x : V) ∈ bag i := Or.inr ⟨x, hxi, Or.inl rfl⟩
      obtain ⟨_, _, _, edge, head, _⟩ := (m_spec x).2
      have head' : G.Adj (r i) (m x) := hxi ▸ head
      rcases hv with rfl | rfl
      · refine ⟨.cons head' (.cons edge.symm .nil), by simp [Adj.toWalk], ?_⟩
        intro z hz
        simp at hz
        rcases hz with rfl | rfl | rfl
        · exact root_mem i
        · exact hmate
        · exact hmember
      · refine ⟨head'.toWalk, by simp [Adj.toWalk], ?_⟩
        intro z hz
        simp [Adj.toWalk] at hz
        rcases hz with rfl | rfl
        · exact root_mem i
        · exact hmate
  refine ⟨{
    bag := bag
    nonempty := fun i => ⟨r i, root_mem i⟩
    connected := fun i => (radius i).connected
    disjoint := disjoint
    adjacent := ?_
    root_mem := root_mem }, radius⟩
  intro i j hij
  obtain ⟨p, hlen, colours⟩ := paths hij
  have hne : r i ≠ r j := fun h => hij.ne (r.injective h)
  rcases short_walk p hne hlen with edge | ⟨x, hx, hleft, hright⟩ |
      ⟨x, hx, y, hy, hleft, hmid, hright⟩
  · exact ⟨r i, root_mem i, r j, root_mem j, edge⟩
  · rcases colours x hx with hxi | hxj
    · exact ⟨x, Or.inl (init_one hxi hleft), r j, root_mem j, hright⟩
    · exact ⟨r i, root_mem i, x, Or.inl (init_one hxj hright.symm), hleft⟩
  · rcases colours x hx with hxi | hxj <;> rcases colours y hy with hyi | hyj
    · exact ⟨y, Or.inl (init_two hxi hyi hleft hmid), r j, root_mem j, hright⟩
    · exact ⟨x, Or.inl (init_one hxi hleft), y, Or.inl (init_one hyj hright.symm), hmid⟩
    · by_cases hx : x ∈ initial j
      · exact ⟨r i, root_mem i, x, Or.inl hx, hleft⟩
      by_cases hy : y ∈ initial i
      · exact ⟨y, Or.inl hy, r j, root_mem j, hright⟩
      have edge : J.Adj x y := by
        refine ⟨by simpa [hxj] using hx, by simpa [hyi] using hy, ?_, hmid, ?_, ?_⟩
        · simpa [hxj, hyi] using (cross hij).symm
        · simpa [hxj] using hright.symm
        · simpa [hyi] using hleft
      rcases cover edge with hxc | hyc
      · exact ⟨r i, root_mem i, x, hxj ▸ matched_mem ⟨x, hxc⟩, hleft⟩
      · exact ⟨y, hyi ▸ matched_mem ⟨y, hyc⟩, r j, root_mem j, hright⟩
    · exact ⟨r i, root_mem i, x, Or.inl (init_two hyj hxj hright.symm hmid.symm), hleft⟩

/-- Theorem 3.1, upper bound. Every scheme with paths of length at most three
for a bipartite graph has a rooted model of intrinsic radius at most two. -/
theorem bipartite_radius_two [Finite V] (side : T → Bool) (cross : Bipartition H side)
    (s : Scheme H G r) (short : ∀ ⦃i j⦄ (h : H.Adj i j), (s.path h).length ≤ 3) :
    ∃ model : RootedModel H G r, ∀ i, IntrinsicRadiusLE G (model.bag i) (r i) 2 := by
  classical
  rcases isEmpty_or_nonempty T with empty | nonempty
  · exact ⟨{
      bag := fun i => (empty.false i).elim
      nonempty := fun i => (empty.false i).elim
      connected := fun i => (empty.false i).elim
      disjoint := fun i _ _ => (empty.false i).elim
      adjacent := fun {i _} _ => (empty.false i).elim
      root_mem := fun i => (empty.false i).elim }, fun i => (empty.false i).elim⟩
  obtain ⟨labels, root_label, path_label⟩ := s.exists_colourOn
  let Used (x : V) := x ∈ Set.range r ∨
    ∃ (i j : T) (h : H.Adj i j), x ∈ (s.path h).support
  let f (x : V) : T := if hx : Used x then labels ⟨x, hx⟩ else Classical.choice nonempty
  refine radius_two_of_labels side cross f (fun i => ?_) ?_
  · have hr : Used (r i) := Or.inl ⟨i, rfl⟩
    simpa only [f, dif_pos hr] using root_label i
  · intro i j h
    refine ⟨s.path h, short h, fun x hx => ?_⟩
    have hu : Used x := Or.inr ⟨i, j, h, hx⟩
    simpa only [f, dif_pos hu] using path_label i j h x hx

end BipartiteContractibility
