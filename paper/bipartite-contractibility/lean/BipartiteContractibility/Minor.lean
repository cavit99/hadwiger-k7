import BipartiteContractibility.Defs

namespace BipartiteContractibility

open SimpleGraph

universe u v w
variable {T : Type u} {V : Type v} {W : Type w}

/-- Lift a walk to the host, replacing each visit to a quotient vertex
by a walk through its connected preimage. -/
theorem MinorModel.liftWalk {Q : SimpleGraph W} {G : SimpleGraph V}
    (m : MinorModel Q G) {i j : W} (p : Q.Walk i j)
    {x y : V} (hx : x ∈ m.bag i) (hy : y ∈ m.bag j) :
    ∃ q : G.Walk x y, ∀ z ∈ q.support, ∃ k ∈ p.support, z ∈ m.bag k := by
  induction p generalizing x with
  | nil =>
    obtain ⟨q, hq⟩ := m.connected _ hx hy
    exact ⟨q, fun z hz => ⟨_, by simp, hq z hz⟩⟩
  | @cons i k j hik p ih =>
    obtain ⟨a, ha, b, hb, hab⟩ := m.adjacent hik
    obtain ⟨s, hs⟩ := m.connected _ hx ha
    obtain ⟨t, ht⟩ := ih hb hy
    refine ⟨s.append (Walk.cons hab t), fun z hz => ?_⟩
    rcases (Walk.mem_support_append_iff s _).mp hz with hz | hz
    · exact ⟨i, by simp, hs z hz⟩
    · simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨i, by simp, ha⟩
      · obtain ⟨k, hk, h⟩ := ht z hz
        exact ⟨k, by simp [hk], h⟩

def RootPreservingMinor.lift {H : SimpleGraph T} {G : SimpleGraph V} {Q : SimpleGraph W}
    {r : T ↪ V} {q : T ↪ W} (m : RootPreservingMinor G Q r q)
    (n : RootedModel H Q q) : RootedModel H G r where
  bag i := {x | ∃ k ∈ n.bag i, x ∈ m.bag k}
  nonempty i := ⟨r i, q i, n.root_mem i, m.root_mem i⟩
  root_mem i := ⟨q i, n.root_mem i, m.root_mem i⟩
  connected i := by
    rintro x y ⟨a, hai, hxa⟩ ⟨b, hbi, hyb⟩
    obtain ⟨p, hp⟩ := n.connected i hai hbi
    obtain ⟨p', hp'⟩ := m.toMinorModel.liftWalk p hxa hyb
    exact ⟨p', fun z hz => let ⟨k, hk, hzk⟩ := hp' z hz; ⟨k, hp k hk, hzk⟩⟩
  disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩
    have hab : a ≠ b := fun hab => Set.disjoint_left.mp (n.disjoint hij) ha (hab ▸ hb)
    exact Set.disjoint_left.mp (m.disjoint hab) hza hzb
  adjacent := by
    intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := n.adjacent hij
    obtain ⟨x, hx, y, hy, hxy⟩ := m.adjacent hab
    exact ⟨x, ⟨a, ha, hx⟩, y, ⟨b, hb, hy⟩, hxy⟩

/-- Map a walk across a vertex map that may identify the ends of an edge. -/
theorem walk_map_or_collapse {G : SimpleGraph V} {Q : SimpleGraph W} (f : V → W)
    {x y : V} (p : G.Walk x y) {C : Set V}
    (hp : ∀ z ∈ p.support, z ∈ C)
    (hf : ∀ ⦃a b⦄, a ∈ C → b ∈ C → G.Adj a b → f a = f b ∨ Q.Adj (f a) (f b)) :
    ∃ q : Q.Walk (f x) (f y), ∀ z ∈ q.support, ∃ a ∈ p.support, f a = z := by
  induction p with
  | @nil a => exact ⟨Walk.nil, fun z hz => ⟨a, by simp, by simpa [eq_comm] using hz⟩⟩
  | @cons a b c hab p ih =>
    obtain ⟨q, hq⟩ := ih (fun z hz => hp z (by simp [hz]))
    rcases hf (hp a (by simp)) (hp b (by simp [p.start_mem_support])) hab with h | h
    · refine ⟨q.copy h.symm rfl, fun z hz => ?_⟩
      obtain ⟨t, ht, htz⟩ := hq z (by simpa only [Walk.support_copy] using hz)
      exact ⟨t, by simp [ht], htz⟩
    · refine ⟨Walk.cons h q, fun z hz => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨t, ht, htz⟩ := hq z hz
        exact ⟨t, by simp [ht], htz⟩

end BipartiteContractibility
