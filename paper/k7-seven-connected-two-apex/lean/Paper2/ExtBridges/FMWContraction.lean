module

public import Paper2.HandoffLifting
public import GraphMinor.Crossing.DefsContract
import Paper2.RootedRings

public section

namespace Paper2.ExtBridges

open GraphMinor.Crossing Set SimpleGraph

variable {V W : Type} [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W}

/-- The vertex map for the contraction that removes `u` and keeps `v`. -/
def contractVertex (u v z : V) : V :=
  if z = u then v else z

@[simp] theorem contractVertex_self (u v : V) : contractVertex u v u = v := by
  simp [contractVertex]

@[simp] theorem contractVertex_of_ne {u v z : V} (h : z ≠ u) :
    contractVertex u v z = z := by
  simp [contractVertex, h]

theorem contractVertex_ne_removed {u v : V} (huv : u ≠ v) (z : V) :
    contractVertex u v z ≠ u := by
  by_cases h : z = u
  · subst z
    rw [contractVertex_self]
    exact huv.symm
  · rwa [contractVertex_of_ne h]

private theorem contractAdj_iff {u v a b : V} (huv : u ≠ v) :
    (contractGraph G u v).Adj a b ↔ a ≠ b ∧
      ∃ x y, G.Adj x y ∧ contractVertex u v x = a ∧ contractVertex u v y = b := by
  constructor
  · rintro ⟨hne, ha, hb, h | ⟨he, h⟩ | ⟨he, h⟩⟩
    · exact ⟨hne, a, b, h, contractVertex_of_ne ha, contractVertex_of_ne hb⟩
    · exact ⟨hne, u, b, h, (contractVertex_self u v).trans he.symm, contractVertex_of_ne hb⟩
    · exact ⟨hne, a, u, h.symm, contractVertex_of_ne ha, (contractVertex_self u v).trans he.symm⟩
  · rintro ⟨hne, x, y, h, rfl, rfl⟩
    refine ⟨hne, contractVertex_ne_removed huv x, contractVertex_ne_removed huv y, ?_⟩
    by_cases hx : x = u <;> by_cases hy : y = u
    · exact False.elim (h.ne (hx.trans hy.symm))
    · exact Or.inr (Or.inl ⟨by simp [hx], by simpa [hx, hy] using h⟩)
    · exact Or.inr (Or.inr ⟨by simp [hy], by simpa [hx, hy] using h.symm⟩)
    · exact Or.inl (by simpa [hx, hy] using h)

/-- Project a walk to the contracted graph, omitting a step when its two ends
have the same image. -/
def contractWalk {u v : V} (huv : u ≠ v) :
    ∀ {a b : V}, G.Walk a b →
      (contractGraph G u v).Walk (contractVertex u v a) (contractVertex u v b)
  | _, _, .nil => .nil
  | a, _, @Walk.cons _ _ _ c _ h rest =>
    if heq : contractVertex u v a = contractVertex u v c then
      (contractWalk huv rest).copy heq.symm rfl
    else
      .cons ((contractAdj_iff huv).mpr ⟨heq, a, c, h, rfl, rfl⟩) (contractWalk huv rest)

theorem mem_support_contractWalk {u v : V} (huv : u ≠ v) {a b : V}
    (p : G.Walk a b) (z : V) :
    z ∈ (contractWalk huv p).support ↔ ∃ y ∈ p.support, contractVertex u v y = z := by
  induction p with
  | nil => simp [contractWalk, eq_comm]
  | @cons a c b h rest ih =>
    dsimp [contractWalk]
    split_ifs with heq
    · rw [Walk.support_copy, ih]
      simp only [List.mem_cons]
      refine ⟨fun ⟨y, hy, hz⟩ => ⟨y, Or.inr hy, hz⟩, ?_⟩
      rintro ⟨y, rfl | hy, hz⟩
      · exact ⟨c, rest.start_mem_support, heq.symm.trans hz⟩
      · exact ⟨y, hy, hz⟩
    · rw [Walk.support_cons, List.mem_cons, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | ⟨y, hy, hz⟩)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr hy, hz⟩
      · rintro ⟨y, rfl | hy, hz⟩
        · exact Or.inl hz.symm
        · exact Or.inr ⟨y, hy, hz⟩

private theorem connected_contraction_fibre {u v a : V} (huv : G.Adj u v) (ha : a ≠ u) :
    (G.induce {z | contractVertex u v z = a}).Connected := by
  by_cases h : a = v
  · subst a
    have he : {z | contractVertex u v z = v} = {z | z ∈ huv.toWalk.support} := by
      ext z
      by_cases hz : z = u <;> simp [hz, contractVertex, Adj.toWalk]
    rw [he]
    exact huv.toWalk.connected_induce_support
  · have he : {z | contractVertex u v z = a} = {z | z ∈ (Walk.nil : G.Walk a a).support} := by
      ext z
      by_cases hz : z = u
      · simp [hz, contractVertex, Ne.symm h, Ne.symm ha]
      · simp [hz, contractVertex]
    rw [he]
    exact (Walk.nil : G.Walk a a).connected_induce_support

private def contractionModel {u v : V} (huv : G.Adj u v) :
    MinorModel ((contractGraph G u v).induce ({u} : Set V)ᶜ) G where
  bag a := {z | contractVertex u v z = a.val}
  connected a := connected_contraction_fibre huv a.property
  disjoint a b hab := by
    refine disjoint_left.mpr (fun z (ha : contractVertex u v z = a.val)
      (hb : contractVertex u v z = b.val) => ?_)
    exact hab (Subtype.ext (ha.symm.trans hb))
  contact {a b} hadd := by
    have h : (contractGraph G u v).Adj a.val b.val := hadd
    obtain ⟨_, x, y, hxy, hx, hy⟩ := (contractAdj_iff huv.ne).mp h
    exact ⟨x, hx, y, hy, hxy⟩

/-- Lift a minor model of a contraction while retaining the specified
root in each branch set. The isolated, deleted vertex belongs to no bag,
since each bag contains the image of its root. -/
theorem liftRootedContract {u v : V} (huv : G.Adj u v)
    (N : MinorModel H (contractGraph G u v)) (r : W → V)
    (hr : ∀ i, contractVertex u v (r i) ∈ N.bag i) :
    ∃ M : MinorModel H G, ∀ i, r i ∈ M.bag i := by
  have hA : ∀ i, N.bag i ⊆ ({u} : Set V)ᶜ := by
    intro i z hz
    change z ≠ u
    intro he
    subst z
    obtain ⟨p⟩ := (N.connected i).preconnected ⟨u, hz⟩
      ⟨contractVertex u v (r i), hr i⟩
    have hne : (⟨u, hz⟩ : ↥(N.bag i)) ≠ ⟨contractVertex u v (r i), hr i⟩ :=
      fun h => contractVertex_ne_removed huv.ne _ (congrArg Subtype.val h).symm
    obtain ⟨b, h, _, _⟩ := p.exists_eq_cons_of_ne hne
    have hadd : (contractGraph G u v).Adj u b.val := h
    exact hadd.2.1 rfl
  refine ⟨(N.induceHost _ hA).comp (contractionModel huv), fun i => ?_⟩
  exact ⟨⟨contractVertex u v (r i), hA i (hr i)⟩, hr i, rfl⟩

end Paper2.ExtBridges
