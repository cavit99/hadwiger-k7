import BipartiteContractibility.Shore
import BipartiteContractibility.ShoreCard
import BipartiteContractibility.Minor
import Mathlib.Data.Fintype.BigOperators

/-! Simultaneous contraction of projection components (Lemma 2.2). -/

namespace BipartiteContractibility

open SimpleGraph
open scoped BigOperators

universe u v
variable {T : Type u} {V : Type v} {H : SimpleGraph T} {G : SimpleGraph V}
  {r : T ↪ V} {c : EndpointColouring H G r} {s : T → Bool}

namespace Projection

variable (P : Projection c s) (X : Set (Labels c s))

abbrev Component (a : LeftShore s) := Quotient ((P.graph a).componentSetoid X)

abbrev LeftVertex := Σ a : LeftShore s, P.Component X a
abbrev Survivor := RightShore s ⊕ {x : Labels c s // x ∉ X}
abbrev Vertex := P.LeftVertex X ⊕ Survivor X

def componentOf (a : LeftShore s) (i : ColourClass c a.val) : P.Component X a :=
  Quotient.mk _ i

theorem componentOf_eq {a : LeftShore s} {i j : ColourClass c a.val} :
    P.componentOf X a i = P.componentOf X a j ↔ (P.graph a).Reach X i j :=
  Quotient.eq

def survivorVertex : Survivor X → V
  | .inl b => r b.val
  | .inr x => x.val.val

theorem survivorVertex_side (y : Survivor X) : s (c.colour (survivorVertex X y)) = true := by
  cases y with
  | inl b => simpa [survivorVertex, c.root_colour] using b.property
  | inr x => exact x.val.property.1

theorem survivorVertex_injective : Function.Injective (survivorVertex X) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext (r.injective h))
    | inr b => exact (b.val.property.2 ⟨a.val, h⟩).elim
  | inr a =>
    cases b with
    | inl b => exact (a.val.property.2 ⟨b.val, h.symm⟩).elim
    | inr b => exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))

def colour : P.Vertex X → T
  | .inl K => K.1.val
  | .inr y => c.colour (survivorVertex X y)

def leftImage (a : LeftShore s) (i : ColourClass c a.val) : P.Vertex X :=
  .inl ⟨a, P.componentOf X a i⟩

def crossAdj (K : P.LeftVertex X) (y : Survivor X) : Prop :=
  ∃ i : ColourClass c K.1.val, P.componentOf X K.1 i = K.2 ∧
    G.Adj i.val (survivorVertex X y)

def quotient : SimpleGraph (P.Vertex X) where
  Adj
    | .inl a, .inr b => P.crossAdj X a b
    | .inr b, .inl a => P.crossAdj X a b
    | _, _ => False
  symm := by intro x y h; cases x <;> cases y <;> exact h
  loopless := by intro x h; cases x <;> exact h

theorem quotient_adj (a : LeftShore s) (i : ColourClass c a.val) (y : Survivor X)
    (h : G.Adj i.val (survivorVertex X y)) :
    (P.quotient X).Adj (P.leftImage X a i) (.inr y) :=
  ⟨i, rfl, h⟩

noncomputable def rootImage (t : T) : P.Vertex X :=
  if ht : s t = false then P.leftImage X ⟨t, ht⟩ (colourRoot c t)
  else .inr (.inl ⟨t, Bool.eq_true_of_not_eq_false ht⟩)

theorem rootImage_left (a : LeftShore s) :
    P.rootImage X a.val = P.leftImage X a (colourRoot c a.val) := by
  simp [rootImage, a.property]

theorem rootImage_right (b : RightShore s) :
    P.rootImage X b.val = .inr (.inl b) := by
  simp [rootImage, b.property]

theorem rootImage_colour (t : T) : P.colour X (P.rootImage X t) = t := by
  by_cases ht : s t = false
  · rw [P.rootImage_left X ⟨t, ht⟩]
    rfl
  · rw [P.rootImage_right X ⟨t, Bool.eq_true_of_not_eq_false ht⟩]
    exact c.root_colour t

noncomputable def roots : T ↪ P.Vertex X :=
  ⟨P.rootImage X, fun {_ _} h => (P.rootImage_colour X _).symm.trans
    ((congrArg (P.colour X) h).trans (P.rootImage_colour X _))⟩

variable (F : LeftShore s → Set (Labels c s))

def leftBag (K : P.LeftVertex X) : Set V :=
  {z | (∃ i : ColourClass c K.1.val, P.componentOf X K.1 i = K.2 ∧ i.val = z) ∨
    ∃ x ∈ F K.1, x.val = z ∧ ∃ i j : ColourClass c K.1.val,
      (P.graph K.1).ends x = some (i, j) ∧ P.componentOf X K.1 i = K.2}

def bag : P.Vertex X → Set V
  | .inl K => P.leftBag X F K
  | .inr y => {survivorVertex X y}

theorem leftBag_vertex (K : P.LeftVertex X) (i : ColourClass c K.1.val)
    (hi : P.componentOf X K.1 i = K.2) :
    i.val ∈ P.leftBag X F K :=
  Or.inl ⟨i, hi, rfl⟩

private theorem liftReach (hF : ∀ a, F a ⊆ X)
    {a : LeftShore s} {i j : ColourClass c a.val} (h : (P.graph a).Reach (F a) i j) :
    ∀ K : P.Component X a, P.componentOf X a i = K →
      ∃ p : G.Walk i.val j.val, ∀ z ∈ p.support, z ∈ P.leftBag X F ⟨a, K⟩ := by
  induction h with
  | rel i j h =>
    intro K hi
    obtain ⟨x, hx, he | he⟩ := h
    all_goals
      have hj : P.componentOf X a j = K := ((P.componentOf_eq X).2
        (.rel i j ⟨x, hF a hx, by tauto⟩)).symm.trans hi
      obtain ⟨hu, hv⟩ := P.lift_edge a x _ _ he
    · refine ⟨Walk.cons hu (Walk.cons hv Walk.nil), ?_⟩
      intro z hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact P.leftBag_vertex X F ⟨a, K⟩ i hi
      · exact Or.inr ⟨x, hx, rfl, i, j, he, hi⟩
      · exact P.leftBag_vertex X F ⟨a, K⟩ j hj
    · refine ⟨Walk.cons hv.symm (Walk.cons hu.symm Walk.nil), ?_⟩
      intro z hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact P.leftBag_vertex X F ⟨a, K⟩ i hi
      · exact Or.inr ⟨x, hx, rfl, j, i, he, hj⟩
      · exact P.leftBag_vertex X F ⟨a, K⟩ j hj
  | refl i =>
    intro K hi
    exact ⟨Walk.nil, fun z hz => by simpa using
      (Walk.mem_support_nil_iff.mp hz).symm ▸ P.leftBag_vertex X F ⟨a, K⟩ i hi⟩
  | symm j i h ih =>
    intro K hi
    have hj := ((P.componentOf_eq X).2 ((P.graph a).reach_mono (hF a) h)).trans hi
    obtain ⟨p, hp⟩ := ih K hj
    exact ⟨p.reverse, fun z hz => hp z (by simpa using hz)⟩
  | trans i j k h _ ih₁ ih₂ =>
    intro K hi
    have hj := ((P.componentOf_eq X).2 ((P.graph a).reach_mono (hF a) h)).symm.trans hi
    obtain ⟨p, hp⟩ := ih₁ K hi
    obtain ⟨q, hq⟩ := ih₂ K hj
    exact ⟨p.append q, fun z hz => ((Walk.mem_support_append_iff p q).mp hz).elim (hp z) (hq z)⟩

private theorem leftBag_connected (hF : ∀ a, F a ⊆ X)
    (hSpan : ∀ a, (P.graph a).Spans (F a) X) (K : P.LeftVertex X) :
    ConnectedIn G (P.leftBag X F K) := by
  obtain ⟨a, K⟩ := K
  obtain ⟨i, hi⟩ := Quotient.exists_rep K
  apply ConnectedIn.of_root (r := i.val)
  intro z hz
  rcases hz with ⟨j, hj, rfl⟩ | ⟨x, hx, rfl, j, k, he, hj⟩
  · exact P.liftReach X F hF (hSpan a ((P.componentOf_eq X).1 (hi.trans hj.symm))) K hi
  · have h := (P.lift_edge a x j k he).1
    obtain ⟨p, hp⟩ := P.liftReach X F hF
      (hSpan a ((P.componentOf_eq X).1 (hi.trans hj.symm))) K hi
    refine ⟨p.append (Walk.cons h Walk.nil), ?_⟩
    intro v hv
    rcases (Walk.mem_support_append_iff p _).mp hv with hv | hv
    · exact hp v hv
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact P.leftBag_vertex X F ⟨a, K⟩ j hj
      · exact Or.inr ⟨x, hx, rfl, j, k, he, hj⟩

private theorem leftBag_disjoint_right (hF : ∀ a, F a ⊆ X)
    (K : P.LeftVertex X) (y : Survivor X) :
    survivorVertex X y ∉ P.leftBag X F K := by
  rintro (⟨i, _, hi⟩ | ⟨x, hx, hxy, _⟩)
  · have eq := survivorVertex_side X y
    rw [← hi, i.property, K.1.property] at eq
    contradiction
  · cases y with
    | inl b => exact x.property.2 ⟨b.val, hxy.symm⟩
    | inr y => exact y.property (Subtype.ext hxy ▸ hF K.1 hx)

private theorem leftBag_disjoint (hDisj : Pairwise fun a b => Disjoint (F a) (F b))
    {K L : P.LeftVertex X} (hne : K ≠ L) :
    Disjoint (P.leftBag X F K) (P.leftBag X F L) := by
  apply Set.disjoint_left.mpr
  rintro z (⟨i, hi, rfl⟩ | ⟨x, hx, rfl, i, j, he, hi⟩)
  · rintro (⟨i', hi', hz⟩ | ⟨x, _, hz, _⟩)
    · obtain ⟨a, K⟩ := K
      obtain ⟨b, L⟩ := L
      have hab : a = b := Subtype.ext (i.property.symm.trans
        ((congrArg c.colour hz).symm.trans i'.property))
      subst b
      have eq : i' = i := Subtype.ext hz
      subst i'
      exact hne (congrArg (Sigma.mk a) (hi.symm.trans hi'))
    · have hs := x.property.1
      rw [hz, i.property, K.1.property] at hs
      contradiction
  · rintro (⟨i', _, hz⟩ | ⟨x', hx', hz, i', j', he', hi'⟩)
    · have hs := x.property.1
      rw [← hz, i'.property, L.1.property] at hs
      contradiction
    · have eq : x' = x := Subtype.ext hz
      subst x'
      obtain ⟨a, K⟩ := K
      obtain ⟨b, L⟩ := L
      have hab : a = b := by
        by_contra h
        exact Set.disjoint_left.mp (hDisj h) hx hx'
      subst b
      have eq : i = i' := congrArg Prod.fst (Option.some.inj (he.symm.trans he'))
      subst i'
      exact hne (congrArg (Sigma.mk a) (hi.symm.trans hi'))

/-- The explicit minor model for simultaneous contraction. -/
noncomputable def minor (hF : ∀ a, F a ⊆ X)
    (hDisj : Pairwise fun a b => Disjoint (F a) (F b))
    (hSpan : ∀ a, (P.graph a).Spans (F a) X) :
    RootPreservingMinor G (P.quotient X) r (P.roots X) where
  bag := P.bag X F
  nonempty q := by
    cases q with
    | inl K =>
      obtain ⟨i, hi⟩ := Quotient.exists_rep K.2
      exact ⟨i.val, P.leftBag_vertex X F K i hi⟩
    | inr y => exact ⟨survivorVertex X y, rfl⟩
  connected q := by
    cases q with
    | inl K => exact P.leftBag_connected X F hF hSpan K
    | inr y =>
      rintro x z (hx : x = survivorVertex X y) (hz : z = survivorVertex X y)
      subst x; subst z
      exact ⟨Walk.nil, by simp [bag]⟩
  disjoint := by
    intro q q' h
    cases q with
    | inl K =>
      cases q' with
      | inl L => exact P.leftBag_disjoint X F hDisj (fun hKL => h (congrArg Sum.inl hKL))
      | inr y => exact Set.disjoint_singleton_right.mpr (P.leftBag_disjoint_right X F hF K y)
    | inr y =>
      cases q' with
      | inl L => exact Set.disjoint_singleton_left.mpr (P.leftBag_disjoint_right X F hF L y)
      | inr z => exact Set.disjoint_singleton.mpr <|
          (fun hEq => h (congrArg Sum.inr (survivorVertex_injective X hEq)))
  adjacent := by
    intro q q' h
    cases q with
    | inl K =>
      cases q' with
      | inl L => exact False.elim h
      | inr y =>
        obtain ⟨i, hi, h⟩ := h
        exact ⟨i.val, P.leftBag_vertex X F K i hi, survivorVertex X y, rfl, h⟩
    | inr y =>
      cases q' with
      | inl K =>
        obtain ⟨i, hi, h⟩ := h
        exact ⟨survivorVertex X y, rfl, i.val, P.leftBag_vertex X F K i hi, h.symm⟩
      | inr z => exact False.elim h
  root_mem t := by
    change r t ∈ P.bag X F (P.rootImage X t)
    by_cases ht : s t = false
    · rw [P.rootImage_left X ⟨t, ht⟩]
      exact P.leftBag_vertex X F ⟨⟨t, ht⟩, P.componentOf X ⟨t, ht⟩ (colourRoot c t)⟩ (colourRoot c t) rfl
    · rw [P.rootImage_right X ⟨t, Bool.eq_true_of_not_eq_false ht⟩]
      rfl


private theorem chainWalk (a : LeftShore s) (b : RightShore s)
    {i j : ColourClass c a.val}
    (h : Relation.ReflTransGen
      (fun i j => ∃ x : Labels c s, (P.graph a).ends x = some (i, j) ∧ c.colour x.val = b.val)
      i j) :
    ∃ p : (P.quotient X).Walk (P.leftImage X a i) (P.leftImage X a j),
      ∀ z ∈ p.support, P.colour X z = a.val ∨ P.colour X z = b.val := by
  induction h with
  | refl => exact ⟨Walk.nil, by simp [colour, leftImage]⟩
  | @tail k j _ step ih =>
    obtain ⟨x, hx, hc⟩ := step
    obtain ⟨p, hp⟩ := ih
    by_cases hX : x ∈ X
    · have hK := (P.componentOf_eq X).2 (.rel k j ⟨x, hX, Or.inl hx⟩)
      have hEq : P.leftImage X a k = P.leftImage X a j :=
        congrArg (fun K => Sum.inl (Sigma.mk a K)) hK
      exact ⟨p.copy rfl hEq, fun z hz => hp z (by simpa only [Walk.support_copy] using hz)⟩
    · let y : Survivor X := .inr ⟨x, hX⟩
      obtain ⟨hk, hj⟩ := P.lift_edge a x k j hx
      let q := Walk.cons (P.quotient_adj X a k y hk)
        (Walk.cons (P.quotient_adj X a j y hj.symm).symm Walk.nil)
      refine ⟨p.append q, ?_⟩
      intro z hz
      rcases (Walk.mem_support_append_iff p q).mp hz with hz | hz
      · exact hp z hz
      · simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hc
        · exact Or.inl rfl

private theorem forward_joins (a : LeftShore s) (b : RightShore s) (h : H.Adj a.val b.val) :
    ∃ p : (P.quotient X).Walk (P.rootImage X a.val) (P.rootImage X b.val),
      ∀ z ∈ p.support, P.colour X z = a.val ∨ P.colour X z = b.val := by
  rw [P.rootImage_left X a, P.rootImage_right X b]
  obtain ⟨j, hchain, hj⟩ := P.path a b h
  obtain ⟨p, hp⟩ := P.chainWalk X a b hchain
  let q := Walk.cons (P.quotient_adj X a j (.inl b) hj) Walk.nil
  refine ⟨p.append q, ?_⟩
  intro z hz
  rcases (Walk.mem_support_append_iff p q).mp hz with hz | hz
  · exact hp z hz
  · simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (c.root_colour b.val)

/-- The quotient supports properly endpoint-coloured paths between all demands. -/
noncomputable def endpoint (cross : Bipartition H s) :
    EndpointColouring H (P.quotient X) (P.roots X) where
  colour := P.colour X
  root_colour := P.rootImage_colour X
  proper := by
    intro i j hadj heq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hadj
      | inr j =>
        have eq := congrArg s heq
        exact Bool.false_ne_true (i.1.property.symm.trans
          (eq.trans (survivorVertex_side X j)))
    | inr i =>
      cases j with
      | inl j =>
        have eq := congrArg s heq
        exact Bool.false_ne_true <| Eq.symm ((survivorVertex_side X i).symm.trans
          (eq.trans j.1.property))
      | inr j => exact hadj
  joins := by
    intro i j h
    by_cases hi : s i = false
    · have hj : s j = true := Bool.eq_true_of_not_eq_false
        (fun hj => cross h (hi.trans hj.symm))
      exact P.forward_joins X ⟨i, hi⟩ ⟨j, hj⟩ h
    · have hi' := Bool.eq_true_of_not_eq_false hi
      have hj : s j = false := Bool.eq_false_of_not_eq_true
        (fun hj => cross h (hi'.trans hj.symm))
      obtain ⟨p, hp⟩ := P.forward_joins X ⟨j, hj⟩ ⟨i, hi'⟩ h.symm
      exact ⟨p.reverse, fun z hz => (hp z (by simpa using hz)).symm⟩

private theorem forward_root_adj_of_all (a : LeftShore s) (b : RightShore s)
    (h : H.Adj a.val b.val) :
    (P.quotient Set.univ).Adj (P.rootImage Set.univ a.val) (P.rootImage Set.univ b.val) := by
  rw [P.rootImage_left Set.univ a, P.rootImage_right Set.univ b]
  obtain ⟨j, hchain, hj⟩ := P.path a b h
  have eq : P.componentOf Set.univ a (colourRoot c a.val) = P.componentOf Set.univ a j := by
    clear hj
    induction hchain with
    | refl => rfl
    | @tail i j _ step ih =>
      obtain ⟨x, hx, _⟩ := step
      exact ih.trans ((P.componentOf_eq Set.univ).2 (.rel i j ⟨x, Set.mem_univ _, Or.inl hx⟩))
  exact ⟨j, eq.symm, hj⟩

/-- When all labels are removed, each demand has a direct root-to-root edge. -/
theorem root_adj_of_all (cross : Bipartition H s) {i j : T} (h : H.Adj i j) :
    (P.quotient Set.univ).Adj (P.roots Set.univ i) (P.roots Set.univ j) := by
  by_cases hi : s i = false
  · have hj : s j = true := Bool.eq_true_of_not_eq_false
      (fun hj => cross h (hi.trans hj.symm))
    exact P.forward_root_adj_of_all ⟨i, hi⟩ ⟨j, hj⟩ h
  · have hi' := Bool.eq_true_of_not_eq_false hi
    have hj : s j = false := Bool.eq_false_of_not_eq_true
      (fun hj => cross h (hi'.trans hj.symm))
    exact (P.forward_root_adj_of_all ⟨j, hj⟩ ⟨i, hi'⟩ h.symm).symm


/-- The number of vertices removed is the number of omitted labels plus
the total graphic rank of those labels on the projected shore. -/
theorem card_drop [Finite T] [Finite V] :
    letI := Fintype.ofFinite (LeftShore s)
    Nat.card V - Nat.card (P.Vertex X) =
      Nat.card X + ∑ a : LeftShore s, (P.graph a).rank X := by
  classical
  letI := Fintype.ofFinite (LeftShore s)
  have hE : Nat.card (Labels c s) = Nat.card X + Nat.card {x : Labels c s // x ∉ X} :=
    (Nat.card_congr (Equiv.sumCompl (· ∈ X))).symm.trans Nat.card_sum
  have hV := c.card_with_shore s
  have hQ : Nat.card (P.Vertex X) =
      (∑ a : LeftShore s, Nat.card (P.Component X a)) +
      Nat.card (RightShore s) + Nat.card {x : Labels c s // x ∉ X} := by
    simp only [Vertex, LeftVertex, Survivor, Nat.card_sum, Nat.card_sigma, Nat.add_assoc]
  have hRanks : (∑ a : LeftShore s, Nat.card (P.Component X a)) +
      (∑ a : LeftShore s, (P.graph a).rank X) =
      (∑ a : LeftShore s, Nat.card (ColourClass c a.val)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact Nat.add_sub_of_le ((P.graph a).components_card_le X)
  omega

theorem card_lt [Finite T] [Finite V] (hX : X.Nonempty) :
    Nat.card (P.Vertex X) < Nat.card V := by
  letI := Fintype.ofFinite (LeftShore s)
  letI : Nonempty X := ⟨⟨hX.choose, hX.choose_spec⟩⟩
  have drop := P.card_drop X
  have positive : 0 < Nat.card X := Nat.card_pos
  omega


/-- Lemma 2.2. Spanning every projected component with disjoint label
sets gives a root-preserving quotient with the exact stated order drop. -/
theorem simultaneous_shore_contraction [Finite T] [Finite V]
    (cross : Bipartition H s) (hF : ∀ a, F a ⊆ X)
    (hDisj : Pairwise fun a b => Disjoint (F a) (F b))
    (hSpan : ∀ a, (P.graph a).Spans (F a) X) :
    letI := Fintype.ofFinite (LeftShore s)
    Nonempty (RootPreservingMinor G (P.quotient X) r (P.roots X)) ∧
      Nonempty (Scheme H (P.quotient X) (P.roots X)) ∧
      Nat.card V - Nat.card (P.Vertex X) =
        Nat.card X + ∑ a : LeftShore s, (P.graph a).rank X :=
  ⟨⟨P.minor X F hF hDisj hSpan⟩, ⟨(P.endpoint X cross).scheme⟩, P.card_drop X⟩

end Projection

end BipartiteContractibility
