module

public import Paper2.HighTangle.ReceiverTurtleBody
public import Paper2.HighTangle.ReceiverWitnessChains
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section7

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

private theorem turtle_neck_feet {S : Society V E} {u v : V} {L : Graph V E} {Z : Set V}
    (neck : IsTurtleNeck S u v L Z) :
    L.vertexSet ∩ S.Ω.bar ⊆ closedSocietyInterval S.Ω u v ∩ (({u, v} : Set V) ∪ Z) := by
  classical
  rcases neck with ⟨neck, _⟩ | ⟨x, y, P, Q, hx, hy, hp, hq, _, he, hz⟩
  · intro z hm
    have ends := neck.2 hm
    exact ⟨Or.inl ends, Or.inl ends⟩
  · have midx : x ∈ Z := by
      rw [hz]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ite_false]
        split
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
    have midy : y ∈ Z := by
      rw [hz]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ite_false]
        split
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl rfl)
    rw [he, vertexSet_subgraphUnion]
    rintro z ⟨(h | h), hz'⟩
    · rcases hp.2 ⟨h, hz'⟩ with rfl | rfl
      · exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl)⟩
      · exact ⟨hx, Or.inr midx⟩
    · rcases hq.2 ⟨h, hz'⟩ with rfl | rfl
      · exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl)⟩
      · exact ⟨hy, Or.inr midy⟩

private theorem turtle_leg_feet_on_other_side {S : Society V E} (u v : Fin 3 → V)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2]) :
    ∀ i : Fin 2, u (Fin.castSucc i) ∈ S.Ω.interval (v 2) (u 2) ∧
      v (Fin.castSucc i) ∈ S.Ω.interval (v 2) (u 2) := by
  let feet := [u 0, u 1, v 0, v 1, u 2, v 2]
  have foot (k : ℕ) (hk : k < 4) :
      feet[k]'(show k < feet.length by simpa [feet] using hk.trans (by decide : 4 < 6)) ∈
        S.Ω.interval (v 2) (u 2) := by
    have h₄ : 4 < feet.length := by simp [feet]
    have h₅ : 5 < feet.length := by simp [feet]
    have hk' : k < feet.length := hk.trans h₄
    let rank (j : ℕ) := if j = 0 then k else j + 3
    have hThree : S.Ω.IsClockwise3 feet[k] (u 2) (v 2) := by
      apply order.of_isBoundedSubseq (lo := 0) (hi := 6)
      refine ⟨Nat.zero_le _, rank, ?_, ?_⟩
      · intro j hj
        change j < 3 at hj
        interval_cases j
        · exact ⟨hk', Nat.zero_le _, hk.trans (by decide : 4 < 6), rfl⟩
        · exact ⟨h₄, Nat.zero_le _, by simp [rank], rfl⟩
        · exact ⟨h₅, Nat.zero_le _, by simp [rank], rfl⟩
      · intro i j hij hj
        change j < 3 at hj
        have hi := hij.trans hj
        interval_cases i <;> interval_cases j <;> simp_all [rank]
        all_goals omega
    have h := S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate hThree)
    obtain ⟨hne, _, hne', _, hx, _, _⟩ := S.Ω.isClockwise3_iff.1 h
    exact ⟨⟨hx, fun e => e.elim hne.symm hne'⟩, h⟩
  intro i
  fin_cases i
  · exact ⟨foot 0 (by decide), foot 2 (by decide)⟩
  · exact ⟨foot 1 (by decide), foot 3 (by decide)⟩

/-- Each body path is free to leave its start and attach at its other
end. Neither body path can attach to the neck, and the two far ends
cannot attach to the same leg. -/
theorem receiver_turtle_body_contacts (S : Society V E) (u v : Fin 3 → V)
    (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V) (a b : Fin 2 → V)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (leg : ∀ i : Fin 2, IsBump S (P i) (u (Fin.castSucc i)) (v (Fin.castSucc i)))
    (neck : IsTurtleNeck S (u 2) (v 2) L Z)
    (legNeck : ∀ i, Disjoint (P i).vertexSet L.vertexSet)
    (start : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z)
    (finish : ∀ i, b i ∈ ((P 0).vertexSet ∪ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (different₀ : ¬ ({b 0, b 1} : Set V) ⊆ (P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (different₁ : ¬ ({b 0, b 1} : Set V) ⊆ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 2)) :
    (∀ i j, a i ∉ (P j).vertexSet) ∧ (∀ i, a i ∉ L.vertexSet) ∧ (∀ i, b i ∉ L.vertexSet) ∧
      ∀ j, b 0 ∈ (P j).vertexSet → b 1 ∉ (P j).vertexSet := by
  have feet := turtle_leg_feet_on_other_side u v order
  have opposite := S.Ω.disjoint_interval_swap (u 2) (v 2)
  have startsOnBoundary (i : Fin 2) : a i ∈ S.Ω.bar := S.Ω.interval_subset_bar _ _ (start i).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    have hside := (leg j).2 ⟨h, startsOnBoundary i⟩
    exact disjoint_left.1 opposite (start i).1 ((hside.elim (fun e => e.symm ▸ (feet j).1)
      (fun e => e.symm ▸ (feet j).2)))
  · intro i h
    rcases (turtle_neck_feet neck ⟨h, startsOnBoundary i⟩).2 with hend | hz
    · exact (start i).1.1.2 hend
    · exact (start i).2 hz
  · intro i h
    rcases (finish i).1 with (left | right) | boundary
    · exact disjoint_left.1 (legNeck 0) left h
    · exact disjoint_left.1 (legNeck 1) right h
    · have bin : b i ∈ S.Ω.interval (v 2) (u 2) :=
        boundary.resolve_left (fun e => (finish i).2 (e.elim Or.inr Or.inl))
      have bar := S.Ω.interval_subset_bar _ _ bin
      rcases (turtle_neck_feet neck ⟨h, bar⟩).1 with bend | hint
      · exact (finish i).2 bend
      · exact disjoint_left.1 opposite hint bin
  · intro j h h'
    fin_cases j
    · apply different₀
      rintro _ (rfl | rfl)
      · exact Or.inl h
      · exact Or.inl h'
    · apply different₁
      rintro _ (rfl | rfl)
      · exact Or.inl h
      · exact Or.inl h'

/-- After pruning an intersecting turtle body, the legs and retained
body are joined only at their specified attachment vertices. Splitting
at these vertices gives at most sixteen chains, with a path to the
second body end still present in the pruned union. -/
theorem receiver_turtle_leg_body_chains [Finite V] (S : Society V E)
    (u v : Fin 3 → V) (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V)
    (a b : Fin 2 → V) (Q : Fin 2 → Graph V E)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (leg : ∀ i : Fin 2, IsBump S (P i) (u (Fin.castSucc i)) (v (Fin.castSucc i)))
    (neck : IsTurtleNeck S (u 2) (v 2) L Z)
    (legApart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet)
    (legNeck : ∀ i, Disjoint (P i).vertexSet L.vertexSet)
    (distinct : b 0 ≠ b 1)
    (finish : ∀ i, b i ∈ ((P 0).vertexSet ∪ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (different₀ : ¬ ({b 0, b 1} : Set V) ⊆ (P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (different₁ : ¬ ({b 0, b 1} : Set V) ⊆ (P 1).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 2))
    (body : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
      Disjoint ((Q i).vertexSet \ {a i, b i}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar)) :
    ∃ (d : V) (R : Graph V E), R ≤ Q 1 ∧
      (Disjoint (Q 0).vertexSet R.vertexSet ∧ d = a 1 ∧ R = Q 1 ∨
        (Q 0).vertexSet ∩ R.vertexSet = {d} ∧
          ∃ T, T ≤ subgraphUnion S.G (Q 0) R ∧ IsGraphPathWithEnds S.G T (a 0) (b 1) ∧
            Disjoint (T.vertexSet \ {a 0, b 1}) ((P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar)) ∧
      let paths : Fin 2 ⊕ (Unit ⊕ Unit) → Graph V E := Sum.elim P (Sum.elim (fun _ => Q 0) (fun _ => R))
      let left : Fin 2 ⊕ (Unit ⊕ Unit) → V := Sum.elim (u ∘ Fin.castSucc) (Sum.elim (fun _ => a 0) (fun _ => d))
      let right : Fin 2 ⊕ (Unit ⊕ Unit) → V := Sum.elim (v ∘ Fin.castSucc) (Sum.elim (fun _ => b 0) (fun _ => b 1))
      ∃ C : ReceiverWitnessChains paths left right (fun _ => {b 0, b 1, d}), Nat.card C.index ≤ 16 := by
  classical
  obtain ⟨starts, _, _, _⟩ := receiver_turtle_body_contacts S u v P L Z a b order leg neck legNeck
    (fun i => (body i).1) finish different₀ different₁
  let F := (P 0).vertexSet ∪ (P 1).vertexSet ∪ L.vertexSet ∪ S.Ω.bar
  have startsNeFinish (i j : Fin 2) : a i ≠ b j := by
    intro eq
    rcases (finish j).1 with (h | h) | h
    · exact starts i 0 (eq.symm ▸ h)
    · exact starts i 1 (eq.symm ▸ h)
    · have hi := h.resolve_left (fun he => (finish j).2 (he.elim Or.inr Or.inl))
      exact disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) ((body i).1.1) (eq.symm ▸ hi)
  have terminalIn (i : Fin 2) : b i ∈ F := by
    rcases (finish i).1 with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr (S.Ω.interval_subset_bar _ _
        (h.resolve_left (fun he => (finish i).2 (he.elim Or.inr Or.inl))))
  have secondOutsideFirst : b 1 ∉ (Q 0).vertexSet := by
    intro h
    exact disjoint_left.1 (body 0).2.2 ⟨h, fun e => e.elim (startsNeFinish 0 1).symm distinct.symm⟩ (terminalIn 1)
  have make {d : V} {R : Graph V E} (sub : R ≤ Q 1) (hR : IsGraphPathWithEnds S.G R d (b 1))
      (hne : d ≠ b 1) (meet : (Q 0).vertexSet ∩ R.vertexSet ⊆ {d}) :
      let paths : Fin 2 ⊕ (Unit ⊕ Unit) → Graph V E := Sum.elim P (Sum.elim (fun _ => Q 0) (fun _ => R))
      let left : Fin 2 ⊕ (Unit ⊕ Unit) → V := Sum.elim (u ∘ Fin.castSucc) (Sum.elim (fun _ => a 0) (fun _ => d))
      let right : Fin 2 ⊕ (Unit ⊕ Unit) → V := Sum.elim (v ∘ Fin.castSucc) (Sum.elim (fun _ => b 0) (fun _ => b 1))
      ∃ C : ReceiverWitnessChains paths left right (fun _ => {b 0, b 1, d}), Nat.card C.index ≤ 16 := by
    intro paths left right
    have hpath (i : Fin 2 ⊕ (Unit ⊕ Unit)) : IsGraphPathWithEnds S.G (paths i) (left i) (right i) := by
      rcases i with i | (_ | _)
      · exact (leg i).1.1
      · exact (body 0).2.1
      · exact hR
    have ends (i : Fin 2 ⊕ (Unit ⊕ Unit)) : left i ≠ right i := by
      rcases i with i | (_ | _)
      · exact (leg i).1.2.1
      · exact startsNeFinish 0 0
      · exact hne
    have hit (i j : Fin 2) {x : V} (hq : x ∈ (Q i).vertexSet) (hp : x ∈ (P j).vertexSet) : x = b i := by
      by_contra hn
      have hf : x ∈ F := by
        fin_cases j
        · exact Or.inl (Or.inl (Or.inl hp))
        · exact Or.inl (Or.inl (Or.inr hp))
      exact disjoint_left.1 (body i).2.2 ⟨hq, fun e => e.elim (fun he => starts i j (he ▸ hp)) hn⟩ hf
    let X : Set V := {b 0, b 1, d}
    have share (i j : Fin 2 ⊕ (Unit ⊕ Unit)) (h : i ≠ j) :
        (paths i).vertexSet ∩ (paths j).vertexSet ⊆ X := by
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · rintro x ⟨hi, hj⟩
        exact (disjoint_left.1 (legApart (fun e => h (congrArg Sum.inl e))) hi hj).elim
      · rintro x ⟨hi, hj⟩
        exact Or.inl (hit 0 i hj hi)
      · rintro x ⟨hi, hj⟩
        exact Or.inr (Or.inl (hit 1 i (sub.vertexSet_mono hj) hi))
      · rintro x ⟨hi, hj⟩
        exact Or.inl (hit 0 j hi hj)
      · exact (h (congrArg (fun z : Unit => Sum.inr (Sum.inl z)) (Subsingleton.elim i j))).elim
      · exact fun _ hx => Or.inr (Or.inr (meet hx))
      · rintro x ⟨hi, hj⟩
        exact Or.inr (Or.inl (hit 1 j (sub.vertexSet_mono hi) hj))
      · exact fun _ hx => Or.inr (Or.inr (meet ⟨hx.2, hx.1⟩))
      · exact (h (congrArg (fun z : Unit => Sum.inr (Sum.inr z)) (Subsingleton.elim i j))).elim
    obtain ⟨C⟩ := receiver_witness_chains paths left right (fun _ => X) hpath ends
      (fun i j h x hx => ⟨Or.inl (share i j h hx), Or.inl (share i j h hx)⟩)
    refine ⟨C, C.count.trans ?_⟩
    have hX : X.ncard ≤ 3 := by
      have h := ncard_insert_le (b 0) ({b 1, d} : Set V)
      have h' := ncard_insert_le (b 1) ({d} : Set V)
      rw [ncard_singleton] at h'
      change (insert (b 0) ({b 1, d} : Set V)).ncard ≤ _
      omega
    have bound : (∑ _i : Fin 2 ⊕ (Unit ⊕ Unit), (X.ncard + 1)) ≤
        (∑ _i : Fin 2 ⊕ (Unit ⊕ Unit), 4) := Finset.sum_le_sum (fun _ _ => by omega)
    exact bound.trans (by simp)
  rcases receiver_turtle_body_disjoint_or_fork S u v P L Z a b Q order (leg 0) (leg 1) finish distinct body with
    apart | ⟨d, R, T, sub, hR, inter, hT, pathT, offT⟩
  · refine ⟨a 1, Q 1, le_rfl, Or.inl ⟨apart, rfl, rfl⟩, ?_⟩
    exact make le_rfl (body 1).2.1 (startsNeFinish 1 1) (fun _ h => (disjoint_left.1 apart h.1 h.2).elim)
  · refine ⟨d, R, sub, Or.inr ⟨inter, T, hT, pathT, offT⟩, ?_⟩
    have hne : d ≠ b 1 := fun e => secondOutsideFirst (e ▸ (show d ∈ (Q 0).vertexSet ∩ R.vertexSet
      from inter.symm ▸ mem_singleton d).1)
    exact make sub hR hne inter.subset

open SimpleGraph in
/-- A simple path can be added to an acyclic graph at any one contact,
including an internal vertex. The two arms at that vertex are disjoint
away from the contact. -/
theorem receiver_acyclic_sup_path_at_contact {G B : SimpleGraph V} {a b c : V}
    (P : G.Walk a b) (path : P.IsPath) (base : B.IsAcyclic) (hc : c ∈ P.support)
    (isolated : ∀ x ∈ P.support, x ≠ c → ∀ y, ¬ B.Adj x y) :
    (B ⊔ walkEdgeGraph P).IsAcyclic := by
  classical
  let U := P.takeUntil c hc
  let W := P.dropUntil c hc
  have whole : U.append W = P := P.take_spec hc
  have shared {x : V} (hx : x ∈ U.support) (hy : x ∈ W.support) : x = c := by
    have disj : U.support.Disjoint W.support.tail := by
      apply List.disjoint_of_nodup_append
      rw [← Walk.support_append, whole]
      exact path.support_nodup
    rw [← W.cons_tail_support, List.mem_cons] at hy
    exact hy.elim id (fun h => (disj hx h).elim)
  have eq : walkEdgeGraph P = walkEdgeGraph U.reverse ⊔ walkEdgeGraph W := by
    rw [← whole, walkEdgeGraph, walkEdgeGraph, walkEdgeGraph, ← fromEdgeSet_union]
    congr 1
    ext e
    simp only [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, mem_union, mem_ofPred_eq]
  have forest : (B ⊔ walkEdgeGraph U.reverse).IsAcyclic :=
    acyclic_sup_walk_at_first U.reverse ((path.takeUntil hc).reverse) base (fun x hx hn y =>
      isolated x (P.support_takeUntil_subset_support hc (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)) hn y)
  rw [eq, ← sup_assoc]
  apply acyclic_sup_walk_at_first W (path.dropUntil hc) forest
  intro x hx hx' y he
  rcases he with he | he
  · exact isolated x (P.support_dropUntil_subset_support hc hx) hx' y he
  · have hy := ((fromEdgeSet_adj _).1 he).1
    have hU : x ∈ U.reverse.support := Walk.mem_support_iff_exists_mem_edges.2
      (Or.inr ⟨_, hy, Sym2.mem_mk_left _ _⟩)
    rw [Walk.support_reverse, List.mem_reverse] at hU
    exact hx' (shared hU hx)

open SimpleGraph in
/-- A path attached at at most one vertex preserves acyclicity. -/
theorem receiver_acyclic_sup_path_at_most_one_contact {G B : SimpleGraph V} {a b : V}
    (P : G.Walk a b) (path : P.IsPath) (base : B.IsAcyclic)
    (contact : ∀ x ∈ P.support, ∀ y ∈ P.support,
      (∃ u, B.Adj x u) → (∃ v, B.Adj y v) → x = y) :
    (B ⊔ walkEdgeGraph P).IsAcyclic := by
  by_cases h : ∃ x ∈ P.support, ∃ y, B.Adj x y
  · obtain ⟨c, hc, hs⟩ := h
    exact receiver_acyclic_sup_path_at_contact P path base hc
      (fun x hx hn y e => hn (contact x hx c hc ⟨y, e⟩ hs))
  · exact receiver_acyclic_sup_path_at_contact P path base P.start_mem_support
      (fun x hx _ y e => h ⟨x, hx, y, e⟩)

open SimpleGraph in
private theorem receiver_walk_edge_mem_support {G : SimpleGraph V} {u v x y : V}
    (P : G.Walk u v) (h : (walkEdgeGraph P).Adj x y) : x ∈ P.support :=
  Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, ((fromEdgeSet_adj _).1 h).1, Sym2.mem_mk_left _ _⟩)

open SimpleGraph in
/-- A pruned turtle body and its two legs form a forest. The body paths
share at most their fork vertex. Each leg meets that body at most once,
and the legs are disjoint. -/
theorem receiver_acyclic_turtle_body_and_legs {G : SimpleGraph V}
    {a₀ b₀ a₁ b₁ x₀ y₀ x₁ y₁ : V} (Q : G.Walk a₀ b₀) (R : G.Walk a₁ b₁)
    (P₀ : G.Walk x₀ y₀) (P₁ : G.Walk x₁ y₁)
    (hQ : Q.IsPath) (hR : R.IsPath) (h₀ : P₀.IsPath) (h₁ : P₁.IsPath)
    (bodyMeet : ∀ x ∈ Q.support, ∀ y ∈ Q.support, x ∈ R.support → y ∈ R.support → x = y)
    (legsApart : Disjoint (walkVertices P₀) (walkVertices P₁))
    (first : ∀ x ∈ P₀.support, ∀ y ∈ P₀.support,
      (x ∈ Q.support ∨ x ∈ R.support) → (y ∈ Q.support ∨ y ∈ R.support) → x = y)
    (second : ∀ x ∈ P₁.support, ∀ y ∈ P₁.support,
      (x ∈ Q.support ∨ x ∈ R.support) → (y ∈ Q.support ∨ y ∈ R.support) → x = y) :
    (((walkEdgeGraph Q ⊔ walkEdgeGraph R) ⊔ walkEdgeGraph P₀) ⊔ walkEdgeGraph P₁).IsAcyclic := by
  have hBase : (walkEdgeGraph Q).IsAcyclic := by
    have h : ((⊥ : SimpleGraph V) ⊔ walkEdgeGraph Q).IsAcyclic :=
      acyclic_sup_walk_at_first Q hQ isAcyclic_bot (fun _ _ _ _ h => h.elim)
    rwa [bot_sup_eq] at h
  have hBody : (walkEdgeGraph Q ⊔ walkEdgeGraph R).IsAcyclic :=
    receiver_acyclic_sup_path_at_most_one_contact R hR hBase (by
      rintro x hx y hy ⟨_, hu⟩ ⟨_, hv⟩
      exact bodyMeet x (receiver_walk_edge_mem_support Q hu) y (receiver_walk_edge_mem_support Q hv) hx hy)
  have onBody {x y : V} (h : (walkEdgeGraph Q ⊔ walkEdgeGraph R).Adj x y) :
      x ∈ Q.support ∨ x ∈ R.support :=
    h.elim (fun e => Or.inl (receiver_walk_edge_mem_support Q e)) (fun e => Or.inr (receiver_walk_edge_mem_support R e))
  have hFirst := receiver_acyclic_sup_path_at_most_one_contact P₀ h₀ hBody (by
    rintro x hx y hy ⟨_, hu⟩ ⟨_, hv⟩
    exact first x hx y hy (onBody hu) (onBody hv))
  apply receiver_acyclic_sup_path_at_most_one_contact P₁ h₁ hFirst
  rintro x hx y hy ⟨u, hu⟩ ⟨v, hv⟩
  have offLeg {x z : V} (h : x ∈ P₁.support) : ¬ (walkEdgeGraph P₀).Adj x z :=
    fun he => disjoint_left.1 legsApart (receiver_walk_edge_mem_support P₀ he) h
  exact second x hx y hy (onBody (hu.resolve_right (offLeg hx))) (onBody (hv.resolve_right (offLeg hy)))

end Paper2.HighTangle
