module

public import Paper2.HighTangle.ReceiverObstructionForest
import Paper2.HighTangle.ReceiverDoublecrossForward
import Paper2.HighTangle.ReceiverTurtleForest
import Paper2.HighTangle.ReceiverTurtleNeck
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Restriction
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

/-- A collar gives each old boundary vertex one private rail to the
new boundary, with the given cyclic order on the rail ends. -/
structure ReceiverBoundaryProlongation (S U : Society V E) where
  core : S.G ≤ U.G
  tip : V → V
  rail : V → Graph V E
  railPath : ∀ x ∈ S.Ω.bar, IsGraphPathWithEnds U.G (rail x) x (tip x)
  meetsCore : ∀ x ∈ S.Ω.bar, (rail x).vertexSet ∩ S.G.vertexSet = {x}
  meetsRim : ∀ x ∈ S.Ω.bar, (rail x).vertexSet ∩ U.Ω.bar = {tip x}
  apart : ∀ ⦃x y⦄, x ∈ S.Ω.bar → y ∈ S.Ω.bar → x ≠ y →
    Disjoint (rail x).vertexSet (rail y).vertexSet
  rimDisjoint : Disjoint S.G.vertexSet U.Ω.bar
  order : ∀ (L : List V), S.Ω.IsClockwiseSeq L → U.Ω.IsClockwiseSeq (L.map tip)

namespace ReceiverBoundaryProlongation

variable {S U : Society V E} (H : ReceiverBoundaryProlongation S U)

theorem tip_mem {x : V} (hx : x ∈ S.Ω.bar) : H.tip x ∈ U.Ω.bar := by
  have h : H.tip x ∈ (H.rail x).vertexSet ∩ U.Ω.bar := H.meetsRim x hx ▸ mem_singleton _
  exact h.2

theorem tip_injOn : InjOn H.tip S.Ω.bar := by
  intro x hx y hy he
  by_contra ne
  exact disjoint_left.1 (H.apart hx hy ne) (H.railPath x hx).right_mem
    (he.symm ▸ (H.railPath y hy).right_mem)

private theorem reverse_clockwise {Ω Ψ : CyclicPerm V} (bar : Ω.bar = Ψ.bar)
    (flip : ∀ {X : Set V} {x y : V}, x ∈ Ω.bar → x ∈ X → Ω.FirstHitIn X x y → Ψ.FirstHitIn X y x)
    {L : List V} (h : Ω.IsClockwiseSeq L) : Ψ.IsClockwiseSeq L.reverse := by
  refine ⟨List.nodup_reverse.2 h.1, fun v hv => bar ▸ h.2.1 v (List.mem_reverse.mp hv), ?_⟩
  intro i hi
  have hi' : i < L.length := by simpa using hi
  let j := L.length - 1 - ((i + 1) % L.length)
  have hm : (i + 1) % L.length < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
  have hj : j < L.length := by dsimp [j]; omega
  have next : (j + 1) % L.length = L.length - 1 - i := by
    by_cases he : i + 1 < L.length
    · have h₁ : j + 1 < L.length := by dsimp [j]; rw [Nat.mod_eq_of_lt he]; omega
      rw [Nat.mod_eq_of_lt h₁]
      dsimp [j]
      rw [Nat.mod_eq_of_lt he]
      omega
    · have he' : i + 1 = L.length := by omega
      have h₁ : j + 1 = L.length := by dsimp [j]; rw [he', Nat.mod_self]; omega
      rw [h₁, Nat.mod_self]
      omega
  have source : L[j] ∈ {v | v ∈ L} := List.getElem_mem _
  have out := flip (h.2.1 _ source) source (h.2.2 j hj)
  have eq : L[((j + 1) % L.length)]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi')) =
      L[L.length - 1 - i]'(by omega) := getElem_congr_idx next
  rw [eq] at out
  simp only [List.getElem_reverse, List.length_reverse, List.mem_reverse]
  exact out

/-- The rail correspondence also preserves the reversed cyclic orders. -/
theorem reverse_order (L : List V) (h : S.Ω.reverse.IsClockwiseSeq L) :
    U.Ω.reverse.IsClockwiseSeq (L.map H.tip) := by
  have hr : S.Ω.IsClockwiseSeq L.reverse :=
    reverse_clockwise (Ω := S.Ω.reverse) (Ψ := S.Ω) rfl
      (fun hx hxX hr => GM14.firstHitIn_of_firstHitIn_reverse hx hxX hr) h
  have hu : U.Ω.reverse.IsClockwiseSeq (L.reverse.map H.tip).reverse :=
    reverse_clockwise (Ω := U.Ω) (Ψ := U.Ω.reverse) rfl
      (fun hx hxX hr => GM14.firstHitIn_reverse_of_firstHitIn hx hxX hr) (H.order _ hr)
  simpa only [List.map_reverse, List.reverse_reverse] using hu

/-- An endpoint attached to another path in the core stays at the old
vertex when only the opposite end is prolonged. -/
theorem extend_path_left {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds S.G P a b)
    (ha : a ∈ S.Ω.bar) :
    ∃ Q : Graph V E, IsGraphPathWithEnds U.G Q (H.tip a) b ∧
      Q.vertexSet = P.vertexSet ∪ (H.rail a).vertexSet := by
  have left : (H.rail a).vertexSet ∩ P.vertexSet = {a} := by
    refine subset_antisymm ?_ ?_
    · intro x hx
      exact H.meetsCore a ha ▸ ⟨hx.1, hP.1.vertexSet_mono hx.2⟩
    · intro x hx
      rw [mem_singleton_iff.1 hx]
      exact ⟨(H.railPath a ha).left_mem, hP.left_mem⟩
  exact ⟨subgraphUnion U.G (H.rail a) P, (H.railPath a ha).symm.subgraphUnion (hP.mono H.core) left,
    by rw [vertexSet_subgraphUnion, union_comm]⟩

/-- Prolong both ends of a path, using disjoint private rails. The exact
support is the old path together with the two named rail supports. -/
theorem extend_path {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds S.G P a b)
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (ne : a ≠ b) :
    ∃ Q : Graph V E, IsGraphPathWithEnds U.G Q (H.tip a) (H.tip b) ∧
      Q.vertexSet = P.vertexSet ∪ (H.rail a).vertexSet ∪ (H.rail b).vertexSet := by
  obtain ⟨B, path, used⟩ := H.extend_path_left hP ha
  have right : B.vertexSet ∩ (H.rail b).vertexSet = {b} := by
    refine subset_antisymm ?_ ?_
    · rw [used]
      rintro x ⟨hx | hx, h⟩
      · exact H.meetsCore b hb ▸ ⟨h, hP.1.vertexSet_mono hx⟩
      · exact (disjoint_left.1 (H.apart ha hb ne) hx h).elim
    · intro x hx
      rw [mem_singleton_iff.1 hx]
      exact ⟨path.right_mem, (H.railPath b hb).left_mem⟩
  exact ⟨subgraphUnion U.G B (H.rail b), path.subgraphUnion (H.railPath b hb) right,
    by rw [vertexSet_subgraphUnion, used]⟩

/-- Extend either endpoint independently and record precisely the added
rail supports. -/
theorem extend_path_ends {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds S.G P a b)
    (ne : a ≠ b) (left right : Prop) [Decidable left] [Decidable right]
    (ha : left → a ∈ S.Ω.bar) (hb : right → b ∈ S.Ω.bar) :
    ∃ Q : Graph V E, IsGraphPathWithEnds U.G Q (if left then H.tip a else a) (if right then H.tip b else b) ∧
      Q.vertexSet = P.vertexSet ∪ (if left then (H.rail a).vertexSet else ∅) ∪
        (if right then (H.rail b).vertexSet else ∅) := by
  by_cases La : left
  · by_cases Rb : right
    · simpa [La, Rb] using H.extend_path hP (ha La) (hb Rb) ne
    · simpa [La, Rb] using H.extend_path_left hP (ha La)
  · by_cases Rb : right
    · obtain ⟨Q, h, support⟩ := H.extend_path_left hP.symm (hb Rb)
      exact ⟨Q, by simpa [La, Rb] using h.symm, by simpa [La, Rb] using support⟩
    · exact ⟨P, by simpa [La, Rb] using hP.mono H.core, by simp [La, Rb]⟩

/-- A path with boundary ends becomes a bump once its ends are carried to
their private tips. Its old interior is allowed to touch the former rim. -/
theorem extend_as_bump {P : Graph V E} {a b : V} (path : IsGraphPathWithEnds S.G P a b)
    (ne : a ≠ b) (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) :
    ∃ Q : Graph V E, IsBump U Q (H.tip a) (H.tip b) ∧
      Q.vertexSet = P.vertexSet ∪ (H.rail a).vertexSet ∪ (H.rail b).vertexSet := by
  obtain ⟨Q, hQ, hV⟩ := H.extend_path path ha hb ne
  refine ⟨Q, ⟨⟨hQ, (H.tip_injOn.ne_iff ha hb).2 ne, H.tip_mem ha, H.tip_mem hb⟩, ?_⟩, hV⟩
  rintro z ⟨hz, hrim⟩
  rw [hV] at hz
  rcases hz with (h | h) | h
  · exact (disjoint_left.1 H.rimDisjoint (path.1.vertexSet_mono h) hrim).elim
  · exact Or.inl (mem_singleton_iff.1 (H.meetsRim a ha ▸ ⟨h, hrim⟩))
  · exact Or.inr (mem_singleton_iff.1 (H.meetsRim b hb ▸ ⟨h, hrim⟩))

/-- Extending a bump changes its boundary contacts to the two new tips. -/
theorem extend_bump {P : Graph V E} {a b : V} (hP : IsBump S P a b) :
    ∃ Q : Graph V E, IsBump U Q (H.tip a) (H.tip b) ∧
      Q.vertexSet = P.vertexSet ∪ (H.rail a).vertexSet ∪ (H.rail b).vertexSet :=
  H.extend_as_bump hP.1.1 hP.1.2.1 hP.1.2.2.1 hP.1.2.2.2

/-- Disjoint core pieces remain disjoint after adding rails that start
in the respective pieces. -/
theorem disjoint_with_rails {A B X Y : Set V}
    (aCore : A ⊆ S.G.vertexSet) (bCore : B ⊆ S.G.vertexSet)
    (xCore : X ⊆ A ∩ S.Ω.bar) (yCore : Y ⊆ B ∩ S.Ω.bar) (apart : Disjoint A B) :
    Disjoint (A ∪ ⋃ x ∈ X, (H.rail x).vertexSet) (B ∪ ⋃ y ∈ Y, (H.rail y).vertexSet) := by
  have coreRail {A B Y : Set V} (core : A ⊆ S.G.vertexSet) (ports : Y ⊆ B ∩ S.Ω.bar)
      (sep : Disjoint A B) : Disjoint A (⋃ y ∈ Y, (H.rail y).vertexSet) := by
    refine disjoint_left.2 fun z h₁ h₂ => ?_
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 h₂
    have eq : z = y := mem_singleton_iff.1 (H.meetsCore y (ports hy).2 ▸ ⟨hz, core h₁⟩)
    exact disjoint_left.1 sep h₁ (eq.symm ▸ (ports hy).1)
  refine (apart.union_right (coreRail aCore yCore apart)).union_left ?_
  refine (coreRail bCore xCore apart.symm).symm.union_right (disjoint_left.2 fun z h₁ h₂ => ?_)
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 h₁
  obtain ⟨y, hy, h'z⟩ := mem_iUnion₂.1 h₂
  have ne : x ≠ y := fun e => disjoint_left.1 apart (xCore hx).1 (e.symm ▸ (yCore hy).1)
  exact disjoint_left.1 (H.apart (xCore hx).2 (yCore hy).2 ne) hz h'z

/-- Prolonging a family of disjoint bumps keeps every pair disjoint and
retains the original path support and its two assigned rails. -/
theorem extend_disjoint_bumps {I : Type} (a b : I → V) (P : I → Graph V E)
    (bump : ∀ i, IsBump S (P i) (a i) (b i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet) :
    ∃ Q : I → Graph V E, (∀ i, IsBump U (Q i) (H.tip (a i)) (H.tip (b i))) ∧
      (∀ i, (Q i).vertexSet = (P i).vertexSet ∪ (H.rail (a i)).vertexSet ∪ (H.rail (b i)).vertexSet) ∧
      Pairwise (fun i j => Disjoint (Q i).vertexSet (Q j).vertexSet) := by
  choose Q hQ support using fun i => H.extend_bump (bump i)
  refine ⟨Q, hQ, support, ?_⟩
  intro i j ne
  have sep {x y : V} (hx : x ∈ (P i).vertexSet) (hy : y ∈ (P j).vertexSet) : x ≠ y :=
    fun he => disjoint_left.1 (apart ne) hx (he.symm ▸ hy)
  have coreRail {i j : I} (hij : i ≠ j) {x : V} (hx : x ∈ (P j).vertexSet) (xBar : x ∈ S.Ω.bar) :
      Disjoint (P i).vertexSet (H.rail x).vertexSet := by
    refine disjoint_left.2 fun w hw hr => ?_
    have same : w = x := mem_singleton_iff.1
      (H.meetsCore x xBar ▸ ⟨hr, (bump i).1.1.1.vertexSet_mono hw⟩)
    exact disjoint_left.1 (apart hij) hw (same.symm ▸ hx)
  have ai := (bump i).1.1.left_mem
  have bi := (bump i).1.1.right_mem
  have aj := (bump j).1.1.left_mem
  have bj := (bump j).1.1.right_mem
  have hai := (bump i).1.2.2.1
  have hbi := (bump i).1.2.2.2
  have haj := (bump j).1.2.2.1
  have hbj := (bump j).1.2.2.2
  rw [support i, support j]
  exact ((apart ne).union_right (coreRail ne aj haj) |>.union_right (coreRail ne bj hbj)).union_left
    (((coreRail ne.symm ai hai).symm.union_right (H.apart hai haj (sep ai aj))).union_right
      (H.apart hai hbj (sep ai bj))) |>.union_left
    (((coreRail ne.symm bi hbi).symm.union_right (H.apart hbi haj (sep bi aj))).union_right
      (H.apart hbi hbj (sep bi bj)))

include H in
/-- The three crossed paths persist across a collar in their original
relative order. -/
theorem extend_three_crossed_paths (h : HasThreeCrossedPaths S) : HasThreeCrossedPaths U := by
  obtain ⟨a, b, P, order, bump, apart⟩ := h
  obtain ⟨Q, hQ, _, hDisj⟩ := H.extend_disjoint_bumps a b P bump apart
  exact ⟨H.tip ∘ a, H.tip ∘ b, Q, H.order _ order, hQ, hDisj⟩

include H in
/-- The four disjoint bumps of an ordinary gridlet persist across the
collar. A gridlet with a shared foot is handled by normalization first. -/
theorem extend_unshared_gridlet (a b : Fin 4 → V) (P : Fin 4 → Graph V E)
    (order : S.Ω.IsClockwiseSeq [a 0, a 1, a 2, b 1, a 3, b 0, b 3, b 2] ∨
      S.Ω.IsClockwiseSeq [a 0, a 1, a 2, a 3, b 1, b 0, b 3, b 2])
    (bump : ∀ i, IsBump S (P i) (a i) (b i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet) : HasGridlet U := by
  obtain ⟨Q, hQ, _, hDisj⟩ := H.extend_disjoint_bumps a b P bump apart
  refine ⟨H.tip ∘ a, H.tip ∘ b, Q, order.elim (fun h => Or.inl (H.order _ h))
    (fun h => Or.inr (Or.inl (H.order _ h))), hQ, ?_⟩
  exact fun i j ne w hw => (disjoint_left.1 (hDisj ne) hw.1 hw.2).elim

include H in
/-- A shared-foot gridlet gives three crossed paths after the joint foot
is left in the core. An ordinary gridlet remains a gridlet. -/
theorem extend_gridlet (h : HasGridlet S) : HasThreeCrossedPaths U ∨ HasGridlet U := by
  rcases receiver_normalize_gridlet S h with ⟨W, same, ⟨_, order⟩, crossed⟩ | ⟨u, v, P, cw, paths, apart⟩
  · let H' : ReceiverBoundaryProlongation W U :=
      { core := same.symm ▸ H.core
        tip := H.tip
        rail := H.rail
        railPath := fun x hx => H.railPath x (order.bar_subset hx)
        meetsCore := fun x hx => same.symm ▸ H.meetsCore x (order.bar_subset hx)
        meetsRim := fun x hx => H.meetsRim x (order.bar_subset hx)
        apart := fun _ _ hx hy ne => H.apart (order.bar_subset hx) (order.bar_subset hy) ne
        rimDisjoint := same.symm ▸ H.rimDisjoint
        order := fun L h => H.order L (order.isClockwiseSeq_iff.1 h).2 }
    exact Or.inl (H'.extend_three_crossed_paths crossed)
  · exact Or.inr (H.extend_unshared_gridlet u v P cw paths apart)

private theorem connector_away {I : Type} {P P' : I → Graph V E} {Q Q' : Graph V E}
    {u v : I → V} (bump : ∀ i, IsBump S (P i) (u i) (v i))
    (path : Q ≤ S.G)
    (support : ∀ i, (P' i).vertexSet = (P i).vertexSet ∪ (H.rail (u i)).vertexSet ∪ (H.rail (v i)).vertexSet)
    {a b : V} {left right : Prop} [Decidable left] [Decidable right]
    (la : left → a ∈ S.Ω.bar) (rb : right → b ∈ S.Ω.bar)
    (afree : left → ∀ i, a ∉ (P i).vertexSet) (bfree : right → ∀ i, b ∉ (P i).vertexSet)
    (qSupport : Q'.vertexSet = Q.vertexSet ∪ (if left then (H.rail a).vertexSet else ∅) ∪
      (if right then (H.rail b).vertexSet else ∅))
    (away : Disjoint (Q.vertexSet \ {a, b}) (⋃ i, (P i).vertexSet)) :
    Disjoint (Q'.vertexSet \ {if left then H.tip a else a, if right then H.tip b else b})
      (⋃ i, (P' i).vertexSet) := by
  have qCore (i : I) {z : V} (hz : z ∈ Q.vertexSet) (hi : z ∈ (P i).vertexSet) :
      z ∈ ({if left then H.tip a else a, if right then H.tip b else b} : Set V) := by
    have end₀ : z ∈ ({a, b} : Set V) := by
      by_contra h
      exact disjoint_left.1 away ⟨hz, h⟩ (mem_iUnion.2 ⟨i, hi⟩)
    rcases end₀ with rfl | rfl
    · exact Or.inl (ite_eq_right (fun h => afree h i hi)).symm
    · exact Or.inr (ite_eq_right (fun h => bfree h i hi)).symm
  have roll {x z : V} (hx : x ∈ S.Ω.bar) (hz : z ∈ S.G.vertexSet) (hr : z ∈ (H.rail x).vertexSet) : z = x :=
    mem_singleton_iff.1 (H.meetsCore x hx ▸ ⟨hr, hz⟩)
  have qRail {x : V} (hx : x ∈ S.Ω.bar) (free : ∀ i, x ∉ (P i).vertexSet)
      (i : I) {z : V} (hr : z ∈ (H.rail x).vertexSet) (h : z ∈ (P' i).vertexSet) : False := by
    rw [support i] at h
    rcases h with (h | h) | h
    · exact free i ((roll hx ((bump i).1.1.1.vertexSet_mono h) hr) ▸ h)
    · exact disjoint_left.1 (H.apart hx (bump i).1.2.2.1
        (fun e => free i (e.symm ▸ (bump i).1.1.left_mem))) hr h
    · exact disjoint_left.1 (H.apart hx (bump i).1.2.2.2
        (fun e => free i (e.symm ▸ (bump i).1.1.right_mem))) hr h
  refine disjoint_left.2 fun z ⟨hz, hno⟩ hi => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hi
  rw [qSupport] at hz
  rcases hz with (hz | hz) | hz
  · rw [support i] at hi
    rcases hi with (hi | hi) | hi
    · exact hno (qCore i hz hi)
    · exact hno (qCore i hz ((roll (bump i).1.2.2.1 (path.vertexSet_mono hz) hi).symm ▸ (bump i).1.1.left_mem))
    · exact hno (qCore i hz ((roll (bump i).1.2.2.2 (path.vertexSet_mono hz) hi).symm ▸ (bump i).1.1.right_mem))
  · by_cases h : left
    · exact qRail (la h) (afree h) i (by simpa [h] using hz) hi
    · simp [h] at hz
  · by_cases h : right
    · exact qRail (rb h) (bfree h) i (by simpa [h] using hz) hi
    · simp [h] at hz

private theorem map_closed_interval {Ω Ω' : CyclicPerm V}
    (mapOrder : ∀ L : List V, Ω.IsClockwiseSeq L → Ω'.IsClockwiseSeq (L.map H.tip))
    (bar : Ω.bar = S.Ω.bar) (bar' : Ω'.bar = U.Ω.bar)
    {a b x : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hx : x ∈ closedSocietyInterval Ω a b) :
    x ∈ S.Ω.bar ∧ H.tip x ∈ closedSocietyInterval Ω' (H.tip a) (H.tip b) := by
  rcases hx with (rfl | rfl) | hx
  · exact ⟨ha, Or.inl (Or.inl rfl)⟩
  · exact ⟨hb, Or.inl (Or.inr rfl)⟩
  · have xb := bar ▸ Ω.interval_subset_bar _ _ hx
    refine ⟨xb, Or.inr ⟨⟨bar'.symm ▸ H.tip_mem xb, ?_⟩, mapOrder _ hx.2⟩⟩
    rintro (e | e)
    · exact hx.1.2 (Or.inl (H.tip_injOn xb ha e))
    · exact hx.1.2 (Or.inr (H.tip_injOn xb hb e))

private theorem tip_interval_iff {a b x : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hx : x ∈ S.Ω.bar) (ab : a ≠ b) :
    H.tip x ∈ U.Ω.interval (H.tip a) (H.tip b) ↔ x ∈ S.Ω.interval a b := by
  have map' {a b : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (h : x ∈ S.Ω.interval a b) :
      H.tip x ∈ U.Ω.interval (H.tip a) (H.tip b) := by
    refine ⟨⟨H.tip_mem hx, ?_⟩, H.order _ h.2⟩
    rintro (e | e)
    · exact h.1.2 (Or.inl (H.tip_injOn hx ha e))
    · exact h.1.2 (Or.inr (H.tip_injOn hx hb e))
  refine ⟨fun h => ?_, map' ha hb⟩
  have xa : x ≠ a := fun e => h.1.2 (Or.inl (congrArg H.tip e))
  have xb : x ≠ b := fun e => h.1.2 (Or.inr (congrArg H.tip e))
  exact (S.Ω.mem_interval_or_interval_swap ha hb hx ab xa xb).resolve_right
    (fun hs => disjoint_left.1 (U.Ω.disjoint_interval_swap _ _) h (map' hb ha hs))

private theorem tip_closed_interval_iff {a b x : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hx : x ∈ S.Ω.bar) (ab : a ≠ b) :
    H.tip x ∈ closedSocietyInterval U.Ω (H.tip a) (H.tip b) ↔ x ∈ closedSocietyInterval S.Ω a b := by
  change (_ ∨ _) ↔ (_ ∨ _)
  exact or_congr (or_congr (H.tip_injOn.eq_iff hx ha) (H.tip_injOn.eq_iff hx hb)) (H.tip_interval_iff ha hb hx ab)

private theorem pair_rails_subset (x y : V) :
    (H.rail x).vertexSet ∪ (H.rail y).vertexSet ⊆ ⋃ z ∈ ({x, y} : Set V), (H.rail z).vertexSet :=
  union_subset (fun _ h => mem_iUnion₂.2 ⟨x, Or.inl rfl, h⟩) (fun _ h => mem_iUnion₂.2 ⟨y, Or.inr rfl, h⟩)

/-- Prolong a turtle neck and track the rail starts in its old support.
A new endpoint excluded by the neck interval was already excluded at
its old position. -/
theorem extend_turtle_neck {u v : V} {L : Graph V E} {Z : Set V} (uv : u ≠ v)
    (h : IsTurtleNeck S u v L Z) :
    ∃ (L' : Graph V E) (Z' A : Set V), L ≤ S.G ∧ IsTurtleNeck U (H.tip u) (H.tip v) L' Z' ∧
      (∀ z ∈ S.Ω.bar, H.tip z ∈ Z' → z ∈ Z) ∧ A ⊆ L.vertexSet ∩ S.Ω.bar ∧
      L'.vertexSet ⊆ L.vertexSet ∪ ⋃ x ∈ A, (H.rail x).vertexSet := by
  classical
  have full {P : Graph V E} (path : IsGraphPathWithEnds S.G P u v) (old : P.vertexSet ⊆ L.vertexSet)
      (Lcore : L ≤ S.G) (hu : u ∈ S.Ω.bar) (hv : v ∈ S.Ω.bar) :
      ∃ (L' : Graph V E) (Z' A : Set V), L ≤ S.G ∧ IsTurtleNeck U (H.tip u) (H.tip v) L' Z' ∧
        (∀ z ∈ S.Ω.bar, H.tip z ∈ Z' → z ∈ Z) ∧ A ⊆ L.vertexSet ∩ S.Ω.bar ∧
        L'.vertexSet ⊆ L.vertexSet ∪ ⋃ x ∈ A, (H.rail x).vertexSet := by
    obtain ⟨J, bump, support⟩ := H.extend_as_bump path uv hu hv
    refine ⟨J, ∅, {u, v}, Lcore, Or.inl ⟨bump, rfl⟩, fun _ _ h => h.elim, ?_, ?_⟩
    · rintro z (rfl | rfl)
      · exact ⟨old path.left_mem, hu⟩
      · exact ⟨old path.right_mem, hv⟩
    · rw [support, union_assoc]
      exact union_subset_union old (H.pair_rails_subset _ _)
  rcases h with ⟨bump, _⟩ | ⟨x, y, P, Q, hx, hy, hp, hq, meet, hL, hZ⟩
  · exact full bump.1.1 Subset.rfl bump.1.1.1 bump.1.2.2.1 bump.1.2.2.2
  · have Lsub : L ≤ S.G := hL.symm ▸ subgraphUnion_le hp.1.1.1 hq.1.1.1
    have vL : L.vertexSet = P.vertexSet ∪ Q.vertexSet := hL.symm ▸ vertexSet_subgraphUnion S.G P Q
    have hu := hp.1.2.2.1
    have hv := hq.1.2.2.1
    have xb := hp.1.2.2.2
    have yb := hq.1.2.2.2
    rcases receiver_normalize_split_turtle_neck S u v x y P Q uv hp hq meet with hp' | hq' | apart | ⟨W, eq, _, neck⟩
    · exact full hp'.1.1 (vL.symm ▸ subset_union_left) Lsub hu hv
    · exact full hq'.1.1.symm (vL.symm ▸ subset_union_right) Lsub hu hv
    · obtain ⟨P', hp', vP⟩ := H.extend_bump hp
      obtain ⟨Q', hq', vQ⟩ := H.extend_bump hq
      have pStarts : ({u, x} : Set V) ⊆ P.vertexSet ∩ S.Ω.bar := by
        rintro z (rfl | rfl)
        · exact ⟨hp.1.1.left_mem, hu⟩
        · exact ⟨hp.1.1.right_mem, xb⟩
      have qStarts : ({v, y} : Set V) ⊆ Q.vertexSet ∩ S.Ω.bar := by
        rintro z (rfl | rfl)
        · exact ⟨hq.1.1.left_mem, hv⟩
        · exact ⟨hq.1.1.right_mem, yb⟩
      have cover {B : Graph V E} {T : Graph V E} {x y : V}
          (h : T.vertexSet = B.vertexSet ∪ (H.rail x).vertexSet ∪ (H.rail y).vertexSet) :
          T.vertexSet ⊆ B.vertexSet ∪ ⋃ z ∈ ({x, y} : Set V), (H.rail z).vertexSet := by
        rw [h, union_assoc]
        exact union_subset_union Subset.rfl (H.pair_rails_subset _ _)
      have disj := (H.disjoint_with_rails hp.1.1.1.vertexSet_mono hq.1.1.1.vertexSet_mono
        pStarts qStarts apart).mono (cover vP) (cover vQ)
      have xy : x ≠ y := fun e => disjoint_left.1 apart hp.1.1.right_mem (e.symm ▸ hq.1.1.right_mem)
      have cond : (U.Ω.IsClockwise3 (H.tip u) (H.tip x) (H.tip y) ∨ H.tip x = H.tip u ∨ H.tip y = H.tip v) ↔
          (S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v) := by
        have uy : u ≠ y := fun e => disjoint_left.1 apart hp.1.1.left_mem (e.symm ▸ hq.1.1.right_mem)
        refine or_congr ⟨?_, fun h => H.order _ h⟩
          (or_congr (H.tip_injOn.eq_iff xb hu) (H.tip_injOn.eq_iff yb hv))
        intro h
        have htip : H.tip x ∈ U.Ω.interval (H.tip u) (H.tip y) :=
          ⟨⟨H.tip_mem xb, fun h => h.elim ((H.tip_injOn.ne_iff xb hu).2 hp.1.2.1.symm)
            ((H.tip_injOn.ne_iff xb yb).2 xy)⟩, h⟩
        exact ((H.tip_interval_iff hu yb xb uy).1 htip).2
      let B := {u, x} ∪ ({v, y} : Set V)
      let Z' := if U.Ω.IsClockwise3 (H.tip u) (H.tip x) (H.tip y) ∨ H.tip x = H.tip u ∨ H.tip y = H.tip v then
        closedSocietyInterval U.Ω (H.tip x) (H.tip y) else closedSocietyInterval U.Ω (H.tip y) (H.tip x)
      refine ⟨subgraphUnion U.G P' Q', Z', B, Lsub, Or.inr ⟨H.tip x, H.tip y, P', Q',
        (H.tip_closed_interval_iff hu hv xb uv).2 hx, (H.tip_closed_interval_iff hu hv yb uv).2 hy,
        hp', hq', fun z hz => (disjoint_left.1 disj hz.1 hz.2).elim, rfl, ?_⟩, ?_, ?_, ?_⟩
      · rw [ite_eq_right ((H.tip_injOn.ne_iff xb yb).2 xy)]
      · intro z hz h'z
        rw [hZ, ite_eq_right xy]
        by_cases hc : S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v
        · rw [ite_eq_left hc]
          exact (H.tip_closed_interval_iff xb yb hz xy).1 ((ite_eq_left (cond.2 hc) : Z' = _) ▸ h'z)
        · rw [ite_eq_right hc]
          exact (H.tip_closed_interval_iff yb xb hz xy.symm).1 ((ite_eq_right (fun hn => hc (cond.1 hn)) : Z' = _) ▸ h'z)
      · rw [vL]
        exact union_subset (fun _ h => ⟨Or.inl (pStarts h).1, (pStarts h).2⟩)
          (fun _ h => ⟨Or.inr (qStarts h).1, (qStarts h).2⟩)
      · rw [vertexSet_subgraphUnion, vL]
        refine union_subset ((cover vP).trans (union_subset_union subset_union_left ?_))
          ((cover vQ).trans (union_subset_union subset_union_right ?_))
        · intro z hz
          obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 hz
          exact mem_iUnion₂.2 ⟨x, Or.inl hx, h⟩
        · intro z hz
          obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 hz
          exact mem_iUnion₂.2 ⟨x, Or.inr hx, h⟩
    · exact full ((eq ▸ neck.1.1 : IsGraphPathWithEnds S.G (subgraphUnion S.G P Q) u v))
        (hL.symm ▸ Subset.rfl) Lsub hu hv

include H in
/-- Preserve a doublecross by extending the connector at its boundary
ends and leaving its attachments to the old bump paths in place. -/
theorem extend_separated_doublecross (h : HasSeparatedDoublecross S) : HasSeparatedDoublecross U := by
  classical
  obtain ⟨u, v, P, Q, a, b, Ω, orientation, cw, paths, apart, qpath, apos, bpos, away⟩ := h
  have bar : Ω.bar = S.Ω.bar := orientation.elim (fun h => h ▸ rfl) (fun h => h ▸ rfl)
  let A : Society V E := {S with Ω := Ω, bar_subset := bar.symm ▸ S.bar_subset}
  have abumps (i : Fin 4) : IsBump A (P i) (u i) (v i) := by
    have h := paths i
    exact ⟨⟨h.1.1, h.1.2.1, bar.symm ▸ h.1.2.2.1, bar.symm ▸ h.1.2.2.2⟩,
      fun _ z => h.2 ⟨z.1, bar ▸ z.2⟩⟩
  obtain ⟨ne, awhere, bwhere⟩ := receiver_clockwise_doublecross_contacts A u v P abumps apart cw a b apos bpos
  obtain ⟨Ω', orient', bar', transfer⟩ : ∃ Ω' : CyclicPerm V, (Ω' = U.Ω ∨ Ω' = U.Ω.reverse) ∧
      Ω'.bar = U.Ω.bar ∧ ∀ L : List V, Ω.IsClockwiseSeq L → Ω'.IsClockwiseSeq (L.map H.tip) := by
    rcases orientation with eq | eq
    · exact ⟨U.Ω, Or.inl rfl, rfl, eq.symm ▸ H.order⟩
    · exact ⟨U.Ω.reverse, Or.inr rfl, rfl, eq.symm ▸ H.reverse_order⟩
  obtain ⟨B, Bump, support, apart'⟩ := H.extend_disjoint_bumps u v P paths apart
  have hu (i : Fin 4) : u i ∈ S.Ω.bar := (paths i).1.2.2.1
  have hv (i : Fin 4) : v i ∈ S.Ω.bar := (paths i).1.2.2.2
  have ends (i : Fin 4) {x c d : V} {X : Set V} (hc : c ∈ S.Ω.bar) (hd : d ∈ S.Ω.bar)
      (hX : X ⊆ S.Ω.bar) (pos : x ∈ ((P i).vertexSet ∪ closedSocietyInterval Ω c d) \ X) :
      (x ∉ (P i).vertexSet → x ∈ S.Ω.bar) ∧
      (if x ∉ (P i).vertexSet then H.tip x else x) ∈
        ((B i).vertexSet ∪ closedSocietyInterval Ω' (H.tip c) (H.tip d)) \ H.tip '' X := by
    have hi (free : x ∉ (P i).vertexSet) := H.map_closed_interval transfer bar bar' hc hd (pos.1.resolve_left free)
    refine ⟨fun free => (hi free).1, ?_⟩
    by_cases free : x ∉ (P i).vertexSet
    · rw [ite_eq_left free]
      refine ⟨Or.inr (hi free).2, ?_⟩
      rintro ⟨y, hy, eq⟩
      exact pos.2 ((H.tip_injOn (hX hy) (hi free).1 eq) ▸ hy)
    · rw [ite_eq_right free]
      have old : x ∈ (P i).vertexSet := not_not.mp free
      refine ⟨Or.inl ((support i).symm ▸ Or.inl (Or.inl old)), ?_⟩
      rintro ⟨y, hy, eq⟩
      exact disjoint_left.1 H.rimDisjoint ((paths i).1.1.1.vertexSet_mono old) (eq ▸ H.tip_mem (hX hy))
  have apos' := ends 0 (hv 3) (hu 1)
    (show ({u 1, v 0, v 3} : Set V) ⊆ S.Ω.bar from fun _ h => by
      rcases h with rfl | rfl | rfl
      · exact hu 1
      · exact hv 0
      · exact hv 3) apos
  have bpos' := ends 2 (hv 1) (hu 3)
    (show ({v 1, v 2, u 3} : Set V) ⊆ S.Ω.bar from fun _ h => by
      rcases h with rfl | rfl | rfl
      · exact hv 1
      · exact hv 2
      · exact hu 3) bpos
  obtain ⟨Q', qpath', qSupport⟩ := H.extend_path_ends qpath ne (a ∉ (P 0).vertexSet) (b ∉ (P 2).vertexSet)
    apos'.1 bpos'.1
  refine ⟨H.tip ∘ u, H.tip ∘ v, B, Q', _, _, Ω', orient', transfer _ cw, Bump, apart', qpath', ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, image_insert_eq, image_singleton] using apos'.2
  · simpa only [Function.comp_apply, image_insert_eq, image_singleton] using bpos'.2
  · exact H.connector_away paths qpath.1 support apos'.1 bpos'.1
      (fun free i h => free ((awhere i h) ▸ h)) (fun free i h => free ((bwhere i h) ▸ h)) qSupport away

private theorem rail_support_union {A A' B B' X Y : Set V}
    (hA : A' ⊆ A ∪ ⋃ x ∈ X, (H.rail x).vertexSet)
    (hB : B' ⊆ B ∪ ⋃ y ∈ Y, (H.rail y).vertexSet) :
    A' ∪ B' ⊆ A ∪ B ∪ ⋃ z ∈ X ∪ Y, (H.rail z).vertexSet := by
  apply union_subset
  · exact hA.trans (union_subset (subset_union_left.trans subset_union_left) (fun _ hm => by
      obtain ⟨x, hx, hw⟩ := mem_iUnion₂.1 hm
      exact Or.inr (mem_iUnion₂.2 ⟨x, Or.inl hx, hw⟩)))
  · exact hB.trans (union_subset (subset_union_right.trans subset_union_left) (fun _ hm => by
      obtain ⟨y, hy, hw⟩ := mem_iUnion₂.1 hm
      exact Or.inr (mem_iUnion₂.2 ⟨y, Or.inr hy, hw⟩)))

include H in
/-- Prolong the turtle's legs, neck, and body. Body ends at either leg
remain at their original attachment vertices, including attachments
strictly inside the old legs. Other body ends move to their private tips. -/
theorem extend_turtle (h : HasTurtle S) : HasTurtle U := by
  classical
  obtain ⟨u, v, P, L, Z, a, b, Q, cw, leg₀, leg₁, neck, legsApart, apart₀, apart₁, bne,
    ends, only₀, only₁, body⟩ := h
  have feet (i : Fin 3) : u i ∈ S.Ω.bar ∧ v i ∈ S.Ω.bar := by
    fin_cases i <;> exact ⟨cw.2.1 _ (by simp), cw.2.1 _ (by simp)⟩
  have uv : u 2 ≠ v 2 := by
    intro eq
    have eq' : (4 : ℕ) = 5 :=
      (List.Nodup.getElem_inj_iff cw.1 (i := 4) (j := 5) (hi := by simp) (hj := by simp)).1 eq
    contradiction
  have close₀ : v 2 ≠ u 0 := by
    intro eq
    have eq' : (5 : ℕ) = 0 :=
      (List.Nodup.getElem_inj_iff cw.1 (i := 5) (j := 0) (hi := by simp) (hj := by simp)).1 eq
    contradiction
  have close₁ : v 1 ≠ u 2 := by
    intro eq
    have eq' : (3 : ℕ) = 4 :=
      (List.Nodup.getElem_inj_iff cw.1 (i := 3) (j := 4) (hi := by simp) (hj := by simp)).1 eq
    contradiction
  have leg (i : Fin 2) : IsBump S (P i) (u (Fin.castSucc i)) (v (Fin.castSucc i)) := by
    fin_cases i
    · exact leg₀
    · exact leg₁
  have disjointLegs : Pairwise fun i j : Fin 2 => Disjoint (P i).vertexSet (P j).vertexSet := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact legsApart
    · exact legsApart.symm
    · exact (hij rfl).elim
  have legNeck (i : Fin 2) : Disjoint (P i).vertexSet L.vertexSet := by
    fin_cases i
    · exact apart₀
    · exact apart₁
  obtain ⟨B, newLeg, legSupport, newDisjoint⟩ :=
    H.extend_disjoint_bumps (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) P leg disjointLegs
  obtain ⟨L', Z', N, oldNeck, newNeck, avoidsZ, startsN, coverN⟩ := H.extend_turtle_neck uv neck
  obtain ⟨startOffLegs, startOffNeck, endOffNeck, _⟩ := receiver_turtle_body_contacts S u v P L Z
    a b cw leg neck legNeck (fun i => (body i).1) ends only₀ only₁
  let F := (P 0).vertexSet ∪ (P 1).vertexSet
  let F' := (B 0).vertexSet ∪ (B 1).vertexSet
  let J (i : Fin 2) : Set V := {u (Fin.castSucc i), v (Fin.castSucc i)}
  let K := J 0 ∪ J 1
  have legCore (i : Fin 2) := (leg i).1.1.1.vertexSet_mono
  have startsJ (i : Fin 2) : J i ⊆ (P i).vertexSet ∩ S.Ω.bar := by
    rintro _ (rfl | rfl)
    · exact ⟨(leg i).1.1.left_mem, (leg i).1.2.2.1⟩
    · exact ⟨(leg i).1.1.right_mem, (leg i).1.2.2.2⟩
  have coverB (i : Fin 2) : (B i).vertexSet ⊆ (P i).vertexSet ∪ ⋃ x ∈ J i, (H.rail x).vertexSet := by
    rw [legSupport i, union_assoc]
    exact union_subset_union Subset.rfl (H.pair_rails_subset _ _)
  have coversF : F' ⊆ F ∪ ⋃ x ∈ K, (H.rail x).vertexSet :=
    H.rail_support_union (coverB 0) (coverB 1)
  have startsK : K ⊆ F ∩ S.Ω.bar := by
    rintro x (hm | hm)
    · exact ⟨Or.inl (startsJ 0 hm).1, (startsJ 0 hm).2⟩
    · exact ⟨Or.inr (startsJ 1 hm).1, (startsJ 1 hm).2⟩
  have newLegNeck (i : Fin 2) : Disjoint (B i).vertexSet L'.vertexSet :=
    (H.disjoint_with_rails (legCore i) oldNeck.vertexSet_mono (startsJ i) startsN (legNeck i)).mono
      (coverB i) coverN
  have covers : F' ∪ L'.vertexSet ⊆ (F ∪ L.vertexSet) ∪ ⋃ x ∈ K ∪ N, (H.rail x).vertexSet :=
    H.rail_support_union coversF coverN
  have startsKN : K ∪ N ⊆ (F ∪ L.vertexSet) ∩ S.Ω.bar := by
    rintro x (hK | hN)
    · exact ⟨Or.inl (startsK hK).1, (startsK hK).2⟩
    · exact ⟨Or.inr (startsN hN).1, (startsN hN).2⟩
  have startBar (i : Fin 2) : a i ∈ S.Ω.bar := S.Ω.interval_subset_bar _ _ (body i).1.1
  have oldEnd (i : Fin 2) : b i ∉ F → b i ∈ S.Ω.interval (v 2) (u 2) := by
    intro free
    exact ((ends i).1.resolve_left free).resolve_left (fun e => (ends i).2 (e.elim Or.inr Or.inl))
  have finishBar (i : Fin 2) (free : b i ∉ F) : b i ∈ S.Ω.bar :=
    S.Ω.interval_subset_bar _ _ (oldEnd i free)
  have startNeEnd (i : Fin 2) : a i ≠ b i := by
    intro he
    by_cases h : b i ∈ F
    · exact h.elim (fun hp => startOffLegs i 0 (he.symm ▸ hp))
        (fun hp => startOffLegs i 1 (he.symm ▸ hp))
    · exact disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) (body i).1.1 (he.symm ▸ oldEnd i h)
  have coreEnd (i : Fin 2) : b i ∈ S.G.vertexSet :=
    (body i).2.1.1.vertexSet_mono (body i).2.1.right_mem
  let b' (i : Fin 2) := if b i ∉ F then H.tip (b i) else b i
  let a' := H.tip ∘ a
  have fixed (i : Fin 2) (h : b i ∈ F) : b' i = b i := ite_eq_right (not_not_intro h)
  have moved (i : Fin 2) (h : b i ∉ F) : b' i = H.tip (b i) := ite_eq_left h
  have movedRim (i : Fin 2) (h : b i ∉ F) : b' i ∈ U.Ω.bar := moved i h ▸ H.tip_mem (finishBar i h)
  have fixedRim (i : Fin 2) (h : b i ∈ F) : b' i ∉ U.Ω.bar :=
    fun hm => disjoint_left.1 H.rimDisjoint (coreEnd i) (fixed i h ▸ hm)
  have endDistinct : b' 0 ≠ b' 1 := by
    intro eq
    by_cases h₀ : b 0 ∈ F <;> by_cases h₁ : b 1 ∈ F
    · exact bne ((fixed 0 h₀).symm.trans (eq.trans (fixed 1 h₁)))
    · exact fixedRim 0 h₀ (eq.symm ▸ movedRim 1 h₁)
    · exact fixedRim 1 h₁ (eq ▸ movedRim 0 h₀)
    · exact bne (H.tip_injOn (finishBar 0 h₀) (finishBar 1 h₁)
        ((moved 0 h₀).symm.trans (eq.trans (moved 1 h₁))))
  have retainLeg (i j : Fin 2) (hm : b i ∈ (P j).vertexSet) : b' i ∈ (B j).vertexSet := by
    have hF : b i ∈ F := by
      fin_cases j
      · exact Or.inl hm
      · exact Or.inr hm
    rw [fixed i hF, legSupport j]
    exact Or.inl (Or.inl hm)
  have recoverLeg (i j : Fin 2) (hm : b' i ∈ (B j).vertexSet) : b i ∈ (P j).vertexSet := by
    rw [legSupport j] at hm
    have rail {x : V} (hx : x ∈ S.Ω.bar) (legx : x ∈ (P j).vertexSet)
        (hm : b' i ∈ (H.rail x).vertexSet) : b i ∈ (P j).vertexSet := by
      by_cases hf : b i ∈ F
      · have eq : b i = x := mem_singleton_iff.1
          (H.meetsCore x hx ▸ ⟨fixed i hf ▸ hm, coreEnd i⟩)
        exact eq.symm ▸ legx
      · have eq : H.tip (b i) = H.tip x := mem_singleton_iff.1
          (H.meetsRim x hx ▸ ⟨moved i hf ▸ hm, H.tip_mem (finishBar i hf)⟩)
        exact (H.tip_injOn (finishBar i hf) hx eq).symm ▸ legx
    rcases hm with (hp | hr) | hr
    · by_cases hf : b i ∈ F
      · exact fixed i hf ▸ hp
      · exact (disjoint_left.1 H.rimDisjoint (legCore j hp) (movedRim i hf)).elim
    · exact rail (leg j).1.2.2.1 (leg j).1.1.left_mem hr
    · exact rail (leg j).1.2.2.2 (leg j).1.1.right_mem hr
  have recoverInterval (i : Fin 2) {x y : V} (hx : x ∈ S.Ω.bar) (hy : y ∈ S.Ω.bar) (hxy : x ≠ y)
      (hm : b' i ∈ closedSocietyInterval U.Ω (H.tip x) (H.tip y)) :
      b i ∈ closedSocietyInterval S.Ω x y := by
    by_cases hf : b i ∈ F
    · refine (fixedRim i hf ?_).elim
      rcases hm with (he | he) | hm
      · exact he.symm ▸ H.tip_mem hx
      · exact he.symm ▸ H.tip_mem hy
      · exact U.Ω.interval_subset_bar _ _ hm
    · exact (H.tip_closed_interval_iff hx hy (finishBar i hf) hxy).1 (moved i hf ▸ hm)
  have newEnd (i : Fin 2) :
      b' i ∈ (F' ∪ closedSocietyInterval U.Ω (H.tip (v 2)) (H.tip (u 2))) \ {H.tip (u 2), H.tip (v 2)} := by
    by_cases hf : b i ∈ F
    · refine ⟨Or.inl (hf.elim (fun hp => Or.inl (retainLeg i 0 hp)) (fun hp => Or.inr (retainLeg i 1 hp))), ?_⟩
      rintro (h | h)
      · exact fixedRim i hf (h.symm ▸ H.tip_mem (feet 2).1)
      · exact fixedRim i hf (h.symm ▸ H.tip_mem (feet 2).2)
    · have hin : b i ∈ closedSocietyInterval S.Ω (v 2) (u 2) := Or.inr (oldEnd i hf)
      rw [moved i hf]
      refine ⟨Or.inr ((H.tip_closed_interval_iff (feet 2).2 (feet 2).1 (finishBar i hf) uv.symm).2 hin), ?_⟩
      rintro (he | he)
      · exact (ends i).2 (Or.inl (H.tip_injOn (finishBar i hf) (feet 2).1 he))
      · exact (ends i).2 (Or.inr (H.tip_injOn (finishBar i hf) (feet 2).2 he))
  have newOnly (j : Fin 2) {x y : V} (hx : x ∈ S.Ω.bar) (hy : y ∈ S.Ω.bar) (ne : x ≠ y)
      (no : ¬ ({b 0, b 1} : Set V) ⊆ (P j).vertexSet ∪ closedSocietyInterval S.Ω x y) :
      ¬ ({b' 0, b' 1} : Set V) ⊆ (B j).vertexSet ∪ closedSocietyInterval U.Ω (H.tip x) (H.tip y) := by
    intro hall
    apply no
    have go (i : Fin 2) (hm : b' i ∈ (B j).vertexSet ∪ closedSocietyInterval U.Ω (H.tip x) (H.tip y)) :
        b i ∈ (P j).vertexSet ∪ closedSocietyInterval S.Ω x y :=
      hm.elim (fun hp => Or.inl (recoverLeg i j hp)) (fun hi => Or.inr (recoverInterval i hx hy ne hi))
    rintro _ (rfl | rfl)
    · exact go 0 (hall (Or.inl rfl))
    · exact go 1 (hall (Or.inr rfl))
  have newStart (i : Fin 2) : a' i ∈ U.Ω.interval (H.tip (u 2)) (H.tip (v 2)) \ Z' :=
    ⟨(H.tip_interval_iff (feet 2).1 (feet 2).2 (startBar i) uv).2 (body i).1.1,
      fun hz => (body i).1.2 (avoidsZ _ (startBar i) hz)⟩
  choose T paths support using fun i => H.extend_path_ends (body i).2.1 (startNeEnd i) True (b i ∉ F)
    (fun _ => startBar i) (finishBar i)
  have hpaths (i : Fin 2) : IsGraphPathWithEnds U.G (T i) (a' i) (b' i) := by
    simpa only [a', b', Function.comp_apply, ite_true] using paths i
  have vs (i : Fin 2) : (T i).vertexSet =
      (Q i).vertexSet ∪ (H.rail (a i)).vertexSet ∪ (if b i ∉ F then (H.rail (b i)).vertexSet else ∅) := by
    simpa only [ite_true] using support i
  have newAway (i : Fin 2) :
      Disjoint ((T i).vertexSet \ {a' i, b' i}) (F' ∪ L'.vertexSet ∪ U.Ω.bar) := by
    let A := (Q i).vertexSet \ {b' i}
    let X := ({a i} : Set V) ∪ if b i ∉ F then {b i} else ∅
    have hA : A ⊆ S.G.vertexSet := fun _ hw => (body i).2.1.1.vertexSet_mono hw.1
    have hB : F ∪ L.vertexSet ⊆ S.G.vertexSet :=
      union_subset (union_subset (legCore 0) (legCore 1)) oldNeck.vertexSet_mono
    have hX : X ⊆ A ∩ S.Ω.bar := by
      rintro x (rfl | hx)
      · refine ⟨⟨(body i).2.1.left_mem, ?_⟩, startBar i⟩
        intro he
        by_cases hf : b i ∈ F
        · exact startNeEnd i (he.trans (fixed i hf))
        · exact disjoint_left.1 H.rimDisjoint ((body i).2.1.1.vertexSet_mono (body i).2.1.left_mem)
            (he.symm ▸ movedRim i hf)
      · by_cases hf : b i ∉ F
        · have eq : x = b i := by rwa [ite_eq_left hf, mem_singleton_iff] at hx
          subst x
          refine ⟨⟨(body i).2.1.right_mem, ?_⟩, finishBar i hf⟩
          intro he
          exact disjoint_left.1 H.rimDisjoint (coreEnd i) (he.symm ▸ movedRim i hf)
        · simp [hf] at hx
    have avoidCore : Disjoint A (F ∪ L.vertexSet) := by
      refine disjoint_left.2 fun z ⟨hz, hb'⟩ hF => ?_
      have endpt : z ∈ ({a i, b i} : Set V) := by
        by_contra hm
        exact disjoint_left.1 (body i).2.2 ⟨hz, hm⟩ (Or.inl hF)
      rcases endpt with rfl | rfl
      · exact hF.elim (fun h => h.elim (startOffLegs i 0) (startOffLegs i 1)) (startOffNeck i)
      · exact hF.elim (fun h => hb' ((fixed i h).symm)) (endOffNeck i)
    have coverBody : (T i).vertexSet \ {a' i, b' i} ⊆ A ∪ ⋃ x ∈ X, (H.rail x).vertexSet := by
      intro z hz
      rw [vs i] at hz
      rcases hz.1 with (hQ | ha) | hb
      · exact Or.inl ⟨hQ, fun he => hz.2 (Or.inr he)⟩
      · exact Or.inr (mem_iUnion₂.2 ⟨a i, Or.inl rfl, ha⟩)
      · by_cases hf : b i ∉ F
        · rw [ite_eq_left hf] at hb
          exact Or.inr (mem_iUnion₂.2 ⟨b i, Or.inr (by simp [hf]), hb⟩)
        · simp [hf] at hb
    refine ((H.disjoint_with_rails hA hB hX startsKN avoidCore).mono coverBody covers).union_right ?_
    refine disjoint_left.2 fun z ⟨hz, ends⟩ rim => ?_
    rw [vs i] at hz
    rcases hz with (hQ | ha) | hb
    · exact disjoint_left.1 H.rimDisjoint ((body i).2.1.1.vertexSet_mono hQ) rim
    · exact ends (Or.inl (mem_singleton_iff.1 (H.meetsRim (a i) (startBar i) ▸ ⟨ha, rim⟩)))
    · by_cases hf : b i ∉ F
      · rw [ite_eq_left hf] at hb
        exact ends (Or.inr ((mem_singleton_iff.1 (H.meetsRim (b i) (finishBar i hf) ▸ ⟨hb, rim⟩)).trans (moved i hf).symm))
      · simp [hf] at hb
  exact ⟨H.tip ∘ u, H.tip ∘ v, B, L', Z', a', b', T, H.order _ cw, newLeg 0, newLeg 1,
    newNeck, newDisjoint (by decide), newLegNeck 0, newLegNeck 1, endDistinct, newEnd,
    newOnly 0 (feet 2).2 (feet 0).1 close₀ only₀,
    newOnly 1 (feet 1).2 (feet 2).1 close₁ only₁, fun i => ⟨newStart i, hpaths i, newAway i⟩⟩

include H in
/-- Every named obstruction persists when the full boundary is carried
to the registered rim. -/
theorem extend_obstruction (h : HasSocietyObstruction S) : HasSocietyObstruction U := by
  rcases h with ht | hc | hg | hd
  · exact Or.inl (H.extend_turtle ht)
  · exact Or.inr (Or.inl (H.extend_three_crossed_paths hc))
  · exact Or.inr ((H.extend_gridlet hg).imp_right Or.inl)
  · exact Or.inr (Or.inr (Or.inr (H.extend_separated_doublecross hd)))

end ReceiverBoundaryProlongation

end Paper2.HighTangle
