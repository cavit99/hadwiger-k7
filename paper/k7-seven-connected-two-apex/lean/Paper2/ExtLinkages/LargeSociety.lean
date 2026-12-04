module

public import Paper2.Basic
public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

/-! The general-graph society predicates used by the high-tangle interface
for KNTWlarge Theorems 11.1 and 11.2. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set GraphMinor GraphMinor.GM09 Graph

variable {V E : Type}

def IsPlanarTruncation (S U : Society V E) (N : Neighborhood V E) : Prop :=
  U.G ≤ S.G ∧ N.G ≤ S.G ∧ subgraphUnion S.G U.G N.G = S.G ∧
    N.Ω = S.Ω ∧ N.Ω₀ = U.Ω ∧ V(U.G) ∩ V(N.G) = U.Ω.bar ∧ N.IsRural

def IsNestedSociety (S : Society V E) (s : ℕ) : Prop :=
  ∃ U N, IsPlanarTruncation S U N ∧
    ∃ (P : Presentation N) (C : Fin s → Graph V E),
      Surface.IsClosedDisc P.Δ₀ ∧ N.IsNest P C

def IsBump (S : Society V E) (P : Graph V E) (a b : V) : Prop :=
  S.IsOmegaPathWithEnds P a b ∧ V(P) ∩ S.Ω.bar ⊆ {a, b}

def closedSocietyInterval (Ω : CyclicPerm V) (a b : V) : Set V :=
  {a, b} ∪ Ω.interval a b

def HasThreeCrossedPaths (S : Society V E) : Prop :=
  ∃ (u v : Fin 3 → V) (P : Fin 3 → Graph V E),
    S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 0, v 1, v 2] ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    Pairwise fun i j => Disjoint V(P i) V(P j)

def HasGridlet (S : Society V E) : Prop :=
  ∃ (u v : Fin 4 → V) (P : Fin 4 → Graph V E),
    (S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2] ∨
      S.Ω.IsClockwiseSeq [u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2] ∨
      (v 1 = u 3 ∧ S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, v 0, v 3, v 2])) ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    ∀ i j, i ≠ j → ∀ w ∈ V(P i) ∩ V(P j),
      w = v 1 ∧ w = u 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))

def HasSeparatedDoublecross (S : Society V E) : Prop :=
  ∃ (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V),
    (let L := [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3]
     S.Ω.IsClockwiseSeq L ∨ S.Ω.IsClockwiseSeq L.reverse) ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
    IsGraphPathWithEnds S.G Q a b ∧
    a ∈ (V(P 0) ∪ closedSocietyInterval S.Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
    b ∈ (V(P 2) ∪ closedSocietyInterval S.Ω (v 1) (u 3)) \ {v 1, v 2, u 3} ∧
    Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))

/-- The order on the eight bump ends also determines the direction of
both intervals used for the connector. The flag requires disjointness
of the whole connector from the four bumps when set. -/
def HasSeparatedDoublecrossOrientedWith (S : Society V E) (wholeConnector : Bool) : Prop :=
  ∃ (Ω : CyclicPerm V) (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V),
    (Ω = S.Ω ∨ Ω = S.Ω.reverse) ∧
    Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
    IsGraphPathWithEnds S.G Q a b ∧
    a ∈ (V(P 0) ∪ closedSocietyInterval Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
    b ∈ (V(P 2) ∪ closedSocietyInterval Ω (v 1) (u 3)) \ {v 1, v 2, u 3} ∧
    Disjoint (if wholeConnector then V(Q) else V(Q) \ {a, b}) (⋃ i, V(P i))

/-- The orientation-consistent separated doublecross. -/
def HasSeparatedDoublecrossOriented (S : Society V E) : Prop :=
  HasSeparatedDoublecrossOrientedWith S false

/-- The orientation-consistent separated doublecross with a connector
disjoint from the four bumps. -/
def HasSeparatedDoublecrossOrientedDisjoint (S : Society V E) : Prop :=
  HasSeparatedDoublecrossOrientedWith S true

theorem hasSeparatedDoublecrossOriented_of_disjoint {S : Society V E}
    (h : HasSeparatedDoublecrossOrientedDisjoint S) : HasSeparatedDoublecrossOriented S := by
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hQi⟩ := h
  exact ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hQi.mono_left sdiff_subset⟩

open Classical in
def IsTurtleNeck (S : Society V E) (u v : V) (L : Graph V E) (Z : Set V) : Prop :=
  (IsBump S L u v ∧ Z = ∅) ∨
    ∃ (x y : V) (P Q : Graph V E),
      x ∈ closedSocietyInterval S.Ω u v ∧ y ∈ closedSocietyInterval S.Ω u v ∧
      IsBump S P u x ∧ IsBump S Q v y ∧
      V(P) ∩ V(Q) ⊆ ({u, x} : Set V) ∩ {v, y} ∧ L = subgraphUnion S.G P Q ∧
      Z = (if x = y then {x}
        else if S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v then closedSocietyInterval S.Ω x y
        else closedSocietyInterval S.Ω y x)

/-- The flag adds vertex-disjointness of the bodies to the turtle witness. -/
def HasTurtleWith (S : Society V E) (disjointBodies : Bool) : Prop :=
  ∃ (u v : Fin 3 → V) (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V)
    (a b : Fin 2 → V) (Q : Fin 2 → Graph V E),
    S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
    IsBump S (P 0) (u 0) (v 0) ∧ IsBump S (P 1) (u 1) (v 1) ∧
    IsTurtleNeck S (u 2) (v 2) L Z ∧ Disjoint V(P 0) V(P 1) ∧
    Disjoint V(P 0) V(L) ∧ Disjoint V(P 1) V(L) ∧ b 0 ≠ b 1 ∧
    (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
    ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
    ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
    (let bodies := ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧
        IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
        Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar)
     if disjointBodies then bodies ∧ Disjoint V(Q 0) V(Q 1) else bodies)

def HasTurtle (S : Society V E) : Prop := HasTurtleWith S false

def HasDisjointBodyTurtle (S : Society V E) : Prop := HasTurtleWith S true

theorem hasTurtle_of_disjoint_bodies {S : Society V E} (h : HasDisjointBodyTurtle S) :
    HasTurtle S := by
  obtain ⟨u, v, P, L, Z, a, b, Q, hcw, hP₀, hP₁, hL, hd, hd₀, hd₁,
    hb, hbmem, hex₀, hex₁, hQ, _⟩ := h
  exact ⟨u, v, P, L, Z, a, b, Q, hcw, hP₀, hP₁, hL, hd, hd₀, hd₁, hb, hbmem, hex₀, hex₁, hQ⟩

def HasSocietyObstruction (S : Society V E) : Prop :=
  HasTurtle S ∨ HasThreeCrossedPaths S ∨ HasGridlet S ∨ HasSeparatedDoublecross S

def HasSocietyObstructionOriented (S : Society V E) : Prop :=
  HasTurtle S ∨ HasThreeCrossedPaths S ∨ HasGridlet S ∨ HasSeparatedDoublecrossOriented S

private theorem reverse_first_hit
    {f g : V → V} {A X : Set V} (hf : MapsTo f A A) (hg : LeftInvOn g f A)
    {x y : V} (hx : x ∈ A) (hxX : x ∈ X)
    (h : ∃ k : ℕ, 1 ≤ k ∧ (f^[k]) x = y ∧ ∀ j : ℕ, 1 ≤ j → j < k → (f^[j]) x ∉ X) :
    ∃ k : ℕ, 1 ≤ k ∧ (g^[k]) y = x ∧ x ∈ X ∧ ∀ j : ℕ, 1 ≤ j → j < k → (g^[j]) y ∉ X := by
  have hinv (n : ℕ) (z : V) (hz : z ∈ A) : (g^[n]) ((f^[n]) z) = z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hg (hf.iterate n hz), ih]
  obtain ⟨k, hk, rfl, hmin⟩ := h
  refine ⟨k, hk, hinv k x hx, hxX, ?_⟩
  intro j hj hjk
  have h : (g^[j]) ((f^[k]) x) = (f^[k - j]) x := by
    conv_lhs => rw [show k = j + (k - j) by omega]
    rw [Function.iterate_add_apply, hinv j _ (hf.iterate (k - j) hx)]
  rw [h]
  exact hmin _ (by omega) (by omega)

private theorem firstHitIn_reverse_iff {Ω : CyclicPerm V} {X : Set V} {x y : V}
    (hx : x ∈ Ω.bar) (hy : y ∈ Ω.bar) (hxX : x ∈ X) (hyX : y ∈ X) :
    Ω.reverse.FirstHitIn X y x ↔ Ω.FirstHitIn X x y := by
  constructor
  · rintro ⟨k, hk, he, _, hmin⟩
    exact reverse_first_hit Ω.reverse.bijOn.mapsTo (fun _ h => Ω.toFun_invFunBar h) hy hyX
      ⟨k, hk, he, hmin⟩
  · rintro ⟨k, hk, he, _, hmin⟩
    exact reverse_first_hit Ω.bijOn.mapsTo (fun _ h => Ω.invFunBar_toFun h) hx hxX
      ⟨k, hk, he, hmin⟩

private theorem clockwise_reverse_of_hits {Ω Ψ : CyclicPerm V}
    (hb : Ω.bar = Ψ.bar)
    (hh : ∀ {X : Set V} {x y : V}, x ∈ Ω.bar → y ∈ Ω.bar → x ∈ X → y ∈ X →
      Ω.FirstHitIn X x y → Ψ.FirstHitIn X y x)
    {L : List V} (h : Ω.IsClockwiseSeq L) : Ψ.IsClockwiseSeq L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, fun v hv => hb ▸ h.2.1 v (List.mem_reverse.mp hv), ?_⟩
  intro i hi
  have hlen : i < L.length := by simpa using hi
  let j := L.length - 1 - ((i + 1) % L.length)
  have hj : j < L.length := by dsimp [j]; omega
  have hnext : (j + 1) % L.length = L.length - 1 - i := by
    dsimp [j]
    by_cases hlt : i + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      omega
    · have he : i + 1 = L.length := by omega
      rw [he, Nat.mod_self, show L.length - 1 - 0 + 1 = L.length by omega, Nat.mod_self]
      omega
  have hm : {v | v ∈ L.reverse} = {v | v ∈ L} := Set.ext (fun _ => List.mem_reverse)
  rw [hm, List.getElem_reverse, List.getElem_reverse]
  have hx := h.2.2 j hj
  have h' := hh (h.2.1 _ (List.getElem_mem hj)) (h.2.1 _ (List.getElem_mem _))
    (List.getElem_mem hj) (List.getElem_mem _) hx
  simpa only [hnext, List.length_reverse, j] using h'

/-- Reversing the cyclic permutation reverses each clockwise sequence. -/
theorem clockwiseSeq_reverse_iff {Ω : CyclicPerm V} {L : List V} :
    Ω.reverse.IsClockwiseSeq L.reverse ↔ Ω.IsClockwiseSeq L := by
  constructor
  · intro h
    rw [← List.reverse_reverse L]
    exact clockwise_reverse_of_hits (Ω := Ω.reverse) (Ψ := Ω) rfl
      (fun hx hy hxX hyX h => (firstHitIn_reverse_iff (Ω := Ω) hy hx hyX hxX).mp h) h
  · exact clockwise_reverse_of_hits (Ω := Ω) (Ψ := Ω.reverse) rfl
      (fun hx hy hxX hyX h => (firstHitIn_reverse_iff (Ω := Ω) hx hy hxX hyX).mpr h)

/-- The reversed interval runs between the same ends in the opposite direction. -/
theorem interval_reverse_eq (Ω : CyclicPerm V) (x y : V) :
    Ω.reverse.interval x y = Ω.interval y x := by
  ext v
  change (v ∈ Ω.bar \ {x, y} ∧ Ω.reverse.IsClockwiseSeq [x, v, y]) ↔
    (v ∈ Ω.bar \ {y, x} ∧ Ω.IsClockwiseSeq [y, v, x])
  rw [show ([x, v, y] : List V) = [y, v, x].reverse from rfl, clockwiseSeq_reverse_iff, pair_comm]

/-- Crossings are unchanged by reversing the boundary orientation. -/
theorem crosses_reverse_iff {Ω : CyclicPerm V} {a b c d : V} :
    Ω.reverse.Crosses a b c d ↔ Ω.Crosses a b c d := by
  unfold CyclicPerm.Crosses
  have h (L : List V) : Ω.reverse.IsClockwiseSeq L ↔ Ω.IsClockwiseSeq L.reverse := by
    simpa only [List.reverse_reverse] using (clockwiseSeq_reverse_iff (Ω := Ω) (L := L.reverse))
  rw [h, h]
  exact or_comm

private theorem clockwise_lists_eq {Ω : CyclicPerm V} {L M : List V}
    (hL : Ω.IsClockwiseSeq L) (hM : Ω.IsClockwiseSeq M)
    (hset : {v | v ∈ L} = {v | v ∈ M}) (hhead : L.head? = M.head?) : L = M := by
  classical
  have hfin : L.toFinset = M.toFinset := by
    ext v
    simpa only [List.mem_toFinset, mem_ofPred_eq] using Set.ext_iff.mp hset v
  have hlen : L.length = M.length := by
    simpa only [List.toFinset_card_of_nodup hL.1, List.toFinset_card_of_nodup hM.1] using
      congrArg Finset.card hfin
  apply List.ext_getElem hlen
  intro i
  induction i with
  | zero =>
    intro hl hm
    exact Option.some.inj (by simpa only [List.head?_eq_getElem?, List.getElem?_eq_getElem hl,
      List.getElem?_eq_getElem hm] using hhead)
  | succ i ih =>
    intro hl hm
    have hiL : i < L.length := by omega
    have hiM : i < M.length := by omega
    have htL : Ω.FirstHitIn {v | v ∈ L} L[i] L[i + 1] := by
      simpa only [Nat.mod_eq_of_lt hl] using hL.2.2 i hiL
    have htM : Ω.FirstHitIn {v | v ∈ M} M[i] M[i + 1] := by
      simpa only [Nat.mod_eq_of_lt hm] using hM.2.2 i hiM
    rw [hset, ih hiL hiM] at htL
    exact htL.unique htM

private theorem insert_clockwise_after_head {Ω : CyclicPerm V} {x a y : V} {T : List V}
    (h : Ω.IsClockwiseSeq (x :: y :: T)) (ha : a ∈ Ω.interval x y) :
    Ω.IsClockwiseSeq (x :: a :: y :: T) := by
  classical
  let X : Set V := {v | v ∈ x :: y :: T}
  have hxX : x ∈ X := by simp [X]
  have hyX : y ∈ X := by simp [X]
  have hxbar := h.2.1 x (by simp)
  have hyhit : Ω.FirstHitIn X x y := by
    have hf := h.2.2 0 (by simp)
    simpa only [X, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < (x :: y :: T).length by simp),
      List.getElem_cons_zero, List.getElem_cons_succ] using hf
  obtain ⟨n, hn, hn_eq, _, hn_min⟩ := hyhit
  obtain ⟨m, hm, hm_eq, _, hm_min⟩ := (Ω.isClockwise3_iff.mp ha.2).2.2.2.2.2.2.1
  have hmn : m < n := by
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact hmn
    · exact (ha.1.2 (Or.inr (hm_eq.symm.trans hn_eq))).elim
    · exact (hm_min n hn hnm (hn_eq.symm ▸ Or.inr (Or.inr rfl))).elim
  have haX : a ∉ X := fun h => hn_min m hm hmn (hm_eq.symm ▸ h)
  let W := insert a X
  have hW : W ⊆ Ω.bar := insert_subset ha.1.1 (fun v hv => h.2.1 v hv)
  have hh : Ω.FirstHitIn W x a := by
    refine ⟨m, hm, hm_eq, mem_insert _ _, fun j hj hjm hjW => ?_⟩
    rcases hjW with hja | hjX
    · exact hm_min j hj hjm (Or.inr (Or.inl hja))
    · exact hn_min j hj (hjm.trans hmn) hjX
  obtain ⟨M, _, hM, hzero, hcw⟩ :=
    Ω.exists_isClockwiseSeq_of_subset_bar hW (mem_insert_of_mem a hxX)
  have hxM : x ∈ M := show x ∈ {v | v ∈ M} from hM.symm ▸ mem_insert_of_mem a hxX
  have haM : a ∈ M := show a ∈ {v | v ∈ M} from hM.symm ▸ mem_insert a X
  cases M with
  | nil => simp at hxM
  | cons z R =>
    have hz : z = x := hzero (by simp)
    subst z
    cases R with
    | nil => exact (ha.1.2 (Or.inl (by simpa using haM))).elim
    | cons b R =>
      have hb : b = a := by
        have hf := hcw.2.2 0 (by simp)
        rw [hM] at hf
        have hf' : Ω.FirstHitIn W x b := by
          simpa only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < (x :: b :: R).length by simp),
            List.getElem_cons_zero, List.getElem_cons_succ] using hf
        exact hf'.unique hh
      subst b
      have hRcw : Ω.IsClockwiseSeq (x :: R) :=
        hcw.sublist ((List.Sublist.refl R).cons a |>.cons_cons x)
      have haR : a ∉ R := fun har =>
        (List.nodup_cons.mp (List.nodup_cons.mp hcw.1).2).1 har
      have hXR : {v | v ∈ x :: R} = X := by
        ext v
        constructor
        · intro hv
          have hmV : v ∈ {v | v ∈ x :: a :: R} := by
            rcases List.mem_cons.mp hv with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
          have hWv : v ∈ W := hM ▸ hmV
          rcases hWv with rfl | hv
          · rcases List.mem_cons.mp hv with he | htail
            · exact (ha.1.2 (Or.inl he)).elim
            · exact (haR htail).elim
          · exact hv
        · intro hv
          have hvM : v ∈ {v | v ∈ x :: a :: R} := hM.symm ▸ mem_insert_of_mem a hv
          rcases List.mem_cons.mp hvM with rfl | hvM
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hvM with rfl | hvM
            · exact (haX hv).elim
            · exact List.mem_cons_of_mem _ hvM
      have he := clockwise_lists_eq hRcw h hXR rfl
      obtain rfl : R = y :: T := List.cons.inj he |>.2
      exact hcw

/-- Insert a new point in the interval between two successive entries of
a clockwise sequence. -/
theorem insert_in_clockwise_gap {Ω : CyclicPerm V} {x a y : V} {L R : List V}
    (h : Ω.IsClockwiseSeq (L ++ x :: y :: R)) (ha : a ∈ Ω.interval x y) :
    Ω.IsClockwiseSeq (L ++ x :: a :: y :: R) := by
  have hrot : Ω.IsClockwiseSeq (x :: y :: (R ++ L)) := h.append_comm
  have hin := insert_clockwise_after_head hrot ha
  exact (show Ω.IsClockwiseSeq ((x :: a :: y :: R) ++ L) from hin).append_comm

/-- Shared edges may be assigned to the annulus, keeping the graph and
boundary of the annulus intact. -/
theorem IsPlanarTruncation.exists_composition {S U : Society V E} {N : Neighborhood V E}
    (h : IsPlanarTruncation S U N) :
    ∃ U' : Society V E, S.IsComposition U' N ∧ U'.Ω = U.Ω := by
  obtain ⟨hU, hN, hunion, hΩ, hΩ₀, hinter, _⟩ := h
  let U' : Society V E :=
    ⟨U.G.deleteEdges E(N.G), U.Ω, U.finite_V, U.finite_E.subset sdiff_subset, U.bar_subset⟩
  have hv : V(U.G) ∪ V(N.G) = V(S.G) :=
    (vertexSet_subgraphUnion S.G U.G N.G).symm.trans (congrArg Graph.vertexSet hunion)
  have he : E(U.G) ∪ E(N.G) = E(S.G) :=
    (edgeSet_subgraphUnion hU hN).symm.trans (congrArg Graph.edgeSet hunion)
  refine ⟨U', ⟨⟨⟨deleteEdges_le.trans hU, hN, hv, ?_, ?_⟩, hΩ ▸ N.bar_subset⟩,
    hΩ, hΩ₀, hinter.symm⟩, rfl⟩
  · change (E(U.G) \ E(N.G)) ∪ E(N.G) = E(S.G)
    rwa [union_comm, union_sdiff_self, union_comm]
  · exact disjoint_sdiff_left

/-- A connector entirely inside the gap between the first two right
ends is accepted by the reversed-order branch of the integration
predicate. The connector can be a single boundary edge. -/
theorem hasSeparatedDoublecross_of_reverse_gap {S : Society V E}
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {Q : Graph V E} {a b : V}
    (hcw : S.Ω.IsClockwiseSeq [v 3, v 2, u 3, u 2, v 1, b, a, v 0, u 1, u 0])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQint : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))) :
    HasSeparatedDoublecross S := by
  let L := [v 3, v 2, u 3, u 2, v 1, b, a, v 0, u 1, u 0]
  have hnd : L.Nodup := hcw.1
  have hne {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
      L[i] ≠ L[j] := fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
  refine ⟨u, v, P, Q, a, b, Or.inr ?_, hP, hd, hQ, ?_, ?_, hQint⟩
  · refine hcw.sublist ?_
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · refine ⟨Or.inr (Or.inr ?_), ?_⟩
    · exact S.Ω.mem_interval_of_lt hcw (i₁ := 0) (i₂ := 6) (i₃ := 8)
        (by decide) (by decide) (by simp)
    · rintro (h | h | h)
      · exact hne (i := 6) (j := 8) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 6) (j := 7) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 6) (j := 0) (by simp [L]) (by simp [L]) (by decide) h
  · refine ⟨Or.inr (Or.inr ?_), ?_⟩
    · have hcw' : S.Ω.IsClockwiseSeq ([v 1, b, a, v 0, u 1, u 0] ++ [v 3, v 2, u 3, u 2]) :=
        (show S.Ω.IsClockwiseSeq ([v 3, v 2, u 3, u 2] ++ [v 1, b, a, v 0, u 1, u 0]) from hcw).append_comm
      exact S.Ω.mem_interval_of_lt hcw' (i₁ := 0) (i₂ := 1) (i₃ := 8)
        (by decide) (by decide) (by simp)
    · rintro (h | h | h)
      · exact hne (i := 5) (j := 4) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 5) (j := 1) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 5) (j := 2) (by simp [L]) (by simp [L]) (by decide) h

end Paper2.ExtLinkages
