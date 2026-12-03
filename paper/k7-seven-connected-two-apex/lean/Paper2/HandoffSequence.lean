module

public import Paper2.HandoffRails
public import Paper2.HandoffTwists

@[expose] public section

namespace Paper2.Handoff

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

def port (k : Fin 8) (r : Fin 2) : Fin 17 :=
  ⟨2 * k.val + r.val, by have := k.isLt; have := r.isLt; omega⟩

def gateLeft (k : Fin 7) : Fin 8 := k.castSucc
def gateRight (k : Fin 7) : Fin 8 := k.succ

def rungZone (k : Fin 3) : Fin 8 :=
  ⟨2 * k.val, by have := k.isLt; omega⟩

/-- The early and late contact positions of seven successive twists on
two disjoint paths. The earlier contact determines the division between
the two consecutive port intervals on that rail. -/
structure GatePositions (G : SimpleGraph V) where
  first : Fin 2 → V
  last : Fin 2 → V
  rail : ∀ r, G.Walk (first r) (last r)
  path : ∀ r, (rail r).IsPath
  disjoint : Pairwise fun r s => Disjoint {x | x ∈ (rail r).support} {x | x ∈ (rail s).support}
  early : Fin 7 → Fin 2 → ℕ
  late : Fin 7 → Fin 2 → ℕ
  contacts_order : ∀ j r, early j r < late j r
  contacts_le : ∀ j r, late j r ≤ (rail r).length
  separated : ∀ ⦃i j⦄, i < j → ∀ r, late i r < early j r

namespace GatePositions

variable (P : GatePositions G)

def lo (i : Fin 8) (r : Fin 2) : ℕ :=
  if h : 0 < i.val then P.early ⟨i.val - 1, by have := i.isLt; omega⟩ r + 1 else 0

def hi (i : Fin 8) (r : Fin 2) : ℕ :=
  if h : i.val < 7 then P.early ⟨i.val, h⟩ r else (P.rail r).length

theorem lo_first (r : Fin 2) : P.lo 0 r = 0 := rfl

theorem hi_last (r : Fin 2) : P.hi 7 r = (P.rail r).length := rfl

theorem hi_gate (i : Fin 7) (r : Fin 2) : P.hi (gateLeft i) r = P.early i r := by
  simp [hi, gateLeft, i.isLt]

theorem lo_gate (i : Fin 7) (r : Fin 2) : P.lo (gateRight i) r = P.early i r + 1 := by
  simp [lo, gateRight]

theorem late_le_hi (i : Fin 7) (r : Fin 2) :
    P.late i r ≤ P.hi (gateRight i) r := by
  by_cases h : i.val + 1 < 7
  · have h' : i < (⟨i.val + 1, h⟩ : Fin 7) := Nat.lt_succ_self _
    simpa [hi, gateRight, h] using (P.separated h' r).le
  · simpa [hi, gateRight, h] using P.contacts_le i r

theorem lo_le_hi (i : Fin 8) (r : Fin 2) : P.lo i r ≤ P.hi i r := by
  cases i using Fin.cases with
  | zero => rw [P.lo_first]; exact Nat.zero_le _
  | succ i =>
    rw [show i.succ = gateRight i from rfl, P.lo_gate]
    exact (P.contacts_order i r).trans_le (P.late_le_hi i r)

theorem hi_le_length (i : Fin 8) (r : Fin 2) : P.hi i r ≤ (P.rail r).length := by
  unfold hi
  split
  · exact (P.contacts_order _ _).le.trans (P.contacts_le _ _)
  · exact le_rfl

theorem hi_lt_lo {i j : Fin 8} (hij : i < j) (r : Fin 2) :
    P.hi i r < P.lo j r := by
  have hil : i.val < 7 := by have := j.isLt; change i.val < j.val at hij; omega
  have hj : 0 < j.val := by change i.val < j.val at hij; omega
  unfold hi lo
  rw [dite_eq_left hil, dite_eq_left hj]
  let i' : Fin 7 := ⟨i.val, hil⟩
  let j' : Fin 7 := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hle : i' ≤ j' := by
    change i.val ≤ j.val - 1
    change i.val < j.val at hij
    omega
  rcases hle.eq_or_lt with he | he
  · change P.early i' r < P.early j' r + 1
    rw [he]
    exact Nat.lt_succ_self _
  · exact ((P.contacts_order i' r).trans (P.separated he r)).trans (Nat.lt_succ_self _)

def ports : RailPorts G where
  first := P.first
  last := P.last
  rail := P.rail
  isPath := P.path
  disjoint := P.disjoint
  lo := P.lo
  hi := P.hi
  orders := P.lo_le_hi
  within := P.hi_le_length
  gaps := fun _ _ h => P.hi_lt_lo h

theorem port_region (hub : Set V) (k : Fin 8) (r : Fin 2) :
    P.ports.region hub (port k r) = P.ports.support k r := by
  classical
  have h : (port k r).val < 16 := by
    have := k.isLt
    have := r.isLt
    change 2 * k.val + r.val < 16
    omega
  rw [RailPorts.region, dite_eq_left h]
  have hk : RailPorts.slot (port k r) h = k := Fin.ext (by
    have := r.isLt
    change (2 * k.val + r.val) / 2 = k.val
    omega)
  have hr : RailPorts.side (port k r) = r := Fin.ext (by
    have := r.isLt
    change (2 * k.val + r.val) % 2 = r.val
    omega)
  rw [hk, hr]

theorem mem_port {hub : Set V} (k : Fin 8) (r : Fin 2) {j : ℕ}
    (hj : P.lo k r ≤ j) (hk : j ≤ P.hi k r) :
    (P.rail r).getVert j ∈ P.ports.region hub (port k r) := by
  rw [P.port_region]
  change (P.rail r).getVert j ∈ (((P.rail r).drop (P.lo k r)).take (P.hi k r - P.lo k r)).support
  have he := (((P.rail r).drop (P.lo k r)).take (P.hi k r - P.lo k r)).getVert_mem_support
    (j - P.lo k r)
  have eq : (((P.rail r).drop (P.lo k r)).take (P.hi k r - P.lo k r)).getVert
      (j - P.lo k r) = (P.rail r).getVert j := by
    rw [Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right (Nat.sub_le_sub_right hk _),
      Nat.add_sub_of_le hj]
  exact eq ▸ he

theorem early_in_port (hub : Set V) (k : Fin 7) (r : Fin 2) :
    (P.rail r).getVert (P.early k r) ∈ P.ports.region hub (port (gateLeft k) r) := by
  rw [← P.hi_gate k r]
  exact P.mem_port _ _ (P.lo_le_hi _ _) le_rfl

theorem late_in_port (hub : Set V) (k : Fin 7) (r : Fin 2) :
    (P.rail r).getVert (P.late k r) ∈ P.ports.region hub (port (gateRight k) r) := by
  apply P.mem_port _ _ _ (P.late_le_hi k r)
  rw [P.lo_gate]
  exact P.contacts_order k r

theorem first_in_port (hub : Set V) (r : Fin 2) :
    P.first r ∈ P.ports.region hub (port 0 r) := by
  simpa only [Walk.getVert_zero] using
    (P.mem_port (hub := hub) 0 r (j := 0) (P.lo_first r).le (Nat.zero_le _))

theorem last_in_port (hub : Set V) (r : Fin 2) :
    P.last r ∈ P.ports.region hub (port 7 r) := by
  rw [← (P.rail r).getVert_length, ← P.hi_last r]
  exact P.mem_port _ _ (P.lo_le_hi _ _) le_rfl

/-- The graph edge on each rail at a division lies between consecutive
vertices, regardless of how long the interval between the twist feet is. -/
theorem straight_gap {crossed : Bool} {i j : Fin 17} (h : (i, j) ∈ straightEdges crossed)
    (hi : i.val < 16) (hj : j.val < 16) :
    P.hi (RailPorts.slot i hi) (RailPorts.side i) + 1 =
      P.lo (RailPorts.slot j hj) (RailPorts.side j) := by
  have equal_slots : ∃ k : Fin 7,
      RailPorts.slot i hi = gateLeft k ∧ RailPorts.slot j hj = gateRight k ∧
      RailPorts.side i = RailPorts.side j := by
    revert crossed i j
    decide
  obtain ⟨k, hk, hk', hs⟩ := equal_slots
  rw [hk, hk', hs, P.hi_gate, P.lo_gate]

/-- Reorient the two crossed walks from the early side of the gate to
the late side. The other rail is indexed by reversal on `Fin 2`. -/
def crossConnector (hub : Set V) (i : Fin 7)
    (W : CrossedPaths G (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support})
      ((P.rail 0).getVert (P.early i 0)) ((P.rail 0).getVert (P.late i 0))
      ((P.rail 1).getVert (P.early i 1)) ((P.rail 1).getVert (P.late i 1))) :
    (r : Fin 2) → ConnectingPath G
      (P.ports.region hub (port (gateLeft i) r))
      (P.ports.region hub (port (gateRight i) r.rev)) :=
  Fin.cases
    ⟨_, _, P.early_in_port hub i 0, P.late_in_port hub i 1, W.forward, W.forward_isPath⟩
    (Fin.cases
      ⟨_, _, P.early_in_port hub i 1, P.late_in_port hub i 0, W.backward.reverse, W.backward_isPath.reverse⟩
      (fun r => r.elim0))

theorem crossConnector_clean (hub : Set V) (i : Fin 7)
    (W : CrossedPaths G (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support})
      ((P.rail 0).getVert (P.early i 0)) ((P.rail 0).getVert (P.late i 0))
      ((P.rail 1).getVert (P.early i 1)) ((P.rail 1).getVert (P.late i 1))) (r : Fin 2) :
    Disjoint (P.crossConnector hub i W r).interior
      (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support}) := by
  apply Set.disjoint_left.2
  rintro x ⟨hx, hx₁, hx₂⟩ hr
  fin_cases r
  · exact (W.forward_clean x hx hr).elim hx₁ hx₂
  · change x ∈ W.backward.reverse.support at hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact (W.backward_clean x hx hr).elim hx₂ hx₁

theorem crossConnector_disjoint (hub : Set V) (i : Fin 7)
    (W : CrossedPaths G (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support})
      ((P.rail 0).getVert (P.early i 0)) ((P.rail 0).getVert (P.late i 0))
      ((P.rail 1).getVert (P.early i 1)) ((P.rail 1).getVert (P.late i 1))) :
    Pairwise fun r s => Disjoint
      (P.crossConnector hub i W r).interior (P.crossConnector hub i W s).interior := by
  have h : Disjoint (P.crossConnector hub i W 0).interior
      (P.crossConnector hub i W 1).interior := by
    apply Set.disjoint_left.2
    rintro x ⟨hx, _, _⟩ ⟨hy, _, _⟩
    change x ∈ W.backward.reverse.support at hy
    rw [Walk.support_reverse, List.mem_reverse] at hy
    exact Set.disjoint_left.1 W.disjoint hx hy
  intro r s hne
  fin_cases r <;> fin_cases s
  · exact (hne rfl).elim
  · exact h
  · exact h.symm
  · exact (hne rfl).elim

end GatePositions

def spokeZone (i : Fin 6) : Fin 8 := i.castAdd 2

def returnSide (crossed : Bool) (r : Fin 2) : Fin 2 :=
  if crossed then r.rev else r

/-- Crosses, rungs, contacts with the seventh bag, and exterior returns.
The straight edges are supplied by the paths themselves. -/
abbrev ConnectorIndex := (Fin 7 × Fin 2) ⊕ (Fin 3 ⊕ (Fin 6 ⊕ Fin 2))

def ConnectorIndex.start : ConnectorIndex → Fin 17
  | .inl (i, r) => port (gateLeft i) r
  | .inr (.inl i) => port (rungZone i) 0
  | .inr (.inr (.inl i)) => port (spokeZone i) 0
  | .inr (.inr (.inr r)) => port 0 r

def ConnectorIndex.finish (crossed : Bool) : ConnectorIndex → Fin 17
  | .inl (i, r) => port (gateRight i) r.rev
  | .inr (.inl i) => port (rungZone i) 1
  | .inr (.inr (.inl _)) => 16
  | .inr (.inr (.inr r)) => port 7 (returnSide crossed r)

/-- The odd blocks carry the gate crossings. A rung and a contact in
the same even block leave the same port, so can share interior vertices.
Returns have a block of their own and have disjoint interiors. -/
def ConnectorIndex.block : ConnectorIndex → Fin 16
  | .inl (i, _) => ⟨2 * i.val + 1, by have := i.isLt; omega⟩
  | .inr (.inl i) => ⟨4 * i.val, by have := i.isLt; omega⟩
  | .inr (.inr (.inl i)) => ⟨2 * i.val, by have := i.isLt; omega⟩
  | .inr (.inr (.inr _)) => 15

theorem ConnectorIndex.cover (crossed : Bool) (i j : Fin 17) (hij : i < j)
    (h : (graph crossed).Adj i j) (hs : (i, j) ∉ straightEdges crossed) :
    ∃ t : ConnectorIndex, t.start = i ∧ t.finish crossed = j := by
  revert crossed i j
  decide

private theorem ConnectorIndex.same_block (i j : ConnectorIndex) (h : i.block = j.block)
    (hne : i.start ≠ j.start) :
    (∃ k r s, r ≠ s ∧ i = .inl (k, r) ∧ j = .inl (k, s)) ∨
      ∃ r s, r ≠ s ∧ i = .inr (.inr (.inr r)) ∧ j = .inr (.inr (.inr s)) := by
  rcases i with ⟨i, a⟩ | i | i | i <;> rcases j with ⟨j, b⟩ | j | j | j <;>
    have hval := congrArg Fin.val h <;>
    simp only [ConnectorIndex.block] at hval <;> try omega
  · have he : i = j := Fin.ext (by omega)
    subst j
    exact Or.inl ⟨i, a, b, fun hab => hne (by subst b; rfl), rfl, rfl⟩
  · have he : i = j := Fin.ext (by omega)
    subst j
    exact (hne rfl).elim
  · have he : rungZone i = spokeZone j := Fin.ext (by
      change 2 * i.val = j.val
      omega)
    exact (hne (congrArg (fun k => port k 0) he)).elim
  · have he : spokeZone i = rungZone j := Fin.ext (by
      change i.val = 2 * j.val
      omega)
    exact (hne (congrArg (fun k => port k 0) he)).elim
  · have he : i = j := Fin.ext (by omega)
    subst j
    exact (hne rfl).elim
  · exact Or.inr ⟨i, j, fun hij => hne (by subst j; rfl), rfl, rfl⟩

/-- The geometric data in one sequence. All non-return path interiors
are contained in the corresponding section, and the two return
interiors lie outside those sections. -/
structure GateRouting (P : GatePositions G) (hub : Set V) (crossed : Bool) where
  hubConnected : (G.induce hub).Connected
  hubDisjoint : ∀ r, Disjoint {x | x ∈ (P.rail r).support} hub
  gate : ∀ i : Fin 7, CrossedPaths G (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support})
    ((P.rail 0).getVert (P.early i 0)) ((P.rail 0).getVert (P.late i 0))
    ((P.rail 1).getVert (P.early i 1)) ((P.rail 1).getVert (P.late i 1))
  rung : ∀ i : Fin 3, ConnectingPath G (P.ports.region hub (port (rungZone i) 0))
    (P.ports.region hub (port (rungZone i) 1))
  spoke : ∀ i : Fin 6, ConnectingPath G (P.ports.region hub (port (spokeZone i) 0))
    (P.ports.region hub 16)
  returns : ∀ r : Fin 2, G.Walk (P.first r) (P.last (returnSide crossed r))
  returnPaths : ∀ r, (returns r).IsPath
  returnDisjoint : Pairwise fun r s => Disjoint {v | v ∈ (returns r).support} {v | v ∈ (returns s).support}
  returnClean : ∀ r x, x ∈ (returns r).support → x ≠ P.first r →
    x ≠ P.last (returnSide crossed r) → x ∉ hub ∪ ⋃ s, {v | v ∈ (P.rail s).support}
  rungClean : ∀ i, Disjoint (rung i).interior (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support})
  spokeClean : ∀ i, Disjoint (spoke i).interior (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support})

namespace GateRouting

variable {P : GatePositions G} {hub : Set V} {crossed : Bool}
variable (W : GateRouting P hub crossed)

private def transport {A B A' B' : Set V} (hA : A = A') (hB : B = B')
    (p : ConnectingPath G A B) : ConnectingPath G A' B' := hA ▸ hB ▸ p

private theorem transport_interior {A B A' B' : Set V} (hA : A = A') (hB : B = B')
    (p : ConnectingPath G A B) : (transport hA hB p).interior = p.interior := by
  subst A'
  subst B'
  rfl

def path (e : ConnectorIndex) :
    ConnectingPath G (P.ports.region hub e.start) (P.ports.region hub (e.finish crossed)) :=
  match e with
  | .inl (i, r) => P.crossConnector hub i (W.gate i) r
  | .inr (.inl i) => W.rung i
  | .inr (.inr (.inl i)) => W.spoke i
  | .inr (.inr (.inr r)) => ⟨_, _, P.first_in_port hub r, P.last_in_port hub _, W.returns r, W.returnPaths r⟩

theorem clean (e : ConnectorIndex) :
    Disjoint (W.path e).interior (hub ∪ ⋃ r, {v | v ∈ (P.rail r).support}) := by
  rcases e with ⟨i, r⟩ | i | i | r
  · exact P.crossConnector_clean hub i (W.gate i) r
  · exact W.rungClean i
  · exact W.spokeClean i
  · exact Set.disjoint_left.2 (fun x ⟨hx, hx₁, hx₂⟩ hr => W.returnClean r x hx hx₁ hx₂ hr)

theorem independent_same_block (e f : ConnectorIndex) (h : e.block = f.block) (hne : e.start ≠ f.start) :
    Disjoint (W.path e).interior (W.path f).interior := by
  rcases ConnectorIndex.same_block e f h hne with ⟨i, r, s, hrs, rfl, rfl⟩ | ⟨r, s, hrs, rfl, rfl⟩
  · exact P.crossConnector_disjoint hub i (W.gate i) hrs
  · exact (W.returnDisjoint hrs).mono (fun _ hx => hx.1) (fun _ hx => hx.1)

/-- A sequence of seven actual twists with its private blocks and two
exterior returns realises the three-handoff minor. -/
theorem hasK7Minor (area : Fin 16 → Set V) (harea : Pairwise fun i j => Disjoint (area i) (area j))
    (hscope : ∀ e, (W.path e).interior ⊆ area e.block) : HasK7Minor G := by
  have hregion (i : Fin 17) :
      P.ports.region hub i ⊆ hub ∪ ⋃ r, {v | v ∈ (P.rail r).support} := by
    classical
    by_cases hi : i.val < 16
    · rw [RailPorts.region, dite_eq_left hi]
      intro v hv
      exact Or.inr (mem_iUnion.2 ⟨RailPorts.side i, P.ports.support_subset_rail _ _ hv⟩)
    · rw [RailPorts.region, dite_eq_right hi]
      exact subset_union_left
  have aux (i j : Fin 17) (hij : i < j) (h : (graph crossed).Adj i j)
      (hs : (i, j) ∉ straightEdges crossed) :
      ∃ e : ConnectorIndex, e.start = i ∧ e.finish crossed = j :=
    ConnectorIndex.cover crossed i j hij h hs
  choose k hstart hend using aux
  let Q ⦃i j : Fin 17⦄ (hij : i < j) (h : (graph crossed).Adj i j)
      (hs : (i, j) ∉ straightEdges crossed) :=
    transport (congrArg _ (hstart i j hij h hs)) (congrArg _ (hend i j hij h hs))
      (W.path (k i j hij h hs))
  have hQ (i j : Fin 17) (hij : i < j) (h : (graph crossed).Adj i j)
      (hs : (i, j) ∉ straightEdges crossed) : (Q hij h hs : ConnectingPath G
      (P.ports.region hub i) (P.ports.region hub j)).interior = (W.path (k i j hij h hs)).interior := by
    exact transport_interior _ _ _
  apply P.ports.hasK7Minor W.hubConnected W.hubDisjoint (fun _ _ h => P.straight_gap h) @Q
  · intro i j hij h hs l
    rw [hQ i j hij h hs]
    exact (W.clean _).mono_right (hregion l)
  · intro i j l m hij hlm h h' hs hs' hne
    rw [hQ i j hij h hs, hQ l m hlm h' hs']
    let a := k i j hij h hs
    let b := k l m hlm h' hs'
    by_cases hblock : a.block = b.block
    · exact W.independent_same_block a b hblock (fun he => hne
        ((hstart i j hij h hs).symm.trans (he.trans (hstart l m hlm h' hs'))))
    · exact (harea hblock).mono (hscope _) (hscope _)

end GateRouting

end Paper2.Handoff
