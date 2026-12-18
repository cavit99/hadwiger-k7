import Section6Pilot.IndexBasic

/-! The FamilySAT constructor up to (but not including) the spare loop.
The same arbitrary auxiliary assignment is used throughout. -/
namespace Section6Pilot.IndexBasic
open C21 C21.Graph Finset Family Section6Pilot.Membership

/-- Definitionally the continuation form from Fast.clause on positive rows. -/
def positive (v : Nat → Prop) : List Nat → Prop
  | [] => False
  | i::is => (¬ v i) → positive v is

theorem positive_of_mem {v : Nat → Prop} {i : Nat} {xs : List Nat}
    (hi : i ∈ xs) (hv : v i) : positive v xs := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    intro h
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (h hv).elim
    · exact ih hi

def row (ps : List Partition) (test : Partition → Bool) (off : Nat) : List Nat :=
  ((List.range ps.length).filter fun i => ps[i]?.any test).map fun i => off + i + 1

theorem row_of_entry {ps : List Partition} {test : Partition → Bool}
    {off : Nat} {v : Nat → Prop} {a : Set Partition}
    (readout : ∀ i (h : i < ps.length), ps[i] ∈ a → v (off + i + 1))
    (covered : ∀ p ∈ a, p ∈ ps) (witness : ∃ p ∈ a, test p = true) :
    positive v (row ps test off) := by
  obtain ⟨p,hp,ok⟩ := witness
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (covered p hp)
  refine positive_of_mem ?_ (readout i hi hp)
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,
    by simp [List.getElem?_eq_getElem hi,ok]⟩,rfl⟩

def stable (m : Nat) (s : Finset V) : Bool :=
  decide (∀ i ∈ s, ∀ j ∈ s, Census.bit m i j ≠ true)

def small (p : Partition) : Bool := decide (p.card ≤ 5)
def has (s : Finset V) (p : Partition) : Bool := decide (s ∈ p)

structure Init (m : Nat) (ps : List Partition) (v : Nat → Prop) : Prop where
  five : ∀ off, off = 0 ∨ off = ps.length → positive v (row ps small off)
  exactSet : ∀ off, off = 0 ∨ off = ps.length → ∀ s, s.Nonempty →
    stable m s = true → positive v (row ps (has s) off)
  forbid : ∀ i, i < ps.length → v (i+1) → v (ps.length+i+1) → False

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}
    {ws : List Word}

theorem init (agree : Realizes G t m) (ok : valid m ws = true)
    (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) (ha : A.Nonempty) (hb : B.Nonempty)
    (triple : ∃ s : Finset V, 3 ≤ s.card ∧ stable m s = true)
    (aux : Nat → Prop) :
    Init m (decode ws) (assign (decode ws) (family G t A) (family G t B) aux) := by
  let ps := decode ws
  let v := assign ps (family G t A) (family G t B) aux
  have transfer (s : Finset V) (h : stable m s = true) :
      ∀ i ∈ s, ∀ j ∈ s, ¬ G.graph.Adj (t i) (t j) :=
    fun i hi j hj e => of_decide_eq_true h i hi j hj ((agree i j).mpr e)
  have both (test : Partition → Bool)
      (ex : ∀ (X Y : Finset (Fin G.n)), G.Separated X Y →
        (∀ x, x ∈ T ↔ x ∉ X ∧ x ∉ Y) → X.Nonempty → Y.Nonempty →
        ∃ p ∈ family G t X, test p = true) :
      ∀ off, off = 0 ∨ off = ps.length → positive v (row ps test off) := by
    rintro off (rfl|rfl)
    · refine row_of_entry ?_ (fun _ h => certified ok agree h) (ex A B sep cut ha hb)
      intro i hi h
      rw [Nat.zero_add]
      exact (Membership.left i hi).mpr h
    · have rev : G.Separated B A :=
        ⟨sep.1.symm,fun x hx y hy e => sep.2 y hy x hx e.symm⟩
      exact row_of_entry (fun i hi h => (Membership.right i hi).mpr h)
        (fun _ h => certified ok agree h)
        (ex B A rev (fun x => (cut x).trans and_comm) hb ha)
  refine ⟨both small ?_, ?_, Membership.forbid t crit sep cut ps aux⟩
  · intro X Y hsep hcut hx hy
    obtain ⟨s,hs,h⟩ := triple
    obtain ⟨p,hp,hc⟩ := at_most_five t crit hsep hcut hx hy s hs (transfer s h)
    exact ⟨p,hp,decide_eq_true hc⟩
  · intro off ho s hn h
    refine both (has s) ?_ off ho
    intro X Y hsep hcut hx hy
    obtain ⟨p,hp,hc⟩ := exact_block t crit hsep hcut hx hy s hn (transfer s h)
    exact ⟨p,hp,decide_eq_true hc⟩

#print axioms init
end Section6Pilot.IndexBasic
