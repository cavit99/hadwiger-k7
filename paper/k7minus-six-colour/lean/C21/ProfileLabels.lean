import C21.CoverageCheck
import C21.NineCases
import C21.Slots

namespace C21.ProfileEncoding

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open C21.CoverageCheck C21.CoverageData C21.Graph

private def edgeList : Array (Fin 7 × Fin 7) :=
  #[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),
    (2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

def index (i j : Fin 7) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  a*(13-a)/2 + (b-a-1)

private theorem indexed : ∀ i j : Fin 7, i ≠ j →
    edgeList[index i j]?.getD (0,0) = (i,j) ∨ edgeList[index i j]?.getD (0,0) = (j,i) := by decide

noncomputable def missing (R : SimpleGraph (Fin 7)) (i : Nat) : Bool := by
  classical exact decide (¬ R.Adj (edgeList[i]?.getD (0,0)).1 (edgeList[i]?.getD (0,0)).2)

theorem missing_iff {R : SimpleGraph (Fin 7)} {i j : Fin 7} (ne : i ≠ j) :
    missing R (index i j) = true ↔ ¬R.Adj i j := by
  classical
  change decide (¬ R.Adj (edgeList[index i j]?.getD (0,0)).1
    (edgeList[index i j]?.getD (0,0)).2) = true ↔ _
  rcases indexed i j ne with eq | eq
  · rw [eq]; simp
  · rw [eq]; simp [R.adj_comm]

private def field (d position : Nat) : Fin 7 := Fin.ofNat' 7 ((d >>> position) % 8)

private def starCentre (d : Nat) := field d 21
private def s1 (d : Nat) := field d 24
private def s2 (d : Nat) := field d 27
private def s3 (d : Nat) := field d 30

private def StarOK (d : Nat) : Prop :=
  let v := starCentre d
  let a := s1 d
  let b := s2 d
  let c := s3 d
  v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  (edgeMask d).testBit (index v a) = true ∧ (edgeMask d).testBit (index v b) = true ∧
  (edgeMask d).testBit (index v c) = true

private instance (d : Nat) : Decidable (StarOK d) := by unfold StarOK; dsimp; infer_instance

set_option maxRecDepth 100000 in
private theorem starsOK : ∀ i : Fin stars.size, StarOK stars[i] := by decide

theorem legality (R : SimpleGraph (Fin 7)) [DecidableRel R.Adj]
    (degree : ∀ v, 4 ≤ (Finset.univ.filter (R.Adj v)).card) (i : Fin stars.size) :
    ¬Agrees (missing R) (edgeMask stars[i]) true := by
  classical
  let d := stars[i]
  let v := starCentre d
  let a := s1 d
  let b := s2 d
  let c := s3 d
  obtain ⟨hva,hvb,hvc,hab,hac,hbc,ha,hb,hc⟩ := starsOK i
  intro agrees
  have va : ¬R.Adj v a := (missing_iff hva).mp (agrees _ ha)
  have vb : ¬R.Adj v b := (missing_iff hvb).mp (agrees _ hb)
  have vc : ¬R.Adj v c := (missing_iff hvc).mp (agrees _ hc)
  let T : Finset (Fin 7) := {v,a,b,c}
  let N := Finset.univ.filter (R.Adj v)
  have nv : v ∉ ({a,b,c} : Finset (Fin 7)) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
      (show v ≠ a ∧ v ≠ b ∧ v ≠ c from ⟨hva,hvb,hvc⟩)
  have na : a ∉ ({b,c} : Finset (Fin 7)) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
      (show a ≠ b ∧ a ≠ c from ⟨hab,hac⟩)
  have four : T.card = 4 := by
    rw [show T = insert v {a,b,c} from rfl,Finset.card_insert_of_not_mem nv,
      Finset.card_insert_of_not_mem na,Finset.card_pair (show b ≠ c from hbc)]
  have disj : Disjoint T N := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    have adj := (Finset.mem_filter.mp hn).2
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact R.loopless _ adj
    · exact va adj
    · exact vb adj
    · exact vc adj
  have limit := (T ∪ N).card_le_univ
  rw [Finset.card_union_of_disjoint disj,four,Fintype.card_fin] at limit
  have bound : 4 ≤ N.card := degree v
  omega

def slot (x : Fin 9) : Slot (Fin 7) :=
  if h : x.val < 7 then .root ⟨x.val,h⟩ else if x = 7 then .centre else .exterior

private def perm (d : Nat) (v : Fin 7) : Fin 7 := field d (25+3*v.val)

def mapSlot {R S : Type} (f : R → S) : Slot R → Slot S
  | .root r => .root (f r)
  | .centre => .centre
  | .exterior => .exterior

theorem mapSlot_inj {R S : Type} {f : R → S} (inj : Function.Injective f) : Function.Injective (mapSlot f) := by
  rintro (a|_|_) (b|_|_) eq <;> simp_all [mapSlot,inj.eq_iff]

def row (d : Nat) : Fin 9 := Fin.ofNat' 9 ((d >>> 21) % 16)

def templ (d : Nat) : Slot (Fin 7) → Slot (Fin 7) → Bool
  | .root a, .root b => decide (a ≠ b) && (edgeMask d).testBit (index a b)
  | .root _, .centre | .centre, .root _ => true
  | .root a, .exterior | .exterior, .root a => decide (a ≠ 0)
  | _, _ => false

def mapping (d : Nat) (x : Fin 9) := mapSlot (perm d) (slot x)

def Valid (d : Nat) : Prop :=
  (∀ x y, mapping d x = mapping d y → x = y) ∧
  (∀ x y, (NineCases.graph (row d)).Adj x y → templ d (mapping d x) (mapping d y) = true)

private instance (d : Nat) : Decidable (Valid d) := by unfold Valid; infer_instance

def MappingsValid : Prop := ∀ i : Fin profiles.size, Valid profiles[i]
instance : Decidable MappingsValid := inferInstanceAs (Decidable (∀ i : Fin profiles.size, Valid profiles[i]))

/-- Iterating the data itself lets the kernel check each numeral once without fetching
the same row by index for every pair of vertices in the profile. -/
def MappingListValid : Prop := profiles.toList.all (fun d => decide (Valid d)) = true
instance : Decidable MappingListValid := inferInstanceAs (Decidable
  (profiles.toList.all (fun d => decide (Valid d)) = true))

theorem mappings_of_list (checked : MappingListValid) : MappingsValid := by
  intro i
  exact of_decide_eq_true ((List.all_eq_true.mp checked) _ (Array.getElem_mem_toList i.isLt))

end C21.ProfileEncoding
