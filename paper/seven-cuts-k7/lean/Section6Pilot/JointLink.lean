import Section6Pilot.RouteAttachments
import Section6Pilot.JointRoute
import PaperFour.CriticalSixNoSevenAtCut

/-! Interpret the eleven-vertex conflict graph in the same two selected
models that supply the attachment requests. The triples may differ. -/
namespace Section6Pilot.Joint
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route

def decode (m : Nat) : Labels := univ.filter fun k => m.testBit k.val

@[simp] theorem mem_decode (m : Nat) (k : Fin 7) :
    k ∈ decode m ↔ m.testBit k.val = true := by simp [decode]

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    {D E : Labels} {g d i e j : Nat}
    (r : Selection G t A B D) (s : Selection G t B A E)

private theorem sideH (hd : D = decode d) (hi : r.I = decode i) (k : Fin 7)
    (h : sideEdge d i k.val 0 = true) : Touch G (r.model.M k) r.model.H := by
  apply r.left
  rw [hi, hd, mem_union, mem_decode, mem_decode]
  simpa [sideEdge] using h

private theorem sideL (hd : D = decode d) (hi : r.I = decode i) (k : Fin 7)
    (h : sideEdge d i k.val 1 = true) : Touch G (r.model.M k) r.model.L := by
  apply r.right
  refine mem_sdiff.mpr ⟨mem_univ _, fun hk => ?_⟩
  have out := (mem_sdiff.mp (r.sub hk)).2
  rw [hd, mem_decode] at out
  rw [hi, mem_decode] at hk
  simp [sideEdge, out, hk] at h

private theorem enlarge {X Y Z : Finset (Fin G.n)} (sub : X ⊆ Y)
    (h : Touch G X Z) : Touch G Y Z := by
  obtain ⟨x,hx,y,hy,a⟩ := h
  exact ⟨x,sub hx,y,hy,a⟩

variable (hg : ∀ k l, G.graph.Adj (t k) (t l) ↔ Census.bit g k l = true)
    (hd : D = decode d) (hi : r.I = decode i) (he : E = decode e) (hj : s.I = decode j)
include hg hd hi he hj

private theorem ordered (x y : Fin 11) (lt : x.val < y.val)
    (h : edge g d i e j x y = true) :
    Touch G (bags r.model s.model x) (bags r.model s.model y) := by
  simp only [edge, min_eq_left lt.le, max_eq_right lt.le, beq_iff_eq, ite_eq_right lt.ne] at h
  by_cases hy : y.val < 7
  · have hx := lt.trans hy
    rw [ite_eq_left hy] at h
    let a : Fin 7 := ⟨x.val,hx⟩
    let b : Fin 7 := ⟨y.val,hy⟩
    have ab : a < b := lt
    rw [bags, dite_eq_left hx, bags, dite_eq_left hy]
    exact ⟨_,mem_union_left _ (r.model.root a).1,_,mem_union_left _ (r.model.root b).1,
      (hg a b).mpr (by rw [Census.bit, ite_eq_left ab]; exact h)⟩
  rw [ite_eq_right hy] at h
  by_cases hx : x.val < 7
  · rw [ite_eq_left hx] at h
    rw [bags, dite_eq_left hx]
    let k : Fin 7 := ⟨x.val,hx⟩
    have ha : r.model.M k ⊆ r.model.M k ∪ s.model.M k := subset_union_left
    have hb : s.model.M k ⊆ r.model.M k ∪ s.model.M k := subset_union_right
    have casesY : y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := by omega
    rcases casesY with rfl | rfl | rfl | rfl
    · exact enlarge ha (sideH r hd hi k h)
    · exact enlarge ha (sideL r hd hi k h)
    · exact enlarge hb (sideH s he hj k h)
    · exact enlarge hb (sideL s he hj k h)
  rw [ite_eq_right hx] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  have c : (x = 7 ∧ y = 8) ∨ (x = 9 ∧ y = 10) := by omega
  rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact r.model.edge
  · exact s.model.edge

theorem contacts (x y : Fin 11) (h : edge g d i e j x y = true) :
    Touch G (bags r.model s.model x) (bags r.model s.model y) := by
  rcases lt_trichotomy x.val y.val with lt | eq | gt
  · exact ordered r s hg hd hi he hj x y lt h
  · simp [edge,eq] at h
  · have h' : edge g d i e j y x = true := by
      unfold edge at h ⊢
      rwa [min_comm, max_comm]
    obtain ⟨a,ha,b,hb,hab⟩ := ordered r s hg hd hi he hj y x gt h'
    exact ⟨b,hb,a,ha,hab.symm⟩

theorem selectedMinor (ab : Disjoint A B) (ta : Disjoint T A) (tb : Disjoint T B)
    {S : Bags} (cert : valid (edge g d i e j) S = true) :
    C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph :=
  lift G (bags r.model s.model) (fun k => (connected r.model s.model k).1)
    (fun k => (connected r.model s.model k).2) (apart r.model s.model ab ta tb)
    (contacts r s hg hd hi he hj) S cert

theorem conflict (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    {S : Bags} (cert : valid (edge g d i e j) S = true) : False := by
  have ta : Disjoint T A := disjoint_left.mpr fun {x} h => ((cut x).mp h).1
  have tb : Disjoint T B := disjoint_left.mpr fun {x} h => ((cut x).mp h).2
  obtain ⟨a,ha,_⟩ := r.model.edge
  obtain ⟨b,hb,_⟩ := s.model.edge
  have hcut : PaperFour.Cut G T := by
    refine ⟨A,⟨a,r.model.left ha⟩,ta.symm,?_,b,
      fun h => disjoint_left.mp sep.1 h (s.model.left hb),
      fun h => disjoint_left.mp tb h (s.model.left hb)⟩
    intro x hx
    obtain ⟨hx,y,hy,adj⟩ := PaperFour.Bundle.boundary_mem_iff.mp hx
    exact (cut x).mpr ⟨hx,fun h => sep.2 y hy x h adj⟩
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T crit card hcut
    (selectedMinor r s hg hd hi he hj sep.1 ta tb cert)

omit hg hd hi he hj in
/-- Negative-negative clause in continuation form. Only true selectors need
supply their corresponding selection, so this also works for pruned options. -/
theorem forbid {p : Nat → Prop} {u v : Nat}
    (crit : SevenColour.CriticalAt 6 G) (sep : G.Separated A B)
    (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (graph : ∀ k l, G.graph.Adj (t k) (t l) ↔ Census.bit g k l = true)
    {S : Bags} (cert : valid (edge g d i e j) S = true)
    (left : p u → ∃ r : Selection G t A B (decode d), r.I = decode i)
    (right : p v → ∃ s : Selection G t B A (decode e), s.I = decode j) :
    p u → p v → False := by
  intro hu hv
  obtain ⟨r,hr⟩ := left hu
  obtain ⟨s,hs⟩ := right hv
  exact conflict r s graph rfl hr rfl hs crit sep cut cert

#print axioms forbid
#print axioms contacts
#print axioms selectedMinor
#print axioms conflict
end Section6Pilot.Joint
