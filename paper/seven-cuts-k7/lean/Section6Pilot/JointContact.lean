import Section6Pilot.JointCaseBase
import Section6Pilot.JointRoute
import PaperFour.CriticalSixNoSevenAtCut
namespace Section6Pilot.JointCase
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open scoped Classical
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
variable {g d e i j : Nat}

theorem contact (r : Selection G t A B (labels d)) (hi : r.I = labels i)
    (x : Fin 7) (b : Nat) (h : sideEdge d i x.val b = true) :
    Touch G (r.model.M x) (if b == 0 then r.model.H else r.model.L) := by
  have mem (n : Nat) : x ∈ labels n ↔ n.testBit x.val = true := by simp [labels]
  unfold sideEdge at h
  split at h
  · rename_i hb
    rw [ite_eq_left hb]
    apply r.left
    rw [hi, mem_union, mem, mem]
    simpa only [Bool.or_eq_true] using h
  · rename_i hb
    rw [ite_eq_right hb]
    apply r.right
    refine mem_sdiff.mpr ⟨mem_univ _,fun hx => ?_⟩
    have no := (mem_sdiff.mp (r.sub hx)).2
    rw [hi, mem] at hx
    rw [mem] at no
    simp [hx, no] at h

set_option maxHeartbeats 1000000
theorem touches (r : Selection G t A B (labels d)) (s : Selection G t B A (labels e))
    (hi : r.I = labels i) (hj : s.I = labels j)
    (adj : ∀ x y, G.graph.Adj (t x) (t y) ↔ Census.bit g x y = true)
    (u v : Fin 11) (h : edge g d i e j u v = true) :
    Touch G (bags r.model s.model u) (bags r.model s.model v) := by
  have ordered (x y : Fin 11) (lt : x.val < y.val) (a : edge g d i e j x y = true) :
      Touch G (bags r.model s.model x) (bags r.model s.model y) := by
    simp only [edge, min_eq_left lt.le, max_eq_right lt.le, beq_iff_eq, ite_eq_right lt.ne] at a
    by_cases hy : y.val < 7
    · have hx := lt.trans hy
      rw [bags, dite_eq_left hx, bags, dite_eq_left hy]
      refine ⟨_,mem_union_left _ (r.model.root _).1,_,mem_union_left _ (r.model.root _).1,
        (adj _ _).mpr ?_⟩
      rw [Census.bit, ite_eq_left (show (⟨x.val,hx⟩ : Fin 7) < ⟨y.val,hy⟩ from lt)]
      exact (ite_eq_left hy).symm.trans a
    rw [ite_eq_right hy] at a
    by_cases hx : x.val < 7
    · rw [ite_eq_left hx] at a
      rw [bags, dite_eq_left hx, bags, dite_eq_right hy]
      let k : Fin 7 := ⟨x.val,hx⟩
      by_cases h9 : y.val < 9
      · rw [ite_eq_left h9] at a
        obtain ⟨p,hp,q,hq,pq⟩ := contact r hi k (y.val-7) a
        refine ⟨p,mem_union_left _ hp,q,?_,pq⟩
        simp only [beq_iff_eq] at hq
        split_ifs at * <;> first | assumption | omega
      · rw [ite_eq_right h9] at a
        obtain ⟨p,hp,q,hq,pq⟩ := contact s hj k (y.val-9) a
        refine ⟨p,mem_union_right _ hp,q,?_,pq⟩
        simp only [beq_iff_eq] at hq
        split_ifs at * <;> first | assumption | omega
    rw [ite_eq_right hx] at a
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at a
    rcases a with ⟨a,b⟩|⟨a,b⟩
    · simpa [bags,a,b] using r.model.edge
    · simpa [bags,a,b] using s.model.edge
  rcases lt_trichotomy u.val v.val with l|eq|l
  · exact ordered u v l h
  · simp [edge,eq] at h
  · have rev : edge g d i e j v u = true := by simpa only [edge,min_comm v.val u.val,max_comm v.val u.val] using h
    obtain ⟨a,ha,b,hb,ab⟩ := ordered v u l rev
    exact ⟨b,hb,a,ha,ab.symm⟩
#print axioms touches

theorem incompatible
    (crit : SevenColour.CriticalAt 6 G) (hc : PaperFour.Cut G T)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (adj : ∀ x y, G.graph.Adj (t x) (t y) ↔ Census.bit g x y = true)
    (r : Selection G t A B (labels d)) (s : Selection G t B A (labels e))
    (hi : r.I = labels i) (hj : s.I = labels j)
    {S : Bags} (cert : valid (edge g d i e j) S = true) : False := by
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  apply PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T crit card hc
  exact Joint.lift G (bags r.model s.model) (fun k => (connected _ _ k).1)
    (fun k => (connected _ _ k).2)
    (apart _ _ sep.1 (disjoint_left.mpr fun {_} hx => ((cut _).mp hx).1)
      (disjoint_left.mpr fun {_} hx => ((cut _).mp hx).2))
    (touches r s hi hj adj) S cert
#print axioms incompatible
end Section6Pilot.JointCase
