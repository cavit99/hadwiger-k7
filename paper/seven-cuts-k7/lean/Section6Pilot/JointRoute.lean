import Section6Pilot.JointProof
import Section6Pilot.HubSupports
namespace Section6Pilot.Joint
open C21 C21.Graph Finset Section6Pilot.Hub
open scoped Classical
variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
variable (r : Routed G t A) (s : Routed G t B)

def bags (i : Fin 11) : Finset (Fin G.n) :=
  if h : i.val < 7 then r.M ⟨i.val,h⟩ ∪ s.M ⟨i.val,h⟩
  else if i.val = 7 then r.H else if i.val = 8 then r.L else if i.val = 9 then s.H else s.L

theorem connected (i : Fin 11) : (bags r s i).Nonempty ∧ Conn G (bags r s i) := by
  unfold bags
  split
  · rename_i hi
    let k : Fin 7 := ⟨i,hi⟩
    have join : ∀ x ∈ r.M k ∪ s.M k, Within G.graph (fun z => z ∈ r.M k ∪ s.M k) x (t k) := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact (r.conn k x h _ (r.root k).1).mono fun _ h => mem_union_left _ h
      · exact (s.conn k x h _ (s.root k).1).mono fun _ h => mem_union_right _ h
    exact ⟨⟨_,mem_union_left _ (r.root k).1⟩,fun x hx y hy => (join x hx).trans (join y hy).reverse⟩
  · obtain ⟨a,ha,b,hb,_⟩ := r.edge
    obtain ⟨c,hc,d,hd,_⟩ := s.edge
    split
    · exact ⟨⟨a,ha⟩,r.connH⟩
    split
    · exact ⟨⟨b,hb⟩,r.connL⟩
    split
    · exact ⟨⟨c,hc⟩,s.connH⟩
    · exact ⟨⟨d,hd⟩,s.connL⟩

theorem apart (ab : Disjoint A B) (ta : Disjoint T A) (tb : Disjoint T B)
    (i j : Fin 11) (ne : i ≠ j) : Disjoint (bags r s i) (bags r s j) := by
  have cross (k : Fin 7) : Disjoint (r.M k) B :=
    Disjoint.mono_left (r.root k).2 (disjoint_insert_left.mpr
      ⟨fun h => disjoint_left.mp tb (t k).property h, ab⟩)
  have rev (k : Fin 7) : Disjoint (s.M k) A :=
    Disjoint.mono_left (s.root k).2 (disjoint_insert_left.mpr
      ⟨fun h => disjoint_left.mp ta (t k).property h, ab.symm⟩)
  have roots (k l : Fin 7) (h : k ≠ l) : Disjoint (r.M k) (s.M l) := by
    refine Disjoint.mono_right (s.root l).2 (disjoint_insert_right.mpr ⟨?_,cross k⟩)
    exact fun hh => disjoint_left.mp (r.apart k l h) hh (r.root l).1
  have term (k : Fin 7) (j : Fin 11) (hj : 7 ≤ j.val) :
      Disjoint (r.M k ∪ s.M k) (bags r s j) := by
    simp only [bags, dite_eq_right (not_lt.mpr hj)]
    split
    · exact disjoint_union_left.mpr ⟨(r.avoid k).1,(rev k).mono_right r.left⟩
    split
    · exact disjoint_union_left.mpr ⟨(r.avoid k).2,(rev k).mono_right r.right⟩
    split
    · exact disjoint_union_left.mpr ⟨(cross k).mono_right s.left,(s.avoid k).1⟩
    · exact disjoint_union_left.mpr ⟨(cross k).mono_right s.right,(s.avoid k).2⟩
  by_cases hi : i.val < 7
  · rw [bags, dite_eq_left hi]
    by_cases hj : j.val < 7
    · rw [bags, dite_eq_left hj]
      have h : (⟨i,hi⟩ : Fin 7) ≠ ⟨j,hj⟩ := fun eq => ne (Fin.ext (congrArg (fun z : Fin 7 => z.val) eq))
      exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨r.apart _ _ h,roots _ _ h⟩,
        disjoint_union_right.mpr ⟨(roots _ _ h.symm).symm,s.apart _ _ h⟩⟩
    · exact term _ _ (by omega)
  by_cases hj : j.val < 7
  · conv_rhs => rw [bags, dite_eq_left hj]
    exact (term _ _ (by omega)).symm
  have c1 := ab.mono r.left s.left
  have c2 := ab.mono r.left s.right
  have c3 := ab.mono r.right s.left
  have c4 := ab.mono r.right s.right
  have hr := r.disj
  have hs := s.disj
  simp only [bags, dite_eq_right hi, dite_eq_right hj]
  split_ifs <;> first | assumption | exact Disjoint.symm (by assumption) | omega
#print axioms apart
end Section6Pilot.Joint
