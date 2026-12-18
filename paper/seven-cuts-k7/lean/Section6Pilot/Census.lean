import Section6Pilot.CensusTree

/-! Completeness of the list of Section 6 representatives. No assumption on
the correctness of the external census, or on the ordering of either triple.
See 'complete' for the relation-valued interface. -/
namespace Section6Pilot.Census
open Finset

def Stable (R : V → V → Prop) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬ R i j

def Clique (R : V → V → Prop) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j

private theorem start (A : Graph) (s t : Finset V)
    (cs : s.card = 3) (ct : t.card = 3) (dis : Disjoint s t)
    (hs : Stable (fun i j => A i j = true) s)
    (ht : Stable (fun i j => A i j = true) t) :
    ∃ p : Equiv.Perm V, fixed (pull A p) = true := by
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card (s := s ∪ t) (t := univ)
    (by rw [card_union_of_disjoint dis, cs, ct]; decide)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp cs
  obtain ⟨d,e,f,de,df,ef,rfl⟩ := card_eq_three.mp ct
  simp at hz dis
  obtain ⟨zd,ze,za,zb,zc,zf⟩ := hz
  obtain ⟨⟨da,db,dc⟩,⟨ea,eb,ec⟩,fa,fb,fc⟩ := dis
  let p : V → V := ![a,b,c,d,e,f,z]
  have inj : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), ?_⟩
  change fixed (pull A p) = true
  simp [fixed, pull, p]
  simp only [Bool.eq_false_iff]
  exact ⟨⟨⟨⟨⟨hs a (by simp) b (by simp), hs a (by simp) c (by simp)⟩,
    hs b (by simp) c (by simp)⟩, ht d (by simp) e (by simp)⟩,
    ht d (by simp) f (by simp)⟩, ht e (by simp) f (by simp)⟩

private theorem relabel (A : Graph) (ha : Simple A)
    (hf : ∀ p : Equiv.Perm V, four (pull A p) = false)
    (hc : ∀ p : Equiv.Perm V, conflict (pull A p) = false)
    (h : ∃ p : Equiv.Perm V, fixed (pull A p) = true) :
    ∃ m ∈ masks, ∃ p : Equiv.Perm V, pull A p = bit m := by
  classical
  have ex : ∃ n : Nat, ∃ p : Equiv.Perm V, fixed (pull A p) = true ∧
      score (pull A p) = n := by
    obtain ⟨p,hp⟩ := h
    exact ⟨_,p,hp,rfl⟩
  obtain ⟨p, hp, hn⟩ := Nat.find_spec ex
  have a : Simple (pull A p) := ⟨fun i j => ha.symm _ _, fun i => ha.diag _⟩
  have pass : Pass (pull A p) := by
    rw [as_table a hp]
    apply exhaustive
  obtain ⟨m, hm, q, hq⟩ := pass a (fun q => hf (q.trans p))
    (fun q => hc (q.trans p)) (fun q hq => hn ▸ Nat.find_min' ex ⟨q.trans p,hq,rfl⟩)
  exact ⟨m,hm,q.trans p,hq⟩

private theorem noFour (A : Graph) (ha : Simple A)
    (hf : ∀ s : Finset V, s.card = 4 → ¬ Stable (fun i j => A i j = true) s)
    (p : Equiv.Perm V) : four (pull A p) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  apply hf (({0,1,2,3} : Finset V).image p) (by rw [card_image_of_injective _ p.injective]; decide)
  simp [four, pull] at h
  obtain ⟨⟨⟨⟨⟨ab,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩ := h
  simp [Stable, ha.diag, ab, ac, ad, bc, bd, cd, ha.symm (p 1) (p 0),
    ha.symm (p 2) (p 0), ha.symm (p 3) (p 0), ha.symm (p 2) (p 1),
    ha.symm (p 3) (p 1), ha.symm (p 3) (p 2)]

private theorem noConflict (A : Graph) (ha : Simple A)
    (hc : ∀ s t : Finset V, s.card = 3 → t.card = 3 → Disjoint s t →
      Stable (fun i j => A i j = true) s → ¬ Clique (fun i j => A i j = true) t)
    (p : Equiv.Perm V) : conflict (pull A p) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp [conflict, pull] at h
  obtain ⟨⟨⟨⟨⟨ab,ac⟩,bc⟩,de⟩,df⟩,ef⟩ := h
  apply hc (({0,1,2} : Finset V).image p) (({3,4,5} : Finset V).image p)
    (by rw [card_image_of_injective _ p.injective]; decide)
    (by rw [card_image_of_injective _ p.injective]; decide)
  · rw [disjoint_left]
    intro i hi hj
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,eq⟩ := mem_image.mp hj
    obtain rfl := p.injective eq
    exact disjoint_left.mp (show Disjoint ({0,1,2} : Finset V) {3,4,5} by decide) ha' hb
  · simp [Stable, ha.diag, ab, ac, bc, ha.symm (p 1) (p 0), ha.symm (p 2) (p 0),
      ha.symm (p 2) (p 1)]
  · simp [Clique, de, df, ef, ha.symm (p 4) (p 3), ha.symm (p 5) (p 3), ha.symm (p 5) (p 4)]


/-- Every admissible adjacency is, after relabelling, one of the
listed bit graphs (existence only; uniqueness is not needed for exclusion).
The permutation sends mask positions to input vertices. -/
theorem complete (R : V → V → Prop)
    (symm : ∀ i j, R i j → R j i) (diag : ∀ i, ¬ R i i)
    (s t : Finset V) (cs : s.card = 3) (ct : t.card = 3) (dis : Disjoint s t)
    (hs : Stable R s) (ht : Stable R t)
    (hf : ∀ u : Finset V, u.card = 4 → ¬ Stable R u)
    (hc : ∀ u v : Finset V, u.card = 3 → v.card = 3 → Disjoint u v →
      Stable R u → ¬ Clique R v) :
    ∃ m ∈ masks, ∃ p : Equiv.Perm V, ∀ i j, R (p i) (p j) ↔ bit m i j = true := by
  classical
  let A : Graph := fun i j => decide (R i j)
  have eq : (fun i j => A i j = true) = R := by funext i j; simp [A]
  have ha : Simple A := by
    constructor
    · intro i j; simp only [A, decide_eq_decide]; exact ⟨symm i j, symm j i⟩
    · intro i; simp [A, diag]
  obtain ⟨m, hm, p, h⟩ := relabel A ha (noFour A ha (by rwa [eq]))
    (noConflict A ha (by rwa [eq])) (start A s t cs ct dis (by rwa [eq]) (by rwa [eq]))
  refine ⟨m, hm, p, ?_⟩
  intro i j
  rw [← h]
  simp [pull, A]

#check complete
#print axioms complete
#print axioms distinct
end Section6Pilot.Census
