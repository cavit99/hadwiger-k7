import C21.RootedSeparation
import C21.SmallRooted
import C21.RootedDart
import C21.Restriction

/-! Minimum-counterexample reductions for the rooted two-helper theorem.
The first minimand counts the nonroots of the closed side. Thus a proper
subside on new boundary roots is smaller even in the same ambient graph. -/

namespace C21.Graph.HelperReductions

open RootedSeparation

variable {G H : Graph}

def HasHelpers (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) : Prop :=
  ∃ a b : Fin 7, a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G r A rootSlot)

/-- A rooted minor retains each prescribed root in its labelled bag, and
the bags used on the smaller closed side lie in the original closed side. -/
structure SideMinor (H : Graph) (s : Fin 5 ↪ Fin H.n) (B : Finset (Fin H.n))
    (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) extends Model H.graph G.graph where
  roots : ∀ i, bag (s i) (r i)
  supported : ∀ j, j ∈ B ∨ j ∈ rootSet s → ∀ x, bag j x → x ∈ A ∨ x ∈ rootSet r

theorem SideMinor.lift {r s A B} (M : SideMinor H s B G r A) (h : HasHelpers H s B) :
    HasHelpers G r A := by
  obtain ⟨a,b,ab,⟨N⟩⟩ := h
  exact ⟨a,b,ab,⟨{ toModel := N.toModel.comp M.toModel
                   rooted := fun i => ⟨s i,N.rooted i,M.roots i⟩
                   support := fun i _ ⟨j,hj,hx⟩ => M.supported j (N.support i j hj) _ hx }⟩⟩

/-- Five-rooted specialization of Dvořák–Norin–Rahman, Lemma 3.3.
The rooted minor, loss of at least one nonroot, lightness, and density
inequality are the properties of the maximal clique/dart replacement used here. -/
def RootedReduction : Prop :=
  ∀ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A Y : Finset (Fin G.n)),
    Side G r A → Light G A → Y ⊆ A → LocallyReducible G Y →
    (∀ Z ⊆ A, Y ⊂ Z → ¬LocallyReducible G Z) →
    ∃ (H : Graph) (s : Fin 5 ↪ Fin H.n) (B : Finset (Fin H.n)),
      Side H s B ∧ Light H B ∧ density G A ≤ density H B ∧ B.card < A.card ∧
      Nonempty (SideMinor H s B G r A)

def Bad (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) : Prop :=
  Side G r A ∧ Light G A ∧ 2 ≤ density G A ∧ ¬HasHelpers G r A

def Minimal (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) : Prop :=
  Bad G r A ∧ ∀ (H : Graph) (s : Fin 5 ↪ Fin H.n) (B : Finset (Fin H.n)),
    B.card < A.card ∨ (B.card = A.card ∧ H.edges < G.edges) → ¬Bad H s B

theorem minimumCounterexample (failure : ¬RootedHelpers) :
    ∃ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)), Minimal G r A := by
  classical
  have bad : ∃ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)), Bad G r A := by
    by_contra! h
    apply failure
    intro G r A side light dense
    by_contra no
    exact h G r A ⟨side,light,dense,no⟩
  let P (n : ℕ) := ∃ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)),
    A.card = n ∧ Bad G r A
  have ex : ∃ n, P n := by
    obtain ⟨G,r,A,h⟩ := bad
    exact ⟨_,G,r,A,rfl,h⟩
  let Q (e : ℕ) := ∃ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)),
    A.card = Nat.find ex ∧ G.edges = e ∧ Bad G r A
  have ey : ∃ e, Q e := by
    obtain ⟨G,r,A,h,b⟩ := Nat.find_spec ex
    exact ⟨_,G,r,A,h,rfl,b⟩
  obtain ⟨G,r,A,hn,he,b⟩ := Nat.find_spec ey
  refine ⟨G,r,A,b,?_⟩
  rintro H s B (less | ⟨size,fewer⟩) h
  · have := Nat.find_min' ex (show P B.card from ⟨H,s,B,rfl,h⟩)
    omega
  · have := Nat.find_min' ey (show Q H.edges from ⟨H,s,B,size.trans hn,rfl,h⟩)
    omega

variable {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

theorem noReducible (reduction : RootedReduction) (min : Minimal G r A) :
    ∀ Y ⊆ A, ¬LocallyReducible G Y := by
  classical
  intro Y sub good
  let C := A.powerset.filter (LocallyReducible G)
  have mem (Z) : Z ∈ C ↔ Z ⊆ A ∧ LocallyReducible G Z := by simp [C]
  obtain ⟨Z,hZ,maximal⟩ := Finset.exists_max_image C Finset.card ⟨Y,(mem _).mpr ⟨sub,good⟩⟩
  obtain ⟨H,s,B,side,light,dense,less,⟨M⟩⟩ := reduction G r A Z min.1.1 min.1.2.1
    ((mem _).mp hZ).1 ((mem _).mp hZ).2 (by
      intro T tA zt ok
      exact (Nat.not_le_of_lt (Finset.card_lt_card zt)) (maximal _ ((mem _).mpr ⟨tA,ok⟩)))
  exact min.2 H s B (.inl less)
    ⟨side,light,min.1.2.2.1.trans dense,fun h => min.1.2.2.2 (M.lift h)⟩

/-- When testing a proper subside, no reindexing of the ambient graph is needed. -/
theorem smallerSide (min : Minimal G r A) {Y : Finset (Fin G.n)}
    (strict : Y ⊂ A) (s : Fin 5 ↪ Fin G.n) (side : Side G s Y)
    (dense : 2 ≤ density G Y) : HasHelpers G s Y := by
  by_contra h
  exact min.2 G s Y (.inl (Finset.card_lt_card strict))
    ⟨side,fun Z hz => min.1.2.1 Z (hz.trans (Finset.ssubset_iff_subset_ne.mp strict).1),dense,h⟩

/-- The minimum boundary among nonempty root-free subsets gives a locally
reducible fragment if it is at most four and every nonroot has degree five or more. -/
theorem internalFive (reduction : RootedReduction) (min : Minimal G r A)
    (degree : ∀ v ∈ A, 5 ≤ G.deg v) :
    ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card := by
  classical
  intro Z sub nz
  by_contra small
  let C := A.powerset.filter Finset.Nonempty
  have mem (T) : T ∈ C ↔ T ⊆ A ∧ T.Nonempty := by simp [C]
  obtain ⟨Y,hY,least⟩ := Finset.exists_min_image C (fun T => (G.boundary T).card)
    ⟨Z,(mem _).mpr ⟨sub,nz⟩⟩
  obtain ⟨ya,ny⟩ := (mem _).mp hY
  have leZ := least Z ((mem _).mpr ⟨sub,nz⟩)
  have k : (G.boundary Y).card ≤ 4 := by omega
  have internal T (ht : T ⊆ Y) (nt : T.Nonempty) :=
    least T ((mem _).mpr ⟨ht.trans ya,nt⟩)
  apply noReducible reduction min Y ya
  refine ⟨ny,k,min.1.2.1 Y ya k,?_⟩
  by_cases tiny : (G.boundary Y).card ≤ 2
  · exact .inl (SmallRooted.rootedAtMostTwo tiny ny internal)
  by_cases three : (G.boundary Y).card = 3
  · exact .inl (SmallRooted.rootedTriangle three ny (three ▸ internal)
      (fun x hx => (by decide : 4 ≤ 5).trans (degree x (ya hx))))
  have four : (G.boundary Y).card = 4 := by omega
  have two : 2 ≤ Y.card := by
    by_contra one
    obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show Y.card = 1 by have := Finset.card_pos.mpr ny; omega)
    have d := degree v (ya (eq ▸ Finset.mem_singleton_self v))
    have bd : G.boundary {v} = G.graph.neighborFinset v := by
      ext w
      rw [mem_vertexBoundary]
      simp [SimpleGraph.mem_neighborFinset,and_iff_right_of_imp (fun h : G.graph.Adj v w => h.ne.symm)]
    rw [eq,bd] at four
    change 5 ≤ (G.graph.neighborFinset v).card at d
    omega
  exact .inr ⟨two,LocalRooted.rootedDart four two (four ▸ internal)⟩

end C21.Graph.HelperReductions
