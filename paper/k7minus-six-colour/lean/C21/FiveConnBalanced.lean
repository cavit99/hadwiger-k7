import C21.BilightGlobal

/-! Orienting the two open sides of a five-cut at density minus eight. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd

variable {G : Graph}

/-- Two disjoint connected sets, each adjacent to every root, give the
two helper bags; the only omitted edge is the edge between these bags. -/
theorem helpersOfFullComponents (r : Fin 5 ↪ Fin G.n) (D E : Finset (Fin G.n))
    (neD : D.Nonempty) (neE : E.Nonempty) (apart : Disjoint D E)
    (bdD : G.boundary D = rootSet r) (bdE : G.boundary E = rootSet r)
    (connD : ∀ x ∈ D, ∀ y ∈ D, Within G.graph (· ∈ D) x y)
    (connE : ∀ x ∈ E, ∀ y ∈ E, Within G.graph (· ∈ E) x y) :
    Nonempty (RootedModel (helperGraph 5 6) G r (D ∪ E) rootSlot) := by
  classical
  let bag (i : Fin 7) (x : Fin G.n) : Prop :=
    if h : i.val < 5 then x = r ⟨i.val,h⟩ else if i = 5 then x ∈ D else x ∈ E
  have br (i : Fin 5) (x : Fin G.n) : bag (rootSlot i) x ↔ x = r i := by
    simp [bag,rootSlot,i.isLt]
  have bD (x : Fin G.n) : bag 5 x ↔ x ∈ D := by simp [bag,show ¬ (5 : Fin 7).val < 5 by decide]
  have bE (x : Fin G.n) : bag 6 x ↔ x ∈ E := by simp [bag,show ¬ (6 : Fin 7).val < 5 by decide]
  have cases7 (i : Fin 7) : (∃ k, i = rootSlot k) ∨ i = 5 ∨ i = 6 := by
    by_cases h : i.val < 5
    · exact .inl ⟨⟨i,h⟩,rfl⟩
    · right; have hi := i.isLt
      rcases (show i.val = 5 ∨ i.val = 6 by omega) with e|e
      · exact .inl (Fin.ext e)
      · exact .inr (Fin.ext e)
  have rmem (i : Fin 5) : r i ∈ rootSet r := (mem_roots _ _).mpr ⟨i,rfl⟩
  have rootD (i : Fin 5) := (mem_vertexBoundary _ _ _).mp (bdD ▸ rmem i)
  have rootE (i : Fin 5) := (mem_vertexBoundary _ _ _).mp (bdE ▸ rmem i)
  have touchesD (k : Fin 5) : ∃ x y, bag (rootSlot k) x ∧ bag 5 y ∧ G.graph.Adj x y := by
    obtain ⟨z,hz,edge⟩ := (rootD k).2
    exact ⟨_,_,(br _ _).mpr rfl,(bD _).mpr hz,edge.symm⟩
  have touchesE (k : Fin 5) : ∃ x y, bag (rootSlot k) x ∧ bag 6 y ∧ G.graph.Adj x y := by
    obtain ⟨z,hz,edge⟩ := (rootE k).2
    exact ⟨_,_,(br _ _).mpr rfl,(bE _).mpr hz,edge.symm⟩
  refine ⟨{ bag := bag, rooted := fun i => (br _ _).mpr rfl, inhabited := ?_,
            exclusive := ?_, connected := ?_, contact := ?_, support := ?_ }⟩
  · intro i
    rcases cases7 i with ⟨k,rfl⟩ | rfl | rfl
    · exact ⟨_,(br _ _).mpr rfl⟩
    · exact neD.imp fun _ hx => (bD _).mpr hx
    · exact neE.imp fun _ hx => (bE _).mpr hx
  · intro i j x hi hj
    rcases cases7 i with ⟨k,rfl⟩ | rfl | rfl <;>
      rcases cases7 j with ⟨l,rfl⟩ | rfl | rfl
    · exact congrArg rootSlot (r.injective (((br _ _).mp hi).symm.trans ((br _ _).mp hj)))
    · exact ((rootD k).1 (((br _ _).mp hi) ▸ (bD _).mp hj)).elim
    · exact ((rootE k).1 (((br _ _).mp hi) ▸ (bE _).mp hj)).elim
    · exact ((rootD l).1 (((br _ _).mp hj) ▸ (bD _).mp hi)).elim
    · rfl
    · exact (Finset.disjoint_left.mp apart ((bD _).mp hi) ((bE _).mp hj)).elim
    · exact ((rootE l).1 (((br _ _).mp hj) ▸ (bE _).mp hi)).elim
    · exact (Finset.disjoint_left.mp apart ((bD _).mp hj) ((bE _).mp hi)).elim
    · rfl
  · intro i x y hx hy
    rcases cases7 i with ⟨k,rfl⟩ | rfl | rfl
    · rw [((br _ _).mp hx).trans ((br _ _).mp hy).symm]; exact .refl hy
    · exact (connD _ ((bD _).mp hx) _ ((bD _).mp hy)).mono fun _ => (bD _).mpr
    · exact (connE _ ((bE _).mp hx) _ ((bE _).mp hy)).mono fun _ => (bE _).mpr
  · intro i j h
    rcases cases7 i with ⟨k,rfl⟩ | rfl | rfl <;>
      rcases cases7 j with ⟨l,rfl⟩ | rfl | rfl
    · have := h.2
      change 5 ≤ k.val ∨ 5 ≤ l.val at this
      omega
    · exact touchesD k
    · exact touchesE k
    · obtain ⟨x,y,hx,hy,e⟩ := touchesD l
      exact ⟨y,x,hy,hx,e.symm⟩
    · exact (h.1.1 rfl).elim
    · exact (h.1.2 (.inl ⟨rfl,rfl⟩)).elim
    · obtain ⟨x,y,hx,hy,e⟩ := touchesE l
      exact ⟨y,x,hy,hx,e.symm⟩
    · exact (h.1.2 (.inr ⟨rfl,rfl⟩)).elim
    · exact (h.1.1 rfl).elim
  · intro i x hx
    rcases cases7 i with ⟨k,rfl⟩ | rfl | rfl
    · exact .inr (((br _ _).mp hx).symm ▸ rmem k)
    · exact .inl (Finset.mem_union_left _ ((bD _).mp hx))
    · exact .inl (Finset.mem_union_right _ ((bE _).mp hx))

private theorem count_finset {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    edgeCount H = H.edgeFinset.card := by
  rw [edgeCount,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]

theorem cutMissingPositive (five : KConnected 5 G) (free : ¬IsMinor k7minus G.graph)
    (P : FiveCut G) (proper : ∀ b, (P.openSide b).Nonempty) : 1 ≤ missing G P.roots := by
  classical
  by_contra! zero
  have nil : (rootGraph G P.roots)ᶜ.edgeFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    have h := count_finset (rootGraph G P.roots)ᶜ
    change edgeCount _ < 1 at zero
    omega
  have clique {i j : Fin 5} (ne : i ≠ j) : G.graph.Adj (P.roots i) (P.roots j) := by
    by_contra no
    have adj : (rootGraph G P.roots)ᶜ.Adj i j := ⟨ne,no⟩
    have he : s(i,j) ∈ (rootGraph G P.roots)ᶜ.edgeFinset := SimpleGraph.mem_edgeFinset.mpr adj
    simp [nil] at he
  have comp (b : Bool) := BilightGlobal.fullComponent five (opposite_separated P b)
    (proper b) (proper (!b)) (cutSide P b).boundary (le_of_eq (roots_card P.roots))
  obtain ⟨D,dsub,dne,dbd,dc⟩ := comp false
  obtain ⟨E,esub,ene,ebd,ec⟩ := comp true
  obtain ⟨H⟩ := helpersOfFullComponents P.roots D E dne ene
    ((opposite_separated P false).1.mono dsub esub) dbd ebd dc ec
  have K : RootedModel (⊤ : SimpleGraph (Fin 5)) G P.roots ∅ id := {
    toModel := Model.ofInjectiveHom P.roots P.roots.injective clique
    rooted := fun _ => rfl
    support := by rintro i x h; exact .inr ((mem_roots _ _).mpr ⟨i,h.symm⟩) }
  exact free (glue (by simp) (by decide : (5 : Fin 7) ≠ 6) K H)

/-- The exact two exceptions to the rooted target table at equality. -/
def BalancedCase (P : FiveCut G) (d : ℤ) : Prop :=
  (missing G P.roots = 4 ∧ Nonempty ((rootGraph G P.roots)ᶜ ≃g triangleAndEdge) ∧ d = 3) ∨
  (missing G P.roots = 10 ∧ d = 6)

theorem targetOrBalanced (P : FiveCut G) {d e : ℤ} (heavy : 2 ≤ e) (order : e ≤ d)
    (sum : d + e = (missing G P.roots : ℤ) + 2) :
    Allowed d (rootGraph G P.roots)ᶜ ∨ (d = e ∧ BalancedCase P d) := by
  classical
  have ub : missing G P.roots ≤ 10 := by
    change edgeCount _ ≤ 10
    rw [count_finset]
    have h := (rootGraph G P.roots)ᶜ.card_edgeFinset_le_card_choose_two
    simpa using h
  unfold BalancedCase Allowed
  unfold missing at *
  by_cases iso : Nonempty ((rootGraph G P.roots)ᶜ ≃g triangleAndEdge) <;>
    simp only [iso,not_true_eq_false,not_false_eq_true, and_true,and_false,false_and,true_and] <;> omega

def Oriented (P : FiveCut G) : Prop :=
  1 ≤ missing G P.roots ∧ ∃ b : Bool, density G (P.openSide (!b)) ≤ 1 ∧
    (missing G P.roots : ℤ) + 1 ≤ density G (P.openSide b)

/-- All proper five-cuts at equality are oriented except, potentially,
the two balanced cases where each shore can supply every missing edge but one. -/
theorem orientationOrBalanced (five : KConnected 5 G) (free : ¬IsMinor k7minus G.graph)
    (eqn : globalDensity G = -8) (targets : RootedTargets) (helpers : RootedHelpers)
    (P : FiveCut G) (proper : ∀ b, (P.openSide b).Nonempty) :
    Oriented P ∨ (density G (P.openSide false) = density G (P.openSide true) ∧
      BalancedCase P (density G (P.openSide false))) := by
  classical
  have pos := cutMissingPositive five free P proper
  obtain ⟨b,le⟩ : ∃ b : Bool, density G (P.openSide (!b)) ≤ density G (P.openSide b) := by
    rcases le_total (density G (P.openSide false)) (density G (P.openSide true)) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have sum := density_sum P b
  rw [eqn] at sum
  by_cases low : density G (P.openSide (!b)) ≤ 1
  · exact .inl ⟨pos,b,low,by omega⟩
  have hv : 2 ≤ density G (P.openSide (!b)) := by omega
  rcases targetOrBalanced P hv le (by omega) with ok | ⟨same,special⟩
  · have light (c : Bool) := cut_light_of_five_connected P five c (proper _)
    obtain ⟨M⟩ := targets G P.roots _ (cutSide P b) (light _) _ ok
    have K : RootedModel (⊤ : SimpleGraph (Fin 5)) G P.roots (P.openSide b) id := by
      refine { toModel := { M.toModel with contact := ?_ }, rooted := M.rooted, support := M.support }
      intro i j ne
      by_cases edge : G.graph.Adj (P.roots i) (P.roots j)
      · exact ⟨_,_,M.rooted i,M.rooted j,edge⟩
      · exact M.contact ⟨ne,edge⟩
    obtain ⟨i,j,ij,⟨H⟩⟩ := helpers G P.roots _ (cutSide P (!b)) (light _) hv
    exact (free (glue (opposite_separated P b).1 ij K H)).elim
  · right
    cases b
    · exact ⟨same,special⟩
    · exact ⟨same.symm,same ▸ special⟩

end C21.Graph.FiveConn
