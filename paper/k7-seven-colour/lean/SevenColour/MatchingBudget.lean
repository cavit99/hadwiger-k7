import SevenColour.MatchingLoss
import SevenColour.InitialCount

namespace SevenColour.Matching
open C21 C21.Graph EndCount Finset
open scoped Classical

variable {G : Graph} {M : Finset (Pair G)} {e : Pair G}

noncomputable def charge (G : Graph) (e f : Pair G) : ℕ := if Opposite G e f then 1 else 0

theorem charge_symm (G : Graph) (e f : Pair G) : charge G e f = charge G f e := by
  unfold charge
  rw [show Opposite G e f ↔ Opposite G f e from ⟨opposite_symm,opposite_symm⟩]

theorem sum_conflicts (G : Graph) (M : Finset (Pair G)) :
    conflicts G M = ∑ e ∈ M, ∑ f ∈ M, charge G e f := by
  unfold conflicts charge
  rw [← sum_product']
  simp only [sum_boole,Nat.cast_id]

theorem conflicts_insert (out : e ∉ M) :
    conflicts G (insert e M) = conflicts G M + 2 * ∑ f ∈ M, charge G e f := by
  have zero : charge G e e = 0 := if_neg (fun h => h.1.1 rfl)
  rw [sum_conflicts,sum_conflicts,sum_insert out,sum_insert out,zero]
  have eq : (∑ i ∈ M, ∑ j ∈ insert e M, charge G i j) =
      ∑ i ∈ M, (charge G e i + ∑ j ∈ M, charge G i j) := by
    apply sum_congr rfl
    intro i _
    rw [sum_insert out,charge_symm G i e]
  rw [eq,sum_add_distrib]
  omega

theorem conflicts_merge (away : ∀ f ∈ M, Apart (G := G) e f) :
    conflicts (mergedGraph G e.1 e.2) M = conflicts G M := by
  rw [sum_conflicts,sum_conflicts]
  refine sum_congr rfl fun i mi => sum_congr rfl fun j mj => ?_
  unfold charge
  rw [same_opponents (away i mi) (away j mj)]

noncomputable def cost (G : Graph) (M : Finset (Pair G)) :=
  ∑ e ∈ M, (common G e.1 e.2).card

theorem cost_merge (edge : G.graph.Adj e.1 e.2) (adj : ∀ f ∈ M, G.graph.Adj f.1 f.2)
    (away : ∀ f ∈ M, Apart (G := G) e f) :
    cost (mergedGraph G e.1 e.2) M ≤ cost G M + ∑ f ∈ M, charge G e f := by
  unfold cost
  rw [← sum_add_distrib]
  exact sum_le_sum fun f m => gained edge (adj f m) (away f m)

theorem support_merge {U : Finset (Fin G.n)} (s : Supported G U) (edge : G.graph.Adj e.1 e.2) :
    Supported (mergedGraph G e.1 e.2) (U.erase e.2) := by
  rintro a b ⟨ay,_,_,h | ⟨ax,_⟩ | ⟨_,h⟩⟩
  · exact mem_erase.mpr ⟨ay,s h⟩
  · exact mem_erase.mpr ⟨ay,ax.symm ▸ s edge⟩
  exact mem_erase.mpr ⟨ay,s h.symm⟩

#print axioms conflicts_insert

/-- Simultaneously contract an arbitrary matching in the supported graph.
New triangles cost at most one per unordered conflict. -/
theorem matching_count (me : MaderEdgeBound) (k : ℕ) (G : Graph) (U : Finset (Fin G.n))
    (M : Finset (Pair G)) (len : M.card = k)
    (free : ¬IsMinor K7 G.graph) (s : Supported G U) (size : 7 + k ≤ U.card)
    (dis : DisjointPairs G M) (adj : ∀ e ∈ M, G.graph.Adj e.1 e.2) :
    2 * G.edges + 30 + 8 * k ≤ 10 * U.card + 2 * cost G M + conflicts G M := by
  induction k generalizing G with
  | zero =>
    have bound := s.bound me free (by omega)
    omega
  | succ k ih =>
    obtain ⟨e,m⟩ := card_pos.mp (show 0 < M.card by omega)
    let N := M.erase e
    let H := mergedGraph G e.1 e.2
    have edge := adj e m
    have nk : N.card = k := by rw [show N = M.erase e from rfl,card_erase_of_mem m,len]; omega
    have away (f) (h : f ∈ N) := dis e m f (mem_erase.mp h).2 (mem_erase.mp h).1.symm
    have old (f) (h : f ∈ N) := adj f (mem_erase.mp h).2
    have ok : ∀ f ∈ N, H.graph.Adj f.1 f.2 := fun f h => (untouched (away f h)).mpr (old f h)
    have d : DisjointPairs H N := fun f a g b => dis f (mem_erase.mp a).2 g (mem_erase.mp b).2
    obtain ⟨fold⟩ := Triple.fold_pair edge
    have no : ¬IsMinor K7 H.graph := fun t => free (fold.lift t)
    have uc := card_erase_add_one (s edge.symm)
    have recBound := ih H (U.erase e.2) N nk no (support_merge (e := e) s edge) (by omega) d ok
    have same : conflicts H N = conflicts G N := conflicts_merge away
    have more : cost H N ≤ cost G N + ∑ f ∈ N, charge G e f := cost_merge edge old away
    have eq : conflicts G M = conflicts G N + 2 * ∑ f ∈ N, charge G e f := by
      have a := conflicts_insert (G := G) (e := e) (M := N) (by simp [N])
      rwa [show insert e N = M from insert_erase m] at a
    have pay : cost G M = cost G N + (common G e.1 e.2).card :=
      (sum_erase_add (s := M) (fun f => (common G f.1 f.2).card) m).symm
    have loss : G.edges = H.edges + 1 + (common G e.1 e.2).card := merge_loss edge
    omega

theorem order (dis : DisjointPairs G M) (adj : ∀ e ∈ M, G.graph.Adj e.1 e.2) :
    2 * M.card ≤ G.n := by
  have first : Set.InjOn Prod.fst (↑M : Set (Pair G)) := by
    intro e a f b eq
    exact Classical.byContradiction fun ne => (dis e a f b ne).1 eq
  have second : Set.InjOn Prod.snd (↑M : Set (Pair G)) := by
    intro e a f b eq
    exact Classical.byContradiction fun ne => (dis e a f b ne).2.2.2 eq
  have sep : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨e,he,rfl⟩ := mem_image.mp a
    obtain ⟨f,hf,eq⟩ := mem_image.mp b
    by_cases ne : e = f
    · subst f; exact (adj e he).ne eq.symm
    exact (dis e he f hf ne).2.1 eq.symm
  have bound := card_le_univ (M.image Prod.fst ∪ M.image Prod.snd)
  rw [card_union_of_disjoint sep,card_image_of_injOn first,card_image_of_injOn second,
    Fintype.card_fin] at bound
  omega

end SevenColour.Matching

namespace SevenColour
open C21 C21.Graph Finset Matching

theorem matching_budget (me : MaderEdgeBound) {G : Graph} (facts : SevenCutFacts G)
    (free : ¬ IsMinor K7 G.graph) : MatchingBudget G (slack G) := by
  intro M dis low
  have edges (e) (m : e ∈ M) := (low e m).1
  have n := order dis edges
  have big := facts.order
  have bound := matching_count me M.card G univ M rfl free (fun _ _ _ => mem_univ _)
    (by rw [card_univ,Fintype.card_fin]; omega) dis edges
  have eq : cost G M = 2 * M.card := by
    unfold cost
    rw [sum_congr rfl (fun i h => (low i h).2),sum_const,smul_eq_mul,mul_comm]
  rw [eq,card_univ,Fintype.card_fin] at bound
  have s := slack_eq facts
  omega

#print axioms Matching.matching_count
#print axioms matching_budget
end SevenColour
