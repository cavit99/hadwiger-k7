import PaperFour.FourRootModelFromNonedgePairingRequests
import PaperFour.RootSupport

namespace PaperFour.CTwelveOwnedFourRootsFromExtendibleDouble
open C21 C21.Graph Finset
open scoped Classical
theorem ctwelve_owned_four_roots_from_extendible_double : ∀ (G : Graph) (B : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ i : Fin 7, t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i : Fin 7, ∃ b ∈ B, G.graph.Adj (t i) b) → let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t 0 ∈ X ∧ t 2 ∈ X ∧ t 3 ∈ Y ∧ t 6 ∈ Y ∧ X ⊆ insert (t 0) (insert (t 2) B) ∧ Y ⊆ insert (t 3) (insert (t 6) B) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)) → let R : Finset (Fin 7) := {0,2,3,6}; ∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i : ↥R, M.bag i (t i.val)) ∧ (∀ (i : ↥R) (x : Fin G.n), M.bag i x → x ∈ insert (t i.val) B) := by
  intro G B t ht hout hconn hattach E hE hXY R
  have edge (i j : Fin 7) (hij : i < j) (hnot : (i,j) ∉ E) :
      G.graph.Adj (t i) (t j) := by
    by_contra hn
    exact hnot ((hE i j).2 ⟨hij, hn⟩)
  have h06 : G.graph.Adj (t 0) (t 6) :=
    edge 0 6 (by decide) (by dsimp only [E]; decide)
  have h23 : G.graph.Adj (t 2) (t 3) :=
    edge 2 3 (by decide) (by dsimp only [E]; decide)
  have h26 : G.graph.Adj (t 2) (t 6) :=
    edge 2 6 (by decide) (by dsimp only [E]; decide)
  have hR : ([0,2,3,6] : List (Fin 7)).toFinset = R := by
    change ([0,2,3,6] : List (Fin 7)).toFinset = ({0,2,3,6} : Finset (Fin 7))
    decide
  have hm :=
    PaperFour.FourRootModelFromNonedgePairingRequests.four_root_model_from_nonedge_pairing_requests
      G t B 0 2 3 6 ht hout hconn hattach (by decide)
      (Or.inr (Or.inr ⟨h06, h23⟩))
      (fun _ _ => hXY)
      (fun _ hn => (hn h26).elim)
      (fun hn _ => (hn h06).elim)
  dsimp only at hm
  rw [hR] at hm
  rcases hm with ⟨M, hroot, hsupport⟩
  refine ⟨M, hroot, ?_⟩
  intro i x hx
  rcases Finset.mem_union.mp (hsupport i x hx) with hb | hr
  · exact Finset.mem_insert.mpr (Or.inr hb)
  · rcases Finset.mem_image.mp hr with ⟨j, hj, hjx⟩
    let k : ↥R := ⟨j, hj⟩
    have hk : M.bag k x := by
      rw [← hjx]
      exact hroot k
    by_cases hik : i = k
    · exact Finset.mem_insert.mpr
        (Or.inl (hjx.symm.trans (congrArg (fun l : ↥R => t l.val) hik.symm)))
    · exfalso
      clear * - M hx hk hik
      cases M
      dsimp only at hx hk
      first
      | solve_by_elim [And.intro]
      | simp only [Pairwise, Set.disjoint_left, Set.mem_setOf_eq] at *
        first
        | solve_by_elim [And.intro, Exists.intro]
        | grind

end PaperFour.CTwelveOwnedFourRootsFromExtendibleDouble

#print axioms PaperFour.CTwelveOwnedFourRootsFromExtendibleDouble.ctwelve_owned_four_roots_from_extendible_double
