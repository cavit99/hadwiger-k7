import PaperFour.LinkEdge
import PaperFour.FourRootAllPairingsModel

namespace PaperFour.FourRootModelFromNonedgePairingRequests
open C21 C21.Graph Finset
open scoped Classical
theorem four_root_model_from_nonedge_pairing_requests : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (a b c d : Fin 7), Function.Injective t → (∀ i, t i ∉ A) → (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → [a,b,c,d].Nodup → ((G.graph.Adj (t a) (t b) ∧ G.graph.Adj (t c) (t d)) ∨ (G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t b) (t d)) ∨ (G.graph.Adj (t a) (t d) ∧ G.graph.Adj (t b) (t c))) → let request := fun (i j k l : Fin 7) => ¬ G.graph.Adj (t i) (t j) → ¬ G.graph.Adj (t k) (t l) → ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t i ∈ X ∧ t j ∈ X ∧ t k ∈ Y ∧ t l ∈ Y ∧ X ⊆ insert (t i) (insert (t j) A) ∧ Y ⊆ insert (t k) (insert (t l) A) ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y); request a b c d → request a c b d → request a d b c → let R := ([a,b,c,d] : List (Fin 7)).toFinset; ∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i : ↥R, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ A ∪ R.image t) := by
  classical
  intro G t A a b c d hinj hout hconn htouch hnd hmatch
  dsimp only
  intro hreqAB hreqAC hreqAD
  let linked := fun (i j k l : Fin 7) =>
    ∃ X Y : Finset (Fin G.n),
      Disjoint X Y ∧ t i ∈ X ∧ t j ∈ X ∧ t k ∈ Y ∧ t l ∈ Y ∧
      X ⊆ insert (t i) (insert (t j) A) ∧
      Y ⊆ insert (t k) (insert (t l) A) ∧
      (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)
  have complete (i j k l : Fin 7) (hn : [i, j, k, l].Nodup)
      (hreq : ¬ G.graph.Adj (t i) (t j) → ¬ G.graph.Adj (t k) (t l) →
        linked i j k l) : linked i j k l := by
    by_cases hij : G.graph.Adj (t i) (t j)
    · exact LinkEdge.link_edge G t A hinj hout hconn htouch i j k l hn hij
    · by_cases hkl : G.graph.Adj (t k) (t l)
      · have hn' : [k, l, i, j].Nodup := by
          simp [List.nodup_cons] at hn ⊢
          grind
        have hlink : linked k l i j :=
          LinkEdge.link_edge G t A hinj hout hconn htouch k l i j hn' hkl
        rcases hlink with ⟨X, Y, hXY, hk, hl, hi, hj, hX, hY, hconnX, hconnY⟩
        exact ⟨Y, X, hXY.symm, hi, hj, hk, hl, hY, hX, hconnY, hconnX⟩
      · exact hreq hij hkl
  have hndAC : [a, c, b, d].Nodup := by
    simp [List.nodup_cons] at hnd ⊢
    grind
  have hndAD : [a, d, b, c].Nodup := by
    simp [List.nodup_cons] at hnd ⊢
    grind
  exact FourRootAllPairingsModel.four_root_all_pairings_model G t A a b c d
    hinj hnd hout hmatch
    ⟨complete a b c d hnd hreqAB, complete a c b d hndAC hreqAC,
      complete a d b c hndAD hreqAD⟩

end PaperFour.FourRootModelFromNonedgePairingRequests

#print axioms PaperFour.FourRootModelFromNonedgePairingRequests.four_root_model_from_nonedge_pairing_requests
