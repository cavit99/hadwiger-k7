import PaperFour.LinkDisk

namespace PaperFour.LinkAll
open C21 C21.Graph Finset
open scoped Classical
theorem link_all : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → ∀ f : Fin 7 → Fin 7 → Bool, (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) → ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → let R := [a,b,c,d]; ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → linked a b c d ∧ linked a c b d ∧ linked a d b c := by
  intro G t A ht hout hconn hadj f hf linked hobs a b c d i j k hn R h
  dsimp only [R] at h
  rcases h with ⟨hab, hac, had⟩
  have disk := PaperFour.LinkDisk.link_disk G t A ht hout hconn hadj f hf hobs
  have pac : List.Perm [a, b, c, d, i, j, k] [a, c, b, d, i, j, k] := by
    apply List.Perm.cons
    first
    | exact List.Perm.swap c b _
    | exact List.Perm.swap b c _
  have pad : List.Perm [a, b, c, d, i, j, k] [a, d, b, c, i, j, k] := by
    apply List.Perm.cons
    have p : List.Perm [b, c, d, i, j, k] [b, d, c, i, j, k] := by
      apply List.Perm.cons
      first
      | exact List.Perm.swap d c _
      | exact List.Perm.swap c d _
    exact p.trans (by
      first
      | exact List.Perm.swap d b _
      | exact List.Perm.swap b d _)
  have hnac : [a, c, b, d, i, j, k].Nodup := pac.nodup_iff.mp hn
  have hnad : [a, d, b, c, i, j, k].Nodup := pad.nodup_iff.mp hn
  refine ⟨disk a b c d i j k hn hab, ?_, ?_⟩
  · apply disk a c b d i j k hnac
    simpa only [List.any_cons, List.any_nil, Bool.or_comm, Bool.or_assoc,
      Bool.or_left_comm] using hac
  · apply disk a d b c i j k hnad
    simpa only [List.any_cons, List.any_nil, Bool.or_comm, Bool.or_assoc,
      Bool.or_left_comm] using had

end PaperFour.LinkAll

#print axioms PaperFour.LinkAll.link_all
