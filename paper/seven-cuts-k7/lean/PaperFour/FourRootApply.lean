import PaperFour.LinkAll

namespace PaperFour.FourRootApply
open C21 C21.Graph Finset
open scoped Classical
theorem four_root_apply : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → ∀ f : Fin 7 → Fin 7 → Bool, (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) → (∀ a b c d : Fin 7, [a,b,c,d].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → linked a b c d ∧ linked a c b d ∧ linked a d b c → rooted A [a,b,c,d]) → criterion A f := by
  intro G t A ht hout hconn hadj f hf linked rooted criterion hfail hroot
  dsimp only [criterion]
  intro a b c d i j k hn hm hs
  have nodupPrefix (l r : List (Fin 7)) : (l ++ r).Nodup → l.Nodup := by
    induction l with
    | nil => simp
    | cons v l ih =>
      intro h
      change (v :: (l ++ r)).Nodup at h
      obtain ⟨hv, hl⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨?_, ih hl⟩
      intro hm'
      exact hv (List.mem_append.mpr (Or.inl hm'))
  have hfour : [a, b, c, d].Nodup := nodupPrefix [a, b, c, d] [i, j, k] hn
  exact hroot a b c d hfour hm
    (PaperFour.LinkAll.link_all G t A ht hout hconn hadj f hf hfail
      a b c d i j k hn hs)

end PaperFour.FourRootApply

#print axioms PaperFour.FourRootApply.four_root_apply
