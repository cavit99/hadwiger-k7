import PaperFour.LinkEither

namespace PaperFour.LinkDisk
open C21 C21.Graph Finset
open scoped Classical
theorem link_disk : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → ∀ f : Fin 7 → Fin 7 → Bool, (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) → ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → let R := [a,b,c,d]; (f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) → linked a b c d := by
  intro G t A ht hout hconn htouch f hf
  dsimp only
  intro hdisk a b c d i j k hnd hcond
  have horders :
      [a, b, c, d].Nodup ∧ a ≠ b ∧ c ≠ d ∧
        [a, b, c, d, i, k, j].Nodup ∧ [a, b, c, d, j, k, i].Nodup := by
    simp [List.nodup_cons, ne_comm] at hnd ⊢ <;> tauto
  rcases horders with ⟨hfour, hab, hcd, hikj, hjki⟩
  by_cases hadj : G.graph.Adj (t a) (t b) ∨ G.graph.Adj (t c) (t d)
  · exact PaperFour.LinkEither.link_either G t A ht hout hconn htouch
      a b c d hfour hadj
  · have hfab : f a b = true := (hf a b hab).2 (fun h => hadj (Or.inl h))
    have hfcd : f c d = true := (hf c d hcd).2 (fun h => hadj (Or.inr h))
    by_contra hfail
    have hrestrict (p q r : Fin 7) (hp : [a, b, c, d, p, q, r].Nodup)
        (he : f p q = true) :=
      hdisk a b c d p q r hp hfail he
    rcases hcond hfab hfcd with h₁ | h₂ | h₃ | ⟨hrest, hcross⟩
    · cases ((hrestrict i j k hnd h₁.1).1.symm.trans h₁.2)
    · cases ((hrestrict i k j hikj h₂.1).1.symm.trans h₂.2)
    · cases ((hrestrict j k i hjki h₃.1).1.symm.trans h₃.2)
    · have hmissing : f a c = false ∧ f a d = false ∧
          f b c = false ∧ f b d = false := by
        rcases hrest with hij | hik | hjk
        · exact (hrestrict i j k hnd hij).2
        · exact (hrestrict i k j hikj hik).2
        · exact (hrestrict j k i hjki hjk).2
      rcases hmissing with ⟨hac, had, hbc, hbd⟩
      simp [hac, had, hbc, hbd] at hcross

end PaperFour.LinkDisk

#print axioms PaperFour.LinkDisk.link_disk
