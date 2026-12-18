import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.ModelToRooted
import PaperFour.RootSupport

namespace PaperFour.CriticalSixRootCompletionRetainedColour
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_root_completion_retained_colour : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (R : Finset (Fin 7)) (M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph), SevenColour.CriticalAt 6 G → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint B (A ∪ T) → (∀ i : ↥R, M.bag i (t i.val)) → (∀ (i : ↥R) x, M.bag i x → x ∈ insert (t i.val) B) → (∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ ¬ G.graph.Adj (t i) (t j)) → ∃ f : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i ∈ R, ∀ j ∈ R, i ≠ j → f (t i) ≠ f (t j)) := by
  classical
  intro G A B T t R M hcrit ht hT hdis hroot hbag hmissing
  have htT (i : Fin 7) : t i ∈ T := (hT (t i)).mpr ⟨i, rfl⟩
  have hBT {x : Fin G.n} (hxB : x ∈ B) (hxT : x ∈ T) : False :=
    Finset.disjoint_left.mp hdis hxB (Finset.mem_union.mpr (Or.inr hxT))
  have htB (i : Fin 7) : t i ∉ B := fun h => hBT h (htT i)
  have hbag' (i : ↥R) (x : Fin G.n) (hx : M.bag i x) :
      x ∈ B ∪ Finset.image t R := by
    rcases Finset.mem_insert.mp (hbag i x hx) with he | hxB
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨i.val, i.property, he.symm⟩))
    · exact Finset.mem_union.mpr (Or.inl hxB)
  obtain ⟨Z, hZ, hZdis, hZconn, hZadj⟩ :=
    PaperFour.ModelToRooted.model_to_rooted G t B R ht htB M hroot hbag'
  have hB : B.Nonempty := by
    obtain ⟨i, hi, j, hj, hij, hn⟩ := hmissing
    obtain ⟨u, hu, v, hv, huv⟩ := hZadj i j hij (Or.inr ⟨hi, hj⟩)
    rcases Finset.mem_insert.mp ((hZ i).2 hu) with he | huB
    · rcases Finset.mem_insert.mp ((hZ j).2 hv) with hf | hvB
      · exact (hn (by simpa only [he, hf] using huv)).elim
      · exact ⟨v, hvB⟩
    · exact ⟨u, huB⟩
  let D (x : Fin G.n) : Finset (Fin G.n) :=
    if hx : x ∈ T then Z (Classical.choose ((hT x).mp hx)) else ∅
  have hD (i : Fin 7) : D (t i) = Z i := by
    unfold D
    rw [dif_pos (htT i)]
    exact congrArg Z (ht (Classical.choose_spec ((hT (t i)).mp (htT i))))
  have hDT (x : Fin G.n) (hx : x ∈ T) :
      x ∈ D x ∧ D x ⊆ insert x B := by
    obtain ⟨i, hi⟩ := (hT x).mp hx
    rw [← hi, hD i]
    exact hZ i
  have hmem (x : Fin G.n) (hx : x ∈ T) (y : Fin G.n) (hy : y ∈ T) :
      y ∈ D x ↔ y = x := by
    constructor
    · intro hyD
      rcases Finset.mem_insert.mp ((hDT x hx).2 hyD) with he | hyB
      · exact he
      · exact (hBT hyB hy).elim
    · intro he
      rw [he]
      exact (hDT x hx).1
  have hOwned : ∀ x ∈ T, D x ⊆ B ∪ T ∧
      (∀ y ∈ T, y ∈ D x ↔ y = x) ∧
      (∀ u ∈ D x, ∀ v ∈ D x, Within G.graph (fun z => z ∈ D x) u v) ∧
      G.graph.IsIndepSet ↑(D x ∩ T) := by
    intro x hx
    refine ⟨?_, hmem x hx, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp ((hDT x hx).2 hy) with he | hyB
      · exact Finset.mem_union.mpr (Or.inr (he.symm ▸ hx))
      · exact Finset.mem_union.mpr (Or.inl hyB)
    · obtain ⟨i, hi⟩ := (hT x).mp hx
      rw [← hi, hD i]
      exact hZconn i
    · intro u hu v hv huv
      change u ∈ D x ∩ T at hu
      change v ∈ D x ∩ T at hv
      obtain ⟨huD, huT⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvD, hvT⟩ := Finset.mem_inter.mp hv
      have he := (hmem x hx u huT).mp huD
      have hf := (hmem x hx v hvT).mp hvD
      exact (huv (he.trans hf.symm)).elim
  have hDD : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (D x) (D y) := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := (hT x).mp hx
    obtain ⟨j, hj⟩ := (hT y).mp hy
    have hij : i ≠ j := by
      intro he
      exact hxy (hi.symm.trans ((congrArg t he).trans hj))
    rw [← hi, ← hj, hD i, hD j]
    exact hZdis i j hij
  have hUnion : (A \ T) ∪ T = A ∪ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h
    · rintro (h | h)
      · by_cases hx : x ∈ T
        · exact Or.inr hx
        · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
  have hAT : Disjoint (A \ T) T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 hy
  have hdis' : Disjoint B ((A \ T) ∪ T) := by
    rw [hUnion]
    exact hdis
  obtain ⟨f, hproper, _, hsep⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G B (A \ T) T T (fun x => x) D hcrit hdis' hAT hB
      (by intro x hx; exact hx) (fun _ hx => hx) (fun _ _ => rfl) hOwned hDD
  refine ⟨f, ?_, ?_⟩
  · simpa only [hUnion] using hproper
  · intro i hi j hj hij
    refine hsep (t i) (htT i) (t j) (htT j) (fun h => hij (ht h)) ?_
    change ∃ u ∈ D (t i), ∃ v ∈ D (t j), G.graph.Adj u v
    rw [hD i, hD j]
    exact hZadj i j hij (Or.inr ⟨hi, hj⟩)

end PaperFour.CriticalSixRootCompletionRetainedColour

#print axioms PaperFour.CriticalSixRootCompletionRetainedColour.critical_six_root_completion_retained_colour
