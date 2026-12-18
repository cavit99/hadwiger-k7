import PaperFour.FourPinRimQuotientCertificate

namespace PaperFour.FourPinRimQuotientFourPalette
open C21 C21.Graph Finset
open scoped Classical
theorem four_pin_rim_quotient_four_palette : ∀ (G : Graph) (C : Finset (Fin G.n)) (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)), Function.Injective r → (∀ i, r i ∉ C) → (∀ i, H.Adj (r i) (r (i + 1))) → (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → H.Adj x y) → (∀ x ∈ C, ∀ i : Fin 4, G.graph.Adj x (r i) → H.Adj x (r i)) → (∀ (B : Finset (Fin 4)) (J : SimpleGraph (Sum (↥C) (↥B))), Nonempty (C21.Model J H) → ∃ k : Sum (↥C) (↥B) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) → ∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), S ⊆ (univ : Finset (Fin 4)).image r → K.card = 4 → (∀ s ∈ S, g s ∈ K) → (S.card ≤ 3 ∨ ∃ i : Fin 4, r i ∈ S ∧ r (i + 1) ∈ S ∧ g (r i) = g (r (i + 1))) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ C, h x ∈ K) ∧ (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ C, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y) := by
  classical
  intro G C r H hr hrC hCycle hCC hCR hFour S K g hS hK hg hSmall
  let T : Finset (Fin 4) := univ.filter fun i => r i ∈ S
  have hT (i : Fin 4) : i ∈ T ↔ r i ∈ S := by
    simp [T]
  have hImage : T.image r = S := by
    ext s
    constructor
    · intro hs
      obtain ⟨i, hi, his⟩ := Finset.mem_image.mp hs
      rw [← his]
      exact (hT i).mp hi
    · intro hs
      obtain ⟨i, _, his⟩ := Finset.mem_image.mp (hS hs)
      exact Finset.mem_image.mpr ⟨i, (hT i).mpr (his ▸ hs : r i ∈ S), his⟩
  have hCard : T.card = S.card := by
    rw [← hImage, Finset.card_image_of_injective T hr]
  have hPalette : Fintype.card ↥K = 4 := by
    simpa using hK
  let e : ↥K ≃ Fin 4 := Fintype.equivFinOfCardEq hPalette
  let f : Fin 4 → Fin 4 := fun i =>
    if hi : r i ∈ S then e ⟨g (r i), hg (r i) hi⟩ else 0
  have hf (i : Fin 4) (hi : r i ∈ S) :
      f i = e ⟨g (r i), hg (r i) hi⟩ := by
    simp [f, hi]
  have hBlock : T.card ≤ 3 ∨ ∃ i ∈ T, i + 1 ∈ T ∧ f i = f (i + 1) := by
    rcases hSmall with hs | ⟨i, hi, hj, hij⟩
    · exact Or.inl (hCard ▸ hs)
    · refine Or.inr ⟨i, (hT i).mpr hi, (hT (i + 1)).mpr hj, ?_⟩
      rw [hf i hi, hf (i + 1) hj]
      exact congrArg (fun a : ↥K => e a) (Subtype.ext hij)
  obtain ⟨p, J, hModel, hRecover⟩ :=
    PaperFour.FourPinRimQuotientCertificate.four_pin_rim_quotient_certificate
      G C r H T f hr hrC hCycle hCC hCR hBlock
  obtain ⟨M, _⟩ := hModel
  obtain ⟨k, hk⟩ := hFour (univ.image p) J ⟨M⟩
  obtain ⟨q, _, hqC, hqT⟩ := hRecover k hk
  let decode : Fin 4 → Fin 6 := fun j => (e.symm j).val
  have hInjective : Function.Injective decode := by
    intro a b hab
    apply e.symm.injective
    exact Subtype.ext hab
  have hDecode (i : Fin 4) (hi : r i ∈ S) : decode (f i) = g (r i) := by
    rw [hf i hi]
    simp [decode]
  refine ⟨fun x => decode (q x), ?_, ?_, ?_⟩
  · intro x hx
    exact (e.symm (q x)).property
  · intro x hx y hy hxy heq
    exact hqC x hx y hy hxy (hInjective heq)
  · intro x hx y hy hxy heq
    obtain ⟨i, _, hiy⟩ := Finset.mem_image.mp (hS hy)
    have hi : r i ∈ S := by
      simpa only [hiy] using hy
    have hxi : G.graph.Adj x (r i) := by
      simpa only [hiy] using hxy
    apply hqT x hx i ((hT i).mpr hi) hxi
    apply hInjective
    calc
      decode (q x) = g y := heq
      _ = g (r i) := congrArg g hiy.symm
      _ = decode (f i) := (hDecode i hi).symm

end PaperFour.FourPinRimQuotientFourPalette

#print axioms PaperFour.FourPinRimQuotientFourPalette.four_pin_rim_quotient_four_palette
