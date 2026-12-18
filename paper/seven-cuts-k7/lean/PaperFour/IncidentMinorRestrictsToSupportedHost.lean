import PaperFour.BagModel
import PaperFour.ModelToRooted

namespace PaperFour.IncidentMinorRestrictsToSupportedHost
open C21 C21.Graph Finset
open scoped Classical
theorem incident_minor_restricts_to_supported_host : ∀ (α β : Type) (K : SimpleGraph α) (H : SimpleGraph β) (S : Set β), (∀ a : α, ∃ b : α, K.Adj a b) → (∀ x y : β, H.Adj x y → x ∈ S ∧ y ∈ S) → C21.IsMinor K H → C21.IsMinor K (H.induce S) := by
  intro α β K H S hK hH hm
  rcases hm with ⟨M⟩
  have startSupported {A : β → Prop} {x y : β} (p : Within H A x y) :
      x ∈ S ∨ x = y := by
    induction p with
    | refl => exact Or.inr rfl
    | step q e hz ih =>
      rcases ih with hs | hxy
      · exact Or.inl hs
      · apply Or.inl
        rw [hxy]
        exact (hH _ _ e).1
  have supported (a : α) (x : β) (hx : M.bag a x) : x ∈ S := by
    obtain ⟨b, e⟩ := hK a
    obtain ⟨y, z, hy, _, hyz⟩ := M.contact e
    rcases startSupported (M.connected hx hy) with hs | hxy
    · exact hs
    · rw [hxy]
      exact (hH y z hyz).1
  let B : α → Set S := fun a x => M.bag a x.val
  have liftWithin (a : α) {x y : β} (p : Within H (fun v => M.bag a v) x y) :
      Within (H.induce S) (B a)
        ⟨x, supported a x p.start⟩ ⟨y, supported a y p.finish⟩ := by
    induction p with
    | refl hx => exact .refl hx
    | step q e hz ih => exact .step ih e hz
  refine ⟨{ bag := B, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ }⟩
  · intro a
    obtain ⟨x, hx⟩ := M.inhabited a
    exact ⟨⟨x, supported a x hx⟩, hx⟩
  · intro a b x hx hy
    exact M.exclusive hx hy
  · intro a x y hx hy
    exact liftWithin a (M.connected hx hy)
  · intro a b e
    obtain ⟨x, y, hx, hy, hxy⟩ := M.contact e
    exact ⟨⟨x, (hH x y hxy).1⟩, ⟨y, (hH x y hxy).2⟩, hx, hy, hxy⟩

end PaperFour.IncidentMinorRestrictsToSupportedHost

#print axioms PaperFour.IncidentMinorRestrictsToSupportedHost.incident_minor_restricts_to_supported_host
