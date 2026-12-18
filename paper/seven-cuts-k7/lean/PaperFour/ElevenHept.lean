import PaperFour.HeptMinor

namespace PaperFour.ElevenHept
open C21 C21.Graph Finset
open scoped Classical
private theorem eleven_singleton_split
    (H : SimpleGraph (Fin 11)) (inc : Fin 7 → Fin 11)
    (hinc : ∀ i, (inc i).val < 7) (a b : Fin 11)
    (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) (hab : a ≠ b)
    (h : H.Adj a b ∧
      (∀ i ∈ ([0, 1, 4] : List (Fin 7)), H.Adj (inc i) a ∧ H.Adj (inc i) b) ∧
      (∀ i ∈ ([2, 3, 5, 6] : List (Fin 7)), H.Adj (inc i) a ∨ H.Adj (inc i) b)) :
    let X : Finset (Fin 11) := {a}
    let Y : Finset (Fin 11) := {b}
    (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within H (fun z => z ∈ X) u v) ∧
      ∀ i : Fin 7, inc i ∉ X) ∧
    (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within H (fun z => z ∈ Y) u v) ∧
      ∀ i : Fin 7, inc i ∉ Y) ∧
    Disjoint X Y ∧
    (∃ u ∈ X, ∃ v ∈ Y, H.Adj u v) ∧
    (∀ i ∈ ([0, 1, 4] : List (Fin 7)),
      (∃ u ∈ X, H.Adj (inc i) u) ∧ ∃ v ∈ Y, H.Adj (inc i) v) ∧
    (∀ i ∈ ([2, 3, 5, 6] : List (Fin 7)),
      (∃ u ∈ X, H.Adj (inc i) u) ∨ ∃ v ∈ Y, H.Adj (inc i) v) := by
  have hconn (c : Fin 11) :
      ∀ u ∈ ({c} : Finset (Fin 11)), ∀ v ∈ ({c} : Finset (Fin 11)),
        Within H (fun z => z ∈ ({c} : Finset (Fin 11))) u v := by
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact Within.refl (by simp)
  have hout (c : Fin 11) (hc : 7 ≤ c.val) :
      ∀ i : Fin 7, inc i ∉ ({c} : Finset (Fin 11)) := by
    intro i hi
    have he := congrArg (fun x : Fin 11 => x.val) (Finset.mem_singleton.mp hi)
    have hi' := hinc i
    omega
  refine ⟨⟨⟨a, by simp⟩, hconn a, hout a ha⟩,
    ⟨⟨b, by simp⟩, hconn b, hout b hb⟩, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hab ((Finset.mem_singleton.mp hx).symm.trans (Finset.mem_singleton.mp hy))
  · exact ⟨a, by simp, b, by simp, h.1⟩
  · intro i hi
    exact ⟨⟨a, by simp, (h.2.1 i hi).1⟩, ⟨b, by simp, (h.2.1 i hi).2⟩⟩
  · intro i hi
    rcases h.2.2 i hi with hia | hib
    · exact Or.inl ⟨a, by simp, hia⟩
    · exact Or.inr ⟨b, by simp, hib⟩

theorem eleven_hept : ∀ H : SimpleGraph (Fin 11), let inc := fun i : Fin 7 => (⟨i.val, by omega⟩ : Fin 11); let sees := fun a b : Fin 11 => H.Adj a b ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), H.Adj (inc i) a ∧ H.Adj (inc i) b) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), H.Adj (inc i) a ∨ H.Adj (inc i) b); (∀ i j, Hᶜ.Adj (inc i) (inc j) ↔ i + 1 = j ∨ j + 1 = i) → sees 7 8 → sees 9 10 → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) H := by
  intro H inc sees hcycle h78 h910
  have hinc : ∀ i : Fin 7, (inc i).val < 7 := by
    intro i
    exact i.isLt
  have hinj : Function.Injective inc := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : Fin 11 => x.val) hij
  refine PaperFour.HeptMinor.hept_minor
    (⟨11, H⟩ : C21.Graph) inc {7} {8} {9} {10} hinj hcycle ?_ ?_ ?_
  · exact eleven_singleton_split H inc hinc 7 8 (by decide) (by decide) (by decide) h78
  · exact eleven_singleton_split H inc hinc 9 10 (by decide) (by decide) (by decide) h910
  · change Disjoint ({7} ∪ {8} : Finset (Fin 11)) ({9} ∪ {10})
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (by decide : (7 : Fin 11) ≠ 9) (hx.symm.trans hy)
    · exact (by decide : (7 : Fin 11) ≠ 10) (hx.symm.trans hy)
    · exact (by decide : (8 : Fin 11) ≠ 9) (hx.symm.trans hy)
    · exact (by decide : (8 : Fin 11) ≠ 10) (hx.symm.trans hy)

end PaperFour.ElevenHept

#print axioms PaperFour.ElevenHept.eleven_hept
