import Section6Pilot.Family
import PaperFour.TransportedTwinRequestsColour
import PaperFour.ExcludeTwoVertexCutComponent
import PaperFour.SmallCutOrder

/-! Section 6, two adjacent sets: one fixed routed model yields all requests.
The producing side is A; membership is on B. -/
namespace Section6Pilot.Hub
open C21 C21.Graph Finset Section6Pilot.Family
open scoped Classical

abbrev Labels := Finset (Fin 7)
def fibre (w : Fin 7 → Fin 6) (c : Fin 6) : Labels :=
  univ.filter fun i => w i = c

/-- Unordered partition version of rules.py supports. Only empty blocks may
repeat, with exactly the padding budget available. An empty intersection
need not come from an empty block. -/
def Supports (a b P Q : Labels) (p : Finset Labels) : Prop :=
  ∃ u ∈ insert ∅ p, ∃ v ∈ insert ∅ p,
    (u = v → u = ∅) ∧
    p.card + (if u = ∅ then 1 else 0) + (if v = ∅ then 1 else 0) ≤ 6 ∧
    u ∩ a = P ∧ v ∩ b = Q

private theorem slot (w : Fin 7 → Fin 6) (c : Fin 6) :
    fibre w c ∈ insert ∅ (blocks w) := by
  by_cases h : c ∈ univ.image w
  · exact mem_insert.mpr (.inr (mem_image.mpr ⟨c, h, rfl⟩))
  · exact mem_insert.mpr (.inl (eq_empty_iff_forall_notMem.mpr fun i hi =>
      h (mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩)))

theorem supports_of_colours (w : Fin 7 → Fin 6) (a b P Q : Labels)
    (h l : Fin 6) (hne : h ≠ l) (hp : fibre w h ∩ a = P) (hq : fibre w l ∩ b = Q) :
    Supports a b P Q (blocks w) := by
  refine ⟨_, slot w h, _, slot w l, ?_, ?_, hp, hq⟩
  · intro e
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' : i ∈ fibre w l := e ▸ hi
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2)
  · let s := univ.image w
    have bound : (blocks w).card ≤ s.card := card_image_le
    have absent (c : Fin 6) (hc : fibre w c = ∅) : c ∉ s := by
      intro hm
      obtain ⟨i, _, hi⟩ := mem_image.mp hm
      have hi' : i ∈ fibre w c := mem_filter.mpr ⟨mem_univ _, hi⟩
      exact notMem_empty _ (hc ▸ hi')
    have size (r : Finset (Fin 6)) : r.card ≤ 6 := by simpa using card_le_univ r
    split
    · rename_i eh
      have ch := card_insert_of_notMem (absent h eh)
      split
      · rename_i el
        have cl := card_insert_of_notMem (show l ∉ insert h s from
          fun m => (mem_insert.mp m).elim hne.symm (absent l el))
        specialize size (insert l (insert h s))
        omega
      · specialize size (insert h s)
        omega
    · split
      · rename_i el
        have cl := card_insert_of_notMem (absent l el)
        specialize size (insert l s)
        omega
      · specialize size s
        omega

variable {G : Graph} {T A B : Finset (Fin G.n)}

def Conn (G : Graph) (X : Finset (Fin G.n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y

def Touch (G : Graph) (X Y : Finset (Fin G.n)) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y

structure Routed (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A : Finset (Fin G.n)) where
  M : Fin 7 → Finset (Fin G.n)
  H : Finset (Fin G.n)
  L : Finset (Fin G.n)
  root : ∀ i, (t i).val ∈ M i ∧ M i ⊆ insert (t i).val A
  apart : ∀ i j, i ≠ j → Disjoint (M i) (M j)
  conn : ∀ i, Conn G (M i)
  left : H ⊆ A
  right : L ⊆ A
  disj : Disjoint H L
  avoid : ∀ i, Disjoint (M i) H ∧ Disjoint (M i) L
  connH : Conn G H
  connL : Conn G L
  edge : Touch G H L

def Stable (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (P : Labels) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, ¬ G.graph.Adj (t i) (t j)

private theorem exact_inter (w : Fin 7 → Fin 6) (c : Fin 6) (P a : Labels)
    (sub : P ⊆ a) (yes : ∀ i ∈ P, w i = c) (no : ∀ i ∉ P, i ∈ a → w i ≠ c) :
    fibre w c ∩ a = P := by
  ext i
  simp only [fibre, mem_inter, mem_filter, mem_univ, true_and]
  exact ⟨fun h => by_contra fun n => no i n h.2 h.1, fun h => ⟨yes i h, sub h⟩⟩

theorem request (t : Fin 7 ≃ ↥T) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (size : 3 ≤ A.card) (r : Routed G t A) (a b : Labels)
    (ha : ∀ i ∈ a, Touch G (r.M i) r.H) (hb : ∀ i ∈ b, Touch G (r.M i) r.L)
    (P Q : Labels) (hp : P ⊆ a) (hq : Q ⊆ b) (dis : Disjoint P Q)
    (sp : Stable G t P) (sq : Stable G t Q) :
    ∃ (f : Fin G.n → Fin 6) (h l : Fin 6),
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ h ≠ l ∧
      fibre (fun i => f (t i)) h ∩ a = P ∧ fibre (fun i => f (t i)) l ∩ b = Q := by
  obtain ⟨f,h,l,valid,ne,yesH,yesL,noH,noL⟩ :=
    PaperFour.TransportedTwinRequestsColour.transported_twin_requests_colour
      G A B T r.H r.L (fun i => (t i).val) r.M P Q crit sep size cut
      (fun _ _ e => t.injective (Subtype.ext e))
      (by
        intro x
        constructor
        · intro hx
          exact ⟨t.symm ⟨x,hx⟩, congrArg Subtype.val (t.apply_symm_apply _)⟩
        · rintro ⟨i,rfl⟩
          exact (t i).property)
      r.root r.apart r.conn r.left r.right r.disj r.avoid
      (by
        intro X hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact r.connH
        · exact r.connL)
      dis sp sq r.edge (fun i hi => ha i (hp hi)) (fun i hi => hb i (hq hi))
  exact ⟨f,h,l,valid,ne,
    exact_inter _ _ _ _ hp yesH (fun i n m => noH i n (ha i m)),
    exact_inter _ _ _ _ hq yesL (fun i n m => noL i n (hb i m))⟩

#print axioms request
#print axioms supports_of_colours
end Section6Pilot.Hub
