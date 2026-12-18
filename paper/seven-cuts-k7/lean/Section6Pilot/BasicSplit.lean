import Section6Pilot.Family

/-! A Kempe switch with a colour absent from the terminals either keeps
the whole block together or gives precisely an anchored FamilySAT split. -/
namespace Section6Pilot.Family
open C21 C21.Graph Finset
open scoped Classical

def fibre (w : Fin 7 → Fin 6) (c : Fin 6) := univ.filter fun i => w i = c

@[simp] theorem mem_fibre {w : Fin 7 → Fin 6} {c : Fin 6} {i : Fin 7} :
    i ∈ fibre w c ↔ w i = c := by simp [fibre]

theorem fibre_mem {w : Fin 7 → Fin 6} {c : Fin 6} (h : (fibre w c).Nonempty) :
    fibre w c ∈ blocks w := by
  obtain ⟨i, hi⟩ := h
  exact mem_image.mpr ⟨c, mem_image.mpr ⟨i, mem_univ _, mem_fibre.mp hi⟩, rfl⟩

theorem blocks_card (w : Fin 7 → Fin 6) :
    (blocks w).card = (univ.image w).card := by
  apply card_image_iff.mpr
  intro c hc d _ e
  obtain ⟨i, _, hi⟩ := mem_image.mp hc
  change fibre w c = fibre w d at e
  exact hi.symm.trans (mem_fibre.mp (e ▸ (mem_fibre.mpr hi : i ∈ fibre w c)))

private theorem split_eq {w v : Fin 7 → Fin 6} {c d : Fin 6}
    (spare : ∀ i, w i ≠ d) (cd : c ≠ d)
    (onC : ∀ i, w i = c → v i = c ∨ v i = d)
    (offC : ∀ i, w i ≠ c → v i = w i)
    (left : (fibre v c).Nonempty) (right : (fibre v d).Nonempty) :
    blocks v = insert (fibre w c \ fibre v c)
      (insert (fibre v c) ((blocks w).erase (fibre w c))) := by
  have ed : fibre w c \ fibre v c = fibre v d := by
    ext i
    simp only [mem_sdiff, mem_fibre]
    by_cases h : w i = c
    · rcases onC i h with hv | hv <;> simp [hv, h, cd, Ne.symm cd]
    · simp [h, offC i h, spare i]
  have keep (a : Fin 6) (ac : a ≠ c) (ad : a ≠ d) : fibre v a = fibre w a := by
    ext i
    simp only [mem_fibre]
    by_cases h : w i = c
    · rcases onC i h with hv | hv <;> simp [hv, h, Ne.symm ac, Ne.symm ad]
    · rw [offC i h]
  rw [ed]
  ext s
  simp only [mem_insert, mem_erase]
  constructor
  · intro hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    change fibre v a = _ ∨ fibre v a = _ ∨ fibre v a ≠ _ ∧ fibre v a ∈ _
    by_cases ad : a = d
    · exact .inl (congrArg _ ad)
    by_cases ac : a = c
    · exact .inr (.inl (congrArg _ ac))
    obtain ⟨i, _, hi⟩ := mem_image.mp ha
    have hm : i ∈ fibre w a := (keep a ac ad) ▸ (mem_fibre.mpr hi : i ∈ fibre v a)
    rw [keep a ac ad]
    exact .inr (.inr ⟨fun h => ac ((mem_fibre.mp hm).symm.trans
      (mem_fibre.mp (h ▸ hm : i ∈ fibre w c))), fibre_mem ⟨i, hm⟩⟩)
  · rintro (rfl | rfl | ⟨hne, hs⟩)
    · exact fibre_mem right
    · exact fibre_mem left
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨i, _, hi⟩ := mem_image.mp ha
    have ac : a ≠ c := fun h => hne (congrArg (fibre w) h)
    have ad : a ≠ d := fun h => spare i (hi.trans h)
    change fibre w a ∈ blocks v
    rw [← keep a ac ad]
    exact fibre_mem ⟨i, mem_fibre.mpr ((offC i (fun h => ac (hi.symm.trans h))).trans hi)⟩

variable {G : Graph} {T A : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}

/-- The subset moved off the anchor is nonempty and excludes the least bit. -/
def CanSplit (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A : Finset (Fin G.n)) (p : Finset (Finset (Fin 7))) (s : Finset (Fin 7)) : Prop :=
  ∃ h : s.Nonempty, ∃ r : Finset (Fin 7), r.Nonempty ∧ r ⊆ s.erase (s.min' h) ∧
    insert (s \ r) (insert r (p.erase s)) ∈ family G t A

theorem unsplit_within {f : Fin G.n → Fin 6}
    (hf : ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y)
    {c d : Fin 6} (spare : ∀ i, f (t i) ≠ d)
    {s : Finset (Fin 7)} (hne : s.Nonempty) (hs : fibre (fun i => f (t i)) c = s)
    (no : ¬ CanSplit G t A (blocks fun i => f (t i)) s) :
    ∀ i ∈ s, Within G.graph (fun x => x ∈ A ∪ T ∧ (f x = c ∨ f x = d))
      (t (s.min' hne)) (t i) := by
  let a := s.min' hne
  let D := A ∪ T
  let P := fun x => x ∈ D ∧ (f x = c ∨ f x = d)
  let R := fun x => Within G.graph P (t a) x
  let g := fun x => if R x then Equiv.swap c d (f x) else f x
  have term (i) : (t i).val ∈ D := mem_union_right _ (t i).property
  have endP {x} (h : R x) : P x := by cases h <;> assumption
  have cross {x y} (hy : y ∈ D) (e : G.graph.Adj x y) (hx : R x) (ny : ¬ R y) :
      g x ≠ g y := by
    simp only [g, ite_eq_left hx, ite_eq_right ny]
    intro eq
    apply ny
    refine .step hx e ⟨hy, ?_⟩
    rcases (endP hx).2 with h | h
    · rw [h, Equiv.swap_apply_left] at eq
      exact .inr eq.symm
    · rw [h, Equiv.swap_apply_right] at eq
      exact .inl eq.symm
  have hg : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y := by
    intro x hx y hy e
    by_cases rx : R x
    · by_cases ry : R y
      · simp only [g, ite_eq_left rx, ite_eq_left ry]
        exact (Equiv.swap c d).injective.ne (hf x hx y hy e)
      exact cross hy e rx ry
    by_cases ry : R y
    · exact (cross hx e.symm ry rx).symm
    simpa only [g, ite_eq_right rx, ite_eq_right ry] using hf x hx y hy e
  have fc (i) : f (t i) = c ↔ i ∈ s := by rw [← hs, mem_fibre]
  have fa := (fc a).mpr (min'_mem _ _)
  have cd := fun h : c = d => spare a (fa.trans h)
  have ra : R (t a) := .refl ⟨term a, .inl fa⟩
  have ga : g (t a) = d := by simp [g, ra, fa]
  intro i hi
  by_contra ni
  change ¬ R (t i) at ni
  have gi : g (t i) = c := by simp [g, ni, (fc i).mpr hi]
  let v := fun j => g (t j)
  have onC (j) (h : f (t j) = c) : v j = c ∨ v j = d := by
    by_cases r : R (t j) <;> simp [v, g, h, r]
  have offC (j) (h : f (t j) ≠ c) : v j = f (t j) := by
    have nr : ¬ R (t j) := fun r => (endP r).2.elim h (spare j)
    simp [v, g, nr]
  have left : (fibre v c).Nonempty := ⟨i, mem_fibre.mpr gi⟩
  have he := split_eq spare cd onC offC left ⟨a, mem_fibre.mpr ga⟩
  rw [hs] at he
  apply no
  refine ⟨hne, fibre v c, left, ?_, g, hg, he⟩
  intro j hj
  have hv := mem_fibre.mp hj
  refine mem_erase.mpr ⟨?_, (fc j).mp ?_⟩
  · intro h
    change j = a at h
    subst j
    exact cd (hv.symm.trans ga)
  · by_contra h
    exact h ((offC j h).symm.trans hv)

#print axioms unsplit_within
end Section6Pilot.Family
