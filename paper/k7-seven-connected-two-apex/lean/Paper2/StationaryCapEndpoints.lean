module

public import Paper2.CapEndAssembly

/-! Identify the actual grouped contacts of the ordinary exterior
indices and the unique final stationary index. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph

def railAt {m : ℕ} (t : ℕ) (i : Fin m) (hi : i.val < t+t) : Fin t :=
  if h : i.val < t then (Fin.mk i.val h).rev else ⟨i.val-t,by omega⟩

variable {V : Type} {G : SimpleGraph V} {q n t κ : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a b c : Fin (n + 1)} {A : Set V} {hab : a ≤ b}

namespace PortalOrder

variable (E : PortalOrder D ρ a b κ)

theorem left_at {i : Fin (t+t+κ)} (h : i.val < t) :
    E.boundary i = D.contact a (ρ (Fin.mk i.val h).rev) := by
  have eq : i = ((Fin.mk i.val h).castAdd t).castAdd κ := Fin.ext rfl
  exact (congrArg E.boundary eq).trans (E.left ⟨i.val,h⟩)

theorem right_at {i : Fin (t+t+κ)} (h : t ≤ i.val) (hi : i.val < t+t) :
    E.boundary i = D.contact b (ρ ⟨i.val-t,by omega⟩) := by
  let j : Fin t := ⟨i.val-t,by omega⟩
  have eq : i = (j.natAdd t).castAdd κ := Fin.ext (by change i.val = t+(i.val-t); omega)
  exact (congrArg E.boundary eq).trans (E.right j)

theorem ordinary_index {i : Fin (t+t+κ)} (hp : E.boundary i ∈ range (D.stripEnd a b ρ)) :
    i.val < t+t := by
  rcases hp with ⟨j | j,hj⟩
  · have hEq := E.boundary.injective ((E.left j).trans hj)
    have hval := congrArg Fin.val hEq
    change j.val = i.val at hval
    have hj := j.isLt
    omega
  · have hEq := E.boundary.injective ((E.right j).trans hj)
    have hval := congrArg Fin.val hEq
    change t + j.val = i.val at hval
    have hj := j.isLt
    omega

end PortalOrder

theorem moved_origins (E : PortalOrder D ρ a b κ) (ends : Fin 4 → Fin (t+t+κ))
    (hi : ∀ i, i ≠ 3 → (ends i).val < t+t) (ordered : StrictMono ends) (ht : 2 ≤ t) :
    ∃ s : Fin t, ∀ i, i ≠ 3 → shifts t ends i →
      E.boundary (ends i) = D.contact (stripOld (shiftToLeft t ends) a b) (ρ s) := by
  classical
  by_cases hSome : ∃ i, i ≠ 3 ∧ shifts t ends i
  · obtain ⟨i,hi3,hiShift⟩ := hSome
    refine ⟨railAt t (ends i) (hi i hi3),?_⟩
    intro j hj3 hjShift
    obtain rfl := unique_shift ordered hj3 hi3 hjShift hiShift
    cases hleft : shiftToLeft t ends
    · have h : t ≤ (ends j).val := by simpa [shifts,hleft] using hjShift
      simp [stripOld]
      simpa only [railAt,dite_eq_right (Nat.not_lt_of_ge h)] using E.right_at h (hi j hj3)
    · have h : (ends j).val < t := by simpa [shifts,hleft] using hjShift
      simp [stripOld]
      simpa only [railAt,dite_eq_left h] using E.left_at h
  · refine ⟨⟨0,by omega⟩,fun i hi hs => (hSome ⟨i,hi,hs⟩).elim⟩

section

variable {m : ℕ} (ends : Fin 4 → Fin m) (ht : 2 ≤ t)
variable (ordinary : ∀ i, i ≠ 3 → (ends i).val < t+t)
variable (E : PortalOrder D ρ (newLeft (shiftToLeft t ends) a c) (newRight (shiftToLeft t ends) c b) 0)

theorem moved_bottom (i : Fin 4) (hi : i ≠ 3) (hm : shifts t ends i) :
    E.boundary (relocatedEnd t ht ends ordinary i) = D.contact c (ρ ⟨0,by omega⟩) := by
  by_cases h : shiftToLeft t ends = false
  · have he := h
    let j : Fin t := ⟨0,by omega⟩
    have eq : relocatedEnd t ht ends ordinary i = (j.natAdd t).castAdd 0 := by
      rw [relocatedEnd,dite_eq_right hi,ite_eq_left hm,he]
      apply Fin.ext
      change t = t + 0
      omega
    rw [eq,E.right]
    simp [newRight,he,j]
  · have he := Bool.eq_true_of_not_eq_false h
    let j : Fin t := ⟨t - 1,by omega⟩
    have eq : relocatedEnd t ht ends ordinary i = (j.castAdd t).castAdd 0 := by
      rw [relocatedEnd,dite_eq_right hi,ite_eq_left hm,he]
      rfl
    rw [eq,E.left]
    simp only [newLeft,he]
    apply congrArg (D.contact c ∘ ρ)
    apply Fin.ext
    rw [Fin.val_rev]
    change t - (t - 1 + 1) = 0
    omega

theorem moved_far :
    E.boundary (relocatedEnd t ht ends ordinary 3) = D.contact c (ρ ⟨t-1,by omega⟩) := by
  by_cases h : shiftToLeft t ends = false
  · have he := h
    let j : Fin t := ⟨t-1,by omega⟩
    have eq : relocatedEnd t ht ends ordinary 3 = (j.natAdd t).castAdd 0 := by
      rw [relocatedEnd,dite_eq_left rfl,he]
      apply Fin.ext
      change t+t-1=t+(t-1)
      omega
    rw [eq,E.right]
    simp [newRight,he,j]
  · have he := Bool.eq_true_of_not_eq_false h
    let j : Fin t := ⟨0,by omega⟩
    have eq : relocatedEnd t ht ends ordinary 3 = (j.castAdd t).castAdd 0 := by
      rw [relocatedEnd,dite_eq_left rfl,he]
      rfl
    rw [eq,E.left]
    simp only [newLeft,he]
    exact congrArg (D.contact c ∘ ρ) (Fin.ext (by rw [Fin.val_rev]))

end

theorem fixed_endpoint (old : PortalOrder D ρ a b κ) (ends : Fin 4 → Fin (t+t+κ)) (ht : 2 ≤ t)
    (ordinary : ∀ i, i ≠ 3 → (ends i).val < t+t)
    (new : PortalOrder D ρ (newLeft (shiftToLeft t ends) a c) (newRight (shiftToLeft t ends) c b) 0)
    (i : Fin 4) (hi : i ≠ 3) (hf : ¬ shifts t ends i) :
    old.boundary (ends i) ∈ D.cuts.decomposition.portal (stripFixed (shiftToLeft t ends) a b) ∧
    old.boundary (ends i) = new.boundary (relocatedEnd t ht ends ordinary i) := by
  have hval : (relocatedEnd t ht ends ordinary i).val = (ends i).val := by
    simp [relocatedEnd,hi,hf]
  by_cases h : shiftToLeft t ends = false
  · have he := h
    have left : (ends i).val < t := by simpa [shifts,he] using hf
    have hnew : (relocatedEnd t ht ends ordinary i).val < t := hval.symm ▸ left
    rw [old.left_at left,new.left_at hnew]
    simp only [stripFixed,newLeft,he]
    exact ⟨(D.contact_mem _ _).2,congrArg (D.contact a ∘ ρ ∘ Fin.rev) (Fin.ext hval.symm)⟩
  · have he := Bool.eq_true_of_not_eq_false h
    have right : t ≤ (ends i).val := by simpa [shifts,he] using hf
    have hnew : t ≤ (relocatedEnd t ht ends ordinary i).val := hval.symm ▸ right
    have ho : (relocatedEnd t ht ends ordinary i).val < t+t := by rw [hval]; exact ordinary i hi
    rw [old.right_at right (ordinary i hi),new.right_at hnew ho]
    simp only [stripFixed,newRight,he]
    exact ⟨(D.contact_mem _ _).2,congrArg (D.contact b ∘ ρ)
      (Fin.ext (congrArg (fun n => n-t) hval.symm))⟩

/-- If an ordered cross has a non-portal end and there is only one
extra boundary slot, its fourth end is the unique stationary one. -/
theorem stationary_index_last {ends : Fin 4 → Fin (t+t+κ)} (order : StrictMono ends)
    (hκ : κ ≤ 1) (nonPortal : ¬ ∀ i, (ends i).val < t+t) :
    (∀ i, i ≠ 3 → (ends i).val < t+t) ∧ t+t ≤ (ends 3).val := by
  have hlast : t+t ≤ (ends 3).val := by
    by_contra! h
    exact nonPortal (fun i => Nat.lt_of_le_of_lt (order.monotone (Fin.le_last i)) h)
  refine ⟨fun i hi => ?_,hlast⟩
  have hi' : i < (3 : Fin 4) := lt_of_le_of_ne (Fin.le_last i) hi
  have h := (ends 3).isLt
  have h' : (ends i).val < (ends 3).val := order hi'
  omega

end Paper2.CapModels
