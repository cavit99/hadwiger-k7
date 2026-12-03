module

public import Paper2.ExtMader.CappedRings

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

/-- The two caps and `n + 1` cyclic rows, indexed outward from row zero. -/
abbrev RingVertex (n : ℕ) := Bool ⊕ (Fin (n + 1) × Fin 5)

/-- The capped pentagonal cylinder with `n` triangulated bands. -/
def ringGraph (n : ℕ) : SimpleGraph (RingVertex n) where
  Adj x y := match x, y with
    | .inl b, .inr (r, _) | .inr (r, _), .inl b => r.val = if b then n else 0
    | .inr (r, a), .inr (s, b) => (r = s ∧ pentagon.Adj a b) ∨
      (r.val + 1 = s.val ∧ (a = b ∨ a = b + 1)) ∨
      (s.val + 1 = r.val ∧ (b = a ∨ b = a + 1))
    | .inl _, .inl _ => False
  symm := by
    constructor
    rintro (x | ⟨r,a⟩) (y | ⟨s,b⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, h⟩ | h | h
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  loopless := by
    constructor
    rintro (b | ⟨r,a⟩) h
    · exact h
    · rcases h with ⟨_, hadj⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
      · exact pentagon.irrefl hadj
      · omega
      · omega

instance (n : ℕ) : DecidableRel (ringGraph n).Adj := by
  rintro (a | ⟨a,i⟩) (b | ⟨b,j⟩)
  all_goals unfold ringGraph; dsimp; infer_instance

/-- An indexing preserving the marked cap used in the operation `grow`. -/
structure RingLayout (H : CappedGraph) (n : ℕ) where
  iso : H.graph ≃g ringGraph n
  pole : iso H.pole = .inl true
  rim : ∀ i, iso (H.rim i).1 = .inr (Fin.last n, i)

private def baseLabels : Fin 12 → RingVertex 1 :=
  ![.inl false, .inr (0,1), .inr (0,2), .inr (0,3), .inr (0,4), .inr (0,0),
    .inr (1,0), .inr (1,1), .inr (1,2), .inr (1,3), .inr (1,4), .inl true]

private noncomputable def baseLayout : RingLayout icosahedronCap 1 where
  iso := ⟨Equiv.ofBijective baseLabels ⟨by
    exact show ∀ a b : Fin 12, baseLabels a = baseLabels b → a = b by decide,
    by
      change ∀ x, ∃ y : Fin 12, baseLabels y = x
      rintro ((_ | _) | ⟨r,c⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨11, rfl⟩
      · fin_cases r <;> fin_cases c
        · exact ⟨5, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
        · exact ⟨10, rfl⟩⟩, by
      have h : ∀ a b : Fin 12, (ringGraph 1).Adj (baseLabels a) (baseLabels b) ↔
        icosahedron.Adj a b := by decide
      intro a b
      exact h a b⟩
  pole := rfl
  rim := by
    intro i
    change baseLabels (icosahedronRim i) = _
    exact (show ∀ i, baseLabels (icosahedronRim i) = .inr (Fin.last 1, i) by decide) i

variable {H : CappedGraph} {n : ℕ}

private def liftLabel : RingVertex n → RingVertex (n + 1)
  | .inl b => .inl b
  | .inr (r,c) => .inr (r.castSucc,c)

private theorem liftLabel_injective : Function.Injective (liftLabel (n := n)) := by
  rintro (a | ⟨a,i⟩) (b | ⟨b,j⟩) h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · cases h
  · cases h
  · obtain ⟨hr, hc⟩ := Prod.mk.inj (Sum.inr_injective h)
    exact congrArg Sum.inr (Prod.ext (Fin.castSucc_injective _ hr) hc)

private def growLabel (L : RingLayout H n) : H.grow.Vertex → RingVertex (n + 1)
  | .inl v => liftLabel (L.iso v.1)
  | .inr none => .inl true
  | .inr (some c) => .inr (Fin.last (n + 1), c)

private theorem old_label_ne_top (L : RingLayout H n) (v : H.Old) : L.iso v.1 ≠ .inl true :=
  fun h => v.2 (L.iso.injective (h.trans L.pole.symm))

private theorem growLabel_bijective (L : RingLayout H n) : Function.Bijective (growLabel L) := by
  refine ⟨?_, ?_⟩
  · rintro (a | (_ | a)) (b | (_ | b)) h
    · exact congrArg Sum.inl (Subtype.ext (L.iso.injective (liftLabel_injective h)))
    · cases he : L.iso a.1 with
      | inl x => exact (old_label_ne_top L a (he.trans (by simpa [growLabel, he, liftLabel] using h))).elim
      | inr x => simp [growLabel, he, liftLabel] at h
    · cases he : L.iso a.1 <;> simp [growLabel, he, liftLabel] at h
    · cases he : L.iso b.1 with
      | inl x => exact (old_label_ne_top L b (he.trans (by simpa [growLabel, he, liftLabel] using h.symm))).elim
      | inr x => simp [growLabel, he, liftLabel] at h
    · rfl
    · cases h
    · cases he : L.iso b.1 with
      | inl x => simp [growLabel, he, liftLabel] at h
      | inr x =>
        simp only [growLabel, he, liftLabel, Sum.inr.injEq, Prod.mk.injEq] at h
        exact (Fin.castSucc_ne_last _ h.1.symm).elim
    · cases h
    · exact congrArg (Sum.inr ∘ some) (congrArg Prod.snd (Sum.inr_injective h))
  · rintro ((_ | _) | ⟨r,c⟩)
    · let v := L.iso.symm (.inl false)
      have hv : L.iso v = .inl false := L.iso.apply_symm_apply _
      have hn : v ≠ H.pole := fun h => by rw [h, L.pole] at hv; cases hv
      exact ⟨.inl ⟨v, hn⟩, by simp [growLabel, hv, liftLabel]⟩
    · exact ⟨.inr none, rfl⟩
    · by_cases h : r.val = n + 1
      · refine ⟨.inr (some c), ?_⟩
        have hr : r = Fin.last (n + 1) := Fin.ext h
        rw [hr]
        rfl
      · let r' : Fin (n + 1) := ⟨r.val, by omega⟩
        let v := L.iso.symm (.inr (r',c))
        have hv : L.iso v = .inr (r', c) := L.iso.apply_symm_apply _
        have hn : v ≠ H.pole := fun h => by rw [h, L.pole] at hv; cases hv
        exact ⟨.inl ⟨v, hn⟩, by simp [growLabel, hv, liftLabel, show r'.castSucc = r from Fin.ext rfl]⟩

private theorem old_adj (L : RingLayout H n) (a b : H.Old) :
    (ringGraph (n + 1)).Adj (liftLabel (L.iso a.1)) (liftLabel (L.iso b.1)) ↔
      H.graph.Adj a.1 b.1 := by
  rw [← L.iso.map_rel_iff]
  cases ha : L.iso a.1 with
  | inl a' =>
    have ha' : a' = false := by cases a' <;> simp_all [old_label_ne_top L a]
    subst a'
    cases hb : L.iso b.1 with
    | inl b' => rfl
    | inr b' => rcases b' with ⟨r,c⟩; rfl
  | inr a' =>
    rcases a' with ⟨r,c⟩
    cases hb : L.iso b.1 with
    | inl b' =>
      have hb' : b' = false := by cases b' <;> simp_all [old_label_ne_top L b]
      subst b'
      rfl
    | inr b' => rcases b' with ⟨s,d⟩; simp [ringGraph, liftLabel]

private theorem old_rim_adj (L : RingLayout H n) (a : H.Old) (c : Fin 5) :
    (ringGraph (n + 1)).Adj (liftLabel (L.iso a.1)) (.inr (Fin.last (n + 1), c)) ↔
      a = H.rim c ∨ a = H.rim (c + 1) := by
  have he (j : Fin 5) : a = H.rim j ↔ L.iso a.1 = .inr (Fin.last n,j) := by
    rw [← L.rim, L.iso.injective.eq_iff, Subtype.val_inj]
  simp only [he]
  cases h : L.iso a.1 with
  | inl t =>
    cases t
    · simp [liftLabel, ringGraph]
    · exact (old_label_ne_top L a h).elim
  | inr p =>
    rcases p with ⟨r,d⟩
    have hne : r.castSucc ≠ Fin.last (n + 1) := by
      intro hr
      have hv := congrArg Fin.val hr
      simp at hv
      omega
    have hn : ¬ (n + 1 + 1 = r.val) := by omega
    have hrt : r.val + 1 = n + 1 ↔ r = Fin.last n := by
      rw [Fin.ext_iff]
      simp
    simp only [liftLabel, ringGraph, hne, false_and, false_or, Fin.val_castSucc, Fin.val_last,
      hn, or_false, hrt, Sum.inr.injEq, Prod.mk.injEq]
    tauto

private noncomputable def growLayout (L : RingLayout H n) : RingLayout H.grow (n + 1) where
  iso := ⟨Equiv.ofBijective (growLabel L) (growLabel_bijective L), by
    rintro (a | (_ | a)) (b | (_ | b))
    · exact old_adj L a b
    · change (ringGraph (n + 1)).Adj (liftLabel (L.iso a.1)) (.inl true) ↔ False
      cases h : L.iso a.1 with
      | inl u => rfl
      | inr u =>
        rcases u with ⟨r,c⟩
        change r.val = n + 1 ↔ False
        simp only [iff_false]
        omega
    · exact old_rim_adj L a b
    · rw [adj_comm (G := ringGraph _)];
      change (ringGraph (n + 1)).Adj (liftLabel (L.iso b.1)) (.inl true) ↔ False
      cases h : L.iso b.1 with
      | inl u => rfl
      | inr u =>
        rcases u with ⟨r,c⟩
        change r.val = n + 1 ↔ False
        simp only [iff_false]
        omega
    · rfl
    · change n + 1 = n + 1 ↔ True
      simp
    · rw [adj_comm (G := ringGraph _)]; exact old_rim_adj L b a
    · change n + 1 = n + 1 ↔ True
      simp
    · change ((Fin.last (n + 1) = Fin.last (n + 1) ∧ pentagon.Adj a b) ∨
        ((n + 1) + 1 = n + 1 ∧ (a = b ∨ a = b + 1)) ∨
        ((n + 1) + 1 = n + 1 ∧ (b = a ∨ b = a + 1))) ↔ pentagon.Adj a b
      simp⟩
  pole := rfl
  rim := fun _ => rfl

/-- The explicit indexing of each capped pentagonal cylinder. -/
@[no_expose] noncomputable def cappedRings_layout : (k : ℕ) → RingLayout (cappedRings k) (k + 1)
  | 0 => baseLayout
  | k + 1 => growLayout (cappedRings_layout k)

end Paper2.ExtMader
