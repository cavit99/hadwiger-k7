import Section6Pilot.RawIndex
import Section6Pilot.PairedIndex

/-! O(n) single-pass replacement for `RawIndex.rawRows` plus `positive_of_forest`
for `paired_colours` head clauses. -/
namespace Section6Pilot.RawFast
open C21 C21.Graph Finset Family Section6Pilot.Membership IndexBasic SlotCheck RawIndex Paired PairedIndex

def rawRowsGo (test : Raw → Bool) : Nat → List Raw → List Nat
  | _, [] => []
  | idx, w :: ws =>
    if test w then idx :: rawRowsGo test (idx + 1) ws
    else rawRowsGo test (idx + 1) ws

def rawRowsFast (raw : List Raw) (test : Raw → Bool) (off : Nat) : List Nat :=
  rawRowsGo test (off + 1) raw

private theorem mem_rawRowsGo {test : Raw → Bool} (ws : List Raw) (idx k : Nat)
    (hk : k < ws.length) (hh : test ws[k] = true) :
    idx + k ∈ rawRowsGo test idx ws := by
  induction ws generalizing idx k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hh
      simp [rawRowsGo, hh]
    | succ k' =>
      simp only [List.getElem_cons_succ] at hh
      have hrec := ih (idx + 1) k' (Nat.lt_of_succ_lt_succ hk) hh
      rw [show idx + 1 + k' = idx + (k' + 1) by omega] at hrec
      unfold rawRowsGo
      split
      · exact List.mem_cons_of_mem _ hrec
      · exact hrec

theorem positive_of_rawFast {G : Graph} {T : Finset (Fin G.n)} {t : V ≃ ↥T}
    {m off : Nat} {ws : List Word} {raw : List Raw} {v : Nat → Prop}
    {X : Finset (Fin G.n)}
    (agree : Realizes G t m) (cert : IndexBasic.valid m ws = true)
    (good : Matched raw (IndexBasic.decode ws))
    (out : ∀ k (h : k < (IndexBasic.decode ws).length),
      (IndexBasic.decode ws)[k] ∈ family G t X → v (off + k + 1))
    (test : Raw → Bool) (P : Partition → Prop)
    (sound : ∀ w p, ok w p → P p → test w = true)
    (ids : List Nat)
    (cover : (rawRowsFast raw test off).all (fun i => ids.contains i) = true)
    (wit : ∃ p ∈ family G t X, P p) :
    positive v ids := by
  obtain ⟨p, hp, hP⟩ := wit
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (certified cert agree hp)
  have hk' : k < raw.length := good.1.symm ▸ hk
  have hh : test raw[k] = true := sound _ _ (good.2 k hk' hk) hP
  have mem : off + k + 1 ∈ rawRowsFast raw test off := by
    have := mem_rawRowsGo raw (off + 1) k hk' hh
    rwa [show off + 1 + k = off + k + 1 by omega] at this
  exact positive_of_mem (List.contains_iff_mem.mp (List.all_eq_true.mp cover _ mem)) (out k hk hp)

theorem sound_nil {P : Nat → Prop} {v : Nat → Prop} :
    ∀ e id, (e, id) ∈ ([] : List (Nat × Nat)) → P e → v id :=
  fun _ _ h => (List.not_mem_nil h).elim

theorem sound_cons {P : Nat → Prop} {v : Nat → Prop} {e id : Nat} {ps : List (Nat × Nat)}
    (h1 : P e → v id) (h2 : ∀ e' id', (e', id') ∈ ps → P e' → v id') :
    ∀ e' id', (e', id') ∈ (e, id) :: ps → P e' → v id' := by
  intro e' id' hm hp
  rcases List.mem_cons.mp hm with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact h1 hp
  · exact h2 e' id' h hp

theorem positive_of_forest {G : Graph} {T A B : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}
    {v : Nat → Prop} {w : V → Fin 6} {p : Pairing}
    (agree : Realizes G t m) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (own : blocks w ∈ family G t A)
    (pairs : List (Nat × Nat))
    (sound : ∀ e id, (e, id) ∈ pairs →
      Switches G t A w p (edgeSet e) ∧ Projects G t B (edgeSet e) → v id)
    (ids : List Nat)
    (cov : (forestExt (baseMask m (pair p ∘ w)) (availBits m (pair p ∘ w)) 0).all
      (fun k => pairs.any fun x => x.1 == k && ids.contains x.2) = true) :
    positive v ids := by
  obtain ⟨k, hk, hsw, hpr⟩ := paired_step agree crit sep cut ha hb w own p
  have h1 := List.all_eq_true.mp cov k hk
  obtain ⟨⟨e, id⟩, hmem, hcond⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨rfl, hid⟩ := hcond
  exact positive_of_mem (List.contains_iff_mem.mp hid) (sound e id hmem ⟨hsw, hpr⟩)

theorem eq_blocks {f g : V → C}
    (eq : ∀ i j : V, f i = f j ↔ g i = g j) : blocks f = blocks g := by
  have sub : ∀ a b : V → C, (∀ i j, a i = a j ↔ b i = b j) →
      blocks a ⊆ blocks b := by
    intro a b h s hs
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨_, mem_image_of_mem b (mem_univ j), ?_⟩
    ext i
    simp [h]
  exact Subset.antisymm (sub _ _ eq) (sub _ _ fun i j => (eq i j).symm)

#print axioms eq_blocks
#print axioms positive_of_rawFast
#print axioms positive_of_forest
end Section6Pilot.RawFast
