import PaperFour

namespace PaperFour.FourRootRimCoalesce
open C21 C21.Graph Finset
open scoped Classical
private def rimDelete {α : Type} : List α → ℕ → List α
  | [], _ => []
  | _ :: L, 0 => L
  | a :: L, t + 1 => a :: rimDelete L t

private theorem rimDelete_length {α : Type} {L : List α} {t : ℕ}
    (ht : t < L.length) : (rimDelete L t).length + 1 = L.length := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a L ih =>
      cases t with
      | zero => simp [rimDelete]
      | succ t =>
          have h := ih (t := t) (by simpa using ht)
          simp only [rimDelete, List.length_cons]
          omega

private theorem rimDelete_sublist {α : Type} (L : List α) (t : ℕ) :
    (rimDelete L t).Sublist L := by
  induction L generalizing t with
  | nil => exact .slnil
  | cons a L ih =>
      cases t with
      | zero => exact .cons a (List.Sublist.refl L)
      | succ t => exact .cons₂ a (ih t)

private theorem rimDelete_roots {α : Type} {R L : List α} (h : R.Sublist L)
    {t : ℕ} (ht : t < L.length) (hn : L[t] ∉ R) :
    R.Sublist (rimDelete L t) := by
  induction h generalizing t with
  | slnil => simp at ht
  | cons a h ih =>
      cases t with
      | zero => exact h
      | succ t =>
          exact .cons a (ih (t := t) (by simpa using ht) (by simpa using hn))
  | cons_cons a h ih =>
      cases t with
      | zero => exact (hn (by simp)).elim
      | succ t =>
          apply List.Sublist.cons_cons
          apply ih (t := t) (by simpa using ht)
          intro hm
          exact hn (List.mem_cons_of_mem _ hm)
private theorem rimDelete_get {α : Type} {L : List α} {t k : ℕ}
    (ht : t < L.length) (hk : k < (rimDelete L t).length)
    (hj : (if k < t then k else k + 1) < L.length) :
    (rimDelete L t)[k] = L[if k < t then k else k + 1] := by
  induction L generalizing t k with
  | nil => simp at ht
  | cons a L ih =>
      cases t with
      | zero => simp [rimDelete, List.getElem_cons_succ]
      | succ t =>
          cases k with
          | zero => simp [rimDelete]
          | succ k =>
              have ht' : t < L.length := by simpa using ht
              have hk' : k < (rimDelete L t).length := by simpa [rimDelete] using hk
              by_cases h : k < t
              · have hs : k.succ < t.succ := Nat.succ_lt_succ h
                have hb : k.succ < (a :: L).length := by
                  simpa only [if_pos hs] using hj
                have hj' : (if k < t then k else k + 1) < L.length := by
                  simpa only [if_pos h] using Nat.lt_of_succ_lt_succ hb
                simpa only [rimDelete, if_pos h, if_pos hs, List.getElem_cons_succ] using
                  ih ht' hk' hj'
              · have hs : ¬ k.succ < t.succ := fun h' => h (Nat.lt_of_succ_lt_succ h')
                have hb : (k + 1).succ < (a :: L).length := by
                  simpa only [if_neg hs] using hj
                have hj' : (if k < t then k else k + 1) < L.length := by
                  simpa only [if_neg h] using Nat.lt_of_succ_lt_succ hb
                simpa only [rimDelete, if_neg h, if_neg hs, List.getElem_cons_succ] using
                  ih ht' hk' hj'
private def rimNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem rimNext_val {n : ℕ} (i : Fin n) :
    (rimNext i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  by_cases h : i.val + 1 < n
  · simp [rimNext, h, Nat.mod_eq_of_lt h]
  · have hi := i.isLt
    have e : i.val + 1 = n := by omega
    simp [rimNext, h, e]

private theorem rimNext_injective {n : ℕ} : Function.Injective (@rimNext n) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have e := congrArg Fin.val h
  simp only [rimNext_val] at e
  apply Fin.ext
  split_ifs at e <;> omega

private def rimLift {m n : ℕ} (hlen : m + 1 = n) (t : Fin n) (k : Fin m) : Fin n :=
  ⟨if k.val < t.val then k.val else k.val + 1, by
    have hk := k.isLt
    split <;> omega⟩

private theorem rimLift_ne {m n : ℕ} (hlen : m + 1 = n) (t : Fin n) (k : Fin m) :
    rimLift hlen t k ≠ t := by
  intro h
  have e := congrArg Fin.val h
  simp only [rimLift] at e
  split_ifs at e <;> omega

private theorem rimLift_injective {m n : ℕ} (hlen : m + 1 = n) (t : Fin n) :
    Function.Injective (rimLift hlen t) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [rimLift] at e
  apply Fin.ext
  split_ifs at e <;> omega

private theorem rimLift_edge {m n : ℕ} (hlen : m + 1 = n) (t : Fin n) (k : Fin m) :
    rimNext (rimLift hlen t k) = rimLift hlen t (rimNext k) ∨
      (rimNext (rimLift hlen t k) = t ∧ rimNext t = rimLift hlen t (rimNext k)) := by
  have hk := k.isLt
  have ht := t.isLt
  simp only [Fin.ext_iff, rimNext_val, rimLift]
  split_ifs <;> omega
private theorem rimGet_mem {α : Type} (L : List α) (i : Fin L.length) :
    L.get i ∈ L := by
  induction L with
  | nil => exact (Nat.not_lt_zero _ i.isLt).elim
  | cons a L ih =>
      cases i using Fin.cases with
      | zero => simp
      | succ i => exact List.mem_cons_of_mem _ (ih i)

private theorem rimMem_get {α : Type} {a : α} {L : List α} (h : a ∈ L) :
    ∃ i : Fin L.length, L.get i = a := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
      rcases List.mem_cons.mp h with e | e
      · exact ⟨0, e.symm⟩
      · obtain ⟨i, hi⟩ := ih e
        exact ⟨i.succ, hi⟩

private theorem rimNodup_get {α : Type} (L : List α) :
    L.Nodup ↔ Function.Injective L.get := by
  first
  | exact List.nodup_iff_injective_get
  | induction L with
    | nil =>
        constructor
        · intro _ i
          exact (Nat.not_lt_zero _ i.isLt).elim
        · intro _
          simp
    | cons a L ih =>
        rw [List.nodup_cons, ih]
        constructor
        · intro h i j e
          cases i using Fin.cases with
          | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j =>
                  change a = L.get j at e
                  exact (h.1 (e.symm ▸ rimGet_mem L j)).elim
          | succ i =>
              cases j using Fin.cases with
              | zero =>
                  change L.get i = a at e
                  exact (h.1 (e ▸ rimGet_mem L i)).elim
              | succ j =>
                  change L.get i = L.get j at e
                  exact congrArg Fin.succ (h.2 e)
        · intro h
          constructor
          · intro ha
            obtain ⟨i, e⟩ := rimMem_get ha
            have hz : (0 : Fin (L.length + 1)) = i.succ :=
              h (show (a :: L).get (0 : Fin (L.length + 1)) =
                (a :: L).get i.succ from e.symm)
            have hv := congrArg Fin.val hz
            change 0 = i.val + 1 at hv
            omega
          · intro i j e
            have hs : i.succ = j.succ :=
              h (show (a :: L).get i.succ = (a :: L).get j.succ from e)
            have hv := congrArg Fin.val hs
            change i.val + 1 = j.val + 1 at hv
            apply Fin.ext
            omega

theorem four_root_rim_coalesce : ∀ (V W : Type) (L : List V) (f : V → W) (a b c d x y : V), let next := fun (i : Fin L.length) => (⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin L.length); L.Nodup → List.Sublist [a,b,c,d] L → x ≠ y → (∃ i : Fin L.length, L.get i = x ∧ L.get (next i) = y) → ¬ (x ∈ [a,b,c,d] ∧ y ∈ [a,b,c,d]) → (∀ u v, f u = f v ↔ u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) → ∃ K : List W, K.Nodup ∧ List.Sublist [f a,f b,f c,f d] K ∧ List.Sublist K (L.map f) ∧ (∀ i : Fin K.length, ∃ j : Fin L.length, K.get i = f (L.get j) ∧ K.get ⟨(i.val + 1) % K.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = f (L.get (next j))) := by
  classical
  intro V W L f a b c d x y
  dsimp only
  intro hL hR _hxy hedge hroot hf
  obtain ⟨i, hx, hy⟩ := hedge
  change L.get (rimNext i) = y at hy
  have hxyf : f x = f y := (hf x y).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let t : Fin L.length := if x ∈ [a,b,c,d] then rimNext i else i
  have htChoice : t = i ∨ t = rimNext i := by
    by_cases h : x ∈ [a,b,c,d]
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have htR : L.get t ∉ [a,b,c,d] := by
    change L.get (if x ∈ [a,b,c,d] then rimNext i else i) ∉ [a,b,c,d]
    by_cases h : x ∈ [a,b,c,d]
    · rw [if_pos h, hy]
      exact fun hyR => hroot ⟨h, hyR⟩
    · rw [if_neg h, hx]
      exact h
  let D := rimDelete L t.val
  let K := D.map f
  have hlenD : D.length + 1 = L.length := rimDelete_length t.isLt
  have hlen : K.length + 1 = L.length := by simpa [K] using hlenD
  have hg (k : Fin K.length) : K.get k = f (L.get (rimLift hlen t k)) := by
    have hk : k.val < D.length := by simpa [K] using k.isLt
    have e := rimDelete_get (L := L) (t := t.val) (k := k.val)
      t.isLt hk (rimLift hlen t k).isLt
    simpa only [List.get_eq_getElem, K, List.getElem_map, D, rimLift] using congrArg f e
  have hInj := (rimNodup_get L).mp hL
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · apply (rimNodup_get K).mpr
    intro k l hkl
    let p := rimLift hlen t k
    let q := rimLift hlen t l
    have e : f (L.get p) = f (L.get q) := (hg k).symm.trans (hkl.trans (hg l))
    have hp : p ≠ t := rimLift_ne hlen t k
    have hq : q ≠ t := rimLift_ne hlen t l
    rcases (hf _ _).mp e with e | ⟨ex, ey⟩ | ⟨ey, ex⟩
    · exact rimLift_injective hlen t (hInj e)
    · have ep : p = i := hInj (ex.trans hx.symm)
      have eq : q = rimNext i := hInj (ey.trans hy.symm)
      rcases htChoice with ht | ht
      · exact (hp (ep.trans ht.symm)).elim
      · exact (hq (eq.trans ht.symm)).elim
    · have ep : p = rimNext i := hInj (ey.trans hy.symm)
      have eq : q = i := hInj (ex.trans hx.symm)
      rcases htChoice with ht | ht
      · exact (hq (eq.trans ht.symm)).elim
      · exact (hp (ep.trans ht.symm)).elim
  · have hRD : [a,b,c,d].Sublist D :=
      rimDelete_roots hR t.isLt (by simpa only [List.get_eq_getElem] using htR)
    simpa [K] using hRD.map f
  · exact (rimDelete_sublist L t.val).map f
  · intro k
    change ∃ j : Fin L.length, K.get k = f (L.get j) ∧
      K.get (rimNext k) = f (L.get (rimNext j))
    let p := rimLift hlen t k
    let q := rimLift hlen t (rimNext k)
    rcases rimLift_edge hlen t k with e | ⟨ep, eq⟩
    · refine ⟨p, hg k, (hg (rimNext k)).trans ?_⟩
      exact congrArg (fun j => f (L.get j)) e.symm
    · change rimNext p = t at ep
      change rimNext t = q at eq
      rcases htChoice with ht | ht
      · refine ⟨p, hg k, (hg (rimNext k)).trans ?_⟩
        change f (L.get q) = f (L.get (rimNext p))
        rw [ep, ← eq, ht, hx, hy]
        exact hxyf.symm
      · have epi : p = i := rimNext_injective (ep.trans ht)
        refine ⟨t, (hg k).trans ?_, (hg (rimNext k)).trans ?_⟩
        · change f (L.get p) = f (L.get t)
          rw [epi, ht, hx, hy]
          exact hxyf
        · exact congrArg (fun j => f (L.get j)) eq.symm

end PaperFour.FourRootRimCoalesce

#print axioms PaperFour.FourRootRimCoalesce.four_root_rim_coalesce
