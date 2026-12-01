import C21.RootedSeparation

/-! Restricting a two-helper model to at most four selected roots. The
canonical pattern uses only contacts to roots, so the helpers may be nonadjacent. -/

namespace C21.Graph.HelperIsolator

open RootedSeparation

/-- On k selected roots the first helper is universal, and the second
sees every root except possibly the last one. -/
private def core (k : ℕ) : SimpleGraph (Fin k ⊕ Bool) where
  Adj u v := match u, v with
    | .inl i, .inr b | .inr b, .inl i => b = true ∨ i.val+1 < k
    | _, _ => False
  symm := by rintro (i|b) (j|c) <;> simp_all
  loopless := by rintro (i|b) <;> simp

private instance (k : ℕ) : DecidableRel (core k).Adj := by
  rintro (i|b) (j|c) <;> unfold core <;> dsimp <;> infer_instance

private instance (a b : Fin 7) : DecidableRel (helperGraph a b).Adj := by
  intro i j
  unfold helperGraph minusPair omitted
  dsimp
  infer_instance

private instance : DecidableRel dart.Adj := by
  intro i j
  unfold dart
  dsimp
  infer_instance

private theorem helperChoices : ∀ a b : Fin 7, ∃ c h : Fin 7,
    5 ≤ c.val ∧ 5 ≤ h.val ∧ c ≠ h ∧ (∀ i : Fin 5, (helperGraph a b).Adj (rootSlot i) c) ∧
      ∃ z : Fin 5, ∀ i : Fin 5, i ≠ z → (helperGraph a b).Adj (rootSlot i) h := by
  decide

private theorem orderRoots {k : ℕ} (s : Fin k ↪ Fin 5) (z : Fin 5) :
    ∃ p : Equiv.Perm (Fin k), ∀ i, i.val + 1 < k → s (p i) ≠ z := by
  classical
  by_cases hits : ∃ i, s i = z
  · obtain ⟨j,hj⟩ := hits
    let l : Fin k := ⟨k-1,by have := j.isLt; omega⟩
    let p := Equiv.swap l j
    have last : p l = j := Equiv.swap_apply_left _ _
    refine ⟨p,?_⟩
    intro i hi eq
    have same := p.injective ((s.injective (eq.trans hj.symm)).trans last.symm)
    have := congrArg Fin.val same
    change i.val = k-1 at this
    omega
  · exact ⟨Equiv.refl _,fun i _ h => hits ⟨i,h⟩⟩

private theorem coreMinor {k : ℕ} (s : Fin k ↪ Fin 5) (a b : Fin 7) :
    ∃ (p : Equiv.Perm (Fin k)) (M : Model (core k) (helperGraph a b)),
      ∀ i, M.bag (.inl i) (rootSlot (s (p i))) := by
  obtain ⟨c,h,c5,h5,ch,all,z,almost⟩ := helperChoices a b
  obtain ⟨p,order⟩ := orderRoots s z
  let lift : Fin k ⊕ Bool → Fin 7
    | .inl i => rootSlot (s (p i))
    | .inr true => c
    | .inr false => h
  have small (i : Fin k) : (rootSlot (s (p i))).val < 5 := (s (p i)).isLt
  have inj : Function.Injective lift := by
    rintro (i|u) (j|v) eq
    · exact congrArg Sum.inl (p.injective (s.injective (Fin.ext (congrArg (Fin.val (n := 7)) eq))))
    · cases v <;> have := congrArg Fin.val eq <;> dsimp [lift] at this <;> have := small i <;> omega
    · cases u <;> have := congrArg Fin.val eq <;> dsimp [lift] at this <;> have := small j <;> omega
    · cases u <;> cases v <;> first | rfl | exact (ch eq).elim | exact (ch eq.symm).elim
  have edge {i j} (e : (core k).Adj i j) : (helperGraph a b).Adj (lift i) (lift j) := by
    cases i with
    | inl i =>
      cases j with
      | inl j => contradiction
      | inr v =>
        cases v with
        | false => exact almost _ (order _ (e.resolve_left (by decide)))
        | true => exact all _
    | inr u =>
      cases j with
      | inl j =>
        cases u with
        | false => exact (almost _ (order _ (e.resolve_left (by decide)))).symm
        | true => exact (all _).symm
      | inr v => contradiction
  exact ⟨p,Model.ofInjectiveHom lift inj edge,fun _ => rfl⟩

/-- A model in which every bag is a singleton or an edge. -/
private def pairModel {I V : Type} {H : SimpleGraph I} {J : SimpleGraph V}
    (b e : I → V)
    (dis : ∀ i j, (b i = b j ∨ b i = e j ∨ e i = b j ∨ e i = e j) → i = j)
    (join : ∀ i, b i = e i ∨ J.Adj (b i) (e i))
    (hits : ∀ i j, H.Adj i j → J.Adj (b i) (b j) ∨ J.Adj (b i) (e j) ∨
      J.Adj (e i) (b j) ∨ J.Adj (e i) (e j)) : Model H J where
  bag i x := x = b i ∨ x = e i
  inhabited i := ⟨_,.inl rfl⟩
  exclusive := by
    rintro i j x (rfl | rfl) (h | h) <;> exact dis i j (by tauto)
  connected := by
    intro i x y hx hy
    have reach (z) (hz : z = b i ∨ z = e i) : Within J (fun w => w = b i ∨ w = e i) (b i) z := by
      rcases hz with rfl | rfl
      · exact .refl (.inl rfl)
      · rcases join i with eq | adj
        · exact eq ▸ (.refl (.inl rfl) : Within J (fun w => w = b i ∨ w = e i) (b i) (b i))
        · exact (Within.refl (.inl rfl)).step adj (.inr rfl)
    exact (reach _ hx).reverse.trans (reach _ hy)
  contact := by
    intro i j adj
    rcases hits i j adj with h | h | h | h
    · exact ⟨_,_,.inl rfl,.inl rfl,h⟩
    · exact ⟨_,_,.inl rfl,.inr rfl,h⟩
    · exact ⟨_,_,.inr rfl,.inl rfl,h⟩
    · exact ⟨_,_,.inr rfl,.inr rfl,h⟩

private def cliqueExtra {k : ℕ} (i : Fin k) : Fin k ⊕ Bool :=
  if i.val+1 = k then .inr true else if i.val = 0 then .inr false else .inl i

private theorem cliqueCore {k : ℕ} (bound : k ≤ 3) :
    ∃ M : Model (⊤ : SimpleGraph (Fin k)) (core k), ∀ i, M.bag i (.inl i) := by
  refine ⟨pairModel Sum.inl cliqueExtra ?_ ?_ ?_,fun _ => .inl rfl⟩
  all_goals obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals decide

private def dartBase (i : Fin 5) : Fin 4 ⊕ Bool :=
  if hi : i.val < 4 then .inl ⟨i.val,hi⟩ else .inr true

private def dartExtra (i : Fin 5) : Fin 4 ⊕ Bool := if i = 1 then .inr false else dartBase i

private theorem dartCore : ∃ M : Model dart (core 4), ∀ i : Fin 4, M.bag i.castSucc (.inl i) := by
  refine ⟨pairModel dartBase dartExtra (by decide) (by decide) (by decide),?_⟩
  intro i
  exact .inl (by simp [dartBase,i.isLt])

/-- A helper model yields a rooted clique on any at most three selected roots.
Every resulting bag lies in the union of the original bags. -/
theorem restrictClique {k : ℕ} (bound : k ≤ 3) (s : Fin k ↪ Fin 5) (a b : Fin 7) :
    ∃ M : Model (⊤ : SimpleGraph (Fin k)) (helperGraph a b),
      ∀ i, M.bag i (rootSlot (s i)) := by
  obtain ⟨p,C,rc⟩ := coreMinor s a b
  obtain ⟨K,rk⟩ := cliqueCore bound
  let N := K.comp C
  refine ⟨{ bag := fun i => N.bag (p.symm i)
            inhabited := fun i => N.inhabited _
            connected := N.connected
            exclusive := fun hx hy => p.symm.injective (N.exclusive hx hy)
            contact := fun {i j} ne => N.contact (show (⊤ : SimpleGraph (Fin k)).Adj _ _ from
              p.symm.injective.ne ne) },?_⟩
  intro i
  refine ⟨Sum.inl (p.symm i),rk _,?_⟩
  simpa using rc (p.symm i)

/-- Four selected roots yield a rooted dart, with a permissible permutation
of its four root labels. -/
theorem restrictDart (s : Fin 4 ↪ Fin 5) (a b : Fin 7) :
    ∃ (q : Equiv.Perm (Fin 4)) (M : Model dart (helperGraph a b)),
      ∀ i, M.bag (q i).castSucc (rootSlot (s i)) := by
  obtain ⟨p,C,rc⟩ := coreMinor s a b
  obtain ⟨K,rk⟩ := dartCore
  refine ⟨p.symm,K.comp C,fun i => ⟨Sum.inl (p.symm i),rk _,?_⟩⟩
  simpa using rc (p.symm i)

end C21.Graph.HelperIsolator
