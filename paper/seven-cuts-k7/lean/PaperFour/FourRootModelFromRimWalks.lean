import PaperFour.FourRootCycleCrossModel

namespace PaperFour.FourRootModelFromRimWalks
open C21 C21.Graph Finset
open scoped Classical
private def rimSources {V : Type} {G : SimpleGraph V} :
    {u v : V} → G.Walk u v → List V
  | _, _, .nil => []
  | u, _, .cons _ p => u :: rimSources p

private theorem rimSources_append {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    ∀ {w : V} (q : G.Walk v w),
      rimSources (p.append q) = rimSources p ++ rimSources q := by
  induction p with
  | nil =>
      intro w q
      rfl
  | cons e p ih =>
      intro w q
      change _ :: rimSources (p.append q) = _ :: (rimSources p ++ rimSources q)
      rw [ih q]

private theorem rimSources_support {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) : p.support = rimSources p ++ [v] := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      change _ :: p.support = _ :: (rimSources p ++ [_])
      rw [ih]

private theorem rimSources_first {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (h : u ≠ v) :
    ∃ T, rimSources p = u :: T := by
  cases p with
  | nil => exact (h rfl).elim
  | cons e q => exact ⟨rimSources q, rfl⟩

private theorem rimSupport_adj {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    ∀ (i : ℕ) (hi : i + 1 < p.support.length),
      G.Adj (p.support[i]'(by omega)) (p.support[i + 1]'hi) := by
  induction p with
  | nil =>
      intro i hi
      change i + 1 < 1 at hi
      omega
  | cons e p ih =>
      intro i hi
      cases i with
      | zero =>
          cases p <;> exact e
      | succ i =>
          change i.succ + 1 < p.support.length + 1 at hi
          exact ih i (by omega)

private theorem rimSupport_adj_of_eq {V : Type} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (L : List V) (h : L = p.support)
    (i : ℕ) (hi : i + 1 < L.length) :
    G.Adj (L[i]'(by omega)) (L[i + 1]'hi) := by
  subst L
  exact rimSupport_adj p i hi

private theorem rim_nodup_rotate {V : Type} (a : V) (T : List V)
    (h : (T ++ [a]).Nodup) : (a :: T).Nodup := by
  have aux : ∀ U : List V, (U ++ [a]).Nodup → a ∉ U ∧ U.Nodup := by
    intro U
    induction U with
    | nil => simp
    | cons x U ih =>
        intro hU
        change (x :: (U ++ [a])).Nodup at hU
        obtain ⟨hx, ht⟩ := List.nodup_cons.mp hU
        obtain ⟨ha, hn⟩ := ih ht
        refine ⟨?_, List.nodup_cons.mpr ⟨?_, hn⟩⟩
        · intro ham
          rcases List.mem_cons.mp ham with he | hm
          · exact hx (List.mem_append.mpr (Or.inr (by simp [he])))
          · exact ha hm
        · intro hm
          exact hx (List.mem_append.mpr (Or.inl hm))
  exact List.nodup_cons.mpr (aux T h)

private theorem rim_sublist_prefix {V : Type} {A B : List V}
    (T : List V) (h : A.Sublist B) : A.Sublist (T ++ B) := by
  induction T with
  | nil => exact h
  | cons x T ih =>
      change A.Sublist (x :: (T ++ B))
      apply List.Sublist.cons
      exact ih

private theorem rim_get_last {V : Type} (T : List V) (a : V) :
    (T ++ [a]).get ⟨T.length, by simp⟩ = a := by
  induction T with
  | nil => rfl
  | cons x T ih => exact ih

private theorem rim_get_first {V : Type} {L T : List V} {a : V}
    (h : L = a :: T) (hp : 0 < L.length) : L.get ⟨0, hp⟩ = a := by
  subst L
  rfl

theorem four_root_model_from_rim_walks : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b c d : V) (hab : G.Adj a b) (hcd : G.Adj c d) (P : G.Walk b c) (Q : G.Walk d a) (R : G.Walk a c) (S : G.Walk b d), [a,b,c,d].Nodup → ((SimpleGraph.Walk.cons hab P).append (SimpleGraph.Walk.cons hcd Q)).IsCycle → R.IsPath → S.IsPath → (∀ x ∈ R.support, x ∉ S.support) → ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G, (∀ i : Fin 4, M.bag i ([a,b,c,d].get i)) ∧ (∀ i x, M.bag i x → x ∈ P.support ∨ x ∈ Q.support ∨ x ∈ R.support ∨ x ∈ S.support) := by
  intro V _ G a b c d hab hcd P Q R S hroots hW hR hS hRS
  let W := (SimpleGraph.Walk.cons hab P).append (SimpleGraph.Walk.cons hcd Q)
  let L := rimSources W
  have hL : L = a :: (rimSources P ++ (c :: rimSources Q)) := by
    change rimSources ((SimpleGraph.Walk.cons hab P).append
      (SimpleGraph.Walk.cons hcd Q)) = _
    rw [rimSources_append] <;> rfl
  have hsupp : W.support = L ++ [a] := rimSources_support W
  have hnd : L.Nodup := by
    change W.IsCycle at hW
    have ht : W.support.tail.Nodup := by
      first
      | exact hW.support_nodup
      | exact hW.2
      | exact hW.nodup
      | exact hW.2.2
      | exact hW.support_tail_nodup
    rw [hsupp, hL] at ht
    change ((rimSources P ++ (c :: rimSources Q)) ++ [a]).Nodup at ht
    rw [hL]
    exact rim_nodup_rotate a _ ht
  have hbc : b ≠ c := by
    intro he
    subst c
    simp at hroots
  have hda : d ≠ a := by
    intro he
    subst d
    simp at hroots
  obtain ⟨LP, hLP⟩ := rimSources_first P hbc
  obtain ⟨LQ, hLQ⟩ := rimSources_first Q hda
  have horder : [a,b,c,d].Sublist L := by
    have he : L = a :: b :: (LP ++ (c :: d :: LQ)) := by
      rw [hL, hLP, hLQ] <;> rfl
    have hcd' : [c,d].Sublist (c :: d :: LQ) := by
      apply List.Sublist.cons₂
      apply List.Sublist.cons₂
      exact List.nil_sublist _
    rw [he]
    apply List.Sublist.cons₂
    apply List.Sublist.cons₂
    exact rim_sublist_prefix LP hcd'
  have hadj : ∀ i : Fin L.length,
      G.Adj (L.get i)
        (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
    intro i
    have hp : 0 < L.length := Nat.zero_lt_of_lt i.isLt
    have hi : i.val + 1 < (L ++ [a]).length := by
      have h := i.isLt
      simp <;> omega
    have e := rimSupport_adj_of_eq W (L ++ [a]) hsupp.symm i.val hi
    rw [List.getElem_append_left i.isLt] at e
    by_cases hj : i.val + 1 < L.length
    · have hnext :
          (⟨(i.val + 1) % L.length, Nat.mod_lt _ hp⟩ : Fin L.length) =
            ⟨i.val + 1, hj⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hnext]
      rw [List.getElem_append_left hj] at e
      first | exact e | simpa only [List.get_eq_getElem] using e
    · have he : i.val + 1 = L.length := by omega
      have hnext :
          (⟨(i.val + 1) % L.length, Nat.mod_lt _ hp⟩ : Fin L.length) =
            ⟨0, hp⟩ := by
        apply Fin.ext
        change (i.val + 1) % L.length = 0
        rw [he, Nat.mod_self]
      have hlast : (L ++ [a])[i.val + 1]'hi = a := by
        have hind : (⟨i.val + 1, hi⟩ : Fin (L ++ [a]).length) =
            ⟨L.length, by simp⟩ := Fin.ext he
        have hget : (L ++ [a]).get ⟨i.val + 1, hi⟩ = a :=
          hind.symm ▸ rim_get_last L a
        first | exact hget | simpa only [List.get_eq_getElem] using hget
      rw [hlast] at e
      rw [hnext, rim_get_first hL hp]
      first | exact e | simpa only [List.get_eq_getElem] using e
  have hmem (x : V) (hx : x ∈ L) : x ∈ P.support ∨ x ∈ Q.support := by
    rw [hL] at hx
    rw [rimSources_support P, rimSources_support Q]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    tauto
  obtain ⟨M, hM, hcover⟩ :=
    PaperFour.FourRootCycleCrossModel.four_root_cycle_cross_model
      V G L a b c d R S hnd horder hR hS hRS hadj
  refine ⟨M, hM, ?_⟩
  intro i x hx
  rcases hcover i x hx with hLx | hRx | hSx
  · rcases hmem x hLx with hPx | hQx
    · exact Or.inl hPx
    · exact Or.inr (Or.inl hQx)
  · exact Or.inr (Or.inr (Or.inl hRx))
  · exact Or.inr (Or.inr (Or.inr hSx))

end PaperFour.FourRootModelFromRimWalks

#print axioms PaperFour.FourRootModelFromRimWalks.four_root_model_from_rim_walks
