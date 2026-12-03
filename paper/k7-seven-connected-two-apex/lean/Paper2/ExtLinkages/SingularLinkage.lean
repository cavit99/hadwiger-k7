module

public import Paper2.Basic
import Mathlib.Algebra.Group.End

/-! Diestel–Kawarabayashi–Wollan Lemma 5.1 (arXiv:1003.3915).
The front vertices are kept in the first bag. Edges between fronts
are already covered, so the successor search only uses non-front vertices. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set SimpleGraph

/-- A family of disjoint ordered paths. Empty slots are allowed during deletion. -/
structure PathFamily {V : Type} (G : SimpleGraph V) (k : ℕ) where
  vertices : Fin k → List V
  chain : ∀ i, (vertices i).IsChain G.Adj
  nodup : ∀ i, (vertices i).Nodup
  disjoint : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃v⦄, v ∈ vertices i → v ∉ vertices j

namespace PathFamily

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

def support (P : PathFamily G k) : Set V := {v | ∃ i, v ∈ P.vertices i}
def front (P : PathFamily G k) : Set V := {v | ∃ i, (P.vertices i).head? = some v}
def back (P : PathFamily G k) : Set V := {v | ∃ i, (P.vertices i).getLast? = some v}

def Singular (P : PathFamily G k) : Prop :=
  ∀ Q : PathFamily G k, Q.support ⊆ P.support →
    (∀ i, (Q.vertices i).head? = (P.vertices i).head?) → Q.back = P.back →
    Q.vertices = P.vertices

private theorem front_card (P : PathFamily G k) : P.front.ncard ≤ k := by
  let S : Set (Fin k) := {i | (P.vertices i).head?.isSome}
  let a (i : S) : V := (P.vertices i.val).head?.get i.property
  have he : range a = P.front := by
    ext x
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, (Option.some_get hi).symm⟩
    · rintro ⟨i, hi⟩
      have hn : (P.vertices i).head?.isSome := by simp [hi]
      exact ⟨⟨i, hn⟩, Option.some.inj ((Option.some_get hn).trans hi)⟩
  rw [← he, ← image_univ]
  have h : S.ncard ≤ k := by simpa only [ncard_univ, Nat.card_fin] using ncard_le_ncard (subset_univ S)
  exact (ncard_image_le (toFinite univ)).trans (by rw [ncard_univ, Nat.card_coe_set_eq]; exact h)

private theorem head_mem_path {P : PathFamily G k} {i : Fin k} {x : V}
    (h : (P.vertices i).head? = some x) : x ∈ P.vertices i :=
  List.mem_of_mem_head? h

private theorem tail_avoids_front (P : PathFamily G k) {i : Fin k} {v : V}
    (hv : v ∈ (P.vertices i).tail) : v ∉ P.front := by
  rintro ⟨j, hj⟩
  by_cases he : i = j
  · subst j
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hj
    have hnd := P.nodup i
    rw [hl, List.nodup_cons] at hnd
    rw [hl] at hv
    exact hnd.1 hv
  · exact P.disjoint he (List.mem_of_mem_tail hv) (head_mem_path hj)

private theorem nonfront_mem_tail (P : PathFamily G k) {i : Fin k} {v : V}
    (hv : v ∈ P.vertices i) (hf : v ∉ P.front) : v ∈ (P.vertices i).tail := by
  cases hp : P.vertices i with
  | nil => simp [hp] at hv
  | cons x xs =>
    rw [hp] at hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact (hf ⟨i, by simp [hp]⟩).elim
    · exact h

private theorem exists_suffix_at {v : V} {l : List V} (h : v ∈ l) :
    ∃ a b, l = a ++ v :: b := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨a, b, rfl⟩ := ih h
      exact ⟨x :: a, b, rfl⟩

/-- Replacement tails can be reassigned bijectively while keeping all front vertices. -/
private def reroute (P : PathFamily G k) (f : Fin k → Fin k) (hf : Function.Injective f)
    (T : Fin k → List V) (hT : ∀ i, T i <:+ (P.vertices (f i)).tail)
    (hchain : ∀ i x y, (P.vertices i).head? = some x → (T i).head? = some y → G.Adj x y) :
    PathFamily G k where
  vertices i := (P.vertices i).head?.toList ++ T i
  chain i := by
    have hc := ((P.chain (f i)).tail).suffix (hT i)
    cases hi : (P.vertices i).head? with
    | none => simpa only [hi, Option.toList_none, List.nil_append] using hc
    | some x =>
      simpa only [hi, Option.toList_some, List.singleton_append] using
        hc.cons (fun y hy => hchain i x y hi hy)
  nodup i := by
    have hn := ((P.nodup (f i)).tail).sublist (hT i).sublist
    cases hi : (P.vertices i).head? with
    | none => simpa only [hi, Option.toList_none, List.nil_append] using hn
    | some x =>
      simpa only [hi, Option.toList_some, List.singleton_append, List.nodup_cons] using
        And.intro (fun h => tail_avoids_front P ((hT i).subset h) ⟨i, hi⟩) hn
  disjoint := by
    intro i j hij v hi hj
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · have h₁ : (P.vertices i).head? = some v := by simpa using hi
      have h₂ : (P.vertices j).head? = some v := by simpa using hj
      exact P.disjoint hij (head_mem_path h₁) (head_mem_path h₂)
    · exact tail_avoids_front P ((hT j).subset hj) ⟨i, by simpa using hi⟩
    · exact tail_avoids_front P ((hT i).subset hi) ⟨j, by simpa using hj⟩
    · exact P.disjoint (hf.ne hij) (List.mem_of_mem_tail ((hT i).subset hi))
        (List.mem_of_mem_tail ((hT j).subset hj))

private theorem head_toList_append (l : List V) :
    l.head?.toList ++ l.tail = l := by cases l <;> rfl

private theorem getLast?_cons_of_ne {l : List V} (h : l ≠ []) (v : V) :
    (v :: l).getLast? = l.getLast? := by cases l <;> simp_all

private theorem getLast?_suffix_of_ne {l a : List V} (hne : l ≠ []) (h : l <:+ a) :
    l.getLast? = a.getLast? := by
  obtain ⟨b, rfl⟩ := h
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact (List.getLast?_append_cons b x xs).symm

private theorem reroute_support (P : PathFamily G k) (f : Fin k → Fin k)
    (hf : Function.Injective f) (T : Fin k → List V) (hT : ∀ i, T i <:+ (P.vertices (f i)).tail)
    (hchain) : (P.reroute f hf T hT hchain).support ⊆ P.support := by
  rintro v ⟨i, hv⟩
  rcases List.mem_append.mp hv with h | h
  · exact ⟨i, head_mem_path (by simpa using h)⟩
  · exact ⟨f i, List.mem_of_mem_tail ((hT i).subset h)⟩

private theorem neutral_end (P : PathFamily G k) (i : Fin k) {t : List V}
    (hn : t ≠ []) (ht : t <:+ (P.vertices i).tail) :
    t.getLast? = (P.vertices i).getLast? := by
  have hj : (P.vertices i).tail ≠ [] := fun h => hn (by simpa [h] using ht)
  have hp : P.vertices i ≠ [] := fun h => hj (by simp [h])
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hp
  rw [hx] at hj ht ⊢
  have hn' : xs ≠ [] := hj
  rw [getLast?_cons_of_ne hn']
  exact getLast?_suffix_of_ne hn ht

private theorem head_of_reroute {P : PathFamily G k} {i : Fin k} {l : List V}
    (h : (P.vertices i).head? ≠ none ∨ l = []) :
    ((P.vertices i).head?.toList ++ l).head? = (P.vertices i).head? := by
  rcases h with h | rfl
  · cases hp : (P.vertices i).head? <;> simp_all
  · simp

/-- A chord skipping the successor on one path gives another linkage. -/
private theorem shortcut_impossible {P : PathFamily G k} (hP : P.Singular)
    {i : Fin k} {x y : V} (hx : (P.vertices i).head? = some x)
    (hy : y ∈ (P.vertices i).tail) (ha : G.Adj x y)
    (hne : (P.vertices i).tail.head? ≠ some y) : False := by
  classical
  obtain ⟨a, b, hab⟩ := exists_suffix_at hy
  let T (j : Fin k) := if j = i then y :: b else (P.vertices j).tail
  have hT (j : Fin k) : T j <:+ (P.vertices j).tail := by
    by_cases h : j = i
    · subst j
      exact ⟨a, by simpa [T] using hab.symm⟩
    · simp [T, h]
  have hc (j : Fin k) (u v : V) (hu : (P.vertices j).head? = some u)
      (hv : (T j).head? = some v) : G.Adj u v := by
    by_cases h : j = i
    · subst j
      have he := Option.some.inj (hx.symm.trans hu)
      have he' : y = v := by simpa [T] using hv
      exact he ▸ he' ▸ ha
    · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hu
      have hcity := P.chain j
      rw [hl] at hcity
      exact (List.isChain_cons.mp hcity).1 v (by simpa [T, h, hl] using hv)
  let Q := P.reroute id Function.injective_id T hT hc
  have hother (j : Fin k) (h : j ≠ i) : Q.vertices j = P.vertices j := by
    change (P.vertices j).head?.toList ++ T j = _
    rw [show T j = (P.vertices j).tail by simp [T, h], head_toList_append]
  have hi : Q.vertices i = x :: y :: b := by
    change (P.vertices i).head?.toList ++ T i = _
    simp [T, hx]
  have hback (j : Fin k) : (Q.vertices j).getLast? = (P.vertices j).getLast? := by
    by_cases h : j = i
    · subst j
      rw [hi, getLast?_cons_of_ne (by simp)]
      exact neutral_end P i (by simp) ⟨a, hab.symm⟩
    · rw [hother j h]
  have hb : Q.back = P.back := by ext; simp only [back, mem_ofPred_eq, hback]
  have hfront (j : Fin k) : (Q.vertices j).head? = (P.vertices j).head? := by
    by_cases h : j = i
    · subst j
      rw [hi, hx, List.head?_cons]
    · rw [hother j h]
  have he := congrFun (hP Q (P.reroute_support id Function.injective_id T hT hc) hfront hb) i
  exact hne (by rw [← he, hi]; rfl)


private theorem exists_invariant_perm {A : Type} [Finite A] (f : A → A)
    (D : Set A) (hD : D.Nonempty) (hf : MapsTo f D D) :
    ∃ S : Set A, S.Nonempty ∧ S ⊆ D ∧ ∃ p : Equiv.Perm A,
      (∀ a ∈ S, p a = f a) ∧ ∀ a ∉ S, p a = a := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Set A, S.Nonempty ∧ S ⊆ D ∧ MapsTo f S S ∧ S.ncard = n :=
    ⟨D.ncard, D, hD, Subset.rfl, hf, rfl⟩
  obtain ⟨S, hS, hSd, hm, hcard⟩ := Nat.find_spec hex
  have hsub : f '' S ⊆ S := image_subset_iff.mpr hm
  have he : f '' S = S := eq_of_subset_of_ncard_le hsub (by
    rw [hcard]
    exact Nat.find_min' hex ⟨f '' S, hS.image f, hsub.trans hSd,
      fun a ha => mem_image_of_mem f (hsub ha), rfl⟩)
  let g (i : S) : S := ⟨f i, hm i.property⟩
  have hsurj : Function.Surjective g := by
    intro a
    obtain ⟨b, hb, hab⟩ : a.val ∈ f '' S := he.symm ▸ a.property
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  let e : Equiv.Perm S := Equiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr ⟨hsurj, rfl⟩)
  exact ⟨S, hS, hSd, Equiv.Perm.ofSubtype e,
    fun i hi => Equiv.Perm.ofSubtype_apply_of_mem e hi,
    fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem e hi⟩

private theorem exists_available_front {P : PathFamily G k} (hP : P.Singular)
    (hs : P.support.Nonempty) :
    ∃ i : Fin k, ∃ x : V, (P.vertices i).head? = some x ∧
      ∀ y ∈ P.support, G.Adj x y → y ∈ P.front ∨ (P.vertices i).tail.head? = some y := by
  classical
  by_contra! hn
  let D : Set (Fin k) := {i | (P.vertices i).head?.isSome}
  have hD : D.Nonempty := by
    obtain ⟨v, i, hi⟩ := hs
    refine ⟨i, ?_⟩
    cases h : P.vertices i <;> simp_all [D]
  have choices (i : Fin k) (hi : i ∈ D) :
      ∃ (j : Fin k) (x y : V) (a b : List V),
        j ∈ D ∧ j ≠ i ∧ (P.vertices i).head? = some x ∧ G.Adj x y ∧
          (P.vertices j).tail = a ++ y :: b := by
    let x := (P.vertices i).head?.get hi
    have hx : (P.vertices i).head? = some x := (Option.some_get hi).symm
    obtain ⟨y, hy, hxy, hyf, hne⟩ := hn i x hx
    obtain ⟨j, hj⟩ := hy
    have ht := nonfront_mem_tail P hj hyf
    have hjne : j ≠ i := fun h => shortcut_impossible hP hx (h ▸ ht) hxy hne
    obtain ⟨a, b, hab⟩ := exists_suffix_at ht
    have hjD : j ∈ D := by cases h : P.vertices j <;> simp_all [D]
    exact ⟨j, x, y, a, b, hjD, hjne, hx, hxy, hab⟩
  choose j x y a b hjD hjne hx hxy hab using choices
  let f (i : Fin k) := if hi : i ∈ D then j i hi else i
  have hf : MapsTo f D D := by
    intro i hi
    simpa only [f, dite_eq_left hi] using hjD i hi
  obtain ⟨S, hS, hSD, p, hp, hp'⟩ := exists_invariant_perm f D hD hf
  have hp_eq (i : Fin k) (hi : i ∈ S) : p i = j i (hSD hi) := by
    simpa only [f, dite_eq_left (hSD hi)] using hp i hi
  let T (i : Fin k) := if hi : i ∈ S then y i (hSD hi) :: b i (hSD hi) else (P.vertices i).tail
  have hT (i : Fin k) : T i <:+ (P.vertices (p i)).tail := by
    by_cases hi : i ∈ S
    · simp only [T, dite_eq_left hi, hp_eq i hi]
      exact ⟨a i (hSD hi), (hab i (hSD hi)).symm⟩
    · simp [T, hi, hp' i hi]
  have hchain (i : Fin k) (u v : V) (hu : (P.vertices i).head? = some u)
      (hv : (T i).head? = some v) : G.Adj u v := by
    by_cases hi : i ∈ S
    · have hleft : x i (hSD hi) = u := Option.some.inj ((hx i (hSD hi)).symm.trans hu)
      have hright : y i (hSD hi) = v := by simpa [T, hi] using hv
      exact hleft ▸ hright ▸ hxy i (hSD hi)
    · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hu
      have h := P.chain i
      rw [hl] at h
      exact (List.isChain_cons.mp h).1 v (by simpa [T, hi, hl] using hv)
  let Q := P.reroute p p.injective T hT hchain
  have hstay (i : Fin k) (hi : i ∉ S) : Q.vertices i = P.vertices i := by
    change (P.vertices i).head?.toList ++ T i = _
    simp only [T, dite_eq_right hi, head_toList_append]
  have hchange (i : Fin k) (hi : i ∈ S) :
      Q.vertices i = x i (hSD hi) :: y i (hSD hi) :: b i (hSD hi) := by
    change (P.vertices i).head?.toList ++ T i = _
    simp only [T, dite_eq_left hi, hx i (hSD hi), Option.toList_some, List.singleton_append]
  have hend (i : Fin k) : (Q.vertices i).getLast? = (P.vertices (p i)).getLast? := by
    by_cases hi : i ∈ S
    · rw [hchange i hi, getLast?_cons_of_ne (by simp), hp_eq i hi]
      exact neutral_end P _ (by simp) ⟨a i (hSD hi), (hab i (hSD hi)).symm⟩
    · rw [hstay i hi, hp' i hi]
  have hends : Q.back = P.back := by
    ext z
    simp only [back, mem_ofPred_eq, hend]
    exact (p.surjective.exists (p := fun i => (P.vertices i).getLast? = some z)).symm
  have hstarts (i : Fin k) : (Q.vertices i).head? = (P.vertices i).head? := by
    by_cases hi : i ∈ S
    · rw [hchange i hi, hx i (hSD hi), List.head?_cons]
    · rw [hstay i hi]
  obtain ⟨i, hi⟩ := hS
  have he := congrFun (hP Q (P.reroute_support p p.injective T hT hchain) hstarts hends) i
  have hyj : y i (hSD hi) ∈ P.vertices (j i (hSD hi)) := by
    apply List.mem_of_mem_tail
    simp [hab i (hSD hi)]
  have hyi : y i (hSD hi) ∈ Q.vertices i := by simp [hchange i hi]
  exact P.disjoint (hjne i (hSD hi)) hyj (he ▸ hyi)


private def dropFront (P : PathFamily G k) (i : Fin k) : PathFamily G k where
  vertices := Function.update P.vertices i (P.vertices i).tail
  chain j := by
    by_cases h : j = i
    · subst j
      simpa using (P.chain i).tail
    · simpa [Function.update_of_ne h] using P.chain j
  nodup j := by
    by_cases h : j = i
    · subst j
      simpa using (P.nodup i).tail
    · simpa [Function.update_of_ne h] using P.nodup j
  disjoint := by
    have sub (j : Fin k) : Function.update P.vertices i (P.vertices i).tail j ⊆ P.vertices j := by
      by_cases h : j = i
      · subst j
        simpa using List.tail_subset (P.vertices i)
      · simp [Function.update_of_ne h]
    exact fun _ _ h _ ha hb => P.disjoint h (sub _ ha) (sub _ hb)

private theorem dropFront_support (P : PathFamily G k) {i : Fin k} {x : V}
    (hx : (P.vertices i).head? = some x) : (P.dropFront i).support = P.support \ {x} := by
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hx
  ext v
  constructor
  · rintro ⟨j, hj⟩
    by_cases he : j = i
    · subst j
      have hv : v ∈ l := by simpa [dropFront, hl] using hj
      have hn := P.nodup i
      exact ⟨⟨i, hl.symm ▸ List.mem_cons_of_mem x hv⟩, by
        rintro rfl
        exact (List.nodup_cons.mp (hl ▸ hn)).1 hv⟩
    · have hv : v ∈ P.vertices j := by simpa [dropFront, Function.update_of_ne he] using hj
      exact ⟨⟨j, hv⟩, fun h => P.disjoint he hv (Set.mem_singleton_iff.mp h ▸ head_mem_path hx)⟩
  · rintro ⟨⟨j, hj⟩, hn⟩
    by_cases he : j = i
    · subst j
      rw [hl, List.mem_cons] at hj
      exact ⟨i, by simpa [dropFront, hl] using hj.resolve_left hn⟩
    · exact ⟨j, by simpa [dropFront, Function.update_of_ne he] using hj⟩

private def prepend (Q : PathFamily G k) (i : Fin k) (x : V) (hn : x ∉ Q.support)
    (hQ : ∀ y, (Q.vertices i).head? = some y → G.Adj x y) : PathFamily G k where
  vertices := Function.update Q.vertices i (x :: Q.vertices i)
  chain j := by
    by_cases hj : j = i
    · subst j
      simpa using (Q.chain i).cons (fun y h => hQ y h)
    · simpa [Function.update_of_ne hj] using Q.chain j
  nodup j := by
    by_cases hj : j = i
    · subst j
      simpa using (List.nodup_cons.mpr ⟨fun h => hn ⟨i, h⟩, Q.nodup i⟩)
    · simpa [Function.update_of_ne hj] using Q.nodup j
  disjoint := by
    intro j l h v hj hl
    by_cases hj' : j = i
    · subst j
      rw [Function.update_self, List.mem_cons] at hj
      rw [Function.update_of_ne h.symm] at hl
      exact hj.elim (fun he => hn ⟨l, he ▸ hl⟩) (fun h' => Q.disjoint h h' hl)
    · rw [Function.update_of_ne hj'] at hj
      by_cases hl' : l = i
      · subst l
        rw [Function.update_self, List.mem_cons] at hl
        exact hl.elim (fun he => hn ⟨j, he ▸ hj⟩) (Q.disjoint h hj)
      · rw [Function.update_of_ne hl'] at hl
        exact Q.disjoint h hj hl

private theorem prepend_back (Q : PathFamily G k) (i : Fin k) (x : V)
    (hx : x ∉ Q.support) (hQ) :
    (Q.prepend i x hx hQ).back =
      if Q.vertices i = [] then insert x Q.back else Q.back := by
  classical
  ext z
  by_cases ht : Q.vertices i = []
  · simp only [ht, ite_true, back, mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨j, hj⟩
      by_cases he : j = i
      · subst j
        left
        simpa [prepend, ht] using hj.symm
      · exact Or.inr ⟨j, by simpa [prepend, Function.update_of_ne he] using hj⟩
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨i, by simp [prepend, ht]⟩
      · have he : j ≠ i := by
          rintro rfl
          simp [ht] at hj
        exact ⟨j, by simpa [prepend, Function.update_of_ne he] using hj⟩
  · simp only [ht, ite_false, back, mem_ofPred_eq]
    apply exists_congr
    intro j
    by_cases he : j = i
    · subst j
      simp [prepend, getLast?_cons_of_ne ht]
    · simp [prepend, Function.update_of_ne he]

private theorem dropFront_singular {P : PathFamily G k} (hP : P.Singular)
    {i : Fin k} {x : V} (hx : (P.vertices i).head? = some x) :
    (P.dropFront i).Singular := by
  let Q := P.dropFront i
  intro R hsub hf hb
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hx
  have hQ : Q.vertices i = l := by simp [Q, dropFront, hl]
  have hxQ : x ∉ Q.support := by simp [Q, dropFront_support P hx]
  have hadj (y : V) (hy : (Q.vertices i).head? = some y) : G.Adj x y := by
    have hc := P.chain i
    rw [hl] at hc
    exact (List.isChain_cons.mp hc).1 y (hQ ▸ hy)
  let U := Q.prepend i x hxQ hadj
  let T := R.prepend i x (fun h => hxQ (hsub h)) (fun y hy => hadj y ((hf i).symm ▸ hy))
  have hU : U.vertices = P.vertices := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [U, prepend, hQ, hl]
    · simp [U, prepend, Q, dropFront, Function.update_of_ne hj]
  have hT : T.support ⊆ P.support := by
    rintro v ⟨j, hj⟩
    have hrest (h : v ∈ R.vertices j) : v ∈ P.support := by
      have hv : v ∈ P.support \ {x} := (dropFront_support P hx).le (hsub ⟨j, h⟩)
      exact hv.1
    by_cases he : j = i
    · subst j
      have hv : v = x ∨ v ∈ R.vertices i := by simpa [T, prepend] using hj
      exact hv.elim (fun h => ⟨i, h.symm ▸ head_mem_path hx⟩) hrest
    · exact hrest (by simpa [T, prepend, Function.update_of_ne he] using hj)
  have hfront (j : Fin k) : (T.vertices j).head? = (P.vertices j).head? := by
    by_cases he : j = i
    · subst j
      simp [T, prepend, hx]
    · simpa [T, Q, prepend, dropFront, Function.update_of_ne he] using hf j
  have he : R.vertices i = [] ↔ Q.vertices i = [] := by
    rw [← List.head?_eq_none_iff, ← List.head?_eq_none_iff, hf i]
  have hback : T.back = P.back := by
    have hUback : U.back = P.back := by simp only [back, hU]
    change R.back = Q.back at hb
    rw [← hUback]
    dsimp [T, U]
    rw [prepend_back, prepend_back, hb]
    by_cases h : Q.vertices i = [] <;> simp [he, h]
  have hTP := hP T hT hfront hback
  funext j
  have hj := congrFun hTP j
  by_cases he : j = i
  · subst j
    have : x :: R.vertices i = x :: l := by simpa [T, prepend, hl] using hj
    rw [hQ]
    exact (List.cons.inj this).2
  · simpa [T, prepend, dropFront, Function.update_of_ne he] using hj


private theorem front_subset_top (P : PathFamily G k) {i : Fin k} {x : V}
    (hx : (P.vertices i).head? = some x) :
    P.front ⊆ insert x (P.dropFront i).front := by
  rintro v ⟨j, hj⟩
  by_cases h : j = i
  · subst j
    exact Or.inl (Option.some.inj (hj.symm.trans hx))
  · exact Or.inr ⟨j, by simpa [dropFront, Function.update_of_ne h] using hj⟩

private theorem front_subset_support (P : PathFamily G k) : P.front ⊆ P.support :=
  fun _ ⟨i, hi⟩ => ⟨i, head_mem_path hi⟩

private structure PartialDecomp (P : PathFamily G k) (m : ℕ) where
  bag : Fin (m + 1) → Set V
  covers : ⋃ i, bag i = P.support
  edge_bag : ∀ ⦃u v⦄, u ∈ P.support → v ∈ P.support → G.Adj u v →
    ∃ i, u ∈ bag i ∧ v ∈ bag i
  interval : ∀ ⦃i j l⦄, i ≤ j → j ≤ l → bag i ∩ bag l ⊆ bag j
  width : ∀ i, (bag i).ncard ≤ k + 1
  first : P.front ⊆ bag 0

private theorem prepend_bag {P : PathFamily G k} {m : ℕ} (i : Fin k) (x : V)
    (hx : (P.vertices i).head? = some x)
    (hn : ∀ y ∈ P.support, G.Adj x y → y ∈ P.front ∨ (P.vertices i).tail.head? = some y)
    (D : PartialDecomp (P.dropFront i) m) : Nonempty (PartialDecomp P (m + 1)) := by
  let Q := P.dropFront i
  let top := insert x Q.front
  let B : Fin (m + 1 + 1) → Set V := Fin.cases top D.bag
  have hs : Q.support = P.support \ {x} := dropFront_support P hx
  have hxP : x ∈ P.support := ⟨i, head_mem_path hx⟩
  have htop : top ⊆ P.support := by
    rintro v (rfl | hv)
    · exact hxP
    · exact (hs.le (front_subset_support Q hv)).1
  have hitop : top ∩ Q.support ⊆ Q.front := by
    rintro y ⟨h | h, hy⟩
    · exact ((hs.le hy).2 h).elim
    · exact h
  have hmem (i : Fin (m + 1)) : D.bag i ⊆ Q.support := D.covers ▸ subset_iUnion D.bag i
  have hneigh (y : V) (hy : y ∈ P.support) (he : G.Adj x y) : y ∈ top := by
    rcases hn y hy he with hp | ht
    · exact front_subset_top P hx hp
    · exact Or.inr ⟨i, by simpa [Q, dropFront] using ht⟩
  refine ⟨⟨B, ?_, ?_, ?_, ?_, front_subset_top P hx⟩⟩
  · ext v
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      cases j using Fin.cases with
      | zero => exact htop hj
      | succ j => exact (hs.le (hmem j hj)).1
    · intro hv
      rw [mem_iUnion]
      by_cases he : v = x
      · exact ⟨0, Or.inl he⟩
      · have hv' : v ∈ Q.support := hs.symm ▸ ⟨hv, he⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp (D.covers.symm ▸ hv')
        exact ⟨j.succ, hj⟩
  · intro u v hu hv he
    by_cases hu' : u = x
    · subst u
      exact ⟨0, Or.inl rfl, hneigh v hv he⟩
    by_cases hv' : v = x
    · subst v
      exact ⟨0, hneigh u hu he.symm, Or.inl rfl⟩
    obtain ⟨j, hj⟩ := D.edge_bag (hs.symm ▸ ⟨hu, hu'⟩) (hs.symm ▸ ⟨hv, hv'⟩) he
    exact ⟨j.succ, hj⟩
  · intro a b c hab hbc v hv
    cases b using Fin.cases with
    | zero =>
      have ha : a = 0 := le_antisymm hab (Fin.zero_le _)
      exact ha ▸ hv.1
    | succ b =>
      cases c using Fin.cases with
      | zero => exact (not_le_of_gt (Fin.succ_pos _) hbc).elim
      | succ c =>
        have hbc' : b ≤ c := Fin.succ_le_succ_iff.mp hbc
        cases a using Fin.cases with
        | zero =>
          have hv₀ := D.first (hitop ⟨hv.1, hmem c hv.2⟩)
          exact D.interval (Fin.zero_le _) hbc' ⟨hv₀, hv.2⟩
        | succ a =>
          have hab' : a ≤ b := Fin.succ_le_succ_iff.mp hab
          exact D.interval hab' hbc' hv
  · intro j
    cases j using Fin.cases with
    | zero => exact (ncard_insert_le _ _).trans (Nat.add_le_add_right (front_card Q) 1)
    | succ j => exact D.width j

private theorem partial_decomp [Finite V] :
    ∀ n (P : PathFamily G k), P.support.ncard = n → P.Singular →
      ∃ m, Nonempty (PartialDecomp P m) := by
  intro n
  induction n with
  | zero =>
    intro P hn _
    have hs : P.support = ∅ := (ncard_eq_zero (toFinite _)).mp hn
    have hf := (front_subset_support P).trans hs.le
    exact ⟨0, ⟨{
      bag := fun _ => ∅
      covers := by simp [hs]
      edge_bag := by simp [hs]
      interval := by
        intro _ _ _ _ _
        exact inter_subset_left
      width := fun _ => by simp
      first := hf }⟩⟩
  | succ n ih =>
    intro P hcard hP
    have hs : P.support.Nonempty := (ncard_pos (toFinite _)).mp (by omega)
    obtain ⟨i, x, hx, hn⟩ := exists_available_front hP hs
    have hxP : x ∈ P.support := ⟨i, head_mem_path hx⟩
    have hQ : (P.dropFront i).support.ncard = n := by
      rw [dropFront_support P hx]
      have := ncard_sdiff_singleton_add_one hxP
      omega
    obtain ⟨m, ⟨D⟩⟩ := ih _ hQ (dropFront_singular hP hx)
    exact ⟨m + 1, prepend_bag i x hx hn D⟩

end PathFamily

/-- A singular spanning linkage with `k` paths gives a path decomposition
of width at most `k`, with all initial terminals in the first bag. -/
theorem dkw2012_5_1 {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (P : PathFamily G k) (hP : P.Singular) (hs : P.support = univ) :
    ∃ (m : ℕ) (D : LinearDecomp G m), (∀ i, (D.bag i).ncard ≤ k + 1) ∧ P.front ⊆ D.bag 0 := by
  obtain ⟨m, ⟨D⟩⟩ := PathFamily.partial_decomp P.support.ncard P rfl hP
  let W : LinearDecomp G m := {
    bag := D.bag
    covers := D.covers.trans hs
    edge_bag := fun {u v} h => D.edge_bag (hs.symm ▸ mem_univ u) (hs.symm ▸ mem_univ v) h
    interval := D.interval }
  exact ⟨m, W, D.width, D.first⟩

end Paper2.ExtLinkages
