module

public import Paper2.ExtBridges.MaderFinite.Representatives
public import Paper2.ExtBridges.MaderFinite.Models

@[expose] public section

namespace Paper2.ExtBridges.MaderFinite

open SimpleGraph Set

def checkMin (n a : ℕ) : Bool :=
  (List.finRange n).all fun i =>
    decide (vertexCount n (fun j => missing a i.val j.val) ≤ n - 6)

theorem checkMin_of_minDegree {n a : ℕ} (hn : 6 ≤ n) (h : MinDegree (graph n a) 5) :
    checkMin n a = true := by
  classical
  apply List.all_eq_true.mpr
  intro i _
  have he := (graph n a).degree_compl (v := i)
  rw [Fintype.card_fin] at he
  have hd := h i
  rw [degree, ncard_neighborSet] at hd
  have hm : vertexCount n (fun j => missing a i.val j.val) = (graph n a)ᶜ.degree i := by
    simp only [vertexCount_eq_ncard, missing_iff, ← ncard_neighborSet, neighborSet]
  rw [hm]
  exact decide_eq_true (by omega)

def edgeBit {n : ℕ} (a : ℕ) (i j : Fin n) : Bool :=
  decide ((graph n a).Adj i j)

def heavy {n : ℕ} (a : ℕ) (i : Fin n) : Bool :=
  (List.finRange n).all fun j =>
    !edgeBit a i j || decide (4 ≤ vertexCount n (fun z => edgeBit a i z && edgeBit a j z))

def checkHeavy (n a : ℕ) : Bool := decide (vertexCount n (heavy a) ≤ 1)

theorem heavy_true {n a : ℕ} {i : Fin n}
    (h : ∀ j, (graph n a).Adj i j → 4 ≤ ((graph n a).commonNeighbors i j).ncard) :
    heavy a i = true := by
  apply List.all_eq_true.mpr
  intro j _
  by_cases he : (graph n a).Adj i j
  · have hcount : 4 ≤ vertexCount n (fun z => edgeBit a i z && edgeBit a j z) := by
      rw [vertexCount_eq_ncard]
      have hs : {z | (edgeBit a i z && edgeBit a j z) = true} =
          (graph n a).commonNeighbors i j := by ext; simp [edgeBit, commonNeighbors]
      rw [hs]
      exact h j he
    simp only [edgeBit, he, decide_true, Bool.not_true, Bool.false_or]
    exact decide_eq_true hcount
  · simp [edgeBit, he]

theorem unique_heavy {n a : ℕ} (h : checkHeavy n a = true) {i j : Fin n}
    (hi : ∀ z, (graph n a).Adj i z → 4 ≤ ((graph n a).commonNeighbors i z).ncard)
    (hj : ∀ z, (graph n a).Adj j z → 4 ≤ ((graph n a).commonNeighbors j z).ncard) :
    i = j := by
  by_contra! hne
  have hb : vertexCount n (heavy a) ≤ 1 := of_decide_eq_true h
  rw [vertexCount_eq_ncard] at hb
  exact (not_lt_of_ge hb) (Set.one_lt_ncard_iff_nontrivial.mpr
    ⟨i, heavy_true hi, j, heavy_true hj, hne⟩)

def subsetSize (n m : ℕ) : ℕ := vertexCount n (fun i => m.testBit i.val)

theorem subsetSize_eq (n m : ℕ) : subsetSize n m = (maskSet n m).ncard :=
  vertexCount_eq_ncard _

def missingDegreeSum (n a m : ℕ) : ℕ :=
  (((List.finRange n).filter fun i => m.testBit i.val).map fun i =>
    vertexCount n (fun j => m.testBit j.val && missing a i.val j.val)).sum

private theorem missingDegreeSum_eq (n a m : ℕ) :
    missingDegreeSum n a m = 2 * edgeCount ((graph n a).induce (maskSet n m))ᶜ := by
  classical
  let S := maskSet n m
  let J := (graph n a).induce S
  let L := (List.finRange n).filter fun i => m.testBit i.val
  let d (i : Fin n) := vertexCount n (fun j => m.testBit j.val && missing a i.val j.val)
  have hL : L.Nodup := (List.nodup_finRange n).filter _
  have hd (i : S) : Jᶜ.degree i = d i.val := by
    dsimp only [d]
    rw [← ncard_neighborSet, vertexCount_eq_ncard]
    have e : Jᶜ.neighborSet i ≃ {j : Fin n // (m.testBit j.val && missing a i.val.val j.val) = true} :=
      { toFun := fun j => ⟨j.val.val, Bool.and_eq_true_iff.mpr
          ⟨j.val.property, (missing_iff i.val j.val.val).mpr
            ⟨fun he => j.property.1 (Subtype.ext he), j.property.2⟩⟩⟩
        invFun := fun j =>
          let h := Bool.and_eq_true_iff.mp j.property
          let e := (missing_iff i.val j.val).mp h.2
          ⟨⟨j.val, h.1⟩, fun he => e.1 (congrArg Subtype.val he), e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_coe_set_eq _).symm.trans ((Nat.card_congr e).trans (Nat.card_coe_set_eq _))
  have hls (i : Fin n) : i ∈ L.toFinset ↔ i ∈ S := by simp [L, S, maskSet]
  change (L.map d).sum = _
  rw [← List.sum_toFinset d hL, Finset.sum_subtype _ hls]
  have hs : (∑ i : S, d i.val) = ∑ i : S, Jᶜ.degree i :=
    Finset.sum_congr rfl (fun i _ => (hd i).symm)
  rw [hs, Jᶜ.sum_degrees_eq_twice_card_edges]
  simp only [edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rfl

def badMasks (n a : ℕ) : List ℕ :=
  (List.range (2 ^ n)).filter fun m =>
    decide (5 < subsetSize n m) || decide (6 < missingDegreeSum n a m)

private theorem bound_of_not_badMask {n a m : ℕ} (hm : m < 2 ^ n) (h : m ∉ badMasks n a) :
    (maskSet n m).ncard ≤ 5 ∧
    (maskSet n m).ncard.choose 2 ≤ edgeCount ((graph n a).induce (maskSet n m)) + 3 := by
  classical
  let S := maskSet n m
  let J := (graph n a).induce S
  have hcard : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard _
  have hu : J.edgeFinset ∪ Jᶜ.edgeFinset = (⊤ : SimpleGraph S).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, top_adj, compl_adj]
      by_cases he : J.Adj x y
      · simp [he, he.ne]
      · simp [he]
  have hdis : Disjoint J.edgeFinset Jᶜ.edgeFinset := by
    simp only [Finset.disjoint_left, mem_edgeFinset]
    intro e he he'
    induction e using Sym2.ind with
    | _ x y => exact he'.2 he
  have hsum := Finset.card_union_of_disjoint hdis
  rw [hu, card_edgeFinset_top_eq_card_choose_two, hcard] at hsum
  have hcount (L : SimpleGraph S) [DecidableRel L.Adj] : edgeCount L = L.edgeFinset.card := by
    simp only [edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  simp only [badMasks, List.mem_filter, List.mem_range, hm, true_and, Bool.or_eq_true,
    decide_eq_true_eq, not_or, not_lt, subsetSize_eq, missingDegreeSum_eq] at h
  change S.ncard ≤ 5 ∧ S.ncard.choose 2 ≤ edgeCount J + 3
  rw [hcount J]
  rw [hcount Jᶜ] at h
  exact ⟨h.1, by omega⟩

abbrev LocalRow := ℕ × Option ℕ × List ℕ

def checkAttachments (n a : ℕ) (certificates : List ℕ) : Bool :=
  let masks := badMasks n a
  (masks.length == certificates.length) &&
    (masks.zip certificates).all fun (m, w) => checkSeven n a m w

def checkLocal (n : ℕ) (row : LocalRow) : Bool :=
  let (a, six, certificates) := row
  if checkMin n a then
    match six with
    | some word => checkSix n a word
    | none => checkHeavy n a && checkAttachments n a certificates
  else true

def checkLocalRows (n : ℕ) (rows : List LocalRow) : Bool := rows.all (checkLocal n)

theorem checkLocalRows_append (n : ℕ) (a b : List LocalRow) :
    checkLocalRows n (a ++ b) = (checkLocalRows n a && checkLocalRows n b) := List.all_append

theorem witnesses_of_checkLocal {n a : ℕ} {six : Option ℕ} {certificates : List ℕ}
    (h : checkLocal n (a, six, certificates) = true)
    (hn : 6 ≤ n) (hmin : MinDegree (graph n a) 5) (hfree : ¬ IsMinor (clique 6) (graph n a)) :
    (∀ x y, (∀ z, (graph n a).Adj x z → 4 ≤ ((graph n a).commonNeighbors x z).ncard) →
      (∀ z, (graph n a).Adj y z → 4 ≤ ((graph n a).commonNeighbors y z).ncard) → x = y) ∧
    (∀ S : Set (Fin n), ¬ HasK7Minor (addNeighbourhoodAttachments (graph n a) S) →
      S.ncard ≤ 5 ∧ S.ncard.choose 2 ≤ edgeCount ((graph n a).induce S) + 3) := by
  classical
  simp only [checkLocal, checkMin_of_minDegree hn hmin, ite_true] at h
  cases six with
  | some word => exact (hfree (six_of_checkSix h)).elim
  | none =>
    obtain ⟨hh, hc⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun _ _ h₁ h₂ => unique_heavy hh h₁ h₂, ?_⟩
    intro S hS
    obtain ⟨m, hm, hbits⟩ := exists_mask (· ∈ S)
    have he : maskSet n m = S := Set.ext hbits
    rw [← he] at hS ⊢
    apply bound_of_not_badMask hm
    intro hbad
    obtain ⟨hl, hchecks⟩ := Bool.and_eq_true_iff.mp hc
    have hlen : (badMasks n a).length = certificates.length := beq_iff_eq.mp hl
    obtain ⟨i, hi, hmi⟩ := List.mem_iff_getElem.mp hbad
    have hi' : i < ((badMasks n a).zip certificates).length := by
      rw [List.length_zip, ← hlen, min_self]
      exact hi
    have hproof := List.all_eq_true.mp hchecks _ (List.getElem_mem hi')
    rw [List.getElem_zip, hmi] at hproof
    exact hS (seven_of_checkSeven hproof)

end Paper2.ExtBridges.MaderFinite
