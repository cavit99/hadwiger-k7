module

public import Paper2.HighTangle.Society
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor.GM09

private theorem interval_of_clockwise_triple {V : Type} {Ω : CyclicPerm V} {a b c : V}
    (h : Ω.IsClockwise3 a b c) : b ∈ Ω.interval a c := by
  obtain ⟨ab, _, bc, _, hb, _, _, _, _⟩ := Ω.isClockwise3_iff.1 h
  exact ⟨⟨hb, fun e => e.elim ab.symm bc⟩, h⟩

private theorem monotone_or_antitone_of_between {n : ℕ} (f : Fin n → ℕ) (inj : Function.Injective f)
    (between : ∀ ⦃i j k⦄, i < j → j < k → (f i < f j ∧ f j < f k) ∨ (f k < f j ∧ f j < f i)) :
    StrictMono f ∨ StrictAnti f := by
  by_cases hn : n = 0
  · subst n
    exact Or.inl (fun i => i.elim0)
  let lo : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let hi : Fin n := ⟨n - 1, by omega⟩
  have min (i : Fin n) : lo ≤ i := Nat.zero_le _
  have max (i : Fin n) : i ≤ hi := by
    have := i.isLt
    change i.val ≤ n - 1
    omega
  by_cases eq : lo = hi
  · exact Or.inl (fun i j h => (not_lt_of_ge ((max j).trans (eq ▸ min i)) h).elim)
  rcases lt_or_gt_of_ne (inj.ne eq) with up | down
  · have first (i : Fin n) (h : lo < i) : f lo < f i := by
      rcases (max i).lt_or_eq with hh | rfl
      · exact ((between h hh).resolve_right (fun hz => (not_lt_of_ge up.le) (hz.1.trans hz.2))).1
      · exact up
    refine Or.inl fun i j h => ?_
    rcases (min i).lt_or_eq with hi' | hEq
    · exact ((between hi' h).resolve_right (fun hz => (not_lt_of_ge (first i hi').le) hz.2)).2
    · subst i
      exact first j h
  · have first (i : Fin n) (h : lo < i) : f i < f lo := by
      rcases (max i).lt_or_eq with hh | rfl
      · exact ((between h hh).resolve_left (fun hz => (not_lt_of_ge down.le) (hz.1.trans hz.2))).2
      · exact down
    refine Or.inr fun i j h => ?_
    rcases (min i).lt_or_eq with hi' | hEq
    · exact ((between hi' h).resolve_left (fun hz => (not_lt_of_ge (first i hi').le) hz.1)).1
    · subst i
      exact first j h

/-- Ordered annular links register the destination ports in the same
cyclic order up to reversal. Both orders start at the paired port with
index zero, so cyclic shifts are already accounted for. -/
theorem receiver_ordered_ports_of_rural_links {V E : Type} {N : Neighborhood V E}
    (rural : N.IsRural) {m : ℕ} (a b : Fin (m + 1) ↪ V) (P : Fin (m + 1) → Graph V E)
    (ha : ∀ i, a i ∈ N.Ω.bar) (hb : ∀ i, b i ∈ N.Ω₀.bar)
    (links : ∀ i, IsGraphPathWithEnds N.G (P i) (a i) (b i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet)
    (source : ∀ i j : Fin m, i < j → N.Ω.IsClockwise3 (a 0) (a i.succ) (a j.succ)) :
    (∀ i j : Fin m, i < j → N.Ω₀.IsClockwise3 (b 0) (b i.succ) (b j.succ)) ∨
    (∀ i j : Fin m, i < j → N.Ω₀.IsClockwise3 (b 0) (b j.succ) (b i.succ)) := by
  classical
  obtain ⟨L, _, bar, start, order⟩ := N.Ω₀.exists_isClockwiseSeq_of_subset_bar
    (show range b ⊆ N.Ω₀.bar from range_subset_iff.2 hb) (mem_range_self (0 : Fin (m + 1)))
  have nonempty : 0 < L.length := List.length_pos_of_mem (bar.symm ▸ mem_range_self (0 : Fin (m + 1)))
  let f (i : Fin m) := L.idxOf (b i.succ)
  have inside (i : Fin m) : f i < L.length :=
    List.idxOf_lt_length_of_mem (show b i.succ ∈ {v | v ∈ L} from bar.symm ▸ mem_range_self i.succ)
  have position (i : Fin m) : L[f i]'(inside i) = b i.succ := List.getElem_idxOf (inside i)
  have inj : Function.Injective f := by
    intro i j h
    have eq : L[f i]'(inside i) = L[f j]'(inside j) := by simp only [h]
    have same : b i.succ = b j.succ := (position i).symm.trans (eq.trans (position j))
    exact Fin.succ_injective _ (b.injective same)
  have positive (i : Fin m) : 0 < f i := by
    by_contra h
    have zero : f i = 0 := by omega
    have eq : L[f i]'(inside i) = L[0]'nonempty := by simp only [zero]
    have same : b i.succ = b 0 := (position i).symm.trans (eq.trans (start nonempty))
    exact Fin.succ_ne_zero i (b.injective same)
  have ordered (i j : Fin m) (h : f i < f j) : N.Ω₀.IsClockwise3 (b 0) (b i.succ) (b j.succ) := by
    have h' := (N.Ω₀.mem_interval_of_lt order (positive i) h (inside j)).2
    rwa [position i, position j, start] at h'
  have inFirst {i j : Fin m} (h : b i.succ ∈ N.Ω₀.interval (b 0) (b j.succ)) : f i < f j := by
    rcases lt_trichotomy (f i) (f j) with hlt | eq | hgt
    · exact hlt
    · exact (h.1.2 (Or.inr (congrArg (fun k : Fin m => b k.succ) (inj eq)))).elim
    · have swap := interval_of_clockwise_triple (N.Ω₀.isClockwise3_rotate (ordered j i hgt))
      exact (disjoint_left.1 (N.Ω₀.disjoint_interval_swap (b 0) (b j.succ)) h swap).elim
  have inLast {i j : Fin m} (h : b i.succ ∈ N.Ω₀.interval (b j.succ) (b 0)) : f j < f i := by
    rcases lt_trichotomy (f j) (f i) with hlt | eq | hgt
    · exact hlt
    · exact (h.1.2 (Or.inl (congrArg (fun k : Fin m => b k.succ) (inj eq).symm))).elim
    · have swap := interval_of_clockwise_triple (ordered i j hgt)
      exact (disjoint_left.1 (N.Ω₀.disjoint_interval_swap (b j.succ) (b 0)) h swap).elim
  have between {i j k : Fin m} (hij : i < j) (hjk : j < k) :
      (f i < f j ∧ f j < f k) ∨ (f k < f j ∧ f j < f i) := by
    have sourceCross : N.Ω.Crosses (a 0) (a j.succ) (a i.succ) (a k.succ) :=
      N.Ω.crosses_iff_interval.2 (Or.inl ⟨interval_of_clockwise_triple (source i j hij),
        interval_of_clockwise_triple (N.Ω.isClockwise3_rotate (source j k hjk))⟩)
    have destination := (crosses_outer_iff_crosses_inner_of_disjoint_paths rural
      (links 0) (ha 0) (hb 0) (links i.succ) (ha i.succ) (hb i.succ)
      (links j.succ) (ha j.succ) (hb j.succ) (links k.succ) (ha k.succ) (hb k.succ)
      (apart (Fin.succ_ne_zero i).symm) (apart (Fin.succ_ne_zero j).symm) (apart (Fin.succ_ne_zero k).symm)
      (apart (Fin.succ_injective _ |>.ne hij.ne)) (apart (Fin.succ_injective _ |>.ne (hij.trans hjk).ne))
      (apart (Fin.succ_injective _ |>.ne hjk.ne))).1 sourceCross
    exact (N.Ω₀.crosses_iff_interval.1 destination).imp
      (fun h => ⟨inFirst h.1, inLast h.2⟩) (fun h => ⟨inFirst h.1, inLast h.2⟩)
  exact (monotone_or_antitone_of_between f inj (@between)).imp
    (fun mono i j h => ordered i j (mono h)) (fun anti i j h => ordered j i (anti h))

end Paper2.HighTangle
