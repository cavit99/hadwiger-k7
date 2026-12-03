module

public import Paper2.ExtKNTW18Leaps.BandSplice

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09

private theorem exists_fin_left_adjoint {n m : ℕ} {g : Fin (m + 1) → Fin (n + 1)}
    (hm : Monotone g) (hlast : g (Fin.last m) = Fin.last n) :
    ∃ f, GaloisConnection f g := by
  classical
  let F (i : Fin (n + 1)) := Finset.univ.filter fun j => i ≤ g j
  have hF (i) : (F i).Nonempty := ⟨Fin.last m, by simp [F, hlast, Fin.le_last]⟩
  let f (i) := (F i).min' (hF i)
  refine ⟨f, fun i j => ⟨?_, ?_⟩⟩
  · intro h
    have hi : i ≤ g (f i) := (Finset.mem_filter.mp ((F i).min'_mem (hF i))).2
    exact hi.trans (hm h)
  · intro h
    exact (F i).min'_le _ (by simp [F, h])

def bankIndex {p : ℕ} (tail : ℕ) (i : Fin (p + 1)) :
    Fin (p + tail + 1) := ⟨i.val, by have := i.isLt; omega⟩

/-- The new internal gaps charge old gaps between the two fixed ends.
If the frontier reaches the last old port early, keep charging the gap
before that port. The last old port itself maps to the last new port,
and slots and gaps on the untouched part keep their correspondence. -/
theorem exists_band_reindex {p q : ℕ} (hp : 0 < p) (tail : ℕ)
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b)
    (hEnd : b (Fin.last q) = Fin.last p) :
    ∃ (f : Fin (p + tail + 1) → Fin (q + tail + 1))
      (g : Fin (q + tail + 1) → Fin (p + tail + 1)), GaloisConnection f g ∧
      (∀ j (hj : j.val < q), (g j).val = min (b ⟨j.val, by omega⟩).val (p - 1)) ∧
      (∀ j, q ≤ j.val → (g j).val = p + (j.val - q)) ∧
      (∀ i, p ≤ i.val → (f i).val = q + (i.val - p)) ∧
      ∀ j : Fin (p + 1), ∃ i : Fin (q + 1),
        (f ⟨j.val, by have := j.isLt; omega⟩).val = i.val ∧
        j ≤ b i ∧ ∀ k < i, b k ≤ j := by
  let cut (j : Fin (q + tail + 1)) :=
    if hj : j.val < q then min (b ⟨j.val, by omega⟩).val (p - 1) else p + (j.val - q)
  let g (j : Fin (q + tail + 1)) : Fin (p + tail + 1) := ⟨cut j, by
    have := j.isLt
    unfold cut
    split
    · have := min_le_right (b ⟨j.val, by omega⟩).val (p - 1)
      omega
    · omega⟩
  have hg₁ (j : Fin (q + tail + 1)) (hj : j.val < q) :
      (g j).val = min (b ⟨j.val, by omega⟩).val (p - 1) := by
    simp only [g, cut, hj, dite_true]
  have hg₂ (j : Fin (q + tail + 1)) (hj : q ≤ j.val) :
      (g j).val = p + (j.val - q) := by
    simp only [g, cut, hj.not_gt, dite_false]
  have hgm : Monotone g := by
    intro i j hij
    change (g i).val ≤ (g j).val
    by_cases hj : j.val < q
    · have hi : i.val < q := LT.lt.trans_le' hj hij
      rw [hg₁ i hi, hg₁ j hj]
      exact min_le_min (hb (show (⟨i.val, by omega⟩ : Fin (q + 1)) ≤ ⟨j.val, by omega⟩ from hij)) le_rfl
    · rw [hg₂ j (by omega)]
      by_cases hi : i.val < q
      · rw [hg₁ i hi]
        exact (min_le_right _ _).trans (by omega)
      · rw [hg₂ i (by omega)]
        omega
  have hgL : g (Fin.last (q + tail)) = Fin.last (p + tail) := by
    apply Fin.ext
    rw [hg₂ _ (by simp)]
    simp
  obtain ⟨f, hfg⟩ := exists_fin_left_adjoint hgm hgL
  have htail (i : Fin (p + tail + 1)) (hi : p ≤ i.val) :
      (f i).val = q + (i.val - p) := by
    let j : Fin (q + tail + 1) := ⟨q + (i.val - p), by have := i.isLt; omega⟩
    have hj : q ≤ j.val := by simp [j]
    have h₁ : f i ≤ j := (hfg i j).mpr (by
      change i.val ≤ (g j).val
      rw [hg₂ _ hj]
      change i.val ≤ p + (q + (i.val - p) - q)
      omega)
    have h₂ : q ≤ (f i).val := by
      by_contra! h
      have hf := (hfg i (f i)).mp le_rfl
      change i.val ≤ (g (f i)).val at hf
      rw [hg₁ _ h] at hf
      exact (Nat.not_lt_of_ge hi) (lt_of_le_of_lt (hf.trans (min_le_right _ _)) (by omega))
    have h₃ := (hfg i (f i)).mp le_rfl
    change i.val ≤ (g (f i)).val at h₃
    rw [hg₂ _ h₂] at h₃
    change (f i).val ≤ q + (i.val - p) at h₁
    omega
  refine ⟨f, g, hfg, hg₁, hg₂, htail, ?_⟩
  intro j
  let i₀ := bankIndex tail j
  let j₀ := bankIndex tail (Fin.last q)
  have hj₀ : (g j₀).val = p := by
    rw [hg₂ _ (by rw [show j₀.val = q from rfl])]
    change p + (q - q) = p
    simp
  have hi₀ : f i₀ ≤ j₀ := (hfg i₀ j₀).mpr (by
    change j.val ≤ (g j₀).val
    rw [hj₀]
    exact Nat.le_of_lt_succ j.isLt)
  let i : Fin (q + 1) := ⟨(f i₀).val, Nat.lt_succ_of_le hi₀⟩
  refine ⟨i, rfl, ?_, ?_⟩
  · by_cases he : i = Fin.last q
    · rw [he, hEnd]
      exact Fin.le_last _
    · have hif : (f i₀).val < q := lt_of_le_of_ne hi₀ (Fin.val_ne_of_ne he)
      have hh := (hfg i₀ (f i₀)).mp le_rfl
      change j.val ≤ (g (f i₀)).val at hh
      rw [hg₁ _ hif] at hh
      exact hh.trans (min_le_left _ _)
  · intro k hk
    by_contra! hn
    have hj : j.val < p := by have := (b k).isLt; omega
    have hkc : (bankIndex tail k).val < q := lt_of_lt_of_le hk hi₀
    have hle : i₀ ≤ g (bankIndex tail k) := by
      change j.val ≤ (g (bankIndex tail k)).val
      rw [hg₁ _ hkc]
      exact le_min hn.le (by omega)
    exact hk.not_ge ((hfg i₀ (bankIndex tail k)).mpr hle)


open BoundaryArcs

variable {V E : Type}

private theorem extend_band_assignment {q : ℕ} {B : Graph V E}
    (a : BoundaryArcs V q) (hzero : a.traversers V(B) (Fin.last q) = ∅) (tail : ℕ) :
    ∃ a' : BoundaryArcs V (q + tail),
      (∀ v ∈ V(B), ∀ i, i ∈ a.slots v → bankIndex tail i ∈ a'.slots v) ∧
      (∀ j (hj : j.val < q), a'.traversers V(B) j ⊆ a.traversers V(B) ⟨j.val, by omega⟩) ∧
      ∀ j, q ≤ j.val → a'.traversers V(B) j = ∅ := by
  let a' : BoundaryArcs V (q + tail) := ⟨bankIndex tail ∘ a.first, bankIndex tail ∘ a.last⟩
  have hstraight {v : V} (hv : v ∈ V(B)) : a.first v ≤ a.last v := by
    by_contra h
    have hlast : Fin.last q ∈ a.gaps v := by
      rw [BoundaryArcs.gaps, arcGaps, ite_eq_right h]
      exact Or.inl (Fin.le_last _)
    have hv' : v ∈ a.traversers V(B) (Fin.last q) := ⟨hv, hlast⟩
    exact (hzero ▸ hv' : v ∈ (∅ : Set V)).elim
  refine ⟨a', ?_, ?_, ?_⟩
  · intro v hv i hi
    rw [BoundaryArcs.slots, arcSlots, ite_eq_left (hstraight hv)] at hi
    have hh : a'.first v ≤ a'.last v := hstraight hv
    rw [BoundaryArcs.slots, arcSlots, ite_eq_left hh]
    exact ⟨hi.1, hi.2⟩
  · intro j hj v hv
    have hh : a'.first v ≤ a'.last v := hstraight hv.1
    have hg := hv.2
    rw [BoundaryArcs.gaps, arcGaps, ite_eq_left hh] at hg
    refine ⟨hv.1, ?_⟩
    rw [BoundaryArcs.gaps, arcGaps, ite_eq_left (hstraight hv.1)]
    exact ⟨hg.1, hg.2⟩
  · intro j hj
    rw [eq_empty_iff_forall_notMem]
    rintro v ⟨hv, hg⟩
    have hh : a'.first v ≤ a'.last v := hstraight hv
    rw [BoundaryArcs.gaps, arcGaps, ite_eq_left hh] at hg
    have hg' : j.val < (a.last v).val := hg.2
    have := (a.last v).isLt
    omega

/-- Replace the first bank of an old boundary by the second bank, with
the remaining slots fixed. Each new gap inside the band inherits the
budget of an old gap inside the band and charges at most two further
vertices. All other gaps inherit their budget without an extra charge. -/
theorem splice_ordered_band {p q : ℕ} (hp : 0 < p) (tail : ℕ)
    {G A B : Graph V E} (hA : A ≤ G) (hB : B ≤ G) (hG : subgraphUnion G A B = G)
    (t : Fin (p + tail + 1) → V) (w : Fin (q + tail + 1) → V)
    (hout : ∀ (i : Fin (p + tail + 1)) (j : Fin (q + tail + 1)),
      p ≤ i.val → j.val = q + (i.val - p) → t i = w j)
    (hrootA : range t ⊆ V(A)) (hrootB : ∀ i : Fin (q + 1), w (bankIndex tail i) ∈ V(B))
    (hinterface : V(A) ∩ V(B) ⊆ range (t ∘ bankIndex tail))
    (a : BoundaryArcs V (p + tail)) (ha : a.CoversEdges A) (hat : ∀ i, i ∈ a.slots (t i))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b) (he : b (Fin.last q) = Fin.last p)
    (c : BoundaryArcs V q) (hc : c.CoversEdges B)
    (hcr : ∀ i : Fin (q + 1), i ∈ c.slots (w (bankIndex tail i)))
    (hcs : ∀ (j : Fin (p + 1)) (i : Fin (q + 1)), j ≤ b i →
      (∀ k < i, b k ≤ j) → i ∈ c.slots (t (bankIndex tail j)))
    (hcload : ∀ i : Fin (q + 1), (c.traversers V(B) i).ncard ≤ 2)
    (hzero : c.traversers V(B) (Fin.last q) = ∅) (hfin : V(G).Finite) :
    ∃ (g : Fin (q + tail + 1) → Fin (p + tail + 1)) (d : BoundaryArcs V (q + tail)),
      d.CoversEdges G ∧ (∀ i, i ∈ d.slots (w i)) ∧
      (∀ i, i.val < q → (g i).val < p ∧
        (d.traversers V(G) i).ncard ≤ (a.traversers V(A) (g i)).ncard + 2) ∧
      ∀ i, q ≤ i.val → (g i).val = p + (i.val - q) ∧
        (d.traversers V(G) i).ncard ≤ (a.traversers V(A) (g i)).ncard := by
  obtain ⟨f, g, hfg, hg₁, hg₂, htail, hports⟩ := exists_band_reindex hp tail b hb he
  obtain ⟨c', hc'₁, hc'₂, hc'₃⟩ := extend_band_assignment c hzero tail
  have hc' : c'.CoversEdges B := by
    intro e he'
    obtain ⟨i, hi⟩ := hc e he'
    exact ⟨bankIndex tail i, fun v hv => hc'₁ v hv.vertex_mem i (hi v hv)⟩
  obtain ⟨d, hd, hda, hdc, hg⟩ := a.splice c' hA hB hG hfg ha hc' (by
    intro v hv
    obtain ⟨j, rfl⟩ := hinterface hv
    obtain ⟨i, hi, h₁, h₂⟩ := hports j
    have hij : f (bankIndex tail j) = bankIndex tail i := Fin.ext hi
    exact ⟨bankIndex tail j, hat _, hij.symm ▸ hc'₁ _ hv.2 i (hcs j i h₁ h₂)⟩)
  have hfinA : V(A).Finite := hfin.subset hA.vertexSet_mono
  have hfinB : V(B).Finite := hfin.subset hB.vertexSet_mono
  have hsize (i : Fin (q + tail + 1)) :
      (d.traversers V(G) i).ncard ≤
        (a.traversers V(A) (g i)).ncard + (c'.traversers V(B) i).ncard :=
    (ncard_le_ncard (hg i) ((hfinA.subset fun _ h => h.1).union (hfinB.subset fun _ h => h.1))).trans
      (ncard_union_le _ _)
  refine ⟨g, d, hd, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val ≤ q
    · let i : Fin (q + 1) := ⟨j.val, Nat.lt_succ_of_le hj⟩
      have heq : bankIndex tail i = j := Fin.ext rfl
      rw [← heq]
      exact hdc _ (hrootB i) (hc'₁ _ (hrootB i) i (hcr i))
    · let i : Fin (p + tail + 1) := ⟨p + (j.val - q), by have := j.isLt; omega⟩
      have hi : p ≤ i.val := by simp [i]
      have hfj : (f i).val = j.val := by
        rw [htail i hi]
        change q + (p + (j.val - q) - p) = j.val
        omega
      have hw : t i = w j := hout i j hi (by change j.val = q + (p + (j.val - q) - p); omega)
      rw [← hw, ← Fin.ext hfj]
      exact hda _ (hrootA (mem_range_self i)) ⟨i, hat i, rfl⟩
  · intro i hi
    refine ⟨by rw [hg₁ i hi]; exact (min_le_right _ _).trans_lt (by omega), ?_⟩
    have hcSize := ncard_le_ncard (hc'₂ i hi) (hfinB.subset fun _ h => h.1)
    exact (hsize i).trans (Nat.add_le_add_left (hcSize.trans (hcload _)) _)
  · intro i hi
    refine ⟨hg₂ i hi, ?_⟩
    simpa only [hc'₃ i hi, ncard_empty, Nat.add_zero] using hsize i

end Paper2.ExtKNTW18Leaps
