module

public import Paper2.HighTangle.FanContactIntervals

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V}

/-- Move the cut back to the beginning of its fibre. A registered foot
outside that fibre retains its position relative to the other feet. -/
theorem align_cycle_cut {ι : Type} (p : V → W) {x : V} (C : G.Walk x x)
    (hc : C.IsCycle) (i₀ : ι) (r : ι → ℕ) (hr : ∀ i, r i < C.length) (hzero : r i₀ = 0)
    (hf : Function.Injective fun i => p (C.getVert (r i))) (hmore : ∃ i, i ≠ i₀) :
    ∃ y : V, ∃ D : G.Walk y y, ∃ s : ι → ℕ,
      D.IsCycle ∧ p D.penultimate ≠ p y ∧ walkVertices D = walkVertices C ∧
      (∀ e, e ∈ D.edges ↔ e ∈ C.edges) ∧
      (∀ i, s i < D.length ∧ D.getVert (s i) = C.getVert (r i)) ∧
      ∀ i j, r i < r j → s i < s j := by
  classical
  have diff (i : ι) (hi : i ≠ i₀) : p (C.getVert (r i)) ≠ p x := by
    intro he
    exact hi (hf (by simpa only [hzero, Walk.getVert_zero] using he))
  let J : Finset ℕ := (Finset.range C.length).filter fun j => p (C.getVert j) ≠ p x
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hmore
    exact ⟨r i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hr i), diff i hi⟩⟩
  let j := J.max' hJ
  obtain ⟨hj, hjdiff⟩ := Finset.mem_filter.1 (J.max'_mem hJ)
  have hjL := Finset.mem_range.1 hj
  have hmax (k : ℕ) (hk : k < C.length) (hne : p (C.getVert k) ≠ p x) : k ≤ j :=
    J.le_max' k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hne⟩)
  by_cases hLast : j + 1 = C.length
  · have heq : C.length - 1 = j := by omega
    have hcut : p C.penultimate ≠ p x := by simpa only [Walk.penultimate, heq] using hjdiff
    exact ⟨x, C, r, hc, hcut, rfl, fun _ => Iff.rfl, fun i => ⟨hr i, rfl⟩, fun _ _ => id⟩
  have hj' : j + 1 < C.length := by omega
  let y := C.getVert (j + 1)
  let hy : y ∈ C.support := C.getVert_mem_support _
  let D := C.rotate y hy
  have hpY : p y = p x := by
    by_contra hn
    have := hmax _ hj' hn
    omega
  have hpre : (C.takeUntil y hy).length = j + 1 := by
    have hle : (C.takeUntil y hy).length ≤ j + 1 :=
      le_of_not_gt fun h => C.getVert_lt_length_takeUntil_ne hy h rfl
    exact cycle_vertex_inj hc (hle.trans_lt hj') hj' (C.getVert_length_takeUntil hy)
  have hpost : (C.dropUntil y hy).length = C.length - (j + 1) := by
    have hh := congrArg Walk.length (C.take_spec hy)
    rw [Walk.length_append, hpre] at hh
    omega
  have hDlen : D.length = C.length := Walk.length_rotate ..
  have hVert (k : ℕ) (hk : k ≤ j) : D.getVert (C.length - (j + 1) + k) = C.getVert k := by
    change ((C.dropUntil y hy).append (C.takeUntil y hy)).getVert _ = _
    rw [Walk.getVert_append, ite_eq_right (by rw [hpost]; omega), hpost, Nat.add_sub_cancel_left]
    exact C.getVert_takeUntil hy (by rw [hpre]; omega)
  have hLastVert : D.penultimate = C.getVert j := by
    have h : D.length - 1 = C.length - (j + 1) + j := by omega
    rw [Walk.penultimate, h]
    exact hVert j le_rfl
  have hrj (i : ι) : r i ≤ j := by
    by_cases hi : i = i₀
    · rw [hi, hzero]
      exact Nat.zero_le _
    · exact hmax _ (hr i) (diff i hi)
  refine ⟨y, D, fun i => C.length - (j + 1) + r i, hc.rotate hy, ?_,
    Set.ext fun _ => Walk.mem_support_rotate_iff .., fun e => (C.rotate_edges y hy).mem_iff,
    fun i => ⟨?_, hVert (r i) (hrj i)⟩, fun i k h => Nat.add_lt_add_left h _⟩
  · rw [hLastVert, hpY]
    exact hjdiff
  · change C.length - (j + 1) + r i < D.length
    rw [hDlen]
    have := hrj i
    omega


open GraphMinor.HP25 GraphMinor.Surface

private theorem ordered_foot_positions {ι V' : Type} {H : SimpleGraph V'} {x : V'}
    (C : H.Walk x x) (hc : C.IsCycle) (w : ι → V') (hw : ∀ i, w i ∈ walkVertices C) :
    ∃ p : ι → ℕ, (∀ i, p i < C.length ∧ C.getVert (p i) = w i) ∧
      ∀ i j k l, k < l → l < C.length → C.getVert k = w i → C.getVert l = w j → p i < p j := by
  have positions (i) : ∃ p < C.length, C.getVert p = w i := by
    have h := hw i
    rw [cycle_support C hc] at h
    exact h
  choose p hp hf using positions
  refine ⟨p, fun i => ⟨hp i, hf i⟩, fun i j k l hkl hl hk' hl' => ?_⟩
  have hi := cycle_vertex_inj hc (hp i) (hkl.trans hl) ((hf i).trans hk'.symm)
  have hj := cycle_vertex_inj hc (hp j) hl ((hf j).trans hl'.symm)
  rwa [hi, hj]

/-- Ordered registration of all the original feet simultaneously survives
contraction of the contact paths on both working rims. -/
theorem registered_feet_of_contact_quotient [Finite W] {ι κ : Type} [Fintype ι]
    (hsize : 3 ≤ Fintype.card ι) (φ : PlaneEmbedding G univ) (f : V → W)
    (block : κ → W) (B : κ → Set V) (fibres : ∀ i, f ⁻¹' {block i} = B i)
    (fixed : ∀ v, (∀ i, v ∉ B i) → f ⁻¹' {f v} = {v})
    (a b : κ → V) (Q : ∀ i, G.Walk (a i) (b i)) (hB : ∀ i, walkVertices (Q i) = B i)
    {x y : V} (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    (sharedC : ∀ i, (B i ∩ walkVertices C).Nonempty → ∀ e ∈ (Q i).edges, e ∈ C.edges)
    (sharedD : ∀ i, (B i ∩ walkVertices D).Nonempty → ∀ e ∈ (Q i).edges, e ∈ D.edges)
    (v w : ι → V) (hv : ∀ i, v i ∈ walkVertices C) (hw : ∀ i, w i ∈ walkVertices D)
    (hfv : Function.Injective (f ∘ v)) (hfw : Function.Injective (f ∘ w))
    (register : ∀ a c b d : ι,
      PairsCrossOn (φ.cycleImage C.support.dropLast) (φ.pt (v a)) (φ.pt (v c)) (φ.pt (v b)) (φ.pt (v d)) →
      PairsCrossOn (φ.cycleImage D.support.dropLast) (φ.pt (w a)) (φ.pt (w c)) (φ.pt (w b)) (φ.pt (w d))) :
    ∃ (x' y' : V) (C₀ : G.Walk x' x') (C' : (quotientGraph G f).Walk (f x') (f x'))
      (D' : (quotientGraph G f).Walk (f y') (f y')) (r p q : ι → ℕ),
      C₀.IsCycle ∧ walkVertices C₀ = walkVertices C ∧
      φ.cycleImage C₀.support.dropLast = φ.cycleImage C.support.dropLast ∧
      C'.IsCycle ∧ D'.IsCycle ∧ walkVertices C' = f '' walkVertices C ∧ walkVertices D' = f '' walkVertices D ∧
      (∀ i, r i < C₀.length ∧ C₀.getVert (r i) = v i) ∧
      (∀ i, p i < C'.length ∧ C'.getVert (p i) = f (v i)) ∧
      (∀ i, q i < D'.length ∧ D'.getVert (q i) = f (w i)) ∧
      (∀ i j, p i < p j ↔ r i < r j) ∧ (∀ i j, p i < p j → q i < q j) ∧
      ∀ i j : ℕ, i < j → j < C₀.length → f (C₀.getVert i) ≠ f (C₀.getVert j) →
        ∃ k l : ℕ, k < l ∧ l < C'.length ∧ C'.getVert k = f (C₀.getVert i) ∧ C'.getVert l = f (C₀.getVert j) := by
  have enough {u : V} (M : G.Walk u u) (z : ι → V) (hz : ∀ i, z i ∈ walkVertices M)
      (inj : Function.Injective (f ∘ z)) : 3 ≤ (f '' walkVertices M).ncard := by
    have hsub : range (f ∘ z) ⊆ f '' walkVertices M := by
      rintro _ ⟨i, hi⟩
      exact hi ▸ mem_image_of_mem f (hz i)
    have h := ncard_le_ncard hsub
    rw [ncard_range_of_injective inj, Nat.card_eq_fintype_card] at h
    exact hsize.trans h
  have hcSize := enough C v hv hfv
  have hdSize := enough D w hw hfw
  obtain ⟨x', C₀, C', hc₀, hC₀V, hC₀U, hc', hC'V, _, orderC⟩ :=
    project_cycle_by_contact_paths f block B fibres fixed a b Q hB C hc hcSize sharedC
  obtain ⟨r, hr, _⟩ := ordered_foot_positions C₀ hc₀ v (fun i => hC₀V.symm ▸ hv i)
  obtain ⟨p, hp, hporder⟩ := ordered_foot_positions C' hc' (f ∘ v) (fun i => hC'V.symm ▸ mem_image_of_mem _ (hv i))
  have hOrderC (i j) (h : r i < r j) : p i < p j := by
    have he : i ≠ j := fun h' => (h'.symm ▸ h : r i < r i).false
    obtain ⟨k, l, hk, hl, hki, hlj⟩ := orderC (r i) (r j) h (hr j).1 (by
      rw [(hr i).2, (hr j).2]
      exact hfv.ne he)
    exact hporder i j k l hk hl (hki.trans (congrArg f (hr i).2)) (hlj.trans (congrArg f (hr j).2))
  let wE : ι ↪ V := ⟨w, fun _ _ he => hfw (congrArg f he)⟩
  have hrInj : Function.Injective r := by
    intro i j h
    apply hfv
    exact congrArg f ((hr i).2.symm.trans ((congrArg C₀.getVert h).trans (hr j).2))
  obtain ⟨base, D₀, s, hd₀, hD₀V, hD₀E, hbase, orderD₀, hs⟩ :=
    orient_finite_rim_with_edges hsize φ C₀ D hc₀ hd r hrInj (fun i => (hr i).1) wE hw (by
      intro i k j l h
      rw [hC₀U φ, (hr i).2, (hr k).2, (hr j).2, (hr l).2] at h
      exact register i k j l h)
  have hmore : ∃ i, i ≠ base := by
    by_contra! h
    have hinj : Function.Injective (fun _ : ι => ()) := fun i j _ => (h i).trans (h j).symm
    have hcap := Fintype.card_le_of_injective _ hinj
    simpa using (show 3 ≤ Fintype.card Unit from hsize.trans hcap)
  obtain ⟨y', D₁, t, hd₁, hcut, hD₁V, hD₁E, ht, orderD₁⟩ :=
    align_cycle_cut f D₀ hd₀ base s (fun i => (hs i).1) hbase (by
      intro i j eq
      apply hfw
      exact (congrArg f (hs i).2).symm.trans (eq.trans (congrArg f (hs j).2))) hmore
  have hDV := hD₁V.trans hD₀V
  obtain ⟨D', hd', hD'V, _, orderD⟩ := project_cycle_of_contact_paths f block B fibres fixed a b Q hB D₁ hd₁
    (hDV.symm ▸ hdSize) hcut (fun i hi e he => (hD₁E e).2 ((hD₀E e).2 (sharedD i (hDV ▸ hi) e he)))
  have hFinalV := hD'V.trans (congrArg (Set.image f) hDV)
  obtain ⟨q, hq, hqorder⟩ := ordered_foot_positions D' hd' (f ∘ w)
    (fun i => hFinalV.symm ▸ mem_image_of_mem _ (hw i))
  have hpr (i j) : p i < p j ↔ r i < r j := by
    refine ⟨fun h => ?_, hOrderC i j⟩
    rcases lt_trichotomy (r i) (r j) with hr' | hr' | hr'
    · exact hr'
    · exact (h.ne (congrArg p (hrInj hr'))).elim
    · exact (h.asymm (hOrderC _ _ hr')).elim
  refine ⟨x', y', C₀, C', D', r, p, q, hc₀, hC₀V, hC₀U φ, hc', hd', hC'V, hFinalV, hr, hp, hq, hpr,
    (fun i j h => ?_), orderC⟩
  have ht' (i) := (ht i).2.trans (hs i).2
  have htt := orderD₁ i j (orderD₀ i j ((hpr i j).1 h))
  obtain ⟨k, l, hkl, hl, hki, hlj⟩ := orderD (t i) (t j) htt (ht j).1 (by
    rw [ht', ht']
    exact hfw.ne (fun he => h.ne (congrArg p he)))
  exact hqorder i j k l hkl hl (hki.trans (congrArg f (ht' i))) (hlj.trans (congrArg f (ht' j)))

/-- Any chosen representative of a contact fibre has the same order
relative to the other contact fibres. In particular, the first prefix
contact can replace the proper rail's endpoint in the plane argument. -/
theorem replace_registered_feet_by_representatives {ι : Type} (f : V → W) {x : V}
    (C : G.Walk x x) (hc : C.IsCycle) (v : ι → V) (hv : ∀ i, v i ∈ walkVertices C)
    {y : W} (D : (quotientGraph G f).Walk y y) (hd : D.IsCycle)
    (p : ι → ℕ) (hp : ∀ i, p i < D.length ∧ D.getVert (p i) = f (v i))
    (hi : Function.Injective (f ∘ v))
    (order : ∀ i j : ℕ, i < j → j < C.length → f (C.getVert i) ≠ f (C.getVert j) →
      ∃ k l : ℕ, k < l ∧ l < D.length ∧ D.getVert k = f (C.getVert i) ∧ D.getVert l = f (C.getVert j)) :
    ∃ r : ι → ℕ, (∀ i, r i < C.length ∧ C.getVert (r i) = v i) ∧
      ∀ i j, r i < r j ↔ p i < p j := by
  obtain ⟨r, hr, _⟩ := ordered_foot_positions C hc v hv
  have below (i j) (hlt : r i < r j) : p i < p j := by
    have hne : i ≠ j := fun e => hlt.ne (congrArg r e)
    obtain ⟨k, l, hkl, hl, hkV, hlV⟩ := order _ _ hlt (hr j).1 (by
      rw [(hr i).2, (hr j).2]
      exact hi.ne hne)
    have hik := cycle_vertex_inj hd (hp i).1 (hkl.trans hl)
      ((hp i).2.trans ((congrArg f (hr i).2).symm.trans hkV.symm))
    have hjl := cycle_vertex_inj hd (hp j).1 hl ((hp j).2.trans ((congrArg f (hr j).2).symm.trans hlV.symm))
    rwa [hik, hjl]
  refine ⟨r, hr, fun i j => ⟨below i j, fun h => ?_⟩⟩
  rcases lt_trichotomy (r i) (r j) with h' | h' | h'
  · exact h'
  · exact (h.ne (congrArg p (hi (congrArg f ((hr i).2.symm.trans ((congrArg C.getVert h').trans (hr j).2)))))).elim
  · exact (h.asymm (below j i h')).elim

end Paper2.HighTangle
