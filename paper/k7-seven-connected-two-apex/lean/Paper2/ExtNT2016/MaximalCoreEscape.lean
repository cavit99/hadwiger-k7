module

public import Paper2.ExtNT2016.InitialTripodCores
import Paper2.ExtNT2016.TriadEscape

/-! A connector to a tail advances its foot. At maximum total rank the
first connector out of the cores must therefore leave the local region. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

def TripodCores.swap {feet : Fin 3 → V} {region : Set V} (C : TripodCores G feet region) :
    TripodCores G feet region where
  first := C.second
  second := C.first
  first_connected := C.second_connected
  second_connected := C.first_connected
  first_subset := C.second_subset
  second_subset := C.first_subset
  disjoint := C.disjoint.symm
  feet_distinct := C.feet_distinct
  feet_outside j := (C.feet_outside j).symm
  first_attaches := C.second_attaches
  second_attaches := C.first_attaches

variable {c : V} {ends : Fin 3 → V}

theorem tripod_tails_disjoint (P : ∀ i, G.Walk c (ends i)) (hP : ∀ i, (P i).IsPath)
    (hMeet : ∀ i j, i ≠ j → ∀ x ∈ (P i).support, x ∈ (P j).support → x = c)
    (p : ∀ i, Fin ((P i).length + 1))
    (hfeet : Function.Injective (fun i => (P i).getVert (p i).val)) :
    Pairwise (fun i j => Disjoint {x | x ∈ ((P i).drop (p i).val).support}
      {x | x ∈ ((P j).drop (p j).val).support}) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hsub (k : Fin 3) : {x | x ∈ ((P k).drop (p k).val).support} ⊆ {x | x ∈ (P k).support} := by
    intro a ha
    change a ∈ (P k).support
    rw [← (P k).append_take_drop_eq (p k).val, Walk.mem_support_append_iff]
    exact Or.inr ha
  have he := hMeet i j hij x (hsub _ hxi) (hsub _ hxj)
  subst x
  have zero (k : Fin 3) (hk : c ∈ ((P k).drop (p k).val).support) : (p k).val = 0 := by
    obtain ⟨n, hn, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hk
    rw [Walk.drop_getVert] at hn
    rw [Walk.drop_length] at hle
    have hb : (p k).val + n ≤ (P k).length := by have := (p k).isLt; omega
    have hzero := (hP k).getVert_injOn hb (Nat.zero_le _) (hn.trans (P k).getVert_zero.symm)
    omega
  apply hij
  apply hfeet
  change (P i).getVert (p i).val = (P j).getVert (p j).val
  rw [zero i hxi, zero j hxj, Walk.getVert_zero, Walk.getVert_zero]

private theorem advancing_rank {n : Fin 3 → ℕ} (p : ∀ i, Fin (n i + 1)) (i : Fin 3)
    (q : Fin (n i + 1)) (h : (p i).val < q.val) :
    (∑ j, (p j).val) < ∑ j, (Function.update p i q j).val := by
  classical
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using h.le
    · simp only [Function.update_of_ne hj, le_refl]
  · exact ⟨i, Finset.mem_univ i, by simpa only [Function.update_self] using h⟩

private theorem advance_on_tail (P : ∀ i, G.Walk c (ends i)) (hP : ∀ i, (P i).IsPath)
    (hMeet : ∀ i j, i ≠ j → ∀ x ∈ (P i).support, x ∈ (P j).support → x = c)
    (p : ∀ i, Fin ((P i).length + 1)) {region : Set V}
    (hRegion : ∀ i, {x | x ∈ (P i).support} ⊆ region)
    (C : TripodCores G (fun i => (P i).getVert (p i).val) region)
    (hfirst : Disjoint C.first (tripodOuterTails P p)) (hsecond : Disjoint C.second (tripodOuterTails P p))
    (hmax : ∀ (q : ∀ i, Fin ((P i).length + 1))
      (D : TripodCores G (fun i => (P i).getVert (q i).val) region),
      Disjoint D.first (tripodOuterTails P q) → Disjoint D.second (tripodOuterTails P q) →
      (∑ i, (q i).val) ≤ ∑ i, (p i).val)
    {x y : V} (hx : x ∈ C.first) (hy : y ∈ tripodOuterTails P p)
    (hyf : y ∉ range (fun i => (P i).getVert (p i).val))
    (Q : G.Walk x y) (hQ : Q.IsPath) (hreg : walkPrefixVerts Q ⊆ region)
    (hQcore : Disjoint (walkPrefixVerts Q) C.second)
    (hQtail : Disjoint (walkPrefixVerts Q) (tripodOuterTails P p)) : False := by
  classical
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  let R := (P i).drop (p i).val
  obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp (show y ∈ R.support from hi)
  have hjp : 0 < j := by
    by_contra! hh
    have he : j = 0 := by omega
    rw [he, Walk.getVert_zero] at hj
    exact hyf ⟨i, hj⟩
  have hlen : (p i).val + j ≤ (P i).length := by
    rw [show R.length = (P i).length - (p i).val from Walk.drop_length _ _] at hjle
    have := (p i).isLt
    omega
  let q : Fin ((P i).length + 1) := ⟨(p i).val + j, Nat.lt_succ_of_le hlen⟩
  let p' := Function.update p i q
  have hp' : (fun k => (P k).getVert (p' k).val) =
      Function.update (fun k => (P k).getVert (p k).val) i y := by
    funext k
    by_cases he : k = i
    · subst k
      simp only [p', Function.update_self]
      exact ((P i).drop_getVert (p i).val j).symm.trans hj
    · simp only [p', Function.update_of_ne he]
  let T : G.Walk ((P i).getVert (p i).val) y := (R.take j).copy rfl hj
  have hT : T.IsPath := by
    simpa only [T, Walk.isPath_def, Walk.support_copy] using
      (((hP i).drop (p i).val).take j).support_nodup
  have hTnon : ¬ T.Nil := fun hn => hyf ⟨i, hn.eq⟩
  have hQnon : ¬ Q.Nil := fun hn => Set.disjoint_left.mp hfirst hx (hn.eq.symm ▸ hy)
  have hprefix : walkPrefixVerts T ⊆ {a | a ∈ R.support} := by
    intro a ha
    have hm : a ∈ T.support := (T.isSubwalk_take _).support_subset ha
    rw [show T.support = (R.take j).support from Walk.support_copy _ _ _] at hm
    have hm' : a ∈ ((R.take j).append (R.drop j)).support :=
      (Walk.mem_support_append_iff _ _).mpr (Or.inl hm)
    exact R.append_take_drop_eq j ▸ hm'
  have hTailSub : tripodOuterTails P p' ⊆ tripodOuterTails P p := by
    intro a ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    by_cases he : k = i
    · subst k
      change a ∈ ((P i).drop (p' i).val).support at hk
      rw [show p' i = q from Function.update_self ..] at hk
      change a ∈ ((P i).drop ((p i).val + j)).support at hk
      have hm : a ∈ (R.drop j).support := by
        have h := congrArg Walk.support (Walk.drop_drop (P i) (p i).val j)
        rw [Walk.support_copy] at h
        exact h.symm ▸ hk
      have hm' : a ∈ ((R.take j).append (R.drop j)).support :=
        (Walk.mem_support_append_iff _ _).mpr (Or.inr hm)
      have hm'' : a ∈ R.support := R.append_take_drop_eq j ▸ hm'
      exact Set.mem_iUnion.mpr ⟨i, hm''⟩
    · exact Set.mem_iUnion.mpr ⟨k, (show p' k = p k from Function.update_of_ne he ..) ▸ hk⟩
  have hTold : walkPrefixVerts T ⊆ tripodOuterTails P p :=
    fun a ha => Set.mem_iUnion.mpr ⟨i, hprefix ha⟩
  have hTnew : Disjoint (walkPrefixVerts T) (tripodOuterTails P p') := by
    apply Set.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha'
    by_cases he : k = i
    · subst k
      change a ∈ ((P i).drop (p' i).val).support at hk
      rw [show p' i = q from Function.update_self ..] at hk
      change a ∈ ((P i).drop ((p i).val + j)).support at hk
      have hm : a ∈ (R.drop j).support := by
        have h := congrArg Walk.support (Walk.drop_drop (P i) (p i).val j)
        rw [Walk.support_copy] at h
        exact h.symm ▸ hk
      have hw : a ∈ (R.take j).support.dropLast := by
        change a ∈ T.dropLast.support at ha
        rw [Walk.support_dropLast hTnon, Walk.support_copy] at ha
        exact ha
      have hno : R.support.Nodup := ((hP i).drop (p i).val).support_nodup
      rw [← R.append_take_drop_eq j, Walk.support_append_eq_support_dropLast_append] at hno
      exact List.disjoint_of_nodup_append hno hw hm
    · have hm : a ∈ ((P k).drop (p k).val).support :=
        (show p' k = p k from Function.update_of_ne he ..) ▸ hk
      exact Set.disjoint_left.mp (tripod_tails_disjoint P hP hMeet p C.feet_distinct (Ne.symm he))
        (hprefix ha) hm
  have hfeetTail : range (fun k => (P k).getVert (p k).val) ⊆ tripodOuterTails P p := by
    rintro _ ⟨k, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, ((P k).drop (p k).val).start_mem_support⟩
  obtain ⟨D, h₁, h₂⟩ := C.advance i hx (fun he => Set.disjoint_left.mp hfirst he hy)
    (fun he => Set.disjoint_left.mp hsecond he hy) hyf Q T hQ hT hQnon hTnon hreg
    (fun _ ha => hRegion i (by
      have hm : _ ∈ ((P i).take (p i).val |>.append R).support :=
        (Walk.mem_support_append_iff _ _).mpr (Or.inr (hprefix ha))
      exact (P i).append_take_drop_eq (p i).val ▸ hm))
    hQcore (hfirst.symm.mono_left hTold) (hQtail.mono_right hTold) (hQtail.mono_right hfeetTail)
    (fun k hk ha => Set.disjoint_left.mp (tripod_tails_disjoint P hP hMeet p C.feet_distinct hk.symm)
      (hprefix ha) ((P k).drop (p k).val).start_mem_support)
  have hD₁ : Disjoint D.first (tripodOuterTails P p') := by
    rw [h₁, disjoint_union_left]
    exact ⟨hfirst.mono_right hTailSub, hQtail.mono_right hTailSub⟩
  have hD₂ : Disjoint D.second (tripodOuterTails P p') := by
    rw [h₂, disjoint_union_left]
    exact ⟨hsecond.mono_right hTailSub, hTnew⟩
  let D' : TripodCores G (fun k => (P k).getVert (p' k).val) region := hp'.symm ▸ D
  have Dfirst : D'.first = D.first := by dsimp only [D']; grind
  have Dsecond : D'.second = D.second := by dsimp only [D']; grind
  exact (advancing_rank p i q (by dsimp [q]; omega)).not_ge
    (hmax p' D' (Dfirst.symm ▸ hD₁) (Dsecond.symm ▸ hD₂))

/-- A maximum placement of two tripod cores has a path that leaves its
region. All vertices before the last are in the region, and the path
meets the cores and the retained tails only at its initial vertex. -/
theorem exists_escape_from_maximal_tripod_cores [Finite V] {k : ℕ} (hc : IsKConnected k G)
    (P : ∀ i, G.Walk c (ends i)) (hP : ∀ i, (P i).IsPath)
    (hMeet : ∀ i j, i ≠ j → ∀ x ∈ (P i).support, x ∈ (P j).support → x = c)
    {region Z : Set V} (hregZ : region ⊆ Zᶜ) (hZ : Z.ncard + 3 < k)
    (hReg : ∀ i, {x | x ∈ (P i).support} ⊆ region) (hOut : (regionᶜ ∩ Zᶜ).Nonempty)
    (hSeed : ∃ (p : ∀ i, Fin ((P i).length + 1))
      (C : TripodCores G (fun i => (P i).getVert (p i).val) region),
      Disjoint C.first (tripodOuterTails P p) ∧ Disjoint C.second (tripodOuterTails P p)) :
    ∃ (p : ∀ i, Fin ((P i).length + 1))
      (C : TripodCores G (fun i => (P i).getVert (p i).val) region),
      Disjoint C.first (tripodOuterTails P p) ∧ Disjoint C.second (tripodOuterTails P p) ∧
      ∃ x ∈ C.first, ∃ y ∈ regionᶜ ∩ Zᶜ, ∃ Q : G.Walk x y, Q.IsPath ∧
        walkPrefixVerts Q ⊆ region ∧
        (∀ a ∈ Q.support, a ≠ x → a ∉ C.first ∪ C.second ∪ tripodOuterTails P p) := by
  classical
  obtain ⟨p, C, hf, hs, hmax⟩ := exists_maximal_tripod_cores (fun i => (P i).length)
    (fun p i => (P i).getVert (p i).val) (tripodOuterTails P) region hSeed
  let feet := range (fun i => (P i).getVert (p i).val)
  let outer := tripodOuterTails P p
  have ho : outer ⊆ region := by
    intro a ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    apply hReg i
    change a ∈ (P i).support
    rw [← (P i).append_take_drop_eq (p i).val, Walk.mem_support_append_iff]
    exact Or.inr hi
  have hfeet : feet ⊆ outer := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, ((P i).drop (p i).val).start_mem_support⟩
  let T := Z ∪ feet
  have hT : T.ncard < k := by
    have hcard : feet.ncard = 3 := by
      rw [Set.ncard_range_of_injective C.feet_distinct, Nat.card_fin]
    have hn := ncard_union_le Z feet
    change (Z ∪ feet).ncard < k
    omega
  let A := C.first ∪ C.second
  let B := (outer ∪ regionᶜ) \ T
  have hA : A.Nonempty := by
    obtain ⟨a⟩ := C.first_connected.nonempty
    exact ⟨a.val, Or.inl a.property⟩
  have hB : B.Nonempty := by
    obtain ⟨a, ha, haZ⟩ := hOut
    exact ⟨a, Or.inr ha, fun h => h.elim haZ (fun hf => ha (ho (hfeet hf)))⟩
  have hAT : A ⊆ Tᶜ := by
    intro a ha h
    rcases ha with ha | ha
    · exact h.elim (hregZ (C.first_subset ha)) (fun he => Set.disjoint_left.mp hf ha (hfeet he))
    · exact h.elim (hregZ (C.second_subset ha)) (fun he => Set.disjoint_left.mp hs ha (hfeet he))
  have hBT : B ⊆ Tᶜ := fun _ h => h.2
  obtain ⟨x, hx, y, hy, Q, hQ, hQcut, hQinter⟩ := exists_short_cut_connector hc hT hA hB hAT hBT
  have haReg : A ⊆ region := union_subset C.first_subset C.second_subset
  have hxy : x ≠ y := by
    intro h
    rcases hy.1 with hy | hy
    · rcases hx with hx | hx
      · exact Set.disjoint_left.mp hf hx (h.symm ▸ hy)
      · exact Set.disjoint_left.mp hs hx (h.symm ▸ hy)
    · exact hy (h ▸ haReg hx)
  have hn : ¬ Q.Nil := fun h => hxy h.eq
  have hPrefix {a : V} (ha : a ∈ walkPrefixVerts Q) : a ∈ Q.support ∧ a ≠ y := by
    change a ∈ Q.dropLast.support at ha
    have h := Q.support_dropLast_concat hn
    refine ⟨h ▸ List.mem_append_left _ ha, fun he => ?_⟩
    exact List.disjoint_of_nodup_append (h.symm ▸ hQ.support_nodup) ha (List.mem_singleton.mpr he)
  have hInternal {a : V} (ha : a ∈ Q.support) (hax : a ≠ x) (hay : a ≠ y) :
      a ∉ A ∧ a ∉ outer ∧ a ∈ region := by
    have h := hQinter a ha hax hay
    exact ⟨fun ha => h (Or.inl ha), fun ho' => h (Or.inr ⟨Or.inl ho', hQcut a ha⟩),
      by_contra (fun hr => h (Or.inr ⟨Or.inr hr, hQcut a ha⟩))⟩
  have hQreg : walkPrefixVerts Q ⊆ region := by
    intro a ha
    obtain ⟨hm, hay⟩ := hPrefix ha
    by_cases hax : a = x
    · exact hax.symm ▸ haReg hx
    · exact (hInternal hm hax hay).2.2
  have hQouter : Disjoint (walkPrefixVerts Q) outer := by
    apply Set.disjoint_left.mpr
    intro a ha hao
    obtain ⟨hm, hay⟩ := hPrefix ha
    by_cases hax : a = x
    · subst a
      exact hx.elim (fun h => Set.disjoint_left.mp hf h hao) (fun h => Set.disjoint_left.mp hs h hao)
    · exact (hInternal hm hax hay).2.1 hao
  have havoid (D : TripodCores G (fun i => (P i).getVert (p i).val) region)
      (hd : D.first ∪ D.second = A) (hx' : x ∈ D.first) (hy' : y ∈ outer) (hf' : Disjoint D.first outer)
      (hs' : Disjoint D.second outer) : False := by
    apply advance_on_tail P hP hMeet p hReg D hf' hs' hmax hx' hy'
      (fun h => hy.2 (Or.inr h)) Q hQ hQreg (hQtail := hQouter)
    apply Set.disjoint_left.mpr
    intro a ha hD
    obtain ⟨hm, hay⟩ := hPrefix ha
    by_cases he : a = x
    · exact Set.disjoint_left.mp D.disjoint hx' (he ▸ hD)
    · exact (hInternal hm he hay).1 (hd ▸ Or.inr hD)
  have hyOut : y ∈ regionᶜ ∩ Zᶜ := by
    refine ⟨?_, fun h => hy.2 (Or.inl h)⟩
    rcases hy.1 with hy' | hy'
    · rcases hx with hx | hx
      · exact (havoid C rfl hx hy' hf hs).elim
      · exact (havoid C.swap (union_comm _ _) hx hy' hs hf).elim
    · exact hy'
  have hAll : ∀ a ∈ Q.support, a ≠ x → a ∉ A ∪ outer := by
    intro a ha hax ha'
    by_cases hay : a = y
    · subst a
      exact hyOut.1 (ha'.elim (fun h => haReg h) (fun h => ho h))
    · exact ha'.elim (hInternal ha hax hay).1 (hInternal ha hax hay).2.1
  rcases hx with hx | hx
  · exact ⟨p, C, hf, hs, x, hx, y, hyOut, Q, hQ, hQreg, hAll⟩
  · refine ⟨p, C.swap, hs, hf, x, hx, y, hyOut, Q, hQ, hQreg, ?_⟩
    simpa only [TripodCores.swap, show C.second ∪ C.first = A from union_comm _ _] using hAll

end Paper2.ExtNT2016
