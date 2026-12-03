module

public import Paper2.HighTangle.TorsoTriangle

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- Keep the indicated vertices and make the retained adhesion a clique. -/
def completeAdhesion (G : SimpleGraph V) (W S : Set V) : SimpleGraph W where
  Adj u v := u ≠ v ∧ (G.Adj u.val v.val ∨ u.val ∈ S ∧ v.val ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm)
    (fun e => Or.inr ⟨e.2, e.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A rooted clique model beyond the retained side gives an anchored lift
of that side's adhesion completion. -/
theorem anchored_minor_of_clique_completion {W S : Set V}
    (N : MinorModel (⊤ : SimpleGraph S) G)
    (hN : ∀ s, N.bag s ∩ W = {s.val}) :
    ∃ M : MinorModel (completeAdhesion G W S) G, (∀ u, M.bag u ∩ W = {u.val}) ∧
      (∀ u : W, u.val ∉ S → M.bag u = {u.val}) := by
  classical
  let bag (u : W) : Set V := if hu : u.val ∈ S then N.bag ⟨u.val, hu⟩ else {u.val}
  have hbag (u : W) : bag u ∩ W = {u.val} := by
    by_cases hu : u.val ∈ S
    · simpa [bag, hu] using hN ⟨u.val, hu⟩
    · have h : ({u.val} : Set V) ⊆ W := by simp [u.2]
      simp [bag, hu, inter_eq_left.2 h]
  have anchor (u : W) : u.val ∈ bag u := by
    have hm : u.val ∈ bag u ∩ W := by rw [hbag]; exact mem_singleton _
    exact hm.1
  let M : MinorModel (completeAdhesion G W S) G :=
    { bag := bag
      connected := by
        intro u
        unfold bag
        by_cases hu : u.val ∈ S
        · rw [dite_eq_left hu]
          exact N.connected ⟨u.val, hu⟩
        · rw [dite_eq_right hu]
          simp
      disjoint := by
        intro u v huv
        refine Set.disjoint_left.2 ?_
        intro x hu hv
        by_cases hx : x ∈ W
        · have heu : x = u.val := by
            have h : x ∈ bag u ∩ W := ⟨hu, hx⟩
            rwa [hbag u] at h
          have hev : x = v.val := by
            have h : x ∈ bag v ∩ W := ⟨hv, hx⟩
            rwa [hbag v] at h
          exact huv (Subtype.ext (heu.symm.trans hev))
        · have huS : u.val ∈ S := by
            by_contra hn
            have h : x = u.val := by simpa [bag, hn] using hu
            exact hx (h.symm ▸ u.2)
          have hvS : v.val ∈ S := by
            by_contra hn
            have h : x = v.val := by simpa [bag, hn] using hv
            exact hx (h.symm ▸ v.2)
          have hne : (⟨u.val, huS⟩ : S) ≠ ⟨v.val, hvS⟩ :=
            fun h => huv (Subtype.ext (congrArg (fun w : S => w.val) h))
          exact Set.disjoint_left.1 (N.disjoint hne) (by simpa [bag, huS] using hu)
            (by simpa [bag, hvS] using hv)
      contact := by
        rintro u v ⟨h, e | ⟨hu, hv⟩⟩
        · exact ⟨u.val, anchor u, v.val, anchor v, e⟩
        · have hne : (⟨u.val, hu⟩ : S) ≠ ⟨v.val, hv⟩ :=
            fun he => h (Subtype.ext (congrArg (fun w : S => w.val) he))
          simpa [bag, hu, hv] using N.contact hne }
  exact ⟨M, hbag, fun u hu => by simp [M, bag, hu]⟩

/-- A three-cut with at least two discarded vertices admits a simultaneous
anchored model of the retained side's clique completion. -/
theorem anchored_three_cut_completion [Finite V] (hc : IsKConnected 3 G)
    {D S : Set V} (hDS : Disjoint D S) (hS : S.ncard = 3)
    (hboundary : boundary G D ⊆ S) (hD : 2 ≤ D.ncard) :
    ∃ M : MinorModel (completeAdhesion G Dᶜ S) G,
      (∀ u, M.bag u ∩ Dᶜ = {u.val}) ∧ (∀ u, u.val ∉ S → M.bag u = {u.val}) := by
  classical
  obtain ⟨r, M, hr, hm, hinside⟩ := rooted_triangle_of_three_cut_shore hc hDS hS hboundary hD
  let f (i : Fin 3) : S := ⟨r i, hr ▸ mem_range_self i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => r.injective (congrArg Subtype.val h), ?_⟩
    intro s
    obtain ⟨i, hi⟩ : s.val ∈ range r := hr.symm ▸ s.2
    exact ⟨i, Subtype.ext hi⟩
  let e : Fin 3 ≃ S := Equiv.ofBijective f hf
  have he (s : S) : r (e.symm s) = s.val := congrArg Subtype.val (e.apply_symm_apply s)
  let N : MinorModel (⊤ : SimpleGraph S) G :=
    { bag := fun s => M.bag (e.symm s)
      connected := fun s => M.connected (e.symm s)
      disjoint := fun _ _ h => M.disjoint (e.symm.injective.ne h)
      contact := by
        intro s t h
        exact M.contact (show (clique 3).Adj (e.symm s) (e.symm t) from e.symm.injective.ne h) }
  refine anchored_minor_of_clique_completion N (fun s => ?_)
  have hroot (s : S) : s.val ∈ N.bag s := he s ▸ hm (e.symm s)
  ext v
  constructor
  · rintro ⟨hv, hd⟩
    have hvS : v ∈ S := (hinside (e.symm s) hv).resolve_left hd
    let v' : S := ⟨v, hvS⟩
    have heq : v' = s := by
      by_contra hn
      exact Set.disjoint_left.1 (N.disjoint hn) (hroot v') hv
    exact congrArg Subtype.val heq
  · rintro rfl
    exact ⟨hroot s, fun h => Set.disjoint_left.1 hDS h s.2⟩

/-- Completing a separator of size at most one adds no edges. -/
theorem anchored_small_cut_completion [Finite V] {W S : Set V} (hS : S.ncard ≤ 1) :
    ∃ M : MinorModel (completeAdhesion G W S) G, ∀ u, M.bag u = {u.val} := by
  let f : completeAdhesion G W S →g G :=
    ⟨Subtype.val, fun {u v} h => h.2.elim id (fun hSuv =>
      (h.1 (Subtype.ext ((ncard_le_one_iff_subsingleton.1 hS) hSuv.1 hSuv.2))).elim)⟩
  exact ⟨MinorModel.ofHom f Subtype.val_injective, fun _ => rfl⟩

/-- At a two-cut of a two-connected graph, one discarded component can
be allocated to a separator root, completing the sole possible edge. -/
theorem anchored_two_cut_completion [Finite V] (hc : IsKConnected 2 G)
    {D S : Set V} (hDS : Disjoint D S) (hS : S.ncard = 2)
    (hboundary : boundary G D ⊆ S) (hD : D.Nonempty) :
    ∃ M : MinorModel (completeAdhesion G Dᶜ S) G,
      (∀ u, M.bag u ∩ Dᶜ = {u.val}) ∧ (∀ u, u.val ∉ S → M.bag u = {u.val}) := by
  classical
  obtain ⟨v, hv⟩ := hD
  let v' : ↥((Dᶜ)ᶜ) := ⟨v, fun h => h hv⟩
  let C := (delete G Dᶜ).connectedComponentMk v'
  let U := componentVertices C
  have hUD : U ⊆ D := by
    rintro _ ⟨u, _, rfl⟩
    exact Classical.byContradiction u.2
  have hUS : boundary G U = S := by
    have hsub : boundary G U ⊆ S := fun z hz => by
      have hzD := componentVertices_boundary_subset C hz
      obtain ⟨_, w, hw, e⟩ := hz
      exact hboundary ⟨hzD, w, hUD hw, e⟩
    apply eq_of_subset_of_ncard_le hsub
    rw [hS]
    exact boundary_large_of_disjoint hc (show U.Nonempty from ⟨v, v', rfl, rfl⟩)
      (hDS.mono_left hUD) hS.ge
  obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard (Set.toFinite S)).1 (by omega : 1 < S.ncard)
  have hSxy : ({x, y} : Set V) = S := by
    apply eq_of_subset_of_ncard_le (by intro z hz; exact hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy))
    simp [ncard_pair hxy, hS]
  have reach (s : S) : ∃ u ∈ U, G.Adj s.val u := by
    have h : s.val ∈ boundary G U := hUS.symm ▸ s.2
    exact h.2
  let bag (s : S) : Set V := if s.val = x then insert x U else {s.val}
  let N : MinorModel (⊤ : SimpleGraph S) G :=
    { bag := bag
      connected := by
        intro s
        unfold bag
        by_cases h : s.val = x
        · rw [ite_eq_left h, ← singleton_union]
          obtain ⟨u, hu, he⟩ := reach ⟨x, hx⟩
          have hconn : (G.induce {x}).Connected := by simp
          exact G.connected_induce_union hconn.preconnected (componentVertices_connected C).preconnected
            (mem_singleton x) hu he
        · rw [ite_eq_right h]
          simp
      disjoint := by
        intro s t hst
        refine Set.disjoint_left.2 ?_
        intro z hs ht
        by_cases hsx : s.val = x
        · have htx : t.val ≠ x := fun h => hst (Subtype.ext (hsx.trans h.symm))
          have hzt : z = t.val := by simpa [bag, htx] using ht
          have hzs : z = x ∨ z ∈ U := by simpa [bag, hsx] using hs
          exact hzs.elim (fun h => htx (hzt.symm.trans h))
            (fun h => Set.disjoint_left.1 hDS (hUD h) (hzt.symm ▸ t.2))
        · have hzs : z = s.val := by simpa [bag, hsx] using hs
          by_cases htx : t.val = x
          · have hzt : z = x ∨ z ∈ U := by simpa [bag, htx] using ht
            exact hzt.elim (fun h => hsx (hzs.symm.trans h))
              (fun h => Set.disjoint_left.1 hDS (hUD h) (hzs.symm ▸ s.2))
          · have hzt : z = t.val := by simpa [bag, htx] using ht
            exact hst (Subtype.ext (hzs.symm.trans hzt))
      contact := by
        intro s t hst
        change s ≠ t at hst
        by_cases hsx : s.val = x
        · have htx : t.val ≠ x := fun h => hst (Subtype.ext (hsx.trans h.symm))
          obtain ⟨u, hu, he⟩ := reach t
          exact ⟨u, by simp [bag, hsx, hu], t.val, by simp [bag, htx], he.symm⟩
        · have htx : t.val = x := by
            by_contra h
            have hs : s.val ∈ ({x, y} : Set V) := hSxy.symm ▸ s.2
            have ht : t.val ∈ ({x, y} : Set V) := hSxy.symm ▸ t.2
            exact hst (Subtype.ext ((hs.resolve_left hsx).trans (ht.resolve_left h).symm))
          obtain ⟨u, hu, he⟩ := reach s
          exact ⟨s.val, by simp [bag, hsx], u, by simp [bag, htx, hu], he⟩ }
  refine anchored_minor_of_clique_completion N (fun s => ?_)
  ext z
  change z ∈ bag s ∩ Dᶜ ↔ z ∈ ({s.val} : Set V)
  have hsD : s.val ∈ Dᶜ := fun h => Set.disjoint_left.1 hDS h s.2
  by_cases h : s.val = x
  · simp only [bag, h, ite_true, mem_inter_iff, mem_insert_iff, mem_singleton_iff] at *
    constructor
    · rintro ⟨he | hu, hzD⟩
      · exact he
      · exact (hzD (hUD hu)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hsD⟩
  · simp only [bag, h, ite_false, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hh => hh.1, fun hz => ⟨hz, hz.symm ▸ hsD⟩⟩

/-- Inseparability of marks is expressed using the two disjoint open
shores of a vertex cut. -/
def MarksInseparable [Finite V] (G : SimpleGraph V) (marks : Set V) (k : ℕ) : Prop :=
  ∀ A B : Set V, Disjoint A B → (A ∪ B)ᶜ.ncard < k →
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → Disjoint A marks ∨ Disjoint B marks

private theorem completion_inseparable_side [Finite V] {W S marks : Set V} {k : ℕ}
    (hboundary : boundary G Wᶜ ⊆ S)
    (hmarks : MarksInseparable G marks k) {A B : Set W} (hAB : Disjoint A B)
    (hsize : (A ∪ B)ᶜ.ncard < k) (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ (completeAdhesion G W S).Adj a b) (hB : Disjoint (Subtype.val '' B) S) :
    Disjoint A (Subtype.val ⁻¹' marks) ∨ Disjoint B (Subtype.val ⁻¹' marks) := by
  let L := Subtype.val '' A ∪ Wᶜ
  let R := Subtype.val '' B
  have hLR : Disjoint L R := by
    refine Set.disjoint_left.2 ?_
    rintro v (⟨u, hu, rfl⟩ | hv) ⟨w, hw, hwv⟩
    · exact Set.disjoint_left.1 hAB hu ((Subtype.ext hwv : w = u) ▸ hw)
    · exact hv (hwv ▸ w.2)
  have hLRcard : (L ∪ R)ᶜ = Subtype.val '' (A ∪ B)ᶜ := by
    ext v
    constructor
    · intro hv
      have hvW : v ∈ W := by
        by_contra h
        exact hv (Or.inl (Or.inr h))
      refine ⟨⟨v, hvW⟩, ?_, rfl⟩
      rintro (hm | hm)
      · exact hv (Or.inl (Or.inl ⟨_, hm, rfl⟩))
      · exact hv (Or.inr ⟨_, hm, rfl⟩)
    · rintro ⟨w, hw, rfl⟩ ((⟨u, hu, h⟩ | hn) | ⟨v, hv, h⟩)
      · exact hw (Or.inl ((Subtype.ext h : u = w) ▸ hu))
      · exact hn w.2
      · exact hw (Or.inr ((Subtype.ext h : v = w) ▸ hv))
  have hsepLR : ∀ a ∈ L, ∀ b ∈ R, ¬ G.Adj a b := by
    rintro a (⟨u, hu, rfl⟩ | ha) b ⟨v, hv, rfl⟩ he
    · exact hsep u hu v hv ⟨fun h => he.ne (congrArg Subtype.val h), Or.inl he⟩
    · exact Set.disjoint_left.1 hB ⟨v, hv, rfl⟩
        (hboundary ⟨fun h => h v.2, a, ha, he.symm⟩)
  have hcut : (L ∪ R)ᶜ.ncard < k := by
    rwa [hLRcard, ncard_image_of_injective _ Subtype.val_injective]
  rcases hmarks L R hLR hcut hsepLR with h | h
  · exact Or.inl (Set.disjoint_left.2 fun v hv hm => Set.disjoint_left.1 h (Or.inl ⟨v, hv, rfl⟩) hm)
  · exact Or.inr (Set.disjoint_left.2 fun v hv hm => Set.disjoint_left.1 h ⟨v, hv, rfl⟩ hm)

/-- Mark inseparability persists when a discarded side is replaced by a
clique on its adhesion. A cut of the completed side lifts by putting every
discarded vertex on the shore containing the surviving adhesion. -/
theorem marks_inseparable_in_clique_completion [Finite V] {W S marks : Set V} {k : ℕ}
    (hboundary : boundary G Wᶜ ⊆ S)
    (hmarks : MarksInseparable G marks k) :
    MarksInseparable (completeAdhesion G W S) (Subtype.val ⁻¹' marks) k := by
  intro A B hAB hsize hsep
  by_cases hB : Disjoint (Subtype.val '' B) S
  · exact completion_inseparable_side hboundary hmarks hAB hsize hsep hB
  · obtain ⟨_, ⟨v, hv, rfl⟩, hvS⟩ := Set.not_disjoint_iff_nonempty_inter.1 hB
    have hA : Disjoint (Subtype.val '' A) S := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ huS
      exact hsep u hu v hv ⟨fun h => Set.disjoint_left.1 hAB hu (h.symm ▸ hv),
        Or.inr ⟨huS, hvS⟩⟩
    have h := completion_inseparable_side hboundary hmarks hAB.symm
      (show (B ∪ A)ᶜ.ncard < k by simpa [union_comm] using hsize)
      (fun b hb a ha e => hsep a ha b hb e.symm) hA
    exact h.symm

end Paper2.HighTangle
