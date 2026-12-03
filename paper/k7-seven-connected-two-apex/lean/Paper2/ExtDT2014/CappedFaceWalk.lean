module

public import Paper2.ExtDT2014.CappedSkeleton
public import Paper2.ExtDT2014.CuffDistance

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface GraphMinor.GM11

variable {V E : Type} {G : Hypergraph V E}

private def RegionStep {S : Type} [TopologicalSpace S] (Γ : GM17.Painting S) (x y : S) : Prop :=
  ∃ R ∈ Γ.regions, x ∈ closure R \ R ∧ y ∈ closure R \ R

private def CuffStep {S : Type} [TopologicalSpace S] (x y : S) : Prop :=
  ∃ Θ ∈ cuffs S, x ∈ Θ ∧ y ∈ Θ

private theorem cofacial_of_cell {S : Type} [TopologicalSpace S] (hS : IsSurface S)
    [ConnectedSpace S] {Γ : GM17.Painting S}
    (hreg : ∀ R ∈ Γ.regions, IsOpenDisc R)
    {c L : Set S} (hi : ¬ (c ∩ bd S).Nonempty)
    {x y : S} (hgap : Γ.IsGap c L x y) : RegionStep Γ x y := by
  let : T2Space S := hS.2.1
  let : CompactSpace S := hS.1
  have hside : Γ.IsSide c L x y := by
    refine ⟨hgap, disjoint_left.mpr fun z hz hb => hi ⟨z, ?_, hb⟩⟩
    exact hgap.mem_cell hz.1 (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))
  obtain ⟨_, _, R, _, _, _, _, _, _, _, hr, _, hLR, _⟩ :=
    GM17.Painting.side_strip hS (fun R hR => (hreg R hR).1) hside (A := ∅) isClosed_empty (by simp)
  have hh {z : S} (hz : z ∈ L) : z ∈ closure R \ R :=
    ⟨hLR hz, fun he => Γ.region_subset hr he (hgap.subset_U hz)⟩
  exact ⟨R, hr, hh hgap.2.1.left_mem, hh hgap.2.1.right_mem⟩

/-- Cuff passages may be inserted between original-region steps. Such
passages cannot allow a short walk to change cuffs, since leaving a cuff
and reaching a different one requires an original-region walk. -/
private theorem no_short_region_or_cuff_walk
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hreg : ∀ q ∈ π.Γ.regions, IsOpenDisc q ∧ IsOArc (closure q \ q))
    {W : Set π.S} (hW : W ⊆ π.Γ.N) (hWcard : W.ncard ≤ r)
    {Θ Ψ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hneq : Θ ≠ Ψ)
    {x y : π.S} (hx : x ∈ Θ) (hy : y ∈ Ψ) (hxW : x ∈ W) :
    ¬ Relation.ReflTransGen
      (fun u v => u ∈ W ∧ v ∈ W ∧ (RegionStep π.Γ u v ∨ CuffStep u v)) x y := by
  let : T2Space π.S := π.isSurface.2.1
  let R := fun u v => u ∈ W ∧ v ∈ W ∧ RegionStep π.Γ u v
  have hremain {z : π.S}
      (h : Relation.ReflTransGen
        (fun u v => u ∈ W ∧ v ∈ W ∧ (RegionStep π.Γ u v ∨ CuffStep u v)) x z) :
      ∃ w ∈ Θ ∩ W, Relation.ReflTransGen R w z := by
    induction h with
    | refl => exact ⟨x, ⟨hx, hxW⟩, .refl⟩
    | @tail u v _ h ihu =>
      obtain ⟨w, hw, hwu⟩ := ihu
      obtain ⟨huW, hvW, hr | ⟨C, hC, hu, hv⟩⟩ := h
      · exact ⟨w, hw, hwu.tail ⟨huW, hvW, hr⟩⟩
      · have he : Θ = C := by
          by_contra hne
          exact no_short_region_walk_between_cuffs hT π htrue (by assumption) hred hreg hW hWcard
            hΘ hC hne hw.1 hu hw.2 hwu
        exact ⟨v, ⟨he.symm ▸ hv, hvW⟩, .refl⟩
  intro h
  obtain ⟨w, hw, hwy⟩ := hremain h
  exact no_short_region_walk_between_cuffs hT π htrue (by assumption) hred hreg hW hWcard
    hΘ hΨ hneq hw.1 hy hw.2 hwy

/-- A chain of successive skeleton nodes, with each step through a face,
cannot run from one cuff face to another within the given budget. Three
nodes per step suffice to expand a step through a cuff face. -/
theorem no_short_capped_face_walk_between_cuffs
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r k : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hreg : ∀ q ∈ π.Γ.regions, IsOpenDisc q ∧ IsOArc (closure q \ q))
    {Z : Type} [TopologicalSpace Z] (cap : GM19.IsCappedSurface π.S Z) (D : Drawing Z)
    (hacc : ∀ R ∈ D.R, CappedFaceAccess π.Γ cap R)
    (hgaps : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
      ∃ L, π.Γ.IsGap c L x y)
    (hcaps : ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S → Θ ≠ Ψ →
      ∀ R ∈ D.R, ¬ (cap.cuffDisc Θ ⊆ R ∧ cap.cuffDisc Ψ ⊆ R))
    (s : Fin (k + 1) → π.S) (hs : ∀ i, s i ∈ π.Γ.N)
    (hstep : ∀ i : Fin k, ∃ R ∈ D.R,
      cap.emb (s i.castSucc) ∈ closure R ∧ cap.emb (s i.succ) ∈ closure R)
    {Θ Ψ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hne : Θ ≠ Ψ)
    {R₀ R₁ : Set Z} (hR₀ : R₀ ∈ D.R) (hR₁ : R₁ ∈ D.R)
    (hcap₀ : cap.cuffDisc Θ ⊆ R₀) (hcap₁ : cap.cuffDisc Ψ ⊆ R₁)
    (h₀ : cap.emb (s 0) ∈ closure R₀) (h₁ : cap.emb (s (Fin.last k)) ∈ closure R₁)
    (hk : 3 * k + 3 ≤ r) : False := by
  classical
  let : ConnectedSpace π.S := π.connected
  let : T2Space π.S := π.isSurface.2.1
  have hnode {x : π.S} {R : Set π.S} (hx : x ∈ π.Γ.N)
      (hR : R ∈ π.Γ.regions) (hxR : x ∈ closure R) : x ∈ closure R \ R :=
    ⟨hxR, fun h => π.Γ.region_subset hR h (π.Γ.N_subset hx)⟩
  have hconnect (R : Set Z) (hR : R ∈ D.R) {x y : π.S} (hx : x ∈ π.Γ.N) (hy : y ∈ π.Γ.N)
      (hxR : cap.emb x ∈ closure R) (hyR : cap.emb y ∈ closure R) :
      ∃ u ∈ π.Γ.N, ∃ v ∈ π.Γ.N, (x = u ∨ RegionStep π.Γ x u) ∧
        (u = v ∨ CuffStep u v) ∧ (v = y ∨ RegionStep π.Γ v y) := by
    rcases hacc R hR with ⟨q, hq, _, h⟩ | ⟨c, hc, hi, _, h⟩ | ⟨C, hC, _, h⟩
    · exact ⟨x, hx, x, hx, Or.inl rfl, Or.inl rfl,
        Or.inr ⟨q, hq, hnode hx hq (h x hx hxR), hnode hy hq (h y hy hyR)⟩⟩
    · refine ⟨x, hx, x, hx, Or.inl rfl, Or.inl rfl, ?_⟩
      by_cases hh : x = y
      · exact Or.inl hh
      · obtain ⟨L, hL⟩ := hgaps c hc hi x (h x hx hxR) y (h y hy hyR) hh
        exact Or.inr (cofacial_of_cell π.isSurface (fun R hR => (hreg R hR).1) hi hL)
    · obtain ⟨u, hu, hu'⟩ := h x hx hxR
      obtain ⟨v, hv, hv'⟩ := h y hy hyR
      refine ⟨u, hu.1, v, hv.1, ?_, Or.inr ⟨C, hC, hu.2, hv.2⟩, ?_⟩
      · rcases hu' with he | ⟨q, hq, hxq, huq⟩
        · exact Or.inl he
        · exact Or.inr ⟨q, hq, hnode hx hq hxq, hnode hu.1 hq huq⟩
      · rcases hv' with he | ⟨q, hq, hyq, hvq⟩
        · exact Or.inl he.symm
        · exact Or.inr ⟨q, hq, hnode hv.1 hq hvq, hnode hy hq hyq⟩
  have hstart (U : Set π.S) (hU : U ∈ cuffs π.S) (R : Set Z) (hR : R ∈ D.R)
      (hcap : cap.cuffDisc U ⊆ R) {x : π.S} (hx : x ∈ π.Γ.N) (hxR : cap.emb x ∈ closure R) :
      ∃ y ∈ π.Γ.N ∩ U, x = y ∨ RegionStep π.Γ x y := by
    rcases hacc R hR with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨C, hC, hcap', h⟩
    · exact (h U hU hcap).elim
    · exact (h U hU hcap).elim
    · have he : C = U := by
        by_contra hh
        exact hcaps C U hC hU hh R hR ⟨hcap', hcap⟩
      obtain ⟨y, hy, he' | ⟨q, hq, hxq, hyq⟩⟩ := h x hx hxR
      · exact ⟨y, he ▸ hy, Or.inl he'⟩
      · exact ⟨y, he ▸ hy, Or.inr ⟨q, hq, hnode hx hq hxq, hnode hy.1 hq hyq⟩⟩
  have hrec (i : Fin k) :
      ∃ u ∈ π.Γ.N, ∃ v ∈ π.Γ.N, (s i.castSucc = u ∨ RegionStep π.Γ (s i.castSucc) u) ∧
        (u = v ∨ CuffStep u v) ∧ (v = s i.succ ∨ RegionStep π.Γ v (s i.succ)) := by
    obtain ⟨R, hR, hleft, hright⟩ := hstep i
    exact hconnect R hR (hs _) (hs _) hleft hright
  choose u hu v hv hsu huv hvs using hrec
  obtain ⟨x, hx, hx₀⟩ := hstart Θ hΘ R₀ hR₀ hcap₀ (hs _) h₀
  obtain ⟨y, hy, hy₁⟩ := hstart Ψ hΨ R₁ hR₁ hcap₁ (hs _) h₁
  let W := ((range s ∪ range u) ∪ range v) ∪ {x, y}
  have hsW (i : Fin (k + 1)) : s i ∈ W := Or.inl (Or.inl (Or.inl (mem_range_self i)))
  have huW (i : Fin k) : u i ∈ W := Or.inl (Or.inl (Or.inr (mem_range_self i)))
  have hvW (i : Fin k) : v i ∈ W := Or.inl (Or.inr (mem_range_self i))
  have hxW : x ∈ W := Or.inr (Or.inl rfl)
  have hyW : y ∈ W := Or.inr (Or.inr rfl)
  have hWN : W ⊆ π.Γ.N := union_subset
    (union_subset (union_subset (range_subset_iff.mpr hs) (range_subset_iff.mpr hu))
      (range_subset_iff.mpr hv)) (pair_subset hx.1 hy.1)
  have hcard {n : ℕ} (f : Fin n → π.S) : (range f).ncard ≤ n := by
    simpa only [image_univ, ncard_univ, Nat.card_fin] using
      (ncard_image_le (f := f) (finite_univ : (univ : Set (Fin n)).Finite))
  have hWcard : W.ncard ≤ r := by
    have hsum := ncard_union_le (range s ∪ range u ∪ range v) ({x, y} : Set π.S)
    have hsum' := ncard_union_le (range s ∪ range u) (range v)
    have hsum'' := ncard_union_le (range s) (range u)
    have hsN := hcard s
    have huN := hcard u
    have hvN := hcard v
    have hp := ncard_insert_le x ({y} : Set π.S)
    rw [ncard_singleton] at hp
    change (((range s ∪ range u) ∪ range v) ∪ {x, y}).ncard ≤ r
    omega
  let P := fun i j => i ∈ W ∧ j ∈ W ∧ (RegionStep π.Γ i j ∨ CuffStep i j)
  have hlink {i j : π.S} (hi : i ∈ W) (hj : j ∈ W)
      (he : i = j ∨ RegionStep π.Γ i j ∨ CuffStep i j) : Relation.ReflTransGen P i j :=
    he.elim (fun h => h ▸ .refl) (fun h => .single ⟨hi, hj, h⟩)
  have hslink (i : Fin k) : Relation.ReflTransGen P (s i.castSucc) (s i.succ) :=
    (hlink (hsW _) (huW _) ((hsu i).imp_right Or.inl)).trans
      ((hlink (huW _) (hvW _) ((huv i).imp_right Or.inr)).trans
        (hlink (hvW _) (hsW _) ((hvs i).imp_right Or.inl)))
  have hwalk (j : ℕ) (hj : j ≤ k) :
      Relation.ReflTransGen P (s 0) (s ⟨j, by omega⟩) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      let i : Fin k := ⟨j, by omega⟩
      exact (ih (by omega)).trans (hslink i)
  have hw₀ : Relation.ReflTransGen P x (s 0) := by
    refine hlink hxW (hsW _) ?_
    rcases hx₀ with h | ⟨q, hq, hu, hv⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨q, hq, hv, hu⟩)
  have hw₁ : Relation.ReflTransGen P (s (Fin.last k)) y :=
    hlink (hsW _) hyW (hy₁.imp_right Or.inl)
  exact no_short_region_or_cuff_walk hT π htrue hw hred hreg hWN hWcard hΘ hΨ hne hx.2 hy.2 hxW
    (hw₀.trans ((hwalk k le_rfl).trans hw₁))

end Paper2.ExtDT2014
