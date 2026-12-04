module

public import Paper2.ExtDT2014.CappedCircuitDiscs
import GraphMinor.Surface.PushOff

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.Surface

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]

/-- Push a curve off one disc while keeping its extra contacts with the
disc's boundary fixed. The closed trace `Q` contains the part of the curve
inside the disc away from the marked nodes. -/
theorem exists_push_off_disc_preserving_contacts (hZ : IsClosedSurface Z)
    {D F L N P Q : Set Z} {u v : Z} (hD : IsClosedDisc D) (hF : IsClosed F)
    (hL : IsLineWithEnds L u v) (hLb : L ⊆ discBd D)
    (hN : N.Finite) (hu : u ∈ N) (hv : v ∈ N) (hP : IsClosed P)
    (hPL : (P ∪ N) ∩ D ⊆ L)
    (hQ : IsClosed Q) (hFQ : F ∩ D ⊆ Q ∪ N) (hQL : Q ∩ L ⊆ {u, v}) :
    ∃ e : Z ≃ₜ Z, EqOn e id (P ∪ N) ∧ (e '' F) ∩ D ⊆ N := by
  let : CompactSpace Z := hZ.1
  let S := (N ∩ D) \ ({u, v} : Set Z)
  have hSfin : S.Finite := hN.subset (sdiff_subset.trans inter_subset_left)
  have hSQ : S ⊆ Qᶜ := fun x hx hxQ => hx.2 (hQL ⟨hxQ, hPL ⟨Or.inr hx.1.1, hx.1.2⟩⟩)
  obtain ⟨O, hO, hSO, hOQ⟩ := normal_exists_closure_subset hSfin.isClosed hQ.isOpen_compl hSQ
  let J := F ∩ closure O
  have hj (x : Z) (hx : x ∈ J) (hxD : x ∈ D) : x ∈ N :=
    (hFQ ⟨hx.1, hxD⟩).resolve_left (hOQ hx.2)
  have hYP : ((P ∪ N) ∪ J) ∩ D ⊆ L := by
    rintro x ⟨hx | hx, hxD⟩
    · exact hPL ⟨hx, hxD⟩
    · exact hPL ⟨Or.inr (hj x hx hxD), hxD⟩
  have hFL : (F \ O) ∩ L ⊆ ({u, v} : Set Z) := by
    rintro x ⟨hx, hxL⟩
    have hxD := discBd_subset D (hLb hxL)
    rcases hFQ ⟨hx.1, hxD⟩ with hxQ | hxN
    · exact hQL ⟨hxQ, hxL⟩
    · by_contra hen
      exact hx.2 (hSO ⟨⟨hxN, hxD⟩, hen⟩)
  obtain ⟨e, hfix, hoff⟩ := push_disc hZ.2.2 hD hL (hLb.trans (discBd_subset _))
    (Or.inl ⟨hLb, hYP⟩) (hLb hL.left_mem) (hLb hL.right_mem)
    ((hP.union hN.isClosed).union (hF.inter isClosed_closure))
    (Or.inl (Or.inr hu)) (Or.inl (Or.inr hv)) (hF.sdiff hO) hFL
  refine ⟨e, fun x hx => hfix x (Or.inl hx), ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, hxD⟩
  by_cases hxO : x ∈ O
  · have hxJ : x ∈ J := ⟨hx, subset_closure hxO⟩
    rw [hfix x (Or.inr hxJ)] at hxD ⊢
    exact hj x hxJ hxD
  · exact pair_subset hu hv (hoff ⟨mem_image_of_mem _ ⟨hx, hxO⟩, hxD⟩)

omit [T2Space Z] in
private theorem image_inter_eq_of_fixed {B F : Set Z} {e : Z ≃ₜ Z} (he : EqOn e id B) :
    (e '' F) ∩ B = F ∩ B := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hx⟩
    exact ⟨(e.injective (hxy.trans (he hx).symm)) ▸ hy, hx⟩
  · exact fun hx => ⟨⟨x, hx.1, he hx.2⟩, hx.2⟩

/-- Push a curve off a finite family of cell discs. Each move fixes the
other discs pointwise, so their intersections with the curve are unchanged
until their own move. -/
theorem exists_push_off_cell_discs {ι : Type} (hZ : IsClosedSurface Z)
    (s : Finset ι) (D L Q : ι → Set Z) (u v : ι → Z) {F N P : Set Z}
    (hF : IsClosed F) (hN : N.Finite) (hP : IsClosed P)
    (hD : ∀ i ∈ s, IsClosedDisc (D i))
    (hL : ∀ i ∈ s, IsLineWithEnds (L i) (u i) (v i) ∧ L i ⊆ discBd (D i))
    (hends : ∀ i ∈ s, u i ∈ N ∧ v i ∈ N)
    (hPL : ∀ i ∈ s, (P ∪ N) ∩ D i ⊆ L i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D i ∩ D j ⊆ N)
    (hQ : ∀ i ∈ s, IsClosed (Q i) ∧ F ∩ D i ⊆ Q i ∪ N ∧ Q i ∩ L i ⊆ {u i, v i}) :
    ∃ e : Z ≃ₜ Z, EqOn e id (P ∪ N) ∧ ∀ i ∈ s, (e '' F) ∩ D i ⊆ N := by
  classical
  induction s using Finset.induction_on generalizing F P with
  | empty => exact ⟨Homeomorph.refl _, fun _ _ => rfl, by simp⟩
  | insert i s hi ih =>
    have hi' : i ∈ insert i s := Finset.mem_insert_self i s
    have hs' : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    let P' := P ∪ ⋃ j ∈ (s : Set ι), D j
    have hp' : IsClosed P' := hP.union
      (s.finite_toSet.isClosed_biUnion fun j hj => (hD j (hs' j hj)).isClosed)
    have hp'L : (P' ∪ N) ∩ D i ⊆ L i := by
      rintro x ⟨(hx | hx) | hx, hxi⟩
      · exact hPL i hi' ⟨Or.inl hx, hxi⟩
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        exact hPL i hi' ⟨Or.inr (hpair i hi' j (hs' j hj) (fun h => hi (h.symm ▸ hj)) ⟨hxi, hxj⟩), hxi⟩
      · exact hPL i hi' ⟨Or.inr hx, hxi⟩
    obtain ⟨e, hfix, he⟩ := exists_push_off_disc_preserving_contacts hZ (hD i hi') hF
      (hL i hi').1 (hL i hi').2 hN (hends i hi').1 (hends i hi').2 hp' hp'L
      (hQ i hi').1 (hQ i hi').2.1 (hQ i hi').2.2
    have heq (j : ι) (hj : j ∈ s) : (e '' F) ∩ D j = F ∩ D j :=
      image_inter_eq_of_fixed (fun x hx => hfix (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hj, hx⟩))))
    have hpDL (j : ι) (hj : j ∈ s) : ((P ∪ D i) ∪ N) ∩ D j ⊆ L j := by
      rintro x ⟨(hx | hx) | hx, hxj⟩
      · exact hPL j (hs' j hj) ⟨Or.inl hx, hxj⟩
      · exact hPL j (hs' j hj) ⟨Or.inr (hpair i hi' j (hs' j hj) (fun h => hi (h.symm ▸ hj)) ⟨hx, hxj⟩), hxj⟩
      · exact hPL j (hs' j hj) ⟨Or.inr hx, hxj⟩
    obtain ⟨f, hf, hfd⟩ := ih (F := e '' F) (P := P ∪ D i)
      (e.isClosed_image.mpr hF) (hP.union (hD i hi').isClosed)
      (fun j hj => hD j (hs' j hj)) (fun j hj => hL j (hs' j hj)) (fun j hj => hends j (hs' j hj))
      hpDL (fun j hj k hk => hpair j (hs' j hj) k (hs' k hk))
      (fun j hj => ⟨(hQ j (hs' j hj)).1, heq j hj ▸ (hQ j (hs' j hj)).2.1, (hQ j (hs' j hj)).2.2⟩)
    refine ⟨e.trans f, ?_, ?_⟩
    · rintro x (hx | hx)
      · exact (congrArg f (hfix (Or.inl (Or.inl hx)))).trans (hf (Or.inl (Or.inl hx)))
      · exact (congrArg f (hfix (Or.inr hx))).trans (hf (Or.inr hx))
    · intro j hj
      rw [show (⇑(e.trans f)) = f ∘ e from rfl, image_comp]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [image_inter_eq_of_fixed (fun x hx => hf (Or.inl (Or.inr hx)))]
        exact he
      · exact hfd j hj

end Paper2.ExtDT2014
