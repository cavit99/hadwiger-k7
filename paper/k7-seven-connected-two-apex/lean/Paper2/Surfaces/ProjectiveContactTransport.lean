module

public import Paper2.Surfaces.ProjectiveCircleMatching
public import Paper2.Surfaces.ProjectiveContactSource
import GraphMinor.Surface.DiscMatch
import GraphMinor.Surface.PlaneDisc
import GraphMinor.GM12.Section4MarkedDiscMatch
import GraphMinor.GM12.Section4DiscEnlargement

/-! Matching prescribed projective root and edge discs. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Topology

private theorem image_disjoint_of_image_eq {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ S) {A B C : Set S} (h : e '' B = C) (hd : Disjoint A B) :
    Disjoint (e '' A) C := by
  rw [← h]
  exact (disjoint_image_iff e.injective).mpr hd

private theorem image_eq_of_fixes {S : Type*} (f : S → S) (A : Set S)
    (h : ∀ x ∈ A, f x = x) : f '' A = A :=
  (image_congr h).trans (image_id' _)

private theorem disc_image {S : Type*} [TopologicalSpace S] (f : S ≃ₜ S)
    {A : Set S} (h : IsClosedDisc A) :
    IsClosedDisc (f '' A) ∧ discBd (f '' A) = f '' discBd A :=
  h.image f.continuous.continuousOn f.symm.continuous.continuousOn (fun x _ => f.symm_apply_apply x)

private theorem exists_root_disc_match
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {A B P Q : Set S} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (hP : P.Finite) (hQ : Q.Finite) (hp : P ⊆ discBd A) (hq : Q ⊆ discBd B)
    (hCard : P.ncard = Q.ncard) :
    ∃ f : S ≃ₜ S, f '' A = B ∧ f '' P = Q := by
  obtain ⟨f,hf,_⟩ := Surface.exists_disc_match hS
    (fun _ : Empty => (∅ : Set S)) (fun x => x.elim) (fun {x} => x.elim)
    hA hB (by simp) (by simp)
  have hfbd : f '' discBd A = discBd B := by
    have h := (disc_image f hA).2
    rw [hf] at h
    exact h.symm
  have hfp : f '' P ⊆ discBd B := hfbd ▸ image_mono hp
  obtain ⟨p⟩ := hB.isOArc_discBd
  let ψ (z : Circle) : S := (p z).val
  have hψ : Function.Injective ψ := fun x y h => p.injective (Subtype.ext h)
  have hRange : range ψ = discBd B := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (p z).property
    · intro hx
      exact ⟨p.symm ⟨x,hx⟩,congrArg Subtype.val (p.apply_symm_apply _)⟩
  let U := ψ ⁻¹' (f '' P)
  let W := ψ ⁻¹' Q
  have hUP : ψ '' U = f '' P := image_preimage_eq_of_subset (hRange.symm ▸ hfp)
  have hWQ : ψ '' W = Q := image_preimage_eq_of_subset (hRange.symm ▸ hq)
  have hCardUW : U.ncard = W.ncard := by
    rw [← ncard_image_of_injective U hψ,← ncard_image_of_injective W hψ,hUP,hWQ,
      ncard_image_of_injective _ f.injective,hCard]
  obtain ⟨g,hg,hUW⟩ := exists_orientation_preserving_circle_match
    ((hP.image f).preimage hψ.injOn) (hQ.preimage hψ.injOn) hCardUW
  obtain ⟨E,hE,hBE,_⟩ := GM12.exists_disc_enlargement_avoiding hS hB isClosed_empty (by simp)
  obtain ⟨k,hk,hψK,_⟩ := Surface.exists_boundary_twist
    (fun x => (hS.2.2 x).isManifoldPoint) hB hE hBE p hg
  have hComp : (k : S → S) ∘ ψ = ψ ∘ g := funext hψK
  refine ⟨f.trans k,?_,?_⟩
  · change (k ∘ f) '' A = B
    rw [image_comp,hf,hk]
  · change (k ∘ f) '' P = Q
    rw [image_comp,← hUP,← image_comp,hComp,image_comp,hUW,hWQ]

/-- Move a finite family of marked discs while fixing a further disjoint
disc pointwise. -/
private theorem exists_marked_site_match_fixing_root
    {S ι : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [Finite ι]
    (hS : IsClosedSurface S) {R : Set S} (hR : IsClosedDisc R) (A B : ι → Set S)
    (hA : ∀ i, IsClosedDisc (A i)) (hB : ∀ i, IsClosedDisc (B i))
    (hAA : Pairwise fun i j => Disjoint (A i) (A j))
    (hBB : Pairwise fun i j => Disjoint (B i) (B j))
    (hAR : ∀ i, Disjoint (A i) R) (hBR : ∀ i, Disjoint (B i) R)
    (a b a' b' : ι → S) (ha : ∀ i, a i ∈ discBd (A i)) (hb : ∀ i, b i ∈ discBd (A i))
    (hab : ∀ i, a i ≠ b i) (ha' : ∀ i, a' i ∈ discBd (B i)) (hb' : ∀ i, b' i ∈ discBd (B i))
    (hab' : ∀ i, a' i ≠ b' i) :
    ∃ f : S ≃ₜ S, (∀ x ∈ R, f x = x) ∧ ∀ i, f '' A i = B i ∧ f (a i) = a' i ∧ f (b i) = b' i := by
  classical
  have step : ∀ F : Set ι, F.Finite → ∃ f : S ≃ₜ S,
      (∀ x ∈ R, f x = x) ∧ ∀ i ∈ F, f '' A i = B i ∧ f (a i) = a' i ∧ f (b i) = b' i := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨Homeomorph.refl _,fun _ _ => rfl,by simp⟩
    | @insert i F hi hF ih =>
      obtain ⟨f,hfR,hf⟩ := ih
      let P : Option F → Set S := fun j => j.elim R (fun j => B j.val)
      have hP : ∀ j, IsClosedDisc (P j) := fun j => by cases j with
        | none => exact hR
        | some j => exact hB j.val
      have hPP : Pairwise fun j k => Disjoint (P j) (P k) := by
        rintro (_ | j) (_ | k) h
        · exact (h rfl).elim
        · exact (hBR k.val).symm
        · exact hBR j.val
        · exact hBB (fun he => h (congrArg some (Subtype.ext he)))
      have hAP : Disjoint (f '' A i) (⋃ j, P j) := by
        rw [disjoint_iUnion_right]
        rintro (_ | j)
        · exact image_disjoint_of_image_eq f (image_eq_of_fixes f R hfR) (hAR i)
        · exact image_disjoint_of_image_eq f (hf j.val j.property).1
            (hAA (fun h => hi (h ▸ j.property)))
      have hBP : Disjoint (B i) (⋃ j, P j) := by
        rw [disjoint_iUnion_right]
        rintro (_ | j)
        · exact hBR i
        · exact hBB (fun h => hi (h ▸ j.property))
      let : Finite F := hF
      have hIm := disc_image f (hA i)
      obtain ⟨g,hg,hga,hgb,hgfix⟩ := GM12.exists_marked_disc_match_fixing_discs hS P hP hPP
        hIm.1 (hB i) hAP hBP
        (hIm.2 ▸ mem_image_of_mem f (ha i)) (hIm.2 ▸ mem_image_of_mem f (hb i))
        (f.injective.ne (hab i)) (ha' i) (hb' i) (hab' i)
      refine ⟨f.trans g,fun x hx => ?_,?_⟩
      · change g (f x) = x
        rw [hfR x hx]
        exact hgfix none x hx
      · intro j hj
        rcases hj with rfl | hj
        · exact ⟨(image_comp g f _).trans hg,hga,hgb⟩
        · obtain ⟨hjB,hja,hjb⟩ := hf j hj
          have hgj : ∀ x ∈ B j, g x = x := fun x hx => hgfix (some ⟨j,hj⟩) x hx
          refine ⟨?_,?_,?_⟩
          · change (g ∘ f) '' A j = B j
            rw [image_comp,hjB,image_eq_of_fixes _ _ hgj]
          · change g (f (a j)) = a' j
            rw [hja]
            exact hgj _ (discBd_subset _ (ha' j))
          · change g (f (b j)) = b' j
            rw [hjb]
            exact hgj _ (discBd_subset _ (hb' j))
  obtain ⟨f,hfR,hf⟩ := step univ (toFinite _)
  exact ⟨f,hfR,fun i => hf i (mem_univ i)⟩

private theorem eleven_disc_union {X : Type*} (R : Set X) (B : Fin 10 → Set X) :
    (⋃ i : Fin 11, Fin.cases R B i) = R ∪ ⋃ e, B e := by
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    cases j using Fin.cases with
    | zero => exact Or.inl hj
    | succ j => exact Or.inr (mem_iUnion_of_mem j hj)
  · rintro (hz | hz)
    · exact mem_iUnion_of_mem 0 hz
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion_of_mem j.succ hj

/-- The projective surface always permits the contact prescription of
five distinct roots on one disc and the ten clique edges on disjoint
two-contact discs. Moving the root disc determines the permutation
of the ten remaining discs and which labels to match on each. -/
theorem projective_rooted_five_contacts_feasible
    {R : Set SurfaceKind.projective.Space} {B : Fin 10 → Set SurfaceKind.projective.Space}
    {root : Fin 5 → SurfaceKind.projective.Space} {p q : Fin 10 → SurfaceKind.projective.Space}
    (hR : IsClosedDisc R) (hRoot : Function.Injective root) (hRootBd : ∀ v, root v ∈ discBd R)
    (hB : ∀ i, IsClosedDisc (B i) ∧ p i ≠ q i ∧ {p i,q i} ⊆ discBd (B i))
    (hBR : ∀ i, Disjoint R (B i)) (hBB : Pairwise fun i j => Disjoint (B i) (B j)) :
    GM12.IsTopologicallyFeasible (Fin.cases R B) (rootedFiveContact root p q) := by
  classical
  have : ConnectedSpace SurfaceKind.projective.Space := by
    change ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide))
    infer_instance
  let hS := ProjectiveCharts.projective_isClosedSurface
  obtain ⟨R₀,A,root₀,a,b,hR₀,hA,hAR₀,hAA,hRoot₀,hRootBd₀,hSrc⟩ :=
    exists_projective_rooted_five_contact_source
  obtain ⟨f,hfR,hfRoot⟩ := exists_root_disc_match hS hR₀ hR (finite_range root₀)
    (finite_range root) (by rintro _ ⟨i,rfl⟩; exact hRootBd₀ i)
    (by rintro _ ⟨i,rfl⟩; exact hRootBd i)
    (by rw [ncard_range_of_injective hRoot₀,ncard_range_of_injective hRoot])
  have hRootChoice (i : Fin 5) : ∃ j, root j = f (root₀ i) :=
    (show f (root₀ i) ∈ range root from hfRoot ▸ mem_image_of_mem f (mem_range_self i))
  choose σ hσ using hRootChoice
  have hσi : Function.Injective σ := fun i j he => hRoot₀ (f.injective
    ((hσ i).symm.trans ((congrArg root he).trans (hσ j))))
  let w := Equiv.ofBijective σ ⟨hσi,Finite.surjective_of_injective hσi⟩
  have hEnds (i : Fin 10) : rootedFiveLower i ≠ rootedFiveUpper i :=
    (show ∀ i, rootedFiveLower i ≠ rootedFiveUpper i by decide) i
  choose π hπ using fun i => rootedFive_pair_present (w.injective.ne (hEnds i))
  have hπi : Function.Injective π := by
    intro i j he
    have hPair := (hπ i).symm.trans ((congrArg
      (fun t => s(rootedFiveLower t,rootedFiveUpper t)) he).trans (hπ j))
    exact (show ∀ i j, s(rootedFiveLower i,rootedFiveUpper i) =
      s(rootedFiveLower j,rootedFiveUpper j) → i = j by decide)
      i j (Sym2.map.injective w.injective hPair)
  let e := Equiv.ofBijective π ⟨hπi,Finite.surjective_of_injective hπi⟩
  let flip (i : Fin 10) (c : Bool) : Bool :=
    if rootedFiveLower (e i) = w (rootedFiveLower i) then c else !c
  have hFlip (i : Fin 10) (c : Bool) : flip i (flip i c) = c := by
    by_cases h : rootedFiveLower (e i) = w (rootedFiveLower i) <;> simp [flip,h]
  let owner (i : Fin 10) (c : Bool) := if c then rootedFiveLower i else rootedFiveUpper i
  have hOwner (i : Fin 10) (c : Bool) : w (owner i c) = owner (e i) (flip i c) := by
    have he : s(rootedFiveLower (e i),rootedFiveUpper (e i)) =
        s(w (rootedFiveLower i),w (rootedFiveUpper i)) := hπ i
    rcases Sym2.eq_iff.mp he with ⟨hL,hU⟩ | ⟨hL,hU⟩
    · cases c
      · simpa [flip,owner,hL] using hU.symm
      · simp [flip,owner,hL]
    · have hn : rootedFiveLower (e i) ≠ w (rootedFiveLower i) :=
        fun he => hEnds i (w.injective (he.symm.trans hL))
      cases c
      · simpa [flip,owner,hn] using hL.symm
      · simpa [flip,owner,hn] using hU.symm
  let point (i : Fin 10) (c : Bool) := if c then p i else q i
  have hBd (i : Fin 10) (c : Bool) : point i c ∈ discBd (B i) := by
    cases c
    · exact (hB i).2.2 (Or.inr rfl)
    · exact (hB i).2.2 (Or.inl rfl)
  have hEnds' (i : Fin 10) : point (e i) (flip i true) ≠ point (e i) (flip i false) := by
    by_cases h : rootedFiveLower (e i) = w (rootedFiveLower i)
    · simpa [point,flip,h] using (hB (e i)).2.1
    · simpa [point,flip,h] using (hB (e i)).2.1.symm
  have hImageDisc (i : Fin 10) := disc_image f (hA i).1
  obtain ⟨g,hgR,hg⟩ := exists_marked_site_match_fixing_root hS hR
    (fun i => f '' A i) (B ∘ e) (fun i => (hImageDisc i).1) (fun i => (hB (e i)).1)
    (fun i j hij => (disjoint_image_iff f.injective).mpr (hAA hij))
    (fun _ _ hij => hBB (e.injective.ne hij))
    (fun i => image_disjoint_of_image_eq f hfR (hAR₀ i).symm) (fun i => (hBR (e i)).symm)
    (f ∘ a) (f ∘ b) (fun i => point (e i) (flip i true)) (fun i => point (e i) (flip i false))
    (fun i => (hImageDisc i).2 ▸ mem_image_of_mem f ((hA i).2.2 (Or.inl rfl)))
    (fun i => (hImageDisc i).2 ▸ mem_image_of_mem f ((hA i).2.2 (Or.inr rfl)))
    (fun i => f.injective.ne (hA i).2.1)
    (fun i => hBd _ _) (fun i => hBd _ _) hEnds'
  let k := f.trans g
  have hkRoot (i : Fin 5) : k (root₀ i) = root (w i) := by
    change g (f (root₀ i)) = root (σ i)
    rw [← hσ i]
    exact hgR _ (discBd_subset _ (hRootBd _))
  have hkPort (i : Fin 10) (c : Bool) :
      k (if c then a i else b i) = point (e i) (flip i c) := by
    cases c
    · exact (hg i).2.2
    · exact (hg i).2.1
  have hSiteUnion : (⋃ i, B (e i)) = ⋃ i, B i := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion_of_mem (e i) hi
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion_of_mem (e.symm i) (by simpa only [Equiv.apply_symm_apply] using hi)
  have hUnion : k '' (⋃ i : Fin 11, Fin.cases R₀ A i) = ⋃ i : Fin 11, Fin.cases R B i := by
    rw [eleven_disc_union,eleven_disc_union,image_union,image_iUnion]
    have hkR : k '' R₀ = R := by
      change (g ∘ f) '' R₀ = R
      rw [image_comp,hfR,image_eq_of_fixes _ _ hgR]
    have hkE (i : Fin 10) : k '' A i = B (e i) := by
      change (g ∘ f) '' A i = _
      rw [image_comp]
      exact (hg i).1
    simp_rw [hkR,hkE,hSiteUnion]
  have hkClass (v : Fin 5) :
      k '' rootedFiveContact root₀ a b v = rootedFiveContact root p q (w v) := by
    simp only [rootedFiveContact,image_union,image_singleton,hkRoot]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨⟨i,c⟩,hc,rfl⟩,rfl⟩
      exact ⟨(e i,flip i c),(hOwner i c).symm.trans (congrArg w hc),(hkPort i c).symm⟩
    · rintro ⟨⟨j,c⟩,hc,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      let d := flip i c
      have hCd : flip i d = c := hFlip i c
      refine ⟨(if d then a i else b i),⟨(i,d),?_,rfl⟩,?_⟩
      · apply w.injective
        rw [hOwner,hCd]
        exact hc
      · exact (hkPort i d).trans (congrArg (point (e i)) hCd)
  obtain ⟨D,hD,hDD,hContacts⟩ := hSrc
  refine ⟨fun i => k '' D (w.symm i),fun i => (disc_image k (hD (w.symm i))).1,
    fun i j hij => (disjoint_image_iff k.injective).mpr (hDD _ _ (w.symm.injective.ne hij)),?_⟩
  intro i
  rw [← hUnion,← Set.image_inter k.injective,hContacts,hkClass,Equiv.apply_symm_apply]

end Paper2.Surfaces
