module

public import Paper2.HighTangle.MixedSupportCover
public import Paper2.HighTangle.MixedSupportConnectivity
public import Paper2.HighTangle.MixedSupportRepresentatives
public import Paper2.HighTangle.PlanarMinor

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W}

/-- Four pairwise noncofacial singleton or edge supports seeing the same
triple force a K₇ minor. Contraction keeps the two ends of every edge
support in the branch set of that support. -/
theorem k7_minor_of_four_noncofacial_mixed_triple_supports [Finite W]
    (fmw : FMW2013_9) (d : PlaneEmbedding B univ) (hc : IsKConnected 3 B) (hi : NoNontrivialThreeCut B)
    (S : Fin 4 → Set W) (hS : ∀ i, (B.induce (S i)).Connected)
    (hs : ∀ i, (S i).ncard ≤ 2) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (apart : ∀ q ∈ d.faces, ∀ i j : Fin 4, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j,
      d.pt a ∈ frontier q → d.pt b ∉ frontier q)
    (hReg : ∀ i, (S i).ncard = 2 → ∀ a ∈ S i, ∀ b, B.Adj a b → degree B b ≠ 3)
    (M : MinorModel B G) (anchor : W → V) (ha : ∀ v, anchor v ∈ M.bag v)
    (root : Fin 3 ↪ V) (R : Fin 2 → Set V)
    (hR : ∀ i, (G.induce (R i)).Connected) (hRd : Pairwise fun i j => Disjoint (R i) (R j))
    (hrootR : ∀ i j, root i ∉ R j) (hRM : ∀ i v, Disjoint (R i) (M.bag v))
    (hrootM : ∀ i v, root i ∉ M.bag v) (hRcontact : ∀ i j, ∃ v ∈ R j, G.Adj (root i) v)
    (hContact : ∀ i j, ∃ v ∈ S j, G.Adj (root i) (anchor v)) : HasK7Minor G := by
  classical
  let U : Set W := ⋃ i, S i
  let Z := Fin 4 ⊕ ↥(Uᶜ : Set W)
  let x : Fin 4 ↪ Z := ⟨Sum.inl, Sum.inl_injective⟩
  let p (v : W) : Z := if h : v ∈ U then Sum.inl (mem_iUnion.1 h).choose else Sum.inr ⟨v, h⟩
  have onSupport {i : Fin 4} {v : W} (hv : v ∈ S i) : p v = x i := by
    have hm : v ∈ U := mem_iUnion.2 ⟨i, hv⟩
    have he : (mem_iUnion.1 hm).choose = i := by
      by_contra hn
      exact Set.disjoint_left.1 (hdis hn) (mem_iUnion.1 hm).choose_spec hv
    dsimp only [p, x]
    rw [dite_eq_left hm, he]
    rfl
  have outside (v : ↥(Uᶜ : Set W)) : p v.val = Sum.inr v := by
    dsimp only [p]
    rw [dite_eq_right v.2]
  have markedFibre (i : Fin 4) : p ⁻¹' ({x i} : Set Z) = S i := by
    ext v
    constructor
    · intro h
      have hx : p v = x i := h
      by_cases hm : v ∈ U
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact x.injective ((onSupport hj).symm.trans hx) ▸ hj
      · exact (Sum.inr_ne_inl ((outside ⟨v, hm⟩).symm.trans hx)).elim
    · exact onSupport
  have outerFibre (v : ↥(Uᶜ : Set W)) : p ⁻¹' ({Sum.inr v} : Set Z) = {v.val} := by
    ext y
    constructor
    · intro h
      have he : p y = Sum.inr v := h
      by_cases hm : y ∈ U
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact (Sum.inl_ne_inr ((onSupport hj).symm.trans he)).elim
      · exact congrArg Subtype.val (Sum.inr_injective ((outside ⟨y, hm⟩).symm.trans he))
    · rintro rfl
      exact outside v
  have hp : Function.Surjective p := by
    rintro (i | v)
    · obtain ⟨v⟩ := (hS i).nonempty
      exact ⟨v.val, onSupport v.2⟩
    · exact ⟨v.val, outside v⟩
  have hsmall : ∀ j, (p ⁻¹' ({j} : Set Z)).ncard ≤ 2 := by
    rintro (i | v)
    · change (p ⁻¹' ({x i} : Set Z)).ncard ≤ 2
      rw [markedFibre]
      exact hs i
    · rw [outerFibre, ncard_singleton]
      decide
  have hconn : ∀ j, (B.induce (p ⁻¹' ({j} : Set Z))).Connected := by
    rintro (i | v)
    · change (B.induce (p ⁻¹' ({x i} : Set Z))).Connected
      rw [markedFibre]
      exact hS i
    · rw [outerFibre, connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨v.val, rfl⟩⟩⟩
  have marked (j : Z) (h : (p ⁻¹' ({j} : Set Z)).ncard = 2) : ∃ i, x i = j := by
    cases j with
    | inl i => exact ⟨i, rfl⟩
    | inr v => rw [outerFibre, ncard_singleton] at h; contradiction
  have reg (j : Z) (h : (p ⁻¹' ({j} : Set Z)).ncard = 2) (v : W)
      (hv : v ∈ p ⁻¹' ({j} : Set Z)) (w : W) (e : B.Adj v w) : degree B w ≠ 3 := by
    obtain ⟨i, rfl⟩ := marked j h
    rw [markedFibre] at hv h
    exact hReg i h v hv w e
  have hCross (a b : W) (e : B.Adj a b) (hn : p a ≠ p b) :
      (p ⁻¹' ({p a} : Set Z)).ncard = 1 ∨ (p ⁻¹' ({p b} : Set Z)).ncard = 1 := by
    by_contra h
    have ca := hsmall (p a)
    have cb := hsmall (p b)
    have la : 0 < (p ⁻¹' ({p a} : Set Z)).ncard := (ncard_pos (toFinite _)).2 ⟨a, rfl⟩
    have lb : 0 < (p ⁻¹' ({p b} : Set Z)).ncard := (ncard_pos (toFinite _)).2 ⟨b, rfl⟩
    obtain ⟨i, ei⟩ := marked (p a) (by push Not at h; omega)
    obtain ⟨j, ej⟩ := marked (p b) (by push Not at h; omega)
    have hij : i ≠ j := fun h => hn (ei.symm.trans (h ▸ ej))
    obtain ⟨q, hq, _, _, hline, _⟩ := d.edge_faces (mem_univ _) (mem_univ _) e
    have L : GraphMinor.Surface.IsLineWithEnds (d.line a b) (d.pt a) (d.pt b) := d.isLine a (mem_univ _) b (mem_univ _) e
    obtain ⟨f, e₀, e₁⟩ := L
    exact apart q hq i j hij a (markedFibre i ▸ (show a ∈ p ⁻¹' ({x i} : Set Z) from ei.symm))
      b (markedFibre j ▸ (show b ∈ p ⁻¹' ({x j} : Set Z) from ej.symm))
      (hline (e₀ ▸ (f 0).2)) (hline (e₁ ▸ (f 1).2))
  have noCut (j k : Z) (hn : j ≠ k) (hj : (p ⁻¹' ({j} : Set Z)).ncard = 2)
      (hk : (p ⁻¹' ({k} : Set Z)).ncard = 2) : (delete B (p ⁻¹' ({j, k} : Set Z))).Connected := by
    obtain ⟨i, rfl⟩ := marked j hj
    obtain ⟨l, rfl⟩ := marked k hk
    have hil : i ≠ l := fun h => hn (congrArg x h)
    rw [markedFibre] at hj hk
    obtain ⟨u, v, huv, hUV⟩ := ncard_eq_two.1 hj
    obtain ⟨a, b, hab, hAB⟩ := ncard_eq_two.1 hk
    have hOuter : p ⁻¹' ({x i, x l} : Set Z) = ({u, v} : Set W) ∪ {a, b} := by
      change (p ⁻¹' ({x i} : Set Z)) ∪ (p ⁻¹' ({x l} : Set Z)) = _
      rw [markedFibre, markedFibre, hUV, hAB]
    have hn' : ((({u, v} : Set W) ∪ {a, b})ᶜ : Set W).Nonempty := by
      have hcnt : ({i, l} : Set (Fin 4)).ncard < (univ : Set (Fin 4)).ncard := by
        rw [ncard_pair hil, ncard_univ, Nat.card_fin]
        decide
      obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_ncard_lt_ncard hcnt
      obtain ⟨w⟩ := (hS k).nonempty
      have wp := (onSupport w.2)
      refine ⟨w.val, ?_⟩
      change w.val ∉ ({u, v} : Set W) ∪ {a, b}
      rw [← hOuter]
      intro h
      have hh : p w.val ∈ ({x i, x l} : Set Z) := h
      rw [wp] at hh
      exact hk (hh.imp (fun e => x.injective e) (fun e => x.injective e))
    rw [hOuter]
    exact connected_after_deleting_noncofacial_pairs d hc huv hab
      (fun q hq y hy z hz => apart q hq i l hil y (hUV.symm ▸ hy) z (hAB.symm ▸ hz)) hn'
  have hord : 3 < order Z := by
    have he := Nat.card_le_card_of_injective x x.injective
    rw [Nat.card_fin] at he
    exact he
  have hcZ := three_connected_quotient_of_disjoint_edges hc hi p hp hord hsmall
    (fun j hj v hv w e => by have := minDegree_of_connected hc w; have := reg j hj v hv w e.symm; omega) noCut
  obtain ⟨D, b, hqG, hconn', hUnique, hFaces⟩ := delete_parallel_support_representatives d hc hi p hsmall hconn
    (fun v hv w e => reg (p v) hv v rfl w e) hCross
  let H := B.deleteEdges (D : Set (Sym2 W))
  obtain ⟨P⟩ := planar_connected_quotient_transport b p hp hconn'
  let φ : PlaneEmbedding (quotientGraph B p) univ := hqG ▸ P.drawing
  have transport {H₁ H₂ : SimpleGraph Z} (h : H₁ = H₂) (b' : PlaneEmbedding H₁ univ) :
      (h ▸ b' : PlaneEmbedding H₂ univ).faces = b'.faces ∧
        (∀ v, (h ▸ b' : PlaneEmbedding H₂ univ).pt v = b'.pt v) := by
    subst H₂
    exact ⟨rfl, fun _ => rfl⟩
  have exactFaces (q : Set ℂ) (hq : q ∈ φ.faces) : ∃ f ∈ d.faces, ∀ i,
      φ.pt (x i) ∈ frontier q → ∃ v, p v = x i ∧ d.pt v ∈ frontier f := by
    have hFacesEq : φ.faces = P.drawing.faces := (transport hqG P.drawing).1
    have hpt (i : Fin 4) : φ.pt (x i) = P.drawing.pt (x i) := (transport hqG P.drawing).2 _
    obtain ⟨f', hf', hqf'⟩ := P.faces_of_small_fibres hsmall hUnique q (hFacesEq ▸ hq)
    obtain ⟨f, hf, hqf⟩ := hFaces f' hf'
    exact ⟨f, hf, fun i hi => (hqf (x i)).1 ((hqf' (x i)).1 (hpt i ▸ hi))⟩
  refine k7_minor_of_contracted_mixed_triple_supports fmw d p x hconn φ hcZ exactFaces ?_
    M anchor ha root R hR hRd hrootR hRM hrootM hRcontact ?_
  · rintro q hq i j hn ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
    exact apart q hq i j hn a (markedFibre i ▸ (show a ∈ p ⁻¹' ({x i} : Set Z) from ha))
      b (markedFibre j ▸ (show b ∈ p ⁻¹' ({x j} : Set Z) from hb)) ha' hb'
  · intro i j
    obtain ⟨v, hv, he⟩ := hContact i j
    exact ⟨v, onSupport hv, he⟩

/-- The mixed singleton and edge supports for one reserved triple have
a common facial cover of size at most six times the maximum degree of a
support vertex. -/
theorem facial_cover_of_reserved_mixed_triple [Finite W] (fmw : FMW2013_9)
    (d : PlaneEmbedding B univ) (hc : IsKConnected 3 B) (hi : NoNontrivialThreeCut B)
    (hfree : ¬ HasK7Minor G) (M : MinorModel B G) (anchor : W → V) (ha : ∀ v, anchor v ∈ M.bag v)
    (root : Fin 3 ↪ V) (R : Fin 2 → Set V) (hR : ∀ i, (G.induce (R i)).Connected)
    (hRd : Pairwise fun i j => Disjoint (R i) (R j)) (hrootR : ∀ i j, root i ∉ R j)
    (hRM : ∀ i v, Disjoint (R i) (M.bag v)) (hrootM : ∀ i v, root i ∉ M.bag v)
    (hRcontact : ∀ i j, ∃ v ∈ R j, G.Adj (root i) v)
    (U : Finset (Finset W)) (deg : ℕ)
    (hU : ∀ A ∈ U, (B.induce (A : Set W)).Connected ∧ A.card ≤ 2)
    (hdeg : ∀ A ∈ U, ∀ v ∈ A, degree B v ≤ deg)
    (hReg : ∀ A ∈ U, A.card = 2 → ∀ a ∈ A, ∀ b, B.Adj a b → degree B b ≠ 3)
    (hcontact : ∀ A ∈ U, ∀ i, ∃ v ∈ A, G.Adj (root i) (anchor v)) :
    ∃ P : Finset (Set ℂ), (P : Set (Set ℂ)) ⊆ d.faces ∧ P.card ≤ 6 * deg ∧
      ∀ A ∈ U, ∃ (q : Set ℂ), q ∈ P ∧ ∃ v ∈ A, d.pt v ∈ frontier q := by
  classical
  obtain ⟨F, hF, _⟩ := plane_face_cycles_of_three_connected d hc
  have hFin : ∀ v, (incidentFaces d v).Finite := fun v =>
    (hF ▸ F.finite_toSet : d.faces.Finite).subset inter_subset_left
  let faces (v : W) := (hFin v).toFinset
  let supports (A : Finset W) := A.biUnion faces
  have seen {A : Finset W} {q : Set ℂ} : q ∈ supports A ↔ ∃ v ∈ A, q ∈ incidentFaces d v := by
    simp only [supports, Finset.mem_biUnion, faces, Set.Finite.mem_toFinset]
  have facesCard (v : W) : (faces v).card = degree B v := by
    change (hFin v).toFinset.card = degree B v
    rw [← ncard_eq_toFinset_card _ (hFin v)]
    exact (rooted_plane_face_cycles_and_degree d v hc).1
  have seenAll (A : Finset W) (hA : A ∈ U) : (supports A).Nonempty := by
    obtain ⟨v⟩ := (hU A hA).1.nonempty
    have hℕ : 0 < (faces v.val).card := by rw [facesCard]; exact (by decide : 0 < 3).trans_le (minDegree_of_connected hc v.val)
    obtain ⟨q, hq⟩ := Finset.card_pos.1 hℕ
    exact ⟨q, Finset.mem_biUnion.2 ⟨v.val, v.2, hq⟩⟩
  let apart (A B : Finset W) := Disjoint (supports A : Set (Set ℂ)) (supports B : Set (Set ℂ))
  let chooseFamily := U.powerset.filter (fun X : Finset (Finset W) => (X : Set (Finset W)).Pairwise apart)
  obtain ⟨K, hK, maxK⟩ := chooseFamily.exists_max_image Finset.card
    ⟨∅, by simp [chooseFamily]⟩
  have hKU : K ⊆ U := Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1
  have hApart : (K : Set (Finset W)).Pairwise apart := (Finset.mem_filter.1 hK).2
  have hsmall : K.card ≤ 3 := by
    by_contra! hn
    obtain ⟨x, hx⟩ := Function.Embedding.exists_of_card_le_finset (show Fintype.card (Fin 4) ≤ K.card from by
      rw [Fintype.card_fin]; omega)
    have xu (i : Fin 4) : x i ∈ U := hKU (hx ⟨i, rfl⟩)
    have dis (i j : Fin 4) (hne : i ≠ j) : Disjoint (supports (x i) : Set (Set ℂ)) (supports (x j) : Set (Set ℂ)) :=
      hApart (hx ⟨i, rfl⟩) (hx ⟨j, rfl⟩) (x.injective.ne hne)
    apply hfree
    refine k7_minor_of_four_noncofacial_mixed_triple_supports fmw d hc hi (fun i => (x i : Set W))
      (fun i => (hU _ (xu i)).1) (fun i => by simpa using (hU _ (xu i)).2) ?_ ?_ ?_
      M anchor ha root R hR hRd hrootR hRM hrootM hRcontact (fun i j => hcontact _ (xu j) i)
    · intro i j hne
      refine Set.disjoint_left.2 fun v hv hv' => ?_
      have hℕ : 0 < (faces v).card := by rw [facesCard]; exact (by decide : 0 < 3).trans_le (minDegree_of_connected hc v)
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hℕ
      exact Set.disjoint_left.1 (dis _ _ hne) (Finset.mem_biUnion.2 ⟨v, hv, hq⟩)
        (Finset.mem_biUnion.2 ⟨v, hv', hq⟩)
    · intro q hq i j hn a ha b hb hqa hqb
      exact Set.disjoint_left.1 (dis i j hn) (seen.2 ⟨a, ha, hq, hqa⟩) (seen.2 ⟨b, hb, hq, hqb⟩)
    · intro i hi a ha b hab
      exact hReg _ (xu i) (by simpa using hi) a ha b hab
  let P := K.biUnion supports
  have hCard (A : Finset W) (hA : A ∈ U) : (supports A).card ≤ 2 * deg := calc
    _ ≤ ∑ v ∈ A, (faces v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ A, deg := Finset.sum_le_sum (fun v hv => (facesCard v).le.trans (hdeg A hA v hv))
    _ = A.card * deg := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (hU A hA).2
  refine ⟨P, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨A, _, hAq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨v, _, hv⟩ := seen.1 hAq
    exact hv.1
  · calc
      P.card ≤ ∑ A ∈ K, (supports A).card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ K, (2 * deg) := Finset.sum_le_sum (fun A hA => hCard A (hKU hA))
      _ = K.card * (2 * deg) := by simp [Nat.mul_comm]
      _ ≤ 6 * deg := by simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (2 * deg) hsmall
  · intro A hA
    by_contra hmissing
    have hAK : A ∉ K := by
      intro hAK
      obtain ⟨q, hq⟩ := seenAll A hA
      obtain ⟨v, hv, hvq⟩ := seen.1 hq
      exact hmissing ⟨q, Finset.mem_biUnion.2 ⟨A, hAK, hq⟩, v, hv, hvq.2⟩
    have hAKdis (B : Finset W) (hBK : B ∈ K) : apart A B := by
      refine Set.disjoint_left.2 fun q hAq hBq => ?_
      obtain ⟨v, hv, hvq⟩ := seen.1 hAq
      exact hmissing ⟨q, Finset.mem_biUnion.2 ⟨B, hBK, hBq⟩, v, hv, hvq.2⟩
    have hext : insert A K ∈ chooseFamily := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hA hKU), ?_⟩
      intro B hBK C hCK hn
      rcases Finset.mem_insert.1 hBK with rfl | hb <;> rcases Finset.mem_insert.1 hCK with rfl | hc
      · exact (hn rfl).elim
      · exact hAKdis _ hc
      · exact (hAKdis _ hb).symm
      · exact hApart hb hc hn
    have hle := maxK _ hext
    rw [Finset.card_insert_of_notMem hAK] at hle
    omega

/-- Taking the union of the covers for the selected triples preserves
the cover and multiplies the face bound by the number of triples. -/
theorem union_facial_covers_for_triples {I : Type} (d : PlaneEmbedding B univ) (J : Finset I)
    (supports : I → Finset (Finset W)) (deg : ℕ)
    (localCover : ∀ i ∈ J, ∃ P : Finset (Set ℂ), (P : Set (Set ℂ)) ⊆ d.faces ∧
      P.card ≤ 6 * deg ∧ ∀ A ∈ supports i, ∃ q ∈ P, ∃ v ∈ A, d.pt v ∈ frontier q) :
    ∃ P : Finset (Set ℂ), (P : Set (Set ℂ)) ⊆ d.faces ∧ P.card ≤ 6 * deg * J.card ∧
      ∀ i ∈ J, ∀ A ∈ supports i, ∃ q ∈ P, ∃ v ∈ A, d.pt v ∈ frontier q := by
  classical
  choose P hP hCard hcover using localCover
  let F := J.attach.biUnion (fun i => P i.val i.2)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hq
    exact hP i.val i.2 hi
  · calc
      F.card ≤ ∑ i ∈ J.attach, (P i.val i.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ J.attach, 6 * deg := Finset.sum_le_sum (fun i _ => hCard i.val i.2)
      _ = 6 * deg * J.card := by simp [Nat.mul_comm]
  · intro i hi A hA
    obtain ⟨q, hq, v, hv, hpt⟩ := hcover i hi A hA
    exact ⟨q, Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, hq⟩, v, hv, hpt⟩

end Paper2.HighTangle
