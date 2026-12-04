module

public import Paper2.HighTangle.AnnulusQuotient
public import Paper2.HighTangle.Conflicts
public import Paper2.HighTangle.FanIntervals
public import Paper2.HighTangle.LadderQuotient
public import Paper2.HighTangle.RimOrder

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph OrdinaryPinwheel

variable {V W : Type} {G : SimpleGraph V}

/-- The selected contact intervals are exactly the fibres of a graph
quotient. Outside those intervals every literal vertex is retained. -/
theorem exists_quotient_by_disjoint_blocks {ι : Type} (B : ι → Set V)
    (hconn : ∀ i, (G.induce (B i)).Connected)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ (Z : Type) (q : V → Z) (block : ι ↪ Z), Function.Surjective q ∧
      (∀ i, q ⁻¹' {block i} = B i) ∧
      (∀ v, (∀ i, v ∉ B i) → q ⁻¹' {q v} = {v}) ∧
      ∀ w, (G.induce (q ⁻¹' {w})).Connected := by
  classical
  let f (v : V) : ι ⊕ V := if h : ∃ i, v ∈ B i then .inl h.choose else .inr v
  have hf (i : ι) (v : V) (hv : v ∈ B i) : f v = Sum.inl i := by
    have h : ∃ j, v ∈ B j := ⟨i, hv⟩
    rw [show f v = Sum.inl h.choose from dite_eq_left h]
    congr 1
    by_contra hn
    exact Set.disjoint_left.1 (apart hn) h.choose_spec hv
  have hback {i : ι} {v : V} (h : f v = .inl i) : v ∈ B i := by
    dsimp only [f] at h
    split at h
    · exact (Sum.inl.inj h) ▸ ‹∃ i, v ∈ B i›.choose_spec
    · contradiction
  choose a ha using fun i => Set.nonempty_coe_sort.1 (hconn i).nonempty
  let Z := range f
  let q (v : V) : Z := ⟨f v, mem_range_self v⟩
  let block : ι ↪ Z := ⟨fun i => q (a i), by
    intro i j h
    have heq := congrArg Subtype.val h
    change f (a i) = f (a j) at heq
    rw [hf _ _ (ha i), hf _ _ (ha j)] at heq
    exact Sum.inl.inj heq⟩
  have onto : Function.Surjective q := by
    rintro ⟨w, v, rfl⟩
    exact ⟨v, rfl⟩
  have hblock (i) : q ⁻¹' {block i} = B i := by
    ext v
    change q v = q (a i) ↔ v ∈ B i
    constructor
    · intro h
      have h' : f v = f (a i) := congrArg Subtype.val h
      exact hback (h'.trans (hf _ _ (ha i)))
    · intro h
      exact Subtype.ext ((hf _ _ h).trans (hf _ _ (ha i)).symm)
  have hsingle (v) (hv : ∀ i, v ∉ B i) : q ⁻¹' {q v} = {v} := by
    have he : f v = Sum.inr v := dite_eq_right (by rintro ⟨i, hi⟩; exact hv i hi)
    ext z
    change q z = q v ↔ z = v
    refine ⟨fun h => ?_, congrArg q⟩
    have h' : f z = Sum.inr v := (congrArg Subtype.val h).trans he
    dsimp only [f] at h'
    split at h'
    · contradiction
    · exact Sum.inr.inj h'
  refine ⟨Z, q, block, onto, hblock, hsingle, ?_⟩
  intro w
  obtain ⟨v, rfl⟩ := onto w
  by_cases h : ∃ i, v ∈ B i
  · obtain ⟨i, hi⟩ := h
    have eq : q v = block i := Subtype.ext ((hf _ _ hi).trans (hf _ _ (ha i)).symm)
    rw [eq, hblock]
    exact hconn i
  · rw [hsingle v (fun i hi => h ⟨i, hi⟩), connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩

/-- Collapse consecutive intervals of the rim after cutting at a boundary
between fibres. The resulting cycle retains the order across distinct fibres. -/
theorem project_quotient_cycle [Finite W] (f : V → W) {x : V} (C : G.Walk x x)
    (hC : C.IsCycle) (hcut : f C.penultimate ≠ f x)
    (hinterval : ∀ i j k : ℕ, i ≤ j → j ≤ k → k < C.length →
      f (C.getVert i) = f (C.getVert k) → f (C.getVert j) = f (C.getVert i))
    (hsize : 3 ≤ (f '' walkVertices C).ncard) :
    ∃ Q : (quotientGraph G f).Walk (f x) (f x), Q.IsCycle ∧
      walkVertices Q = f '' walkVertices C ∧
      (∀ e ∈ Q.edges, ∃ e' ∈ C.edges, Sym2.map f e' = e) ∧
      ∀ i j : ℕ, i < j → j < C.length → f (C.getVert i) ≠ f (C.getVert j) →
        ∃ k l : ℕ, k < l ∧ l < Q.length ∧
          Q.getVert k = f (C.getVert i) ∧ Q.getVert l = f (C.getVert j) := by
  classical
  obtain ⟨P, hV, hE, hP, hPorder⟩ := project_quotient_walk f C.dropLast
  have len (i : ℕ) (h : i ≤ C.dropLast.length) : i < C.length := by
    rw [Walk.length_dropLast] at h
    have := hC.three_le_length
    omega
  have hp : P.IsPath := hP fun i j k hij hjk hk eq => by
    simpa only [Walk.getVert_dropLast (len _ (hij.trans (hjk.trans hk))),
      Walk.getVert_dropLast (len _ (hjk.trans hk)), Walk.getVert_dropLast (len _ hk)] using
      hinterval i j k hij hjk (len _ hk) (by
        simpa only [Walk.getVert_dropLast (len _ (hij.trans (hjk.trans hk))),
          Walk.getVert_dropLast (len _ hk)] using eq)
  let e : (quotientGraph G f).Adj (f C.penultimate) (f x) :=
    ⟨hcut, C.penultimate, x, rfl, rfl, C.adj_penultimate hC.not_nil⟩
  let Q := P.concat e
  have hCV : walkVertices C = insert x (walkVertices C.dropLast) := by
    ext v
    change v ∈ C.support ↔ v = x ∨ v ∈ C.dropLast.support
    rw [← Walk.support_dropLast_concat hC.not_nil, List.mem_append, List.mem_singleton, or_comm]
  have hCV' : walkVertices C.dropLast = walkVertices C := by
    rw [hCV]
    exact (insert_eq_of_mem (show x ∈ walkVertices C.dropLast from C.dropLast.start_mem_support)).symm
  have hPV : walkVertices P = f '' walkVertices C := hV.trans (congrArg (Set.image f) hCV')
  have hplen : 3 ≤ P.length + 1 := by
    have hc : (walkVertices P).ncard ≤ P.support.length := by
      rw [show walkVertices P = (P.support.toFinset : Set W) from by ext; simp [walkVertices],
        Set.ncard_coe_finset]
      exact List.toFinset_card_le _
    rw [hPV, Walk.length_support] at hc
    omega
  have hQlen : Q.length = P.length + 1 := by simp [Q]
  have hq : Q.IsCycle := by
    refine Walk.isCycle_iff_isPath_dropLast_and_le_length.2 ⟨?_, hQlen.symm ▸ hplen⟩
    change (P.concat e).dropLast.IsPath
    rw [Walk.dropLast_concat]
    exact (P.isPath_copy _ _).2 hp
  refine ⟨Q, hq, ?_, ?_, ?_⟩
  · rw [← hPV]
    ext w
    change w ∈ (P.concat e).support ↔ w ∈ P.support
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun eq => eq.symm ▸ P.start_mem_support), Or.inl⟩
  · intro a ha
    rw [show Q.edges = P.edges ++ [s(f C.penultimate, f x)] from by
        change (P.concat e).edges = _
        rw [Walk.edges_concat, List.concat_eq_append],
      List.mem_append, List.mem_singleton] at ha
    have hCE : C.edges = C.dropLast.edges ++ [s(C.penultimate, x)] := by
      rw [← List.concat_eq_append, ← Walk.edges_concat C.dropLast (C.adj_penultimate hC.not_nil),
        Walk.concat_dropLast]
    rcases ha with ha | rfl
    · obtain ⟨b, hb, he⟩ := hE a ha
      exact ⟨b, hCE.symm ▸ List.mem_append_left _ hb, he⟩
    · exact ⟨_, hCE.symm ▸ List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · intro i j hij hj hne
    have hi := hij.trans hj
    obtain ⟨k, l, hkl, hl, hk, hl'⟩ := hPorder i j hij (by rw [Walk.length_dropLast]; omega)
      (by simpa only [Walk.getVert_dropLast hi, Walk.getVert_dropLast hj] using hne)
    refine ⟨k, l, hkl, by omega, ?_, ?_⟩
    · simpa only [Q, Walk.concat, Walk.getVert_append', ite_eq_left (hkl.le.trans hl),
        Walk.getVert_dropLast hi] using hk
    · simpa only [Q, Walk.concat, Walk.getVert_append', ite_eq_left hl, Walk.getVert_dropLast hj] using hl'

/-- An arm segment with only singleton interior fibres projects to a
simple path, keeping its precise interior and the ownership of its ends. -/
theorem project_path_with_singleton_interiors (f : V → W) {a b : V} (P : G.Walk a b)
    (hP : P.IsPath) (hne : f a ≠ f b) (fixed : ∀ z ∈ walkInterior P, f ⁻¹' {f z} = {z}) :
    ∃ Q : (quotientGraph G f).Walk (f a) (f b), Q.IsPath ∧
      walkVertices Q = f '' walkVertices P ∧ walkInterior Q = f '' walkInterior P := by
  have hf : InjOn f (walkVertices P) := by
    intro u hu v hv eq
    by_cases hu' : u ∈ ({a, b} : Set V)
    · by_cases hv' : v ∈ ({a, b} : Set V)
      · rcases hu' with (rfl | rfl) <;> rcases hv' with (rfl | rfl)
        · rfl
        · exact (hne eq).elim
        · exact (hne eq.symm).elim
        · rfl
      · have hm : u ∈ f ⁻¹' {f v} := eq
        rwa [fixed v ⟨hv, hv'⟩] at hm
    · have hm : v ∈ f ⁻¹' {f u} := eq.symm
      rw [fixed u ⟨hu, hu'⟩] at hm
      exact (show v = u from hm).symm
  obtain ⟨Q, hV, _, hQ, _⟩ := project_quotient_walk f P
  refine ⟨Q, hQ ?_, hV, ?_⟩
  · intro i j k hij hjk hk he
    have e : P.getVert i = P.getVert k := hf (P.getVert_mem_support i) (P.getVert_mem_support k) he
    have eq := hP.getVert_injOn (hij.trans (hjk.trans hk)) hk e
    have : i = j := by omega
    rw [this]
  · ext w
    change w ∈ walkVertices Q \ {f a, f b} ↔ w ∈ f '' (walkVertices P \ {a, b})
    rw [show walkVertices Q = f '' walkVertices P from hV]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, fun hp => h (hp.elim (fun e => Or.inl (congrArg f e))
        (fun e => Or.inr (congrArg f e)))⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzNot⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hz, ?_⟩
      rintro (h | h)
      · exact hzNot (Or.inl (hf hz P.start_mem_support h))
      · exact hzNot (Or.inr (hf hz P.end_mem_support h))

/-- Thin the two routings of each fan by its star conflicts, then construct
and uncontract the marked ladder. The quotient need not contain the apices
in its plane part, since the pinwheel is used in the original host. -/
theorem planar_of_fan_routings_in_quotient [Finite V] [Finite W] {ι : Type} [Fintype ι] {x y : W}
    (nt : NT2016_10_2) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (p : V → W) (fibres : ∀ w, (G.induce (p ⁻¹' {w})).Connected)
    (C : (quotientGraph G p).Walk x x) (D : (quotientGraph G p).Walk y y)
    (hc : C.IsCycle) (hd : D.IsCycle) (hCD : Disjoint (walkVertices C) (walkVertices D))
    (R : ι → FanLadderRouting C D) (stars fans : ι → Set W)
    (hstars : ∀ i, (stars i).ncard ≤ 16)
    (apartStars : Pairwise fun i j => Disjoint (stars i) (stars j))
    (apartFans : Pairwise fun i j => Disjoint (fans i) (fans j))
    (hRoute : ∀ i, (R i).vertices ⊆ stars i ∪ fans i)
    (many : 33 * ((104 - 1) ^ 2 + 1) ≤ Fintype.card ι)
    (foot_inj : Function.Injective fun a : Fin 2 × ι => if a.1 = 0 then (R a.2).left else (R a.2).right)
    (registered : ∀ a b : Fin 2 × ι,
      (if a.1 = 0 then (R a.2).left else (R a.2).right) <
        (if b.1 = 0 then (R b.2).left else (R b.2).right) → (R a.2).other a.1 < (R b.2).other b.1)
    (nonalt : ∀ i j, ¬ ((R i).left < (R j).left ∧ (R j).left < (R i).right ∧ (R i).right < (R j).right))
    (middle_registered : ∀ i j, (R i).right < (R j).left → (R i).middle < (R j).middle)
    (hubs : Fin 2 ↪ V) (centre : ι → V) (centre_eq : ∀ i, (R i).centre = p (centre i))
    (fixed : ∀ i, p ⁻¹' {p (centre i)} = {centre i}) (sees : ∀ i j, G.Adj (hubs j) (centre i))
    (outside : Disjoint (p '' range hubs) ((walkVertices C ∪ walkVertices D) ∪ ⋃ i, (R i).vertices)) :
    IsPlanar (delete G (range hubs)) := by
  let N : ℕ := (104 - 1) ^ 2 + 1
  obtain ⟨retain, apart⟩ := retain_disjoint_fan_routings stars fans (fun i => (R i).vertices)
    hstars apartStars apartFans hRoute N many
  have hmany : (104 - 1) ^ 2 < Fintype.card (Fin N) := by simp [N]
  let crossIndex (a : Fin 2 × Fin N) : Fin 2 × ι := (a.1, retain a.2)
  have hfeet : Function.Injective fun a : Fin 2 × Fin N =>
      if a.1 = 0 then (R (retain a.2)).left else (R (retain a.2)).right := by
    intro a b h
    have he : crossIndex a = crossIndex b := foot_inj h
    exact Prod.ext (congrArg (fun a : Fin 2 × ι => a.1) he) (retain.injective (congrArg Prod.snd he))
  obtain ⟨S, sel, hS, hsub⟩ := ladder_of_fan_routings C D hc hd hCD (R ∘ retain) hmany
    apart hfeet (fun a b h => registered (crossIndex a) (crossIndex b) h)
    (fun i j => nonalt (retain i) (retain j)) (fun i j => middle_registered (retain i) (retain j))
  have hCarrier : S.carrier.verts ⊆ (walkVertices C ∪ walkVertices D) ∪ ⋃ i, (R i).vertices :=
    hsub.trans (union_subset_union Subset.rfl (iUnion_subset fun i =>
      subset_iUnion (fun j => (R j).vertices) (retain i)))
  apply planar_of_ladder_in_quotient nt hconn hfree p fibres S hubs (outside.mono_right hCarrier)
    (fun i => centre (retain (sel i))) (fun i => ?_) (fun i => fixed (retain (sel i)))
    (fun i j => sees (retain (sel i)) j)
  simpa only [Function.comp_apply, centre_eq] using hS i

end Paper2.HighTangle
