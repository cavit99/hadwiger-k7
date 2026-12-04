module

public import Paper2.ExtKNTW18.Cosmopolitan
public import Paper2.ExtKNTW18.Fans
public import Paper2.ExtKNTW18.Windmills
import Paper2.ExtKNTW18.Depth
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section10c
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section9
import GraphMinor.GM16.SeparationLiftDeletion

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S U W : Society V E} {N : Neighborhood V E}

/-- A linkage of the entire inner boundary of a truncation to the original
boundary. Each path meets the truncation only at its initial vertex.
The endpoint map preserves all clockwise sequences. -/
def HasOrderedTruncationLinkage (S U : Society V E) : Prop :=
  ∃ (f : V → V) (P : V → Graph V E),
    (∀ v ∈ U.Ω.bar, f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
      V(P v) ∩ V(U.G) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v}) ∧
    U.Ω.bar.Pairwise (fun v w => Disjoint V(P v) V(P w)) ∧
    ∀ L, (∀ v ∈ L, v ∈ U.Ω.bar) →
      (U.Ω.IsClockwiseSeq L ↔ S.Ω.IsClockwiseSeq (L.map f))

theorem HasOrderedTruncationLinkage.refl (S : Society V E) :
    HasOrderedTruncationLinkage S S := by
  classical
  let P (v : V) := if h : v ∈ S.Ω.bar then walkSubgraph (GraphWalk.nil (S.bar_subset h)) else S.G
  have hv (v : V) (h : v ∈ S.Ω.bar) : V(P v) = {v} := by
    simp [P, h, vertexSet_walkSubgraph, GraphWalk.support]
  refine ⟨id, P, fun v h => ⟨h, ?_, ?_, ?_⟩, ?_, fun L _ => by simp⟩
  · rw [show P v = _ from dite_eq_left h]
    exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton v)
  · rw [hv v h]
    exact inter_eq_left.mpr (singleton_subset_iff.mpr (S.bar_subset h))
  · rw [hv v h]
    exact inter_eq_left.mpr (singleton_subset_iff.mpr h)
  · intro a ha b hb hne
    rw [hv a ha, hv b hb, disjoint_singleton]
    exact hne

/-- Ordered linkages compose across a planar truncation, including at
vertices common to the original and intermediate boundaries. -/
theorem HasOrderedTruncationLinkage.trans (hSU : HasOrderedTruncationLinkage S U)
    (hUW : HasOrderedTruncationLinkage U W) (htr : IsPlanarTruncation S U N)
    (hW : W.G ≤ U.G) : HasOrderedTruncationLinkage S W := by
  obtain ⟨f, P, hP, hdP, hoP⟩ := hSU
  obtain ⟨g, Q, hQ, hdQ, hoQ⟩ := hUW
  let B (v : V) := subgraphUnion S.G (Q v) (P (g v))
  have hQV {v : V} (hv : v ∈ W.Ω.bar) : Q v ≤ U.G := (hQ v hv).2.1.le
  have meet {v w : V} (hv : v ∈ W.Ω.bar) (hw : w ∈ W.Ω.bar) :
      V(Q v) ∩ V(P (g w)) ⊆ {g w} := by
    rintro a ⟨ha, hb⟩
    exact (hP (g w) (hQ w hw).1).2.2.1 ▸ ⟨hb, (hQV hv).vertexSet_mono ha⟩
  have houter {v : V} (hv : v ∈ W.Ω.bar) :
      V(Q v) ∩ S.Ω.bar ⊆ {f (g v)} := by
    rintro a ⟨ha, hb⟩
    have haN : a ∈ V(N.G) := N.bar_subset (htr.2.2.2.1.symm ▸ hb)
    have haU : a ∈ U.Ω.bar := htr.2.2.2.2.2.1 ▸ ⟨(hQV hv).vertexSet_mono ha, haN⟩
    have he : a = g v := mem_singleton_iff.mp ((hQ v hv).2.2.2 ▸ ⟨ha, haU⟩)
    have hPv := hP (g v) (hQ v hv).1
    exact hPv.2.2.2 ▸ ⟨he.symm ▸ hPv.2.1.left_mem, hb⟩
  refine ⟨f ∘ g, B, ?_, ?_, fun L hL => ?_⟩
  · intro v hv
    have hPv := hP (g v) (hQ v hv).1
    have hQv := hQ v hv
    have hh : V(Q v) ∩ V(P (g v)) = {g v} :=
      (meet hv hv).antisymm (singleton_subset_iff.mpr ⟨hQv.2.1.right_mem, hPv.2.1.left_mem⟩)
    have hp : IsGraphPathWithEnds S.G (B v) v (f (g v)) :=
      (hQv.2.1.mono htr.1).subgraphUnion hPv.2.1 hh
    refine ⟨hPv.1, hp, ?_, ?_⟩
    · change V(subgraphUnion S.G (Q v) (P (g v))) ∩ V(W.G) = {v}
      rw [vertexSet_subgraphUnion, union_inter_distrib_right, hQv.2.2.1]
      apply union_eq_left.mpr
      rintro a ⟨ha, haW⟩
      have he : a = g v := mem_singleton_iff.mp (hPv.2.2.1 ▸ ⟨ha, hW.vertexSet_mono haW⟩)
      exact hQv.2.2.1 ▸ ⟨he.symm ▸ hQv.2.1.right_mem, haW⟩
    · change V(subgraphUnion S.G (Q v) (P (g v))) ∩ S.Ω.bar = {f (g v)}
      rw [vertexSet_subgraphUnion, union_inter_distrib_right, hPv.2.2.2]
      exact union_eq_right.mpr (houter hv)
  · intro v hv w hw hne
    have hvw := hdQ hv hw hne
    have hne' : g v ≠ g w := fun he =>
      Set.disjoint_left.mp hvw (hQ v hv).2.1.right_mem (he.symm ▸ (hQ w hw).2.1.right_mem)
    have cross {a b : V} (ha : a ∈ W.Ω.bar) (hb : b ∈ W.Ω.bar)
        (hab : Disjoint V(Q a) V(Q b)) : Disjoint V(Q a) V(P (g b)) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      have he : x = g b := meet ha hb ⟨hx, hy⟩
      exact Set.disjoint_left.mp hab hx (he.symm ▸ (hQ b hb).2.1.right_mem)
    change Disjoint (V(subgraphUnion S.G (Q v) (P (g v)))) (V(subgraphUnion S.G (Q w) (P (g w))))
    rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, disjoint_union_left,
      disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hvw, cross hv hw hvw⟩, ⟨(cross hw hv hvw.symm).symm,
      hdP (hQ v hv).1 (hQ w hw).1 hne'⟩⟩
  · rw [← List.map_map]
    exact (hoQ L hL).trans (hoP _ (by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      exact (hQ v (hL v hv)).1))

private theorem ordered_linkage_extends_fence (f : V → V)
    (hf : MapsTo f U.Ω.bar S.Ω.bar) (hinj : InjOn f U.Ω.bar)
    (horder : ∀ L, (∀ v ∈ L, v ∈ U.Ω.bar) →
      (U.Ω.IsClockwiseSeq L ↔ S.Ω.IsClockwiseSeq (L.map f)))
    {A B : Set V} (hAB : U.Ω.IsFence A B) :
    ∃ C D, S.Ω.IsFence C D ∧ MapsTo f A C ∧ MapsTo f B D := by
  let Y := f '' U.Ω.bar
  have hY : Y ⊆ S.Ω.bar := image_subset_iff.mpr hf
  have hrefl {a b c d : V}
      (ha : a ∈ U.Ω.bar) (hb : b ∈ U.Ω.bar) (hc : c ∈ U.Ω.bar) (hd : d ∈ U.Ω.bar)
      (h : S.Ω.Crosses (f a) (f b) (f c) (f d)) : U.Ω.Crosses a b c d := by
    rcases h with h | h
    · exact Or.inl ((horder [a, c, b, d] (by simpa using ⟨ha, hc, hb, hd⟩)).mpr h)
    · exact Or.inr ((horder [d, b, c, a] (by simpa using ⟨hd, hb, hc, ha⟩)).mpr h)
  have hI : (S.Ω.restrict Y hY).IsFence (f '' A) (f '' B) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [S.Ω.restrict_bar]
      exact image_mono hAB.1
    · rw [S.Ω.restrict_bar]
      exact image_mono hAB.2.1
    · refine Set.disjoint_left.mpr ?_
      rintro a ⟨b, hb, rfl⟩ ⟨c, hc, he⟩
      exact Set.disjoint_left.mp hAB.2.2.1 hb (hinj (hAB.2.1 hc) (hAB.1 hb) he ▸ hc)
    · rw [S.Ω.restrict_bar, ← image_union, hAB.2.2.2.1]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd h
      exact hAB.2.2.2.2 a ha b hb (hab ∘ congrArg f) c hc d hd (hcd ∘ congrArg f)
        (hrefl (hAB.1 ha) (hAB.1 hb) (hAB.2.1 hc) (hAB.2.1 hd)
          ((S.Ω.crosses_restrict_iff hY).mp h).2.2.2.2)
  obtain ⟨C, D, hCD, hC, hD⟩ := S.Ω.exists_isFence_of_restrict hY hI
  exact ⟨C, D, hCD, fun x hx => hC (mem_image_of_mem f hx), fun x hx => hD (mem_image_of_mem f hx)⟩

/-- A transaction of an ordered linked truncation lifts to a transaction
of the same size in the original society. -/
theorem HasOrderedTruncationLinkage.lift_transaction (hlink : HasOrderedTruncationLinkage S U)
    (hGU : U.G ≤ S.G) {T : Set (Graph V E)} (hT : U.IsTransaction T) :
    ∃ T', S.IsTransaction T' ∧ T'.ncard = T.ncard := by
  classical
  obtain ⟨f, P, hP, hdP, hoP⟩ := hlink
  obtain ⟨A, B, hAB⟩ := hT
  have hf : MapsTo f U.Ω.bar S.Ω.bar := fun v hv => (hP v hv).1
  have hinj : InjOn f U.Ω.bar := by
    intro a ha b hb he
    by_contra hne
    exact Set.disjoint_left.mp (hdP ha hb hne)
      (hP a ha).2.1.right_mem (he.symm ▸ (hP b hb).2.1.right_mem)
  obtain ⟨C, D, hCD, hC, hD⟩ := ordered_linkage_extends_fence f hf hinj hoP hAB.2.1
  have hmeet {Q : Graph V E} (hQ : Q ≤ U.G) {a : V} (ha : a ∈ U.Ω.bar) (haQ : a ∈ V(Q)) :
      V(P a) ∩ V(Q) = {a} :=
    (show V(P a) ∩ V(Q) ⊆ {a} from fun _ h => (hP a ha).2.2.1 ▸ ⟨h.1, hQ.vertexSet_mono h.2⟩).antisymm
      (singleton_subset_iff.mpr ⟨(hP a ha).2.1.left_mem, haQ⟩)
  have extend (Q : T) :
      ∃ (a b : V) (L : Graph V E), a ∈ A ∧ b ∈ B ∧
        U.IsOmegaPathWithEnds Q.val a b ∧ S.IsOmegaPathWithEnds L (f a) (f b) ∧
        V(L) = (V(P a) ∪ V(Q.val)) ∪ V(P b) := by
    obtain ⟨a, ha, b, hb, hp⟩ := hAB.2.2 Q.val Q.property
    have ha' := hp.2.2.1
    have hb' := hp.2.2.2
    let L := subgraphUnion S.G (P a) Q.val
    have hL := (hP a ha').2.1.symm.subgraphUnion (hp.1.mono hGU)
      (hmeet hp.1.le ha' hp.1.left_mem)
    have hlv : V(L) = V(P a) ∪ V(Q.val) := vertexSet_subgraphUnion _ _ _
    have hlb : V(L) ∩ V(P b) = {b} := by
      rw [hlv, union_inter_distrib_right, (hdP ha' hb' hp.2.1).inter_eq, empty_union, inter_comm]
      exact hmeet hp.1.le hb' hp.1.right_mem
    refine ⟨a, b, subgraphUnion S.G L (P b), ha, hb, hp, ?_, ?_⟩
    · exact ⟨hL.subgraphUnion (hP b hb').2.1 hlb, fun he => hp.2.1 (hinj ha' hb' he), hf ha', hf hb'⟩
    · rw [vertexSet_subgraphUnion, hlv]
  choose a b L ha hb hQ hL hLV using extend
  let carrier (Q : T) := (⋃ x ∈ V(Q.val) ∩ U.Ω.bar, V(P x)) ∪ V(Q.val)
  have hcar (Q : T) : V(L Q) ⊆ carrier Q := by
    rw [hLV]
    rintro x ((hx | hx) | hx)
    · exact Or.inl (mem_iUnion₂.mpr ⟨a Q, ⟨(hQ Q).1.left_mem, (hQ Q).2.2.1⟩, hx⟩)
    · exact Or.inr hx
    · exact Or.inl (mem_iUnion₂.mpr ⟨b Q, ⟨(hQ Q).1.right_mem, (hQ Q).2.2.2⟩, hx⟩)
  have hdis : Pairwise fun Q R : T => Disjoint V(L Q) V(L R) := by
    intro Q R hne
    have hQR := hAB.1.2 Q.property R.property (fun he => hne (Subtype.ext he))
    apply Disjoint.mono (hcar Q) (hcar R)
    have side {D₁ D₂ : T} (hd : Disjoint V(D₁.val) V(D₂.val)) :
        Disjoint (⋃ x ∈ V(D₁.val) ∩ U.Ω.bar, V(P x)) V(D₂.val) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      have he : x = v := mem_singleton_iff.mp
        ((hP v hv.2).2.2.1 ▸ ⟨hxv, (hQ D₂).1.le.vertexSet_mono hx'⟩)
      exact Set.disjoint_left.mp hd hv.1 (he ▸ hx')
    unfold carrier
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨?_, side hQR⟩, ⟨(side hQR.symm).symm, hQR⟩⟩
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx'
    have hne' : u ≠ v := fun he => Set.disjoint_left.mp hQR hu.1 (he.symm ▸ hv.1)
    exact Set.disjoint_left.mp (hdP hu.2 hv.2 hne') hxu hxv
  have hLinj : Function.Injective L := by
    intro p q he
    by_contra hn
    exact Set.disjoint_left.mp (hdis hn) (hL p).1.left_mem (he ▸ (hL p).1.left_mem)
  refine ⟨range L, ⟨C, D, ⟨?_, ?_⟩, hCD, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, _, hL p⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hn
    exact hdis (fun he => hn (congrArg L he))
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, hC (ha p), _, hD (hb p), hL p⟩
  · rw [ncard_range_of_injective hLinj, Nat.card_coe_set_eq]

/-- An ordered linked truncation inherits at most twice the original depth. -/
theorem HasOrderedTruncationLinkage.depth {k d : ℕ} (hlink : HasOrderedTruncationLinkage S U)
    (htr : IsPlanarTruncation S U N) (hcos : IsCosmopolitan S k) (hk : 1 ≤ k)
    (hd : S.HasLinearDecompositionOfDepthLE d) :
    U.HasLinearDecompositionOfDepthLE (2 * d) := by
  have hne : U.Ω.bar.Nonempty := by
    rcases U.Ω.bar.eq_empty_or_nonempty with hbar | hbar
    · have hh := hcos U N htr
      simp [hbar] at hh
      omega
    · exact hbar
  apply U.theorem_8_1_proof (Or.inl hne)
  intro T hT
  obtain ⟨T', hT', he⟩ := hlink.lift_transaction htr.1 hT
  exact he ▸ ncard_le_two_mul_depth_of_transaction hd hT'

private structure BoundaryExtension (S U : Society V E) (X : Set V) where
  foot : V → V
  tail : V → Graph V E
  path : ∀ a ∈ V(U.G), IsGraphPathWithEnds S.G (tail a) a (foot a)
  core : ∀ a ∈ V(U.G), V(tail a) ∩ V(U.G) = {a}
  outer : ∀ a ∈ V(U.G), ∀ w ∈ V(tail a) ∩ S.Ω.bar, a ∈ U.Ω.bar ∧ w = foot a
  disjoint : V(U.G).Pairwise fun a b => Disjoint V(tail a) V(tail b)
  fixed : ∀ a ∈ V(U.G), a ∉ X → foot a = a ∧ V(tail a) = {a}
  marked : MapsTo foot X S.Ω.bar
  clockwise : ∀ L, (∀ a ∈ L, a ∈ X) →
    (U.Ω.IsClockwiseSeq L ↔ S.Ω.IsClockwiseSeq (L.map foot))

private theorem HasOrderedTruncationLinkage.exists_boundaryExtension
    (hlink : HasOrderedTruncationLinkage S U) (htr : IsPlanarTruncation S U N)
    {X : Set V} (hX : X ⊆ U.Ω.bar) : Nonempty (BoundaryExtension S U X) := by
  classical
  obtain ⟨f, R, hR, hd, ho⟩ := hlink
  let p (a : V) := if a ∈ X then f a else a
  let T (a : V) := if a ∈ X then R a else
    if h : a ∈ V(U.G) then walkSubgraph (GraphWalk.nil (htr.1.vertexSet_mono h)) else S.G
  have hTv {a : V} (ha : a ∈ V(U.G)) (hn : a ∉ X) : V(T a) = {a} := by
    simp [T, hn, ha, vertexSet_walkSubgraph, GraphWalk.support]
  have hp : ∀ a ∈ V(U.G), IsGraphPathWithEnds S.G (T a) a (p a) := by
    intro a ha
    by_cases h : a ∈ X
    · simpa only [T, p, ite_eq_left h] using (hR a (hX h)).2.1
    · simp only [T, p, ite_eq_right h, dite_eq_left ha]
      exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton a)
  have hcore : ∀ a ∈ V(U.G), V(T a) ∩ V(U.G) = {a} := by
    intro a ha
    by_cases h : a ∈ X
    · simpa only [T, ite_eq_left h] using (hR a (hX h)).2.2.1
    · rw [hTv ha h, inter_eq_left.mpr (singleton_subset_iff.mpr ha)]
  refine ⟨⟨p, T, hp, hcore, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha w hw
    by_cases h : a ∈ X
    · exact ⟨hX h, by
        simpa only [T, p, ite_eq_left h, (hR a (hX h)).2.2.2, mem_singleton_iff] using hw⟩
    · rw [hTv ha h] at hw
      have he := mem_singleton_iff.mp hw.1
      refine ⟨htr.2.2.2.2.2.1 ▸ ⟨ha, N.bar_subset (htr.2.2.2.1.symm ▸ (he ▸ hw.2))⟩, ?_⟩
      simpa only [p, ite_eq_right h] using he
  · intro a ha b hb hne
    by_cases ha' : a ∈ X <;> by_cases hb' : b ∈ X
    · simpa only [T, ite_eq_left ha', ite_eq_left hb'] using hd (hX ha') (hX hb') hne
    · rw [hTv hb hb', disjoint_singleton_right]
      exact fun h => hne (mem_singleton_iff.mp (hcore a ha ▸ ⟨h, hb⟩)).symm
    · rw [hTv ha ha', disjoint_singleton_left]
      exact fun h => hne (mem_singleton_iff.mp (hcore b hb ▸ ⟨h, ha⟩))
    · rwa [hTv ha ha', hTv hb hb', disjoint_singleton]
  · exact fun a ha hn => ⟨ite_eq_right hn, hTv ha hn⟩
  · intro a ha
    simpa only [p, ite_eq_left ha] using (hR a (hX ha)).1
  · intro L hL
    rw [List.map_congr_left (show ∀ a ∈ L, p a = f a from fun _ ha => ite_eq_left (hL _ ha))]
    exact ho L fun a ha => hX (hL a ha)

private def BoundaryExtension.grow {X : Set V} (D : BoundaryExtension S U X) (A : Set V) : Set V :=
  ⋃ a ∈ A, V(D.tail a)

private theorem BoundaryExtension.grow_union {X : Set V} (D : BoundaryExtension S U X) (A B : Set V) :
    D.grow (A ∪ B) = D.grow A ∪ D.grow B := by
  ext w
  simp only [grow, mem_iUnion₂, mem_union]
  constructor
  · rintro ⟨a, ha | ha, hw⟩
    · exact Or.inl ⟨a, ha, hw⟩
    · exact Or.inr ⟨a, ha, hw⟩
  · rintro (⟨a, ha, hw⟩ | ⟨a, ha, hw⟩)
    · exact ⟨a, Or.inl ha, hw⟩
    · exact ⟨a, Or.inr ha, hw⟩

private theorem BoundaryExtension.same_origin {X : Set V} (D : BoundaryExtension S U X)
    {a b w : V} (ha : a ∈ V(U.G)) (hb : b ∈ V(U.G))
    (hwa : w ∈ V(D.tail a)) (hwb : w ∈ V(D.tail b)) : a = b := by
  by_contra hne
  exact Set.disjoint_left.mp (D.disjoint ha hb hne) hwa hwb

private theorem BoundaryExtension.mem_grow {X : Set V} (D : BoundaryExtension S U X)
    {A : Set V} (hA : A ⊆ V(U.G)) {a w : V} (ha : a ∈ V(U.G)) (hw : w ∈ V(D.tail a)) :
    w ∈ D.grow A ↔ a ∈ A := by
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := mem_iUnion₂.mp h
    exact D.same_origin (hA hb) ha h hw ▸ hb
  · exact fun h => mem_iUnion₂.mpr ⟨a, h, hw⟩

private theorem BoundaryExtension.extend_path {X : Set V} (D : BoundaryExtension S U X)
    (hGU : U.G ≤ S.G) {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds U.G P a b)
    (hne : a ≠ b) : ∃ P', IsGraphPathWithEnds S.G P' (D.foot a) (D.foot b) ∧
      V(P') = (V(D.tail a) ∪ V(P)) ∪ V(D.tail b) := by
  have ha := hP.le.vertexSet_mono hP.left_mem
  have hb := hP.le.vertexSet_mono hP.right_mem
  have meet {c : V} (hc : c ∈ V(P)) : V(D.tail c) ∩ V(P) = {c} := by
    have hc' := hP.le.vertexSet_mono hc
    exact (show V(D.tail c) ∩ V(P) ⊆ {c} from fun _ hw =>
      D.core c hc' ▸ ⟨hw.1, hP.le.vertexSet_mono hw.2⟩).antisymm
      (singleton_subset_iff.mpr ⟨(D.path c hc').left_mem, hc⟩)
  let B := subgraphUnion S.G (D.tail a) P
  have hB : IsGraphPathWithEnds S.G B (D.foot a) b :=
    (D.path a ha).symm.subgraphUnion (hP.mono hGU) (meet hP.left_mem)
  have hBV : V(B) = V(D.tail a) ∪ V(P) := vertexSet_subgraphUnion _ _ _
  have hmeet : V(B) ∩ V(D.tail b) = {b} := by
    rw [hBV, union_inter_distrib_right, (D.disjoint ha hb hne).inter_eq, empty_union, inter_comm]
    exact meet hP.right_mem
  refine ⟨subgraphUnion S.G B (D.tail b), hB.subgraphUnion (D.path b hb) hmeet, ?_⟩
  rw [vertexSet_subgraphUnion, hBV]

private theorem BoundaryExtension.grow_path {X : Set V} (D : BoundaryExtension S U X)
    (hGU : U.G ≤ S.G) {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds U.G P a b)
    (hne : a ≠ b) (hX : V(P) ∩ X ⊆ {a, b}) :
    ∃ P', IsGraphPathWithEnds S.G P' (D.foot a) (D.foot b) ∧ V(P') = D.grow V(P) := by
  obtain ⟨P', hP', hV⟩ := D.extend_path hGU hP hne
  refine ⟨P', hP', ?_⟩
  rw [hV]
  ext w
  constructor
  · rintro ((hw | hw) | hw)
    · exact mem_iUnion₂.mpr ⟨a, hP.left_mem, hw⟩
    · exact mem_iUnion₂.mpr ⟨w, hw, (D.path w (hP.le.vertexSet_mono hw)).left_mem⟩
    · exact mem_iUnion₂.mpr ⟨b, hP.right_mem, hw⟩
  · intro hw
    obtain ⟨c, hc, hw⟩ := mem_iUnion₂.mp hw
    by_cases h : c ∈ X
    · rcases hX ⟨hc, h⟩ with he | he
      · exact Or.inl (Or.inl (he ▸ hw))
      · exact Or.inr (he ▸ hw)
    · exact Or.inl (Or.inr ((mem_singleton_iff.mp ((D.fixed c (hP.le.vertexSet_mono hc) h).2 ▸ hw)).symm ▸ hc))

/-- An ordered boundary linkage extends the feet of a fan while retaining its hubs. -/
theorem HasOrderedTruncationLinkage.lift_fan {m : ℕ} (hlink : HasOrderedTruncationLinkage S U)
    (htr : IsPlanarTruncation S U N) (hf : HasFan U m) : HasFan S m := by
  obtain ⟨x, y, u, v, P, Q, hxy, hord, harms, hdis⟩ := hf
  let H : Set V := {x, y}
  obtain ⟨D⟩ := hlink.exists_boundaryExtension htr (X := U.Ω.bar \ H) sdiff_subset
  have hu (i : Fin m) : u i ∈ U.Ω.bar \ H :=
    ⟨(hord u (fun _ => Or.inl rfl)).2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩), (harms i).2.2.2.2.2.2.1⟩
  have hv (i : Fin m) : v i ∈ U.Ω.bar \ H :=
    ⟨(hord v (fun _ => Or.inr rfl)).2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩), (harms i).2.2.2.2.2.2.2⟩
  have hubs (i : Fin m) : H ⊆ V(U.G) := by
    rintro w (hw | hw)
    · exact hw.symm ▸ (harms i).1.le.vertexSet_mono (harms i).1.left_mem
    · exact hw.symm ▸ (harms i).2.1.le.vertexSet_mono (harms i).2.1.left_mem
  have arm {z a : V} {L : Graph V E} (hH : H ⊆ V(U.G)) (hz : z ∈ H) (ha : a ∈ U.Ω.bar \ H)
      (hL : IsGraphPathWithEnds U.G L z a) (havoid : V(L) \ {z} ⊆ V(U.G) \ H)
      (hbar : V(L) ∩ U.Ω.bar ⊆ {z, a}) :
      ∃ L', IsGraphPathWithEnds S.G L' z (D.foot a) ∧
        (V(L') \ {z} ⊆ V(S.G) \ H) ∧ V(L') ∩ S.Ω.bar ⊆ {z, D.foot a} ∧
        D.foot a ∉ H ∧ V(L') = D.grow V(L) := by
    have hz' := hL.le.vertexSet_mono hL.left_mem
    have hfz := (D.fixed z hz' (fun h => h.2 hz)).1
    obtain ⟨L', hL', hLV⟩ := D.grow_path htr.1 hL (fun e => ha.2 (e ▸ hz))
      (fun _ hw => hbar ⟨hw.1, hw.2.1⟩)
    refine ⟨L', hfz ▸ hL', ?_, ?_, ?_, hLV⟩
    · rintro w ⟨hw, hwz⟩
      refine ⟨hL'.le.vertexSet_mono hw, fun hwH => ?_⟩
      obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.mp (hLV ▸ hw)
      have he : w = c := mem_singleton_iff.mp (D.core c (hL.le.vertexSet_mono hc) ▸ ⟨hwc, hH hwH⟩)
      exact (havoid ⟨he.symm ▸ hc, hwz⟩).2 hwH
    · rintro w ⟨hw, hwbar⟩
      obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.mp (hLV ▸ hw)
      obtain ⟨hcbar, rfl⟩ := D.outer c (hL.le.vertexSet_mono hc) w ⟨hwc, hwbar⟩
      rcases hbar ⟨hc, hcbar⟩ with he | he
      · exact Or.inl (he.symm ▸ hfz)
      · exact Or.inr (congrArg D.foot he)
    · intro he
      have ha' := hL.le.vertexSet_mono hL.right_mem
      have hh : D.foot a ∈ V(D.tail a) ∩ V(U.G) := ⟨(D.path a ha').right_mem, hH he⟩
      have he' : D.foot a = a := mem_singleton_iff.mp (D.core a ha' ▸ hh)
      exact ha.2 (he' ▸ he)
  choose P' hP hPa hPb hPf hPV using fun i =>
    arm (hubs i) (mem_insert x _) (hu i) (harms i).1 (harms i).2.2.1 (harms i).2.2.2.2.1
  choose Q' hQ hQa hQb hQf hQV using fun i =>
    arm (hubs i) (mem_insert_of_mem x (mem_singleton y)) (hv i) (harms i).2.1
      (harms i).2.2.2.1 (harms i).2.2.2.2.2.1
  refine ⟨x, y, D.foot ∘ u, D.foot ∘ v, P', Q', hxy, ?_,
    fun i => ⟨hP i, hQ i, hPa i, hQa i, hPb i, hQb i, hPf i, hQf i⟩, ?_⟩
  · intro a ha
    classical
    let b (i : Fin m) := if a i = D.foot (u i) then u i else v i
    have hb (i : Fin m) : b i = u i ∨ b i = v i := by simp only [b]; split_ifs <;> simp
    have hba : D.foot ∘ b = a := funext fun i => by
      dsimp only [Function.comp_apply, b]
      split_ifs with h
      · exact h.symm
      · exact ((ha i).resolve_left h).symm
    rw [← hba, ← List.map_ofFn]
    apply (D.clockwise _ ?_).mp (hord b hb)
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact (hb i).elim (fun h => h ▸ hu i) (fun h => h ▸ hv i)
  · intro i j hij
    rw [hPV, hQV, hPV, hQV, ← D.grow_union, ← D.grow_union]
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨hwi, hwn⟩ ⟨hwj, _⟩
    obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hwi
    obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.mp hwj
    have hcore (k : Fin m) : V(P k) ∪ V(Q k) ⊆ V(U.G) :=
      union_subset (harms k).1.le.vertexSet_mono (harms k).2.1.le.vertexSet_mono
    have he := D.same_origin (hcore i ha) (hcore j hb) hwa hwb
    have hna : a ∉ H := fun h => hwn
      (mem_singleton_iff.mp ((D.fixed a (hcore i ha) (fun h' => h'.2 h)).2 ▸ hwa) ▸ h)
    exact Set.disjoint_left.mp (hdis hij) ⟨ha, hna⟩ ⟨he.symm ▸ hb, hna⟩

private theorem BoundaryExtension.foot_injective {X : Set V} (D : BoundaryExtension S U X) :
    InjOn D.foot V(U.G) :=
  fun a ha b hb he => D.same_origin ha hb (D.path a ha).right_mem (he.symm ▸ (D.path b hb).right_mem)

private theorem BoundaryExtension.open_interval (D : BoundaryExtension S U U.Ω.bar)
    {a b w : V} (ha : a ∈ U.Ω.bar) (hb : b ∈ U.Ω.bar) (hw : w ∈ V(U.G)) :
    D.foot w ∈ S.Ω.interval (D.foot a) (D.foot b) ↔ w ∈ U.Ω.interval a b := by
  have he (x : V) (hx : x ∈ V(U.G)) : D.foot w = D.foot x ↔ w = x :=
    ⟨D.foot_injective hw hx, congrArg D.foot⟩
  by_cases h : w ∈ U.Ω.bar
  · have hc := D.clockwise [a, w, b] (by simpa using ⟨ha, h, hb⟩)
    simp only [CyclicPerm.interval, mem_ofPred_eq, mem_sdiff, mem_insert_iff, mem_singleton_iff,
      D.marked h, h, he a (U.bar_subset ha), he b (U.bar_subset hb), true_and, CyclicPerm.IsClockwise3]
    exact and_congr_right fun _ => hc.symm
  · refine ⟨fun h' => ?_, fun h' => (h h'.1.1).elim⟩
    exact (h (D.outer w hw _ ⟨(D.path w hw).right_mem, h'.1.1⟩).1).elim

private theorem BoundaryExtension.closed_interval (D : BoundaryExtension S U U.Ω.bar)
    {a b w : V} (ha : a ∈ U.Ω.bar) (hb : b ∈ U.Ω.bar) (hw : w ∈ V(U.G)) :
    D.foot w ∈ closedSocietyInterval S.Ω (D.foot a) (D.foot b) ↔ w ∈ closedSocietyInterval U.Ω a b := by
  have he (x : V) (hx : x ∈ V(U.G)) : D.foot w = D.foot x ↔ w = x :=
    ⟨D.foot_injective hw hx, congrArg D.foot⟩
  simp only [closedSocietyInterval, mem_union, mem_insert_iff, mem_singleton_iff,
    he a (U.bar_subset ha), he b (U.bar_subset hb), D.open_interval ha hb hw]

private theorem BoundaryExtension.grow_mono {X : Set V} (D : BoundaryExtension S U X)
    {A B : Set V} (h : A ⊆ B) : D.grow A ⊆ D.grow B := by
  intro w hw
  obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hw
  exact mem_iUnion₂.mpr ⟨a, h ha, hwa⟩

private theorem BoundaryExtension.grow_disjoint {X : Set V} (D : BoundaryExtension S U X)
    {A B : Set V} (hA : A ⊆ V(U.G)) (hB : B ⊆ V(U.G)) (hd : Disjoint A B) :
    Disjoint (D.grow A) (D.grow B) := by
  refine Set.disjoint_left.mpr fun w ha hb => ?_
  obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp ha
  obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.mp hb
  exact Set.disjoint_left.mp hd ha (D.same_origin (hA ha) (hB hb) hwa hwb ▸ hb)

private theorem BoundaryExtension.grow_bump (D : BoundaryExtension S U U.Ω.bar)
    (hGU : U.G ≤ S.G) {P : Graph V E} {a b : V} (hp : IsBump U P a b) :
    ∃ P', IsBump S P' (D.foot a) (D.foot b) ∧ V(P') = D.grow V(P) := by
  obtain ⟨P', hp', hV⟩ := D.grow_path hGU hp.1.1 hp.1.2.1 hp.2
  refine ⟨P', ⟨⟨hp', D.foot_injective.ne (U.bar_subset hp.1.2.2.1) (U.bar_subset hp.1.2.2.2) hp.1.2.1,
    D.marked hp.1.2.2.1, D.marked hp.1.2.2.2⟩, ?_⟩, hV⟩
  rintro w ⟨hw, hwbar⟩
  obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.mp (hV ▸ hw)
  obtain ⟨hcbar, rfl⟩ := D.outer c (hp.1.1.le.vertexSet_mono hc) w ⟨hwc, hwbar⟩
  rcases hp.2 ⟨hc, hcbar⟩ with h | h
  · exact Or.inl (congrArg D.foot h)
  · exact Or.inr (congrArg D.foot h)

private theorem BoundaryExtension.lift_neck (D : BoundaryExtension S U U.Ω.bar)
    (hGU : U.G ≤ S.G) {u v : V} (hu : u ∈ U.Ω.bar) (hv : v ∈ U.Ω.bar) (huv : u ≠ v)
    {L : Graph V E} {Z : Set V} (h : IsTurtleNeck U u v L Z) :
    V(L) ⊆ V(U.G) ∧ ∃ L' Z', IsTurtleNeck S (D.foot u) (D.foot v) L' Z' ∧
      V(L') ⊆ D.grow V(L) ∧ ∀ a ∈ U.Ω.bar, D.foot a ∈ Z' → a ∈ Z := by
  classical
  rcases h with ⟨hL, rfl⟩ | ⟨x, y, P, Q, hx, hy, hp, hq, hmeet, rfl, rfl⟩
  · obtain ⟨L', hL', hLV⟩ := D.grow_bump hGU hL
    exact ⟨hL.1.1.le.vertexSet_mono, L', ∅, Or.inl ⟨hL', rfl⟩, hLV.subset, fun _ _ h => h⟩
  have hpU := hp.1.1.le
  have hqU := hq.1.1.le
  have hxbar := hp.1.2.2.2
  have hybar := hq.1.2.2.2
  have hxU := U.bar_subset hxbar
  have hyU := U.bar_subset hybar
  have hLV := vertexSet_subgraphUnion U.G P Q
  refine ⟨hLV.symm ▸ union_subset hpU.vertexSet_mono hqU.vertexSet_mono, ?_⟩
  obtain ⟨P', hp', hP'⟩ := D.grow_bump hGU hp
  obtain ⟨Q', hq', hQ'⟩ := D.grow_bump hGU hq
  have hpSub : V(P') ⊆ D.grow V(subgraphUnion U.G P Q) :=
    hP'.symm ▸ D.grow_mono (hLV.symm ▸ subset_union_left)
  have hqSub : V(Q') ⊆ D.grow V(subgraphUnion U.G P Q) :=
    hQ'.symm ▸ D.grow_mono (hLV.symm ▸ subset_union_right)
  by_cases hxv : x = v
  · exact ⟨P', ∅, Or.inl ⟨hxv ▸ hp', rfl⟩, hpSub, fun _ _ h => h.elim⟩
  by_cases hyu : y = u
  · exact ⟨Q', ∅, Or.inl ⟨hyu ▸ ⟨hq'.1.symm, by simpa only [pair_comm] using hq'.2⟩, rfl⟩,
      hqSub, fun _ _ h => h.elim⟩
  have hmeet' : V(P) ∩ V(Q) ⊆ {x} := by
    intro w hw
    rcases (hmeet hw).1 with h | h
    · exact ((hmeet hw).2.elim (fun e => huv (h.symm.trans e)) (fun e => hyu (e.symm.trans h))).elim
    · exact h
  by_cases hxy : x = y
  · subst y
    by_cases hxS : x ∈ S.Ω.bar
    · have hfx : x = D.foot x := (D.outer x hxU x ⟨(D.path x hxU).left_mem, hxS⟩).2
      have htail : V(D.tail x) = {x} := by
        have hp := D.path x hxU
        rw [← hfx] at hp
        exact hp.eq_of_same_ends.1
      refine ⟨subgraphUnion S.G P' Q', {D.foot x}, Or.inr ⟨D.foot x, D.foot x, P', Q',
        (D.closed_interval hu hv hxU).mpr hx, (D.closed_interval hu hv hxU).mpr hy,
        hp', hq', ?_, rfl, by simp⟩, ?_, ?_⟩
      · rw [hP', hQ']
        rintro w ⟨hwp, hwq⟩
        obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hwp
        obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.mp hwq
        have hab := D.same_origin (hpU.vertexSet_mono ha) (hqU.vertexSet_mono hb) hwa hwb
        have hax : a = x := hmeet' ⟨ha, hab ▸ hb⟩
        have hwx : w = x := mem_singleton_iff.mp (htail ▸ (hax ▸ hwa))
        exact ⟨Or.inr (hwx.trans hfx), Or.inr (hwx.trans hfx)⟩
      · rw [vertexSet_subgraphUnion]
        exact union_subset hpSub hqSub
      · intro a ha hb
        simpa using D.foot_injective (U.bar_subset ha) hxU (mem_singleton_iff.mp hb)
    · have hPX : V(P) ∩ V(Q) = {x} := hmeet'.antisymm
        (singleton_subset_iff.mpr ⟨hp.1.1.right_mem, hq.1.1.right_mem⟩)
      have hB := hp.1.1.subgraphUnion hq.1.1.symm hPX
      obtain ⟨B, hB', hBV⟩ := D.extend_path hGU hB huv
      have houter {a : V} (ha : a ∈ V(U.G)) {w : V}
          (hw : w ∈ V(D.tail a) ∩ S.Ω.bar) : w = D.foot a := (D.outer a ha w hw).2
      refine ⟨B, ∅, Or.inl ⟨⟨⟨hB', D.foot_injective.ne (U.bar_subset hu) (U.bar_subset hv) huv,
        D.marked hu, D.marked hv⟩, ?_⟩, rfl⟩, ?_, fun _ _ h => h.elim⟩
      · rw [hBV, hLV]
        rintro w ⟨(hw | hw) | hw, hwbar⟩
        · exact Or.inl (houter (U.bar_subset hu) ⟨hw, hwbar⟩)
        · have hwU := (union_subset hpU.vertexSet_mono hqU.vertexSet_mono) hw
          have hw' := D.outer w hwU w ⟨(D.path w hwU).left_mem, hwbar⟩
          rcases hw with hw | hw
          · rcases hp.2 ⟨hw, hw'.1⟩ with he | he
            · exact Or.inl (he.trans (he ▸ hw'.2))
            · exact (hxS (he ▸ hwbar)).elim
          · rcases hq.2 ⟨hw, hw'.1⟩ with he | he
            · exact Or.inr (he.trans (he ▸ hw'.2))
            · exact (hxS (he ▸ hwbar)).elim
        · exact Or.inr (houter (U.bar_subset hv) ⟨hw, hwbar⟩)
      · rw [hBV]
        rintro w ((hw | hw) | hw)
        · exact mem_iUnion₂.mpr ⟨u, hB.left_mem, hw⟩
        · exact mem_iUnion₂.mpr ⟨w, hw, (D.path w (hB.le.vertexSet_mono hw)).left_mem⟩
        · exact mem_iUnion₂.mpr ⟨v, hB.right_mem, hw⟩
  · have hn : D.foot x ≠ D.foot y := D.foot_injective.ne hxU hyU hxy
    have ho : (S.Ω.IsClockwise3 (D.foot u) (D.foot x) (D.foot y) ∨ D.foot x = D.foot u ∨ D.foot y = D.foot v) ↔
        (U.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v) := by
      exact or_congr (D.clockwise [u, x, y] (by simpa using ⟨hu, hxbar, hybar⟩)).symm
        (or_congr ⟨D.foot_injective hxU (U.bar_subset hu), congrArg _⟩
          ⟨D.foot_injective hyU (U.bar_subset hv), congrArg _⟩)
    let Z' := if S.Ω.IsClockwise3 (D.foot u) (D.foot x) (D.foot y) ∨ D.foot x = D.foot u ∨ D.foot y = D.foot v
      then closedSocietyInterval S.Ω (D.foot x) (D.foot y) else closedSocietyInterval S.Ω (D.foot y) (D.foot x)
    refine ⟨subgraphUnion S.G P' Q', Z', Or.inr ⟨D.foot x, D.foot y, P', Q',
      (D.closed_interval hu hv hxU).mpr hx, (D.closed_interval hu hv hyU).mpr hy,
      hp', hq', ?_, rfl, by rw [ite_eq_right hn]⟩, ?_, ?_⟩
    · rw [hP', hQ']
      rintro w ⟨hwp, hwq⟩
      obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hwp
      obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.mp hwq
      have hab := D.same_origin (hpU.vertexSet_mono ha) (hqU.vertexSet_mono hb) hwa hwb
      have hax : a = x := hmeet' ⟨ha, hab ▸ hb⟩
      exact (((hmeet ⟨ha, hab ▸ hb⟩).2).elim (fun e => hxv (hax.symm.trans e))
        (fun e => hxy (hax.symm.trans e))).elim
    · rw [vertexSet_subgraphUnion]
      exact union_subset hpSub hqSub
    · intro a ha hz
      rw [ite_eq_right hxy]
      by_cases h : U.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v
      · rw [ite_eq_left h]
        exact (D.closed_interval hxbar hybar (U.bar_subset ha)).mp
          (by simpa only [Z', ite_eq_left (ho.mpr h)] using hz)
      · rw [ite_eq_right h]
        exact (D.closed_interval hybar hxbar (U.bar_subset ha)).mp
          (by simpa only [Z', ite_eq_right (fun hs => h (ho.mp hs))] using hz)

/-- Each boundary foot of a turtle can be extended along the ordered linkage.
A shared neck foot that becomes internal joins its two neck paths into one. -/
theorem HasOrderedTruncationLinkage.lift_turtle (hlink : HasOrderedTruncationLinkage S U)
    (htr : IsPlanarTruncation S U N) (ht : HasTurtle U) : HasTurtle S := by
  obtain ⟨u, v, P, L, Z, a, b, Q, hord, hp, hq, hn, hd, hpL, hqL, hbne, hb, hb₀, hb₁, hbody⟩ := ht
  obtain ⟨D⟩ := hlink.exists_boundaryExtension htr (X := U.Ω.bar) Subset.rfl
  have hmarks : ∀ x ∈ [u 0, u 1, v 0, v 1, u 2, v 2], x ∈ U.Ω.bar := hord.2.1
  have hu₂ : u 2 ∈ U.Ω.bar := hmarks _ (by simp)
  have hv₂ : v 2 ∈ U.Ω.bar := hmarks _ (by simp)
  have huv : u 2 ≠ v 2 := by
    have h := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hord.1).2).2).2).2
    simpa using (List.nodup_cons.mp h).1
  obtain ⟨A, hA, hAV⟩ := D.grow_bump htr.1 hp
  obtain ⟨B, hB, hBV⟩ := D.grow_bump htr.1 hq
  obtain ⟨hL, L', Z', hn', hLV, hZ⟩ := D.lift_neck htr.1 hu₂ hv₂ huv hn
  have ha (i : Fin 2) : a i ∈ U.Ω.bar := (hbody i).1.1.1.1
  have hbU (i : Fin 2) : b i ∈ V(U.G) := (hbody i).2.1.le.vertexSet_mono (hbody i).2.1.right_mem
  have hP₀ := hp.1.1.le.vertexSet_mono
  have hP₁ := hq.1.1.le.vertexSet_mono
  let Bdy := V(P 0) ∪ V(P 1)
  classical
  let b' (i : Fin 2) := if b i ∈ Bdy then b i else D.foot (b i)
  have hb'T (i : Fin 2) : b' i ∈ V(D.tail (b i)) := by
    dsimp only [b']
    split_ifs
    · exact (D.path _ (hbU i)).left_mem
    · exact (D.path _ (hbU i)).right_mem
  have hb₀' (i : Fin 2) : b' i ∈ V(A) ↔ b i ∈ V(P 0) :=
    hAV.symm ▸ D.mem_grow hP₀ (hbU i) (hb'T i)
  have hb₁' (i : Fin 2) : b' i ∈ V(B) ↔ b i ∈ V(P 1) :=
    hBV.symm ▸ D.mem_grow hP₁ (hbU i) (hb'T i)
  have b_interval_forward (i : Fin 2) :
      b' i ∈ closedSocietyInterval S.Ω (D.foot (v 2)) (D.foot (u 2)) ∨ b i ∈ Bdy := by
    by_cases hi : b i ∈ Bdy
    · exact Or.inr hi
    · have hj := (hb i).1.resolve_left hi
      exact Or.inl (by simpa only [b', ite_eq_right hi] using
        (D.closed_interval hv₂ hu₂ (hbU i)).mpr hj)
  have b_interval_back {x y : V} (hx : x ∈ U.Ω.bar) (hy : y ∈ U.Ω.bar) (i : Fin 2)
      (h : b' i ∈ closedSocietyInterval S.Ω (D.foot x) (D.foot y)) :
      b i ∈ closedSocietyInterval U.Ω x y := by
    have hbar : b' i ∈ S.Ω.bar := by
      rcases h with (h | h) | h
      · exact h.symm ▸ D.marked hx
      · exact h.symm ▸ D.marked hy
      · exact h.1.1
    have he := (D.outer _ (hbU i) _ ⟨hb'T i, hbar⟩).2
    exact (D.closed_interval hx hy (hbU i)).mp (he ▸ h)
  have closed_disjoint : Disjoint (closedSocietyInterval U.Ω (u 2) (v 2))
      (U.Ω.interval (v 2) (u 2)) := by
    refine Set.disjoint_left.mpr ?_
    rintro w ((e | e) | h) hw
    · exact hw.1.2 (Or.inr e)
    · exact hw.1.2 (Or.inl e)
    · exact Set.disjoint_left.mp (U.Ω.disjoint_interval_swap _ _) h hw
  have neck_bar : V(L) ∩ U.Ω.bar ⊆ closedSocietyInterval U.Ω (u 2) (v 2) := by
    rcases hn with ⟨hnL, _⟩ | ⟨x, y, F, J, hx, hy, hF, hJ, _, rfl, _⟩
    · exact hnL.2.trans subset_union_left
    · rw [vertexSet_subgraphUnion]
      rintro w ⟨hw | hw, hwB⟩
      · exact (hF.2 ⟨hw, hwB⟩).elim (fun e => Or.inl (Or.inl e)) (fun e => e.symm ▸ hx)
      · exact (hJ.2 ⟨hw, hwB⟩).elim (fun e => Or.inl (Or.inr e)) (fun e => e.symm ▸ hy)
  have a_off_neck (i : Fin 2) : a i ∉ V(L) := by
    have hi := (hbody i).1
    rcases hn with ⟨hnL, _⟩ | ⟨x, y, F, J, _, _, hF, hJ, _, rfl, rfl⟩
    · exact fun h => hi.1.1.2 (hnL.2 ⟨h, ha i⟩)
    · have hxy : x ∈ (if x = y then ({x} : Set V)
          else if U.Ω.IsClockwise3 (u 2) x y ∨ x = u 2 ∨ y = v 2 then closedSocietyInterval U.Ω x y
          else closedSocietyInterval U.Ω y x) ∧
          y ∈ (if x = y then ({x} : Set V)
          else if U.Ω.IsClockwise3 (u 2) x y ∨ x = u 2 ∨ y = v 2 then closedSocietyInterval U.Ω x y
          else closedSocietyInterval U.Ω y x) := by
        split_ifs with he
        · simp [he]
        · exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr rfl)⟩
        · exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl rfl)⟩
      rw [vertexSet_subgraphUnion]
      rintro (h | h)
      · exact (hF.2 ⟨h, ha i⟩).elim (fun e => hi.1.1.2 (Or.inl e)) (fun e => hi.2 (e.symm ▸ hxy.1))
      · exact (hJ.2 ⟨h, ha i⟩).elim (fun e => hi.1.1.2 (Or.inr e)) (fun e => hi.2 (e.symm ▸ hxy.2))
  have outside {w : V} (hc : U.Ω.IsClockwiseSeq [w, u 2, v 2]) : w ∉ U.Ω.interval (u 2) (v 2) := by
    have h := U.Ω.isClockwise3_iff.mp hc
    have hswap : w ∈ U.Ω.interval (v 2) (u 2) :=
      ⟨⟨h.2.2.2.1, fun h' => h'.elim h.2.1 h.1⟩, U.Ω.isClockwise3_rotate (U.Ω.isClockwise3_rotate hc)⟩
    exact fun hw => Set.disjoint_left.mp (U.Ω.disjoint_interval_swap _ _) hw hswap
  have a_off_legs (i : Fin 2) : a i ∉ Bdy := by
    have hi := (hbody i).1.1
    rintro (h | h)
    · rcases hp.2 ⟨h, ha i⟩ with e | e
      · exact outside (hord.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
          (e ▸ hi)
      · exact outside (hord.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
          (e ▸ hi)
    · rcases hq.2 ⟨h, ha i⟩ with e | e
      · exact outside (hord.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
          (e ▸ hi)
      · exact outside (hord.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
          (e ▸ hi)
  have body (i : Fin 2) : ∃ T, (D.foot (a i) ∈ S.Ω.interval (D.foot (u 2)) (D.foot (v 2)) \ Z') ∧
      IsGraphPathWithEnds S.G T (D.foot (a i)) (b' i) ∧
      Disjoint (V(T) \ {D.foot (a i), b' i}) (V(A) ∪ V(B) ∪ V(L') ∪ S.Ω.bar) := by
    have hi := hbody i
    have haU := U.bar_subset (ha i)
    have hia : D.foot (a i) ∈ S.Ω.interval (D.foot (u 2)) (D.foot (v 2)) \ Z' :=
      ⟨(D.open_interval hu₂ hv₂ haU).mpr hi.1.1, fun h => hi.1.2 (hZ _ (ha i) h)⟩
    have extend : ∃ T, IsGraphPathWithEnds S.G T (D.foot (a i)) (b' i) ∧ V(T) ⊆ D.grow V(Q i) ∧
        (b i ∈ Bdy → V(T) ∩ V(D.tail (b i)) ⊆ {b' i}) := by
      by_cases hkeep : b i ∈ Bdy
      · have hmeet : V(D.tail (a i)) ∩ V(Q i) = {a i} :=
          (show V(D.tail (a i)) ∩ V(Q i) ⊆ {a i} from fun _ h =>
            D.core _ haU ▸ ⟨h.1, hi.2.1.le.vertexSet_mono h.2⟩).antisymm
            (singleton_subset_iff.mpr ⟨(D.path _ haU).left_mem, hi.2.1.left_mem⟩)
        refine ⟨subgraphUnion S.G (D.tail (a i)) (Q i), ?_, ?_, ?_⟩
        · simp only [b', ite_eq_left hkeep]
          exact (D.path _ haU).symm.subgraphUnion (hi.2.1.mono htr.1) hmeet
        · rw [vertexSet_subgraphUnion]
          rintro w (hw | hw)
          · exact mem_iUnion₂.mpr ⟨_, hi.2.1.left_mem, hw⟩
          · exact mem_iUnion₂.mpr ⟨w, hw, (D.path _ (hi.2.1.le.vertexSet_mono hw)).left_mem⟩
        · intro _
          rw [vertexSet_subgraphUnion, show b' i = b i from ite_eq_left hkeep]
          rintro w ⟨hw | hw, hwB⟩
          · exact ((a_off_legs i) (D.same_origin haU (hbU i) hw hwB ▸ hkeep)).elim
          · exact D.core _ (hbU i) ▸ ⟨hwB, hi.2.1.le.vertexSet_mono hw⟩
      · have hne : a i ≠ b i := by
          intro e
          have h := (hb i).1.resolve_left hkeep
          rcases h with (h | h) | h
          · exact hi.1.1.1.2 (Or.inr (e.trans h))
          · exact hi.1.1.1.2 (Or.inl (e.trans h))
          · exact Set.disjoint_left.mp (U.Ω.disjoint_interval_swap _ _) hi.1.1 (e.symm ▸ h)
        have hQbar : V(Q i) ∩ U.Ω.bar ⊆ {a i, b i} := by
          intro w hw
          by_contra hne'
          exact Set.disjoint_left.mp hi.2.2 ⟨hw.1, hne'⟩ (Or.inr hw.2)
        obtain ⟨T, hT, hTV⟩ := D.grow_path htr.1 hi.2.1 hne hQbar
        exact ⟨T, (show b' i = D.foot (b i) from ite_eq_right hkeep).symm ▸ hT,
          hTV.subset, fun h => (hkeep h).elim⟩
    obtain ⟨T, hT, hTV, hkeep⟩ := extend
    refine ⟨T, hia, hT, Set.disjoint_left.mpr ?_⟩
    rintro w ⟨hw, hwend⟩ (havo | havo)
    · have hsmall : V(A) ∪ V(B) ∪ V(L') ⊆ D.grow (Bdy ∪ V(L)) := by
        rw [hAV, hBV, D.grow_union, D.grow_union]
        exact union_subset_union subset_rfl hLV
      obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.mp (hTV hw)
      have hcore : c ∈ Bdy ∪ V(L) :=
        (D.mem_grow (union_subset (union_subset hP₀ hP₁) hL)
          (hi.2.1.le.vertexSet_mono hc) hwc).mp (hsmall havo)
      have hcend : c ∈ ({a i, b i} : Set V) := by
        by_contra h
        exact Set.disjoint_left.mp hi.2.2 ⟨hc, h⟩ (Or.inl hcore)
      rcases hcend with rfl | rfl
      · exact hcore.elim (a_off_legs i) (a_off_neck i)
      · by_cases h : b i ∈ Bdy
        · exact hwend (Or.inr (hkeep h ⟨hw, hwc⟩))
        · have hbI := (hb i).1.resolve_left h
          rcases hbI with hbI | hbI
          · exact (hb i).2 (hbI.elim Or.inr Or.inl)
          · exact Set.disjoint_left.mp closed_disjoint
              (neck_bar ⟨hcore.resolve_left h, hbI.1.1⟩) hbI
    · obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.mp (hTV hw)
      have ho := D.outer c (hi.2.1.le.vertexSet_mono hc) w ⟨hwc, havo⟩
      have hcend : c ∈ ({a i, b i} : Set V) := by
        by_contra h
        exact Set.disjoint_left.mp hi.2.2 ⟨hc, h⟩ (Or.inr ho.1)
      rcases hcend with rfl | rfl
      · exact hwend (Or.inl ho.2)
      · by_cases h : b i ∈ Bdy
        · exact hwend (Or.inr (hkeep h ⟨hw, hwc⟩))
        · exact hwend (Or.inr (by simpa only [b', ite_eq_right h, mem_singleton_iff] using ho.2))
  choose Q' hQa hQ hQd using body
  refine ⟨D.foot ∘ u, D.foot ∘ v, ![A, B], L', Z', D.foot ∘ a, b', Q',
    (D.clockwise _ hmarks).mp hord, hA, hB, hn', ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, fun i => ⟨hQa i, hQ i, hQd i⟩⟩
  · change Disjoint V(A) V(B)
    rw [hAV, hBV]
    exact D.grow_disjoint hP₀ hP₁ hd
  · change Disjoint V(A) V(L')
    rw [hAV]
    exact (D.grow_disjoint hP₀ hL hpL).mono_right hLV
  · change Disjoint V(B) V(L')
    rw [hBV]
    exact (D.grow_disjoint hP₁ hL hqL).mono_right hLV
  · intro he
    exact hbne (D.same_origin (hbU 0) (hbU 1) (hb'T 0) (he.symm ▸ hb'T 1))
  · intro i
    refine ⟨?_, ?_⟩
    · rcases b_interval_forward i with h | h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl ((hb₀' i).mpr h))
      · exact Or.inl (Or.inr ((hb₁' i).mpr h))
    · rintro (h | h)
      · exact (hb i).2 (Or.inl (D.same_origin (hbU i) (U.bar_subset hu₂) (hb'T i)
          (h.symm ▸ (D.path _ (U.bar_subset hu₂)).right_mem)))
      · exact (hb i).2 (Or.inr (D.same_origin (hbU i) (U.bar_subset hv₂) (hb'T i)
          (h.symm ▸ (D.path _ (U.bar_subset hv₂)).right_mem)))
  · intro h
    apply hb₀
    rintro w (rfl | rfl)
    · exact (h (Or.inl rfl)).elim (fun h' => Or.inl ((hb₀' 0).mp h'))
        (fun h' => Or.inr (b_interval_back hv₂ (hmarks _ (by simp)) 0 h'))
    · exact (h (Or.inr rfl)).elim (fun h' => Or.inl ((hb₀' 1).mp h'))
        (fun h' => Or.inr (b_interval_back hv₂ (hmarks _ (by simp)) 1 h'))
  · intro h
    apply hb₁
    rintro w (rfl | rfl)
    · exact (h (Or.inl rfl)).elim (fun h' => Or.inl ((hb₁' 0).mp h'))
        (fun h' => Or.inr (b_interval_back (hmarks _ (by simp)) hu₂ 0 h'))
    · exact (h (Or.inr rfl)).elim (fun h' => Or.inl ((hb₁' 1).mp h'))
        (fun h' => Or.inr (b_interval_back (hmarks _ (by simp)) hu₂ 1 h'))

/-- The annular linkage extends a windmill's boundary feet while retaining
the common hub itself. In particular a hub on the inner boundary does
not acquire a common path segment shared by its spokes. -/
theorem HasOrderedTruncationLinkage.lift_windmill {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (hlink : HasOrderedTruncationLinkage S U)
    (htr : IsPlanarTruncation S U N) (h : IsWindmill U x u z v P Q) :
    ∃ (u' z' v' : Fin m → V) (P' Q' : Fin m → Graph V E), IsWindmill S x u' z' v' P' Q' := by
  classical
  obtain ⟨f, R, hR, hd, ho⟩ := hlink
  have outer_core {a : V} (ha : a ∈ V(U.G)) (ha' : a ∈ S.Ω.bar) : a ∈ U.Ω.bar :=
    htr.2.2.2.2.2.1 ▸ ⟨ha, N.bar_subset (htr.2.2.2.1.symm ▸ ha')⟩
  have fixed {a : V} (ha : a ∈ U.Ω.bar) (ha' : a ∈ S.Ω.bar) : a = f a :=
    mem_singleton_iff.mp ((hR a ha).2.2.2 ▸ ⟨(hR a ha).2.1.left_mem, ha'⟩)
  have firstOnly {a b : V} (hb : b ∈ U.Ω.bar) (ha : a ∈ V(U.G)) (hr : a ∈ V(R b)) : a = b :=
    mem_singleton_iff.mp ((hR b hb).2.2.1 ▸ ⟨hr, ha⟩)
  have hu (i : Fin m) : u i ∈ U.Ω.bar := (h.2.2.1 i).1.1.2.2.1
  have hv (i : Fin m) : v i ∈ U.Ω.bar := (h.2.2.1 i).1.1.2.2.2
  have hz (i : Fin m) : z i ∈ U.Ω.bar := h.2.1.2.1 _ (List.mem_flatten.mpr
    ⟨[u i, z i, v i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
  let C (a : V) : Set V := if a ∈ U.Ω.bar \ {x} then V(R a) else {a}
  have hCmem (a : V) : a ∈ C a := by
    by_cases ha : a ∈ U.Ω.bar \ {x}
    · simpa only [C, ite_eq_left ha] using (hR a ha.1).2.1.left_mem
    · rw [show C a = {a} from ite_eq_right ha]
      exact mem_singleton a
  have hCx : C x = {x} := by simp [C]
  have hCdis : V(U.G).Pairwise fun a b => Disjoint (C a) (C b) := by
    intro a ha b hb hne
    by_cases ha' : a ∈ U.Ω.bar \ {x} <;> by_cases hb' : b ∈ U.Ω.bar \ {x}
    · simpa only [C, ite_eq_left ha', ite_eq_left hb'] using hd ha'.1 hb'.1 hne
    · rw [show C a = V(R a) from ite_eq_left ha', show C b = {b} from ite_eq_right hb', disjoint_singleton_right]
      exact fun hr => hne (firstOnly ha'.1 hb hr).symm
    · rw [show C a = {a} from ite_eq_right ha', show C b = V(R b) from ite_eq_left hb', disjoint_singleton_left]
      exact fun hr => hne (firstOnly hb'.1 ha hr)
    · simpa only [C, ite_eq_right ha', ite_eq_right hb', disjoint_singleton] using hne
  let grow (A : Set V) := ⋃ a ∈ A, C a
  have growDis {A B : Set V} (hA : A ⊆ V(U.G)) (hB : B ⊆ V(U.G))
      (hAB : Disjoint (A \ {x}) (B \ {x})) : Disjoint (grow A \ {x}) (grow B \ {x}) := by
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨hwA, hwx⟩ ⟨hwB, _⟩
    obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hwA
    obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.mp hwB
    have he : a = b := by
      by_contra hne
      exact Set.disjoint_left.mp (hCdis (hA ha) (hB hb) hne) hwa hwb
    subst b
    have hax : a ∉ ({x} : Set V) := by
      rintro rfl
      exact hwx (hCx ▸ hwa)
    exact Set.disjoint_left.mp hAB ⟨ha, hax⟩ ⟨hb, hax⟩
  have extend {L : Graph V E} (hL : L ≤ U.G) {a : V}
      (ha : a ∈ U.Ω.bar) (haL : a ∈ V(L)) : V(L) ∩ V(R a) = {a} := by
    refine Subset.antisymm (fun _ hw => firstOnly ha (hL.vertexSet_mono hw.1) hw.2)
      (singleton_subset_iff.mpr ⟨haL, (hR a ha).2.1.left_mem⟩)
  let P₀ (i : Fin m) := subgraphUnion S.G (R (u i)) (P i)
  let P' (i : Fin m) := subgraphUnion S.G (P₀ i) (R (v i))
  let Q' (i : Fin m) := subgraphUnion S.G (Q i) (R (z i))
  have hP₀v (i : Fin m) : V(P₀ i) = V(R (u i)) ∪ V(P i) := vertexSet_subgraphUnion _ _ _
  have hP'v (i : Fin m) : V(P' i) = (V(R (u i)) ∪ V(P i)) ∪ V(R (v i)) := by
    change V(subgraphUnion S.G (P₀ i) (R (v i))) = _
    rw [vertexSet_subgraphUnion, hP₀v]
  have hQ'v (i : Fin m) : V(Q' i) = V(Q i) ∪ V(R (z i)) := vertexSet_subgraphUnion _ _ _
  have hP' (i : Fin m) : IsGraphPathWithEnds S.G (P' i) (f (u i)) (f (v i)) := by
    have hb := (h.2.2.1 i).1.1
    have h₀ := (hR _ (hu i)).2.1.symm.subgraphUnion (hb.1.mono htr.1)
      ((inter_comm _ _).trans (extend hb.1.le (hu i) hb.1.left_mem))
    have hsep : V(P₀ i) ∩ V(R (v i)) = {v i} := by
      rw [hP₀v, union_inter_distrib_right, (hd (hu i) (hv i) hb.2.1).inter_eq, empty_union]
      exact extend hb.1.le (hv i) hb.1.right_mem
    exact h₀.subgraphUnion (hR _ (hv i)).2.1 hsep
  have hQ' (i : Fin m) : IsGraphPathWithEnds S.G (Q' i) x (f (z i)) := by
    have hq := (h.2.2.1 i).2.2.2.1
    exact (hq.mono htr.1).subgraphUnion (hR _ (hz i)).2.1
      (extend hq.le (hz i) hq.right_mem)
  have tail {a : V} (ha : a ∈ U.Ω.bar) (hne : a ≠ x) :
      V(R a) ⊆ C a := by rw [show C a = V(R a) from ite_eq_left ⟨ha, hne⟩]
  have hPgrow (i : Fin m) : V(P' i) ⊆ grow V(P i) := by
    have hi := h.2.2.1 i
    rw [hP'v]
    rintro w ((hw | hw) | hw)
    · exact mem_iUnion₂.mpr ⟨u i, hi.1.1.1.left_mem,
        tail (hu i) (fun he => hi.2.1 (he ▸ hi.1.1.1.left_mem)) hw⟩
    · exact mem_iUnion₂.mpr ⟨w, hw, hCmem w⟩
    · exact mem_iUnion₂.mpr ⟨v i, hi.1.1.1.right_mem,
        tail (hv i) (fun he => hi.2.1 (he ▸ hi.1.1.1.right_mem)) hw⟩
  have hQgrow (i : Fin m) : V(Q' i) ⊆ grow V(Q i) := by
    have hi := h.2.2.1 i
    rw [hQ'v]
    rintro w (hw | hw)
    · exact mem_iUnion₂.mpr ⟨w, hw, hCmem w⟩
    · exact mem_iUnion₂.mpr ⟨z i, hi.2.2.2.1.right_mem, tail (hz i) hi.2.2.1 hw⟩
  have bar_tail {a w : V} (ha : a ∈ U.Ω.bar) (hw : w ∈ V(R a)) (hw' : w ∈ S.Ω.bar) :
      w = f a := mem_singleton_iff.mp ((hR a ha).2.2.2 ▸ ⟨hw, hw'⟩)
  refine ⟨f ∘ u, f ∘ z, f ∘ v, P', Q', htr.1.vertexSet_mono h.1, ?_, ?_, ?_⟩
  · have hbar (a : V) (ha : a ∈ (List.ofFn (fun i => [u i, z i, v i])).flatten) :
        a ∈ U.Ω.bar := h.2.1.2.1 a ha
    have horder := (ho _ hbar).mp h.2.1
    simpa only [List.map_flatten, List.map_ofFn, Function.comp_def, List.map_cons, List.map_nil] using horder
  · intro i
    have hi := h.2.2.1 i
    have hPx : x ∉ V(P' i) := by
      intro hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hPgrow i hx)
      by_cases ha' : a ∈ U.Ω.bar \ {x}
      · have hm : x ∈ V(R a) := (show C a = V(R a) from ite_eq_left ha') ▸ hxa
        exact hi.2.1 ((firstOnly ha'.1 h.1 hm).symm ▸ ha)
      · have he : x = a := mem_singleton_iff.mp ((show C a = {a} from ite_eq_right ha') ▸ hxa)
        exact hi.2.1 (he.symm ▸ ha)
    have hp := hi.1.1
    have hq := hi.2.2.2.1
    refine ⟨⟨⟨hP' i, ?_, (hR _ (hu i)).1, (hR _ (hv i)).1⟩, ?_⟩, hPx, ?_, hQ' i, ?_, ?_⟩
    · intro he
      change f (u i) = f (v i) at he
      exact Set.disjoint_left.mp (hd (hu i) (hv i) hp.2.1)
        (hR _ (hu i)).2.1.right_mem (he.symm ▸ (hR _ (hv i)).2.1.right_mem)
    · rw [hP'v]
      rintro w ⟨(hw | hw) | hw, hwbar⟩
      · exact Or.inl (bar_tail (hu i) hw hwbar)
      · rcases hi.1.2 ⟨hw, outer_core (hp.1.le.vertexSet_mono hw) hwbar⟩ with he | he
        · exact Or.inl (he.trans (fixed (hu i) (he ▸ hwbar)))
        · exact Or.inr (he.trans (fixed (hv i) (he ▸ hwbar)))
      · exact Or.inr (bar_tail (hv i) hw hwbar)
    · intro he
      change f (z i) = x at he
      have hfx : f (z i) ∈ V(U.G) := he.symm ▸ h.1
      exact hi.2.2.1 ((firstOnly (hz i) hfx (hR _ (hz i)).2.1.right_mem).symm.trans he)
    · rw [hQ'v]
      rintro w ⟨hw | hw, hwbar⟩
      · rcases hi.2.2.2.2.1 ⟨hw, outer_core (hq.le.vertexSet_mono hw) hwbar⟩ with he | he
        · exact Or.inl he
        · exact Or.inr (he.trans (fixed (hz i) (he ▸ hwbar)))
      · exact Or.inr (bar_tail (hz i) hw hwbar)
    · refine Set.disjoint_left.mpr fun w hwP hwQ => ?_
      have hdis := growDis hp.1.le.vertexSet_mono hq.le.vertexSet_mono
        (hi.2.2.2.2.2.mono sdiff_subset sdiff_subset)
      have hn : w ∉ ({x} : Set V) := fun he => hPx (he ▸ hwP)
      exact Set.disjoint_left.mp hdis ⟨hPgrow i hwP, hn⟩ ⟨hQgrow i hwQ, hn⟩
  · intro i j hij
    let A (i : Fin m) := V(P i) ∪ V(Q i)
    have hA (i : Fin m) : A i ⊆ V(U.G) :=
      union_subset (h.2.2.1 i).1.1.1.le.vertexSet_mono (h.2.2.1 i).2.2.2.1.le.vertexSet_mono
    have hsub (i : Fin m) : V(P' i) ∪ V(Q' i) ⊆ grow (A i) := by
      have mono {B : Set V} (hB : B ⊆ A i) : grow B ⊆ grow (A i) := by
        intro w hw
        obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hw
        exact mem_iUnion₂.mpr ⟨a, hB ha, hwa⟩
      exact union_subset ((hPgrow i).trans (mono subset_union_left))
        ((hQgrow i).trans (mono subset_union_right))
    have hsub' (i : Fin m) : (V(P' i) ∪ V(Q' i)) \ {x} ⊆ grow (A i) \ {x} :=
      fun _ hw => ⟨hsub i hw.1, hw.2⟩
    exact (growDis (hA i) (hA j) (h.2.2.2 hij)).mono (hsub' i) (hsub' j)

/-- A windmill in an ordered linked truncation gives the classification
in the original society once it has eighteen vanes. -/
theorem nearlyRural_or_obstruction_of_windmill_in_linked_truncation {m : ℕ} {x : V}
    {u z v : Fin m → V} {P Q : Fin m → Graph V E} (hlink : HasOrderedTruncationLinkage S U)
    (htr : IsPlanarTruncation S U N) (hc : S.IsKConnected 5)
    (h : IsWindmill U x u z v P Q) (hm : 18 ≤ m) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  obtain ⟨_, _, _, _, _, hW⟩ := hlink.lift_windmill htr h
  exact nearlyRural_or_obstruction_of_large_windmill hW hc hm

private theorem exists_minimum_ordered_linked_planarTruncation_satisfying {k : ℕ}
    (hcos : IsCosmopolitan S k) (hk : 1 ≤ k) (P : Society V E → Prop) (hP : P S) :
    ∃ U : Society V E, ∃ N, IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧
      P U ∧ ∀ (W : Society V E) (I : Neighborhood V E), P W → IsPlanarTruncation U W I →
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard ∧
          (V(U.G).ncard = V(W.G).ncard → E(U.G).ncard ≤ E(W.G).ncard) := by
  classical
  let candidate (v e : ℕ) := ∃ U : Society V E, ∃ N,
    IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧ P U ∧
      V(U.G).ncard = v ∧ E(U.G).ncard = e
  have hex : ∃ v, ∃ e, candidate v e := by
    obtain ⟨N, hN⟩ := exists_reflexive_planarTruncation S
    exact ⟨_, _, S, N, hN, HasOrderedTruncationLinkage.refl S, hP, rfl, rfl⟩
  have hminv : ∃ e, candidate (Nat.find hex) e := Nat.find_spec hex
  obtain ⟨U, N, hN, hlink, hPU, hv, he⟩ := Nat.find_spec hminv
  refine ⟨U, N, hN, hlink, hPU, fun W I hPW hI hlink' => ?_⟩
  have hne : U.Ω.bar.Nonempty := by
    rcases U.Ω.bar.eq_empty_or_nonempty with hbar | hbar
    · have hh := hcos U N hN
      simp [hbar] at hh
      omega
    · exact hbar
  obtain ⟨J, hJ⟩ := hN.trans hI hne
  have hl := hlink.trans hlink' hN hI.1
  refine ⟨hv.symm ▸ Nat.find_min' hex ⟨_, W, J, hJ, hl, hPW, rfl, rfl⟩, ?_⟩
  intro h
  rw [he]
  exact Nat.find_min' hminv ⟨W, J, hJ, hl, hPW, h.symm.trans hv, rfl⟩

/-- Among the smallest ordered-linked planar truncations, an edge-minimal
one also admits no further ordered-linked descent preserving vertex count. -/
theorem exists_vertex_edge_minimum_ordered_linked_planarTruncation {k : ℕ}
    (hcos : IsCosmopolitan S k) (hk : 1 ≤ k) :
    ∃ U : Society V E, ∃ N, IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧
      ∀ (W : Society V E) (I : Neighborhood V E), IsPlanarTruncation U W I →
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard ∧
          (V(U.G).ncard = V(W.G).ncard → E(U.G).ncard ≤ E(W.G).ncard) := by
  obtain ⟨U, N, hN, hlink, _, hmin⟩ :=
    exists_minimum_ordered_linked_planarTruncation_satisfying hcos hk (fun _ => True) trivial
  exact ⟨U, N, hN, hlink, fun W I => hmin W I trivial⟩

/-- There is a smallest planar truncation among those with an ordered
linkage of their full boundary. Any further planar truncation carrying
such a linkage has at least as many vertices. -/
theorem exists_minimum_ordered_linked_planarTruncation {k : ℕ}
    (hcos : IsCosmopolitan S k) (hk : 1 ≤ k) :
    ∃ U : Society V E, ∃ N, IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧
      ∀ (W : Society V E) (I : Neighborhood V E), IsPlanarTruncation U W I →
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard := by
  obtain ⟨U, N, hN, hlink, hmin⟩ := exists_vertex_edge_minimum_ordered_linked_planarTruncation hcos hk
  exact ⟨U, N, hN, hlink, fun W I ht hl => (hmin W I ht hl).1⟩

/-- Minimising among ordered linked truncations of fixed nest depth
permits descent by any further truncation that retains that depth. -/
theorem exists_minimum_nested_ordered_linked_planarTruncation {k s : ℕ}
    (hcos : IsCosmopolitan S k) (hk : 1 ≤ k) (hn : IsNestedSociety S s) :
    ∃ U : Society V E, ∃ N, IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧
      IsNestedSociety U s ∧ ∀ (W : Society V E) (I : Neighborhood V E), IsNestedSociety W s →
        IsPlanarTruncation U W I → HasOrderedTruncationLinkage U W →
        V(U.G).ncard ≤ V(W.G).ncard :=
  by
    obtain ⟨U, N, ht, hl, hUn, hmin⟩ :=
      exists_minimum_ordered_linked_planarTruncation_satisfying hcos hk (fun U => IsNestedSociety U s) hn
    exact ⟨U, N, ht, hl, hUn, fun W I hn ht hl => (hmin W I hn ht hl).1⟩

end Paper2.ExtKNTW18
