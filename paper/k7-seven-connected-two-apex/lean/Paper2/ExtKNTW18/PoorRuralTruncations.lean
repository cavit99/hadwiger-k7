module

public import Paper2.ExtKNTW18.Cosmopolitan
public import Paper2.ExtKNTW18.Windmills
import Paper2.ExtKNTW18.Depth
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.Section2c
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
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard := by
  classical
  let candidate (v : ℕ) := ∃ U : Society V E, ∃ N,
    IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧ P U ∧ V(U.G).ncard = v
  have hex : ∃ v, candidate v := by
    obtain ⟨N, hN⟩ := exists_reflexive_planarTruncation S
    exact ⟨_, S, N, hN, HasOrderedTruncationLinkage.refl S, hP, rfl⟩
  obtain ⟨U, N, hN, hlink, hPU, he⟩ := Nat.find_spec hex
  refine ⟨U, N, hN, hlink, hPU, fun W I hPW hI hlink' => ?_⟩
  have hne : U.Ω.bar.Nonempty := by
    rcases U.Ω.bar.eq_empty_or_nonempty with hbar | hbar
    · have hh := hcos U N hN
      simp [hbar] at hh
      omega
    · exact hbar
  obtain ⟨J, hJ⟩ := hN.trans hI hne
  rw [he]
  exact Nat.find_min' hex ⟨W, J, hJ, hlink.trans hlink' hN hI.1, hPW, rfl⟩

/-- There is a smallest planar truncation among those with an ordered
linkage of their full boundary. Any further planar truncation carrying
such a linkage has at least as many vertices. -/
theorem exists_minimum_ordered_linked_planarTruncation {k : ℕ}
    (hcos : IsCosmopolitan S k) (hk : 1 ≤ k) :
    ∃ U : Society V E, ∃ N, IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧
      ∀ (W : Society V E) (I : Neighborhood V E), IsPlanarTruncation U W I →
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard := by
  obtain ⟨U, N, hN, hlink, _, hmin⟩ :=
    exists_minimum_ordered_linked_planarTruncation_satisfying hcos hk (fun _ => True) trivial
  exact ⟨U, N, hN, hlink, fun W I => hmin W I trivial⟩

/-- Minimising among ordered linked truncations of fixed nest depth
permits descent by any further truncation that retains that depth. -/
theorem exists_minimum_nested_ordered_linked_planarTruncation {k s : ℕ}
    (hcos : IsCosmopolitan S k) (hk : 1 ≤ k) (hn : IsNestedSociety S s) :
    ∃ U : Society V E, ∃ N, IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧
      IsNestedSociety U s ∧ ∀ (W : Society V E) (I : Neighborhood V E), IsNestedSociety W s →
        IsPlanarTruncation U W I → HasOrderedTruncationLinkage U W →
        V(U.G).ncard ≤ V(W.G).ncard :=
  exists_minimum_ordered_linked_planarTruncation_satisfying hcos hk (fun U => IsNestedSociety U s) hn

end Paper2.ExtKNTW18
