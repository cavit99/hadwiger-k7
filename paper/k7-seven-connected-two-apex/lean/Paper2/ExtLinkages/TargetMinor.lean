module

public import Paper2.ExtLinkages.TargetSweep
public import Paper2.ExtLinkages.ForkSpecial
public import Paper2.ExtLinkages.TemplateCap
public import Paper2.ExtLinkages.TurtleForkExtraction
import GraphMinor.GM09.Section10g

/-! A target with no exterior path between distinct marked leaves
combs to its subdivided cap on a rooted cylinder. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.GM22

private theorem cap_minor_of_target_in_strict_core {V W : Type} [Finite V]
    {G : SimpleGraph V} {F : SimpleGraph W} {S T : Society V (Sym2 V)}
    {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T N) {w : ℕ}
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w) (hn : N.HasBreadthGe (2 * w + 8))
    {m j r : ℕ} (J : TargetTemplate (m + j) r) (hr : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10)
    (hleaves : ∀ i, i ∈ J.leaves ↔ i.val < m) {Ω : CyclicPerm V}
    (hΩ : Ω = N.Ω ∨ Ω = N.Ω.reverse) {fixed c : Fin (m + j) → V}
    (hcw : Ω.IsClockwiseSeq (List.ofFn fun i : Fin m => fixed (i.castAdd j)))
    (hbar : N.Ω.bar = range fun i : Fin m => fixed (i.castAdd j))
    (hc : J.Placement fixed c) (P : SubdivisionPaths S.G c J.a J.b)
    (hcore : ∀ i ∉ J.leaves, c i ∈ V(T.G) \ N.Ω₀.bar)
    (hNo : ∀ (Q : SubdivisionPaths S.G c J.a J.b) {A : Graph V (Sym2 V)} {x y : V},
      A ≤ Q.supportGraph → IsGraphPathWithEnds N.G A x y → x ∈ N.Ω.bar → y ∈ N.Ω.bar → x = y)
    (certificate : IsMinor F (cappedCylinder (rails := m) (junctions := j)
      (List.ofFn fun i => (J.a i, J.b i)))) : IsMinor F G := by
  classical
  have marked (i : Fin (m + j)) (hi : i ∈ J.leaves) : fixed i ∈ N.Ω.bar := by
    rw [hbar]
    exact ⟨⟨i.val, (hleaves i).mp hi⟩, rfl⟩
  obtain ⟨T', N', D', C, Q, hcomp', hΩ', hclean, hC, hCo, hCi, hcore', hinj, hshared, hav, hN'⟩ :=
    target_with_clear_rings_in_strict_core (s := 5) hSG hcomp hwidth hn J hc P marked hcore
  have hLC (i : Fin (m + j)) (hi : i ∈ J.leaves) : c i ∈ N'.Ω.bar :=
    (hc.1 i hi).symm ▸ hΩ'.symm ▸ marked i hi
  have hMark : N'.Ω.bar ⊆ range c := by
    rw [hΩ', hbar]
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castAdd j, hc.1 _ ((hleaves _).mpr i.isLt)⟩
  have hOut (i : Fin r) (ha : J.a i ∈ J.leaves) (hb : J.b i ∈ J.leaves) :
      ¬ Q.path i ≤ N'.G := by
    intro he
    exact hinj.ne (J.noLoop i) (hNo Q (Q.path_le_supportGraph i)
      ((Q.ends i).of_le (he.trans hN')) ((hc.1 _ ha).symm ▸ marked _ ha)
      ((hc.1 _ hb).symm ▸ marked _ hb))
  obtain ⟨c', Qc, L, hcinj, hcK, hL, hLd, hLcap, hCcap⟩ :=
    cap_and_radials_of_target_in_core hcomp' hclean (disjoint_bar_bar₀_of_isNest hC (by decide))
      J hleaves Q hinj hLC hMark hcore' hshared hOut hC hCi
      (fun k R i hi => hav k R (hi.edgeSet_mono.trans (subset_iUnion (fun i => E(Q.path i)) i)))
  have hΩ'' : Ω = N'.Ω ∨ Ω = N'.Ω.reverse := hΩ'.symm ▸ hΩ
  have ht (i : Fin m) : c (i.castAdd j) = fixed (i.castAdd j) := hc.1 _ ((hleaves _).mpr i.isLt)
  have hL' (i : Fin m) :
      IsFromToPathWithEnds N'.G (L i) N'.Ω.bar N'.Ω₀.bar (fixed (i.castAdd j)) (c' (i.castAdd j)) :=
    ht i ▸ hL i
  have : Nonempty (Fin (m + j)) := ⟨⟨0, by omega⟩⟩
  let K := ⋃ i, V(Qc.path i)
  let QG : SubdivisionPaths (Graph.ofSimpleGraph G) c' J.a J.b :=
    ⟨Qc.path, fun i => (Qc.ends i).mono hSG, Qc.centres, Qc.meet⟩
  exact minor_of_subdivision_on_clockwise_radials (j := j) D' (hcomp'.1.1.2.1.trans hSG)
    hr hΩ'' hcw hC hCo hCi hL' hLd K hCcap hLcap hcinj hcK (fun _ => rfl)
    J.a J.b QG (fun i => subset_iUnion (fun i => V(Qc.path i)) i) certificate

/-- Comb a finite target in a sufficiently deep nest when no realization
of its placement has an exterior path between distinct marked leaves. -/
theorem target_minor_of_deep_nest_without_exterior_leaf_paths {m j r : ℕ}
    (J : TargetTemplate (m + j) r) (hr : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10)
    (hleaves : ∀ i, i ∈ J.leaves ↔ i.val < m) {W : Type} {F : SimpleGraph W}
    (certificate : IsMinor F (cappedCylinder (rails := m) (junctions := j)
      (List.ofFn fun i => (J.a i, J.b i)))) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {Ω : CyclicPerm V} {fixed c : Fin (m + j) → V},
      l ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition T N → N.HasBreadthGe s →
      (Ω = N.Ω ∨ Ω = N.Ω.reverse) →
      Ω.IsClockwiseSeq (List.ofFn fun i : Fin m => fixed (i.castAdd j)) →
      N.Ω.bar = range (fun i : Fin m => fixed (i.castAdd j)) →
      J.Placement fixed c → SubdivisionPaths S.G c J.a J.b →
      (∀ {c}, J.Placement fixed c → ∀ Q : SubdivisionPaths S.G c J.a J.b,
        ∀ {A : Graph V (Sym2 V)} {x y : V},
        A ≤ Q.supportGraph → IsGraphPathWithEnds N.G A x y → x ∈ N.Ω.bar → y ∈ N.Ω.bar → x = y) →
      IsMinor F G := by
  obtain ⟨w, hw⟩ := bounded_width_nested_subdivision_allowing_singletons (m + j + r)
  refine ⟨(m + j) * (2 * w + 4) + (2 * w + 8), by omega, ?_⟩
  intro V _ G S T N s Ω fixed c hs hSG hcomp hn hΩ hcw hbar hc P hNo
  obtain ⟨D, C, hC⟩ := hn
  obtain ⟨G', N', D', hcomp', hC', hS'G, hG', hN', hΩ', _, hw', ⟨P'⟩⟩ :=
    hw hSG hcomp hC le_rfl P
  let S' := restrictSocietyEdges S G'.edgeSet
  have hS' : S'.G ≤ S.G := restrict_le
  let lift {z : Fin (m + j) → V} (Q : SubdivisionPaths S'.G z J.a J.b) :
      SubdivisionPaths S.G z J.a J.b :=
    ⟨Q.path, fun i => (Q.ends i).mono hS', Q.centres, Q.meet⟩
  have hLift {z : Fin (m + j) → V} (Q : SubdivisionPaths S'.G z J.a J.b) :
      Q.supportGraph ≤ (lift Q).supportGraph := by
    refine ⟨?_, ?_⟩
    · change V(subgraphUnionFamily S'.G ⊥ Q.path) ⊆ V(subgraphUnionFamily S.G ⊥ Q.path)
      simp only [vertexSet_subgraphUnionFamily]
      exact Subset.rfl
    intro e x y h
    change (subgraphUnionFamily S'.G ⊥ Q.path).IsLink e x y at h
    change (subgraphUnionFamily S.G ⊥ Q.path).IsLink e x y
    rw [isLink_subgraphUnionFamily_iff bot_le (fun i => (Q.ends i).le)] at h
    rw [isLink_subgraphUnionFamily_iff bot_le (fun i => ((Q.ends i).mono hS').le)]
    exact ⟨h.1, hS'.isLink_mono h.2⟩
  have hLeaf (i : Fin (m + j)) (hi : i ∈ J.leaves) : fixed i ∈ N'.Ω.bar := by
    rw [hΩ', hbar]
    exact ⟨⟨i.val, (hleaves i).mp hi⟩, rfl⟩
  obtain ⟨T'', N'', z, hcomp'', hN'', hΩ'', hn'', hz, _, ⟨Q⟩, hcore⟩ :=
    sweep_target_junctions_into_core hS'G hcomp' J fixed hLeaf hs hw' ⟨D', C, hC'⟩
      (fun _ => True) (fun _ _ _ _ _ => trivial) hc trivial P' (by
        intro T₁ N₁ hcomp₁ hN₁ hΩ₁ D₁ hclean z hz _ Q hout
        have he : N₁.Ω = N.Ω := hΩ₁.trans hΩ'
        exact target_special_return_of_no_exterior_leaf_path hcomp₁ hclean hz
          (fun i hi => hΩ₁.symm ▸ hLeaf i hi) Q
          (fun hAQ hA hx hy => hNo hz (lift Q) (hAQ.trans (hLift Q))
            (hA.mono (hN₁.trans hN')) (he ▸ hx) (he ▸ hy)) hout)
  have he : N''.Ω = N.Ω := hΩ''.trans hΩ'
  obtain ⟨M⟩ := cap_minor_of_target_in_strict_core hS'G hcomp'' hw' hn'' J hr hleaves
    (he.symm ▸ hΩ) hcw (he.symm ▸ hbar) hz Q hcore
    (by
      intro U A x y hAU hA hx hy
      exact hNo hz (lift U) (hAU.trans (hLift U))
        (hA.mono (hN''.trans hN')) (he ▸ hx) (he ▸ hy))
    certificate
  exact ⟨widenMinorModel hG' M⟩

end Paper2.ExtLinkages
