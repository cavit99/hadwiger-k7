module

public import Paper2.Basic
import GraphMinor.GM13.Section8a
import GraphMinor.HP25.Gap43

@[expose] public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.HP25 Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

def pocketBoundary (G : SimpleGraph V) (D : Set V) : Set V :=
  {v | v ∉ D ∧ ∃ w ∈ D, G.Adj v w}

def pocketCompletion {I : Type} (G : SimpleGraph V) (D : I → Set V) :
    SimpleGraph ↥(⋃ i, D i)ᶜ where
  Adj u v := u ≠ v ∧ (G.Adj u.val v.val ∨
    ∃ i, u.val ∈ pocketBoundary G (D i) ∧ v.val ∈ pocketBoundary G (D i))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm)
    (fun ⟨i, hu, hv⟩ => Or.inr ⟨i, hv, hu⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem restrictEmbedding {U : Type} [Finite U] {H : SimpleGraph U}
    {Z : Set V} (E : PlaneEmbedding G Z) (f : U ↪ V) (hf : ∀ u, f u ∈ Z)
    (hadj : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) : IsPlanar H := by
  refine ⟨{
    pt := E.pt ∘ f
    line := fun u v => E.line (f u) (f v)
    finite := toFinite _
    injOn := fun u _ v _ h => f.injective (E.injOn (hf u) (hf v) h)
    line_comm := fun u v => E.line_comm (f u) (f v)
    isLine := fun u _ v _ h => E.isLine _ (hf u) _ (hf v) (hadj u v h)
    inter := ?_
    avoid := ?_ }⟩
  · intro u _ v _ a _ b _ huv hab hne z hz
    have hmap : s(f u, f v) ≠ s(f a, f b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨f.injective h₁, f.injective h₂⟩))
      · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨f.injective h₁, f.injective h₂⟩))
    obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := E.inter _ (hf u) _ (hf v) _ (hf a) _ (hf b)
      (hadj u v huv) (hadj a b hab) hmap hz
    have pair {w : U} (h : f w ∈ ({f a, f b} : Set V)) : w ∈ ({a, b} : Set U) :=
      h.elim (fun h' => Or.inl (f.injective h')) (fun h' => Or.inr (f.injective h'))
    rcases hp with rfl | rfl
    · exact ⟨u, ⟨by simp, pair hp'⟩, rfl⟩
    · exact ⟨v, ⟨by simp, pair hp'⟩, rfl⟩
  · intro u _ v _ huv w _ hw
    exact (E.avoid _ (hf u) _ (hf v) (hadj u v huv) _ (hf w) hw).imp
      (fun h => f.injective h) (fun h => f.injective h)

private theorem noSocietyCross [Finite V] (x : Fin 4 ↪ V)
    (h : ¬ ∃ (P : G.Walk (x 0) (x 2)) (Q : G.Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support}) :
    ¬ GM13.HasCross (cycleSociety G (List.ofFn x) (List.nodup_ofFn_ofInjective x.injective)
      (by simp)) := by
  intro hcr
  obtain ⟨a, b, c, d, P, Q, ⟨i, r, j, s, hir, hrj, hjs, hi, hr, hj, hs⟩, hp, hq, hd⟩ :=
    isCrossed_of_hasCross _ _ hcr
  obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp hs
  rw [List.length_ofFn] at hbound
  obtain rfl : i = 0 := by omega
  obtain rfl : r = 1 := by omega
  obtain rfl : j = 2 := by omega
  obtain rfl : s = 3 := by omega
  have ha : x 0 = a := by simpa using hi
  have hb : x 2 = b := by simpa using hj
  have hc : x 1 = c := by simpa using hr
  have he : x 3 = d := by simpa using hs
  subst a b c d
  exact h ⟨P, Q, hp.1, hq.1, disjoint_left.mpr (fun _ hv hq' => hd hv hq')⟩

private theorem offCoreWalk {Z : Set V} (C : (G.induce Zᶜ).ConnectedComponent)
    {u v : ↥Zᶜ} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    ∃ P : G.Walk u.val v.val, ∀ t ∈ P.support, t ∉ Z := by
  obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
  refine ⟨p.map (SimpleGraph.Embedding.induce Zᶜ).toHom, fun t ht => ?_⟩
  change t ∈ (p.map (SimpleGraph.Embedding.induce Zᶜ).toHom).support at ht
  rw [Walk.support_map] at ht
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
  exact w.property

/-- Yu's four-terminal pocket-completion conclusion in the Paper 2 graph types.
The external neighbourhood and completion are the definitions used by the high-tangle input. -/
theorem yu2003_2_4 [Finite V] (G : SimpleGraph V) (x : Fin 4 ↪ V)
    (h : ¬ ∃ (P : G.Walk (x 0) (x 2)) (Q : G.Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support}) :
    ∃ (m : ℕ) (D : Fin m → Set V),
      (∀ i, Disjoint (D i) (range x)) ∧ (∀ i, (pocketBoundary G (D i)).ncard ≤ 3) ∧
      Pairwise (fun i j => Disjoint (D i) (D j) ∧ Disjoint (pocketBoundary G (D i)) (D j)) ∧
      IsPlanar (pocketCompletion G D) := by
  classical
  let L := List.ofFn x
  have hNodup : L.Nodup := List.nodup_ofFn_ofInjective x.injective
  have hNonempty : L ≠ [] := by simp [L]
  let S := cycleSociety G L hNodup hNonempty
  have hRootSet : S.Ω.bar = range x := by
    rw [cycleSociety_bar]
    ext v
    exact List.mem_ofFn
  obtain ⟨K, hK⟩ := GM13.theorem_8_3_proof S
  obtain ⟨Ω₀, h₀, _, hr⟩ := (GM13.theorem_8_5_proof hK).mp (noSocietyCross x h)
  let Z := K.vertexSet
  have hXZ : range x ⊆ Z := hRootSet ▸ hK.isCore.isTrisecting.bar_subset
  have hThree : 3 ≤ S.Ω.bar.ncard := by
    rw [hRootSet, ncard_range_of_injective x.injective, Nat.card_fin]
    decide
  obtain ⟨E, _, _, _, _, _, _⟩ := exists_planeEmbedding hr hK.isCore.isSimple hThree
    (coreGraph G Z) (fun _ _ adj => core_adj_of_coreGraph_adj hK.isCore adj)
  let Koff := G.induce Zᶜ
  let := Fintype.ofFinite Koff.ConnectedComponent
  let m := Fintype.card Koff.ConnectedComponent
  let e : Fin m ≃ Koff.ConnectedComponent := (Fintype.equivFin _).symm
  let D (i : Fin m) : Set V := Subtype.val '' (e i).supp
  have hOff (i : Fin m) : D i ⊆ Zᶜ := fun _ ⟨u, _, he⟩ => he ▸ u.property
  have hUnion : ⋃ i, D i = Zᶜ := by
    apply le_antisymm (iUnion_subset hOff)
    intro v hv
    let w : ↥Zᶜ := ⟨v, hv⟩
    let C := Koff.connectedComponentMk w
    refine mem_iUnion.mpr ⟨e.symm C, w, ?_, rfl⟩
    rw [e.apply_symm_apply, ConnectedComponent.mem_supp_iff]
  have hBoundary (i : Fin m) : pocketBoundary G (D i) ⊆ Z := by
    rintro v ⟨hv, _, ⟨w, hw, rfl⟩, hadj⟩
    by_contra vOut
    let u : ↥Zᶜ := ⟨v, vOut⟩
    exact hv ⟨u, (e i).mem_supp_of_adj_mem_supp hw (show Koff.Adj w u from hadj.symm), rfl⟩
  have hBound (i : Fin m) : (pocketBoundary G (D i)).ncard ≤ 3 := by
    obtain ⟨u, hu⟩ := (e i).nonempty_supp
    have hsub : pocketBoundary G (D i) ⊆ {v | ReachOut G Z u.val v} := by
      rintro v hv
      have hvZ := hBoundary i hv
      obtain ⟨_, _, ⟨w, hw, rfl⟩, hadj⟩ := hv
      obtain ⟨P, hP⟩ := offCoreWalk (e i) hu hw
      refine ⟨hvZ, P.append hadj.symm.toWalk, ?_⟩
      intro t ht htV
      rcases (Walk.mem_support_append_iff _ _).mp ht with ht | ht
      · exact hP t ht
      · simp only [Adj.support_toWalk, List.mem_cons, List.mem_nil_iff, or_false] at ht
        rcases ht with hw' | hv'
        · exact hw'.symm ▸ w.property
        · exact (htV hv').elim
    exact (ncard_le_ncard (hsub.trans reachOut_subset)).trans
      (hK.isCore.isTrisecting.attach_ncard_le_three u.val ⟨mem_univ _, u.property⟩)
  refine ⟨m, D, fun i => Set.disjoint_left.mpr fun v hv hx => hOff i hv (hXZ hx), hBound, ?_, ?_⟩
  · intro i j hij
    refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr fun v hv hv' => hOff j hv' (hBoundary i hv)⟩
    rintro v ⟨u, hu, rfl⟩ ⟨w, hw, hwEq⟩
    have heq : w = u := Subtype.ext hwEq
    exact hij (e.injective (ConnectedComponent.eq_of_common_vertex hu (heq ▸ hw)))
  · have hsub : (⋃ i, D i)ᶜ ⊆ Z := by rw [hUnion, compl_compl]
    have hKept (v : ↥(⋃ i, D i)ᶜ) : v.val ∈ Z := hsub v.property
    apply restrictEmbedding E (Function.Embedding.subtype _) hKept
    rintro u v ⟨hne, hvu | ⟨i, hu, hv⟩⟩
    · exact ⟨fun h => hne (Subtype.ext h), hKept u, hKept v, hvu.toWalk, by simp⟩
    · obtain ⟨_, _, ⟨a, ha, rfl⟩, hAu⟩ := hu
      obtain ⟨_, _, ⟨b, hb, rfl⟩, hBv⟩ := hv
      obtain ⟨P, hP⟩ := offCoreWalk (e i) ha hb
      refine ⟨fun h => hne (Subtype.ext h), hKept u, hKept v,
        hAu.toWalk.append (P.append hBv.symm.toWalk), ?_⟩
      intro t ht htu htv
      change t ∈ (hAu.toWalk.append (P.append hBv.symm.toWalk)).support at ht
      simp only [Walk.mem_support_append_iff, Adj.support_toWalk, List.mem_cons, List.mem_nil_iff,
        or_false] at ht
      rcases ht with (htu' | hta) | htP | htb | htv'
      · exact (htu htu').elim
      · exact hta.symm ▸ a.property
      · exact hP t htP
      · exact htb.symm ▸ b.property
      · exact (htv htv').elim

end Paper2.ExtBridges
