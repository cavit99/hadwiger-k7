module

public import Paper2.ExtHT2018.SplitRoutes
public import Paper2.ExtHT2018.CubicTwin

/-! A cross at a cubic branch can exchange its centre for a new branch
and supply a second vertex joined to all three neighbours. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private def twinStar : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j => i.val < 2 ∧ 2 ≤ j.val)

private theorem twinStar_adj (i j : Fin 5) (hi : i.val < 2) (hj : 2 ≤ j.val) :
    twinStar.Adj i j := ⟨fun h => by rw [h] at hi; omega, Or.inl ⟨hi,hj⟩⟩

private theorem graft_cubic_star [Finite U] (M : Subdivision F G)
    {a b c w : U} (hab : F.Adj a b) (hac : F.Adj a c) (haw : F.Adj a w)
    (hbc : b ≠ c) (hbw : b ≠ w) (hcw : c ≠ w)
    (hN : ∀ v, F.Adj a v → v = b ∨ v = c ∨ v = w)
    (L : MinorModel twinStar G)
    (hB : M.branch b ∈ L.bag 2) (hC : M.branch c ∈ L.bag 3) (hW : M.branch w ∈ L.bag 4)
    (hLocal : ∀ i x, x ∈ L.bag i →
      x ∈ ((M.restrictEdges (deleteEdges_le {s(a,b),s(a,c),s(a,w)})).image ⊤).verts →
      (i = 2 ∧ x = M.branch b) ∨ (i = 3 ∧ x = M.branch c) ∨
      (i = 4 ∧ (x = M.branch a ∨ x = M.branch w))) :
    IsMinor (addTripod F ({b,c,w} : Set U)) G := by
  classical
  let E : Set (Sym2 U) := {s(a,b),s(a,c),s(a,w)}
  obtain ⟨N,hBase⟩ := (M.restrictEdges (deleteEdges_le E)).exists_minorModel
  let rim (u : U) : Set V := if u = b then L.bag 2 else if u = c then L.bag 3 else
    if u = w then L.bag 4 else ∅
  let bag : Option U → Set V
    | none => L.bag 1
    | some u => if u = a then L.bag 0 else N.bag u ∪ rim u
  have hA : bag (some a) = L.bag 0 := by simp [bag]
  have hOld {u : U} (h : u ≠ a) : bag (some u) = N.bag u ∪ rim u := by simp [bag,h]
  have hOldSub {u : U} (h : u ≠ a) : N.bag u ⊆ bag (some u) := by
    rw [hOld h]
    exact subset_union_left
  have hRimB : rim b = L.bag 2 := by simp [rim]
  have hRimC : rim c = L.bag 3 := by simp [rim,hbc.symm]
  have hRimW : rim w = L.bag 4 := by simp [rim,hbw.symm,hcw.symm]
  have hRimSub {u : U} (h : u ≠ a) : rim u ⊆ bag (some u) := by
    rw [hOld h]
    exact subset_union_right
  have hRim' {u : U} {x : V} (hx : x ∈ rim u) :
      (u = b ∧ x ∈ L.bag 2) ∨ (u = c ∧ x ∈ L.bag 3) ∨ (u = w ∧ x ∈ L.bag 4) := by
    by_cases h : u = b
    · subst u
      exact Or.inl ⟨rfl,hRimB ▸ hx⟩
    by_cases h' : u = c
    · subst u
      exact Or.inr (Or.inl ⟨rfl,hRimC ▸ hx⟩)
    by_cases h'' : u = w
    · subst u
      exact Or.inr (Or.inr ⟨rfl,hRimW ▸ hx⟩)
    simp [rim,h,h',h''] at hx
  have hOwner {u t : U} {x : V} (hx : x ∈ N.bag u) (he : x = M.branch t) : u = t := by
    by_contra hn
    exact Set.disjoint_left.mp (N.disjoint hn) hx (he.symm ▸ (hBase t).1)
  have hOverlap {i : Fin 5} {u : U} {x : V} (hx : x ∈ N.bag u) (hy : x ∈ L.bag i) :
      (i = 2 ∧ u = b) ∨ (i = 3 ∧ u = c) ∨ (i = 4 ∧ (u = a ∨ u = w)) := by
    rcases hLocal i x hy ((hBase u).2 hx) with ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩
    · exact Or.inl ⟨h,hOwner hx he⟩
    · exact Or.inr (Or.inl ⟨h,hOwner hx he⟩)
    · exact Or.inr (Or.inr ⟨h,he.imp (hOwner hx) (hOwner hx)⟩)
  have hNoOverlap {i : Fin 5} (hi : i.val < 2) (u : U) : Disjoint (L.bag i) (N.bag u) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hOverlap hy hx with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  have hRimDis {u v : U} (h : u ≠ v) : Disjoint (rim u) (rim v) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have clash {i j : Fin 5} (hx : x ∈ L.bag i) (hy : x ∈ L.bag j) (h : i ≠ j) : False :=
      Set.disjoint_left.mp (L.disjoint h) hx hy
    rcases hRim' hx with ⟨rfl,hx'⟩ | ⟨rfl,hx'⟩ | ⟨rfl,hx'⟩ <;>
      rcases hRim' hy with ⟨rfl,hy'⟩ | ⟨rfl,hy'⟩ | ⟨rfl,hy'⟩
    all_goals first | exact h rfl | exact clash hx' hy' (by decide)
  have hRimDisL {i : Fin 5} (hi : i.val < 2) (u : U) : Disjoint (L.bag i) (rim u) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hRim' hy with ⟨_,hy⟩ | ⟨_,hy⟩ | ⟨_,hy⟩ <;>
      exact Set.disjoint_left.mp (L.disjoint (by intro h; rw [h] at hi; omega)) hx hy
  have hRimDisN {u v : U} (hu : u ≠ a) (h : u ≠ v) : Disjoint (N.bag u) (rim v) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have aux (i : Fin 5) (hxi : x ∈ L.bag i) (hv : (i = 2 ∧ v = b) ∨ (i = 3 ∧ v = c) ∨
        (i = 4 ∧ v = w)) : False := by
      rcases hOverlap hx hxi with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
      · have hv' : v = b := by simpa using hv
        exact h (he.trans hv'.symm)
      · have hv' : v = c := by simpa using hv
        exact h (he.trans hv'.symm)
      · have hv' : v = w := by simpa using hv
        exact h ((he.resolve_left hu).trans hv'.symm)
    rcases hRim' hy with ⟨h',hx'⟩ | ⟨h',hx'⟩ | ⟨h',hx'⟩
    · exact aux 2 hx' (Or.inl ⟨rfl,h'⟩)
    · exact aux 3 hx' (Or.inr (Or.inl ⟨rfl,h'⟩))
    · exact aux 4 hx' (Or.inr (Or.inr ⟨rfl,h'⟩))
  have hOldDis {u v : U} (hu : u ≠ a) (hv : v ≠ a) (hne : u ≠ v) :
      Disjoint (bag (some u)) (bag (some v)) := by
    rw [hOld hu,hOld hv]
    exact ((N.disjoint hne).union_right (hRimDisN hu hne)).union_left
      ((hRimDisN hv hne.symm).symm.union_right (hRimDis hne))
  have hApexDis {i : Fin 5} (hi : i.val < 2) {u : U} (hu : u ≠ a) :
      Disjoint (L.bag i) (bag (some u)) := by
    rw [hOld hu]
    exact (hNoOverlap hi u).union_right (hRimDisL hi u)
  have hNconn (u : U) : (G.induce (N.bag u ∪ rim u)).Connected := by
    have join (i : Fin 5) (he : rim u = L.bag i) (h : M.branch u ∈ L.bag i) :
        (G.induce (N.bag u ∪ rim u)).Connected := by
      rw [he]
      exact induce_union_connected (N.connected u).preconnected (L.connected i).preconnected
        ⟨M.branch u,(hBase u).1,h⟩
    rcases eq_or_ne u b with rfl | hb
    · exact join 2 hRimB hB
    rcases eq_or_ne u c with rfl | hc
    · exact join 3 hRimC hC
    rcases eq_or_ne u w with rfl | hw
    · exact join 4 hRimW hW
    rw [show rim u = ∅ by simp only [rim,hb,hc,hw,ite_false],union_empty]
    exact N.connected u
  let Contact (i j : Option U) := ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y
  have hRev {i j : Option U} : Contact i j → Contact j i := by
    rintro ⟨x,hx,y,hy,he⟩
    exact ⟨y,hy,x,hx,he.symm⟩
  have hStar {i : Fin 5} {j : Option U} (hi : i.val < 2) (hs : bag j = L.bag i)
      {u : U} (hu : u ∈ ({b,c,w} : Set U)) : Contact j (some u) := by
    have core (k : Fin 5) (hk : 2 ≤ k.val) (hru : rim u = L.bag k) (hua : u ≠ a) :
        Contact j (some u) := by
      obtain ⟨x,hx,y,hy,he⟩ := L.contact (twinStar_adj i k hi hk)
      exact ⟨x,hs.symm ▸ hx,y,hRimSub hua (hru.symm ▸ hy),he⟩
    rcases hu with rfl | rfl | rfl
    · exact core 2 (by decide) hRimB hab.ne.symm
    · exact core 3 (by decide) hRimC hac.ne.symm
    · exact core 4 (by decide) hRimW haw.ne.symm
  refine ⟨⟨bag,?_,?_,?_⟩⟩
  · intro i
    cases i with
    | none => exact L.connected 1
    | some u =>
      by_cases hu : u = a
      · subst u
        exact hA.symm ▸ L.connected 0
      · exact (hOld hu).symm ▸ hNconn u
  · intro i j h
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some u =>
        by_cases hu : u = a
        · subst u
          exact hA.symm ▸ L.disjoint (by decide : (1 : Fin 5) ≠ 0)
        · exact hApexDis (i := 1) (by decide) hu
    | some u =>
      cases j with
      | none =>
        by_cases hu : u = a
        · subst u
          exact hA.symm ▸ L.disjoint (by decide : (0 : Fin 5) ≠ 1)
        · exact (hApexDis (i := 1) (by decide) hu).symm
      | some v =>
        have hne : u ≠ v := fun e => h (congrArg some e)
        by_cases hu : u = a
        · subst u
          rw [hA]
          exact hApexDis (i := 0) (by decide) hne.symm
        by_cases hv : v = a
        · subst v
          rw [hA]
          exact (hApexDis (i := 0) (by decide) hne).symm
        exact hOldDis hu hv hne
  · intro i j h
    cases i with
    | none =>
      cases j with
      | none => exact (h.ne rfl).elim
      | some u => exact hStar (i := 1) (j := none) (by decide) rfl ((addTripod_none_some _ _).mp h)
    | some u =>
      cases j with
      | none =>
        exact hRev (i := none) (j := some u)
          (hStar (i := 1) (j := none) (by decide) rfl ((addTripod_some_none _ _).mp h))
      | some v =>
        have huv := (addTripod_some_some _ _ _).mp h
        by_cases hu : u = a
        · subst u
          exact hStar (i := 0) (j := some a) (by decide) hA (hN v huv)
        by_cases hv : v = a
        · subst v
          exact hRev (i := some a) (j := some u)
            (hStar (i := 0) (j := some a) (by decide) hA (hN u huv.symm))
        have he : s(u,v) ∉ E := fun h => by
          rcases h with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h',_⟩ | ⟨_,h'⟩
          all_goals first | exact hu h' | exact hv h'
        obtain ⟨x,hx,y,hy,he⟩ := N.contact (deleteEdges_adj.mpr ⟨huv,he⟩)
        exact ⟨x,hOldSub hu hx,y,hOldSub hv hy,he⟩

private def vertices {x y : V} (p : G.Walk x y) : Set V := {v | v ∈ p.support}

private theorem partition_segment {x r s y : V} (p : G.Walk x r) (q : G.Walk r s)
    (t : G.Walk s y) (hpq : x ≠ r) (hqt : r ≠ s)
    (hpath : ((p.append q).append t).IsPath) :
    let A := vertices p.dropLast; let B := vertices q.dropLast; let C := vertices t
    (A ∪ (B ∪ C) = vertices ((p.append q).append t)) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  have support_append_prefix {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (hne : u ≠ v) :
      (p.append q).support = p.dropLast.support ++ q.support := by
    rw [Walk.support_append_eq_support_dropLast_append,Walk.support_dropLast (Walk.not_nil_of_ne hne)]
  have he : ((p.append q).append t).support = p.dropLast.support ++ q.dropLast.support ++ t.support := by
    rw [← Walk.append_assoc,support_append_prefix p _ hpq,support_append_prefix q _ hqt,List.append_assoc]
  have hN := hpath.support_nodup
  rw [he,List.nodup_append',List.nodup_append'] at hN
  refine ⟨?_,?_,?_,?_⟩
  · ext v
    simp [vertices,he]
  · exact Set.disjoint_left.mpr (fun _ hx hy => hN.1.2.2 hx hy)
  · exact Set.disjoint_left.mpr (fun _ hx hy => hN.2.2 (List.mem_append_left _ hx) hy)
  · exact Set.disjoint_left.mpr (fun _ hx hy => hN.2.2 (List.mem_append_right _ hx) hy)

private theorem connected_vertices {x y : V} (p : G.Walk x y) : (G.induce (vertices p)).Connected :=
  p.connected_induce_support

private theorem cross_twinModel {A B C W x₁ x₂ y₁ y₂ : V}
    (p₀ : G.Walk A x₂) (p₁ : G.Walk x₂ x₁) (p₂ : G.Walk x₁ B)
    (q₀ : G.Walk A y₁) (q₁ : G.Walk y₁ y₂) (q₂ : G.Walk y₂ C) (t : G.Walk A W)
    (p : G.Walk x₁ y₁) (q : G.Walk x₂ y₂)
    (hp : p.IsPath) (hq : q.IsPath) (hpq : Disjoint (vertices p) (vertices q))
    (hP : ((p₀.append p₁).append p₂).IsPath) (hQ : ((q₀.append q₁).append q₂).IsPath)
    (hA₂ : A ≠ x₂) (hA₁ : A ≠ y₁) (hx : x₂ ≠ x₁) (hy : y₁ ≠ y₂)
    (hPQ : vertices ((p₀.append p₁).append p₂) ∩ vertices ((q₀.append q₁).append q₂) ⊆ {A})
    (htP : vertices t ∩ vertices ((p₀.append p₁).append p₂) ⊆ {A})
    (htQ : vertices t ∩ vertices ((q₀.append q₁).append q₂) ⊆ {A})
    (hpOld : ∀ z ∈ vertices p, z ∈ vertices ((p₀.append p₁).append p₂) ∨
      z ∈ vertices ((q₀.append q₁).append q₂) ∨ z ∈ vertices t → z = x₁ ∨ z = y₁)
    (hqOld : ∀ z ∈ vertices q, z ∈ vertices ((p₀.append p₁).append p₂) ∨
      z ∈ vertices ((q₀.append q₁).append q₂) ∨ z ∈ vertices t → z = x₂ ∨ z = y₂) :
    ∃ L : MinorModel twinStar G, B ∈ L.bag 2 ∧ C ∈ L.bag 3 ∧ W ∈ L.bag 4 ∧
      (∀ i, L.bag i ⊆ vertices ((p₀.append p₁).append p₂) ∪
        (vertices ((q₀.append q₁).append q₂) ∪ (vertices t ∪ (vertices p ∪ vertices q)))) ∧
      (∀ i, A ∈ L.bag i → i = 4) := by
  classical
  have hp₁ : x₁ ∈ vertices ((p₀.append p₁).append p₂) :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inr p₂.start_mem_support)
  have hp₂ : x₂ ∈ vertices ((p₀.append p₁).append p₂) :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inr p₁.start_mem_support)))
  have hq₁ : y₁ ∈ vertices ((q₀.append q₁).append q₂) :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inr q₁.start_mem_support)))
  have hq₂ : y₂ ∈ vertices ((q₀.append q₁).append q₂) :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inr q₂.start_mem_support)
  have hnP : y₁ ≠ x₁ := fun he => hA₁ (show y₁ = A from hPQ ⟨he.symm ▸ hp₁,hq₁⟩).symm
  have hnQ : x₂ ≠ y₂ := fun he => hA₂ (show x₂ = A from hPQ ⟨hp₂,he.symm ▸ hq₂⟩).symm
  let L₀ := vertices p₀.dropLast
  let L₁ := vertices p₁.dropLast
  let L₂ := vertices p₂
  let R₀ := vertices q₀.reverse.dropLast
  let R₁ := vertices q₁.dropLast
  let R₂ := vertices q₂
  let P := vertices p.reverse.dropLast
  let Q := vertices q.dropLast
  obtain ⟨hL,hL01,hL02,hL12⟩ := partition_segment p₀ p₁ p₂ hA₂ hx hP
  obtain ⟨hR,hR01,hR02,hR12⟩ := partition_segment q₀ q₁ q₂ hA₁ hy hQ
  change L₀ ∪ (L₁ ∪ L₂) = _ at hL
  have hR₀ : R₀ ⊆ vertices ((q₀.append q₁).append q₂) := by
    intro z hz
    have hz' := support_prefix_mem _ hA₁.symm hz
    rw [Walk.support_reverse,List.mem_reverse] at hz'
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz')))
  have hR₀' : R₀ ⊆ insert y₁ (vertices q₀.dropLast) := by
    intro z hz
    have hz' := support_prefix_mem _ hA₁.symm hz
    rw [Walk.support_reverse,List.mem_reverse,← q₀.support_dropLast_concat (Walk.not_nil_of_ne hA₁),
      List.mem_append,List.mem_singleton] at hz'
    exact hz'.symm
  have hP₀ : P ⊆ vertices p := by
    intro z hz
    have hz' := support_prefix_mem _ hnP hz
    rwa [Walk.support_reverse,List.mem_reverse] at hz'
  have hQ₀ : Q ⊆ vertices q := fun _ => support_prefix_mem _ hnQ
  have hA_R₀ : A ∉ R₀ := by
    intro h
    exact support_prefix_ne_end _ hQ.of_append_left.of_append_left.reverse hA₁.symm h rfl
  have ha_L₁ : A ∉ L₁ := fun h => Set.disjoint_left.mp hL01 p₀.dropLast.start_mem_support h
  have ha_L₂ : A ∉ L₂ := fun h => Set.disjoint_left.mp hL02 p₀.dropLast.start_mem_support h
  have ha_R₁ : A ∉ R₁ := fun h => Set.disjoint_left.mp hR01 q₀.dropLast.start_mem_support h
  have ha_R₂ : A ∉ R₂ := fun h => Set.disjoint_left.mp hR02 q₀.dropLast.start_mem_support h
  have hA_P : A ∉ P := by
    intro h
    exact (hpOld A (hP₀ h) (Or.inr (Or.inr t.start_mem_support))).elim
      (fun he => ha_L₂ (he.symm ▸ p₂.start_mem_support)) hA₁
  have hA_Q : A ∉ Q := by
    intro h
    exact (hqOld A (hQ₀ h) (Or.inr (Or.inr t.start_mem_support))).elim hA₂
      (fun he => ha_R₂ (he.symm ▸ q₂.start_mem_support))
  have hl0 : L₀ ⊆ vertices ((p₀.append p₁).append p₂) := hL ▸ subset_union_left
  have hl1 : L₁ ⊆ vertices ((p₀.append p₁).append p₂) := hL ▸ subset_union_left.trans subset_union_right
  have hl2 : L₂ ⊆ vertices ((p₀.append p₁).append p₂) := hL ▸ subset_union_right.trans subset_union_right
  have hr1 : R₁ ⊆ vertices ((q₀.append q₁).append q₂) := hR ▸ subset_union_left.trans subset_union_right
  have hr2 : R₂ ⊆ vertices ((q₀.append q₁).append q₂) := hR ▸ subset_union_right.trans subset_union_right
  have hAcross {S T : Set V} (hS : S ⊆ vertices ((p₀.append p₁).append p₂))
      (hT : T ⊆ vertices ((q₀.append q₁).append q₂)) (hA : A ∉ S ∨ A ∉ T) : Disjoint S T :=
    Set.disjoint_left.mpr (fun z hs ht =>
      have he := (hPQ ⟨hS hs,hT ht⟩ : z = A)
      hA.elim (fun hn => hn (he ▸ hs)) (fun hn => hn (he ▸ ht)))
  have hAwayT {S : Set V} {T : Set V} (h : vertices t ∩ T ⊆ {A}) (hs : S ⊆ T)
      (ha : A ∉ S) : Disjoint (vertices t) S :=
    Set.disjoint_left.mpr (fun z hz hz' => ha ((h ⟨hz,hs hz'⟩ : z = A) ▸ hz'))
  have hAvoidP {S : Set V} (hs : S ⊆ vertices ((p₀.append p₁).append p₂) ∪
      (vertices ((q₀.append q₁).append q₂) ∪ vertices t)) (hy : y₁ ∉ S) : Disjoint S P := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases hpOld z (hP₀ hz') (hs hz) with he | he
    · exact support_prefix_ne_end _ hp.reverse hnP hz' he
    · exact hy (he ▸ hz)
  have hAvoidQ {S : Set V} (hs : S ⊆ vertices ((p₀.append p₁).append p₂) ∪
      (vertices ((q₀.append q₁).append q₂) ∪ vertices t)) (hx : x₂ ∉ S) : Disjoint S Q := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases hqOld z (hQ₀ hz') (hs hz) with he | he
    · exact hx (he ▸ hz)
    · exact support_prefix_ne_end _ hq hnQ hz' he
  have hA_L₀ : x₂ ∉ L₀ := fun h =>
    support_prefix_ne_end _ hP.of_append_left.of_append_left hA₂ h rfl
  have hA_L₂ : x₂ ∉ L₂ := fun h => Set.disjoint_left.mp hL12 p₁.dropLast.start_mem_support h
  have hyR₂ : y₁ ∉ R₂ := fun h => Set.disjoint_left.mp hR12 q₁.dropLast.start_mem_support h
  have hR0R2 : Disjoint R₀ R₂ := by
    rw [Set.disjoint_left]
    intro z hz ht'
    rcases hR₀' hz with he | he
    · exact hyR₂ (he ▸ ht')
    · exact Set.disjoint_left.mp hR02 he ht'
  have hxT : x₂ ∉ vertices t := fun h => hA₂ (htP ⟨h,hl1 p₁.dropLast.start_mem_support⟩).symm
  have hxR₂ : x₂ ∉ R₂ := fun h => hA₂ (hPQ ⟨hl1 p₁.dropLast.start_mem_support,hr2 h⟩).symm
  have hyL₀ : y₁ ∉ L₀ := fun h => hA₁ (hPQ ⟨hl0 h,hr1 q₁.dropLast.start_mem_support⟩).symm
  have hyL₁ : y₁ ∉ L₁ := fun h => hA₁ (hPQ ⟨hl1 h,hr1 q₁.dropLast.start_mem_support⟩).symm
  have hyL₂ : y₁ ∉ L₂ := fun h => hA₁ (hPQ ⟨hl2 h,hr1 q₁.dropLast.start_mem_support⟩).symm
  have hyT : y₁ ∉ vertices t := fun h => hA₁ (htQ ⟨h,hr1 q₁.dropLast.start_mem_support⟩).symm
  have hX : Disjoint Q P := (hpq.mono hP₀ hQ₀).symm
  let bag : Fin 5 → Set V := ![L₁ ∪ Q,R₀ ∪ (R₁ ∪ P),L₂,R₂,L₀ ∪ vertices t]
  have hConn (i : Fin 5) : (G.induce (bag i)).Connected := by
    fin_cases i
    · exact induce_union_connected (connected_vertices p₁.dropLast).preconnected
        (connected_vertices q.dropLast).preconnected
        ⟨x₂,p₁.dropLast.start_mem_support,q.dropLast.start_mem_support⟩
    · exact induce_union_connected (connected_vertices q₀.reverse.dropLast).preconnected
        (induce_union_connected (connected_vertices q₁.dropLast).preconnected
          (connected_vertices p.reverse.dropLast).preconnected
          ⟨y₁,q₁.dropLast.start_mem_support,p.reverse.dropLast.start_mem_support⟩).preconnected
        ⟨y₁,q₀.reverse.dropLast.start_mem_support,Or.inl q₁.dropLast.start_mem_support⟩
    · exact connected_vertices p₂
    · exact connected_vertices q₂
    · exact induce_union_connected (connected_vertices p₀.dropLast).preconnected
        (connected_vertices t).preconnected ⟨A,p₀.dropLast.start_mem_support,t.start_mem_support⟩
  have hDis (i j : Fin 5) (hij : i < j) : Disjoint (bag i) (bag j) := by
    fin_cases i <;> fin_cases j
    all_goals norm_num at hij
    · refine ((hAcross hl1 hR₀ (Or.inl ha_L₁)).union_right
        ((hAcross hl1 hr1 (Or.inl ha_L₁)).union_right (hAvoidP (hl1.trans subset_union_left) hyL₁))).union_left ?_
      refine ((hAvoidQ ?_ ?_).symm).union_right (((hAvoidQ ?_ ?_).symm).union_right hX)
      · exact hR₀.trans (subset_union_left.trans subset_union_right)
      · exact fun h => hA₂ (hPQ ⟨hl1 p₁.dropLast.start_mem_support,hR₀ h⟩).symm
      · exact hr1.trans (subset_union_left.trans subset_union_right)
      · exact fun h => hA₂ (hPQ ⟨hl1 p₁.dropLast.start_mem_support,hr1 h⟩).symm
    · exact hL12.union_left (hAvoidQ (hl2.trans subset_union_left) hA_L₂).symm
    · exact (hAcross hl1 hr2 (Or.inl ha_L₁)).union_left
        (hAvoidQ (hr2.trans (subset_union_left.trans subset_union_right)) hxR₂).symm
    · exact (hL01.symm.union_right (hAwayT htP hl1 ha_L₁).symm).union_left
        ((hAvoidQ (hl0.trans subset_union_left) hA_L₀).symm.union_right
          (hAvoidQ (subset_union_right.trans subset_union_right) hxT).symm)
    · exact (hAcross hl2 hR₀ (Or.inl ha_L₂)).symm.union_left
        ((hAcross hl2 hr1 (Or.inl ha_L₂)).symm.union_left (hAvoidP (hl2.trans subset_union_left) hyL₂).symm)
    · exact hR0R2.union_left (hR12.union_left
        (hAvoidP (hr2.trans (subset_union_left.trans subset_union_right)) hyR₂).symm)
    · exact ((hAcross hl0 hR₀ (Or.inr hA_R₀)).symm.union_right (hAwayT htQ hR₀ hA_R₀).symm).union_left
        (((hAcross hl0 hr1 (Or.inr ha_R₁)).symm.union_right (hAwayT htQ hr1 ha_R₁).symm).union_left
          ((hAvoidP (hl0.trans subset_union_left) hyL₀).symm.union_right
            (hAvoidP (subset_union_right.trans subset_union_right) hyT).symm))
    · exact hAcross hl2 hr2 (Or.inl ha_L₂)
    · exact hL02.symm.union_right (hAwayT htP hl2 ha_L₂).symm
    · exact (hAcross hl0 hr2 (Or.inr ha_R₂)).symm.union_right (hAwayT htQ hr2 ha_R₂).symm
  have hContact {i j : Fin 5} (hi : i.val < 2) (hj : 2 ≤ j.val) :
      ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y := by
    fin_cases i <;> fin_cases j
    all_goals norm_num at hi
    all_goals norm_num at hj
    · exact ⟨p₁.penultimate,Or.inl p₁.dropLast.end_mem_support,x₁,p₂.start_mem_support,
        p₁.adj_penultimate (Walk.not_nil_of_ne hx)⟩
    · exact ⟨q.penultimate,Or.inr q.dropLast.end_mem_support,y₂,q₂.start_mem_support,
        q.adj_penultimate (Walk.not_nil_of_ne hnQ)⟩
    · exact ⟨x₂,Or.inl p₁.dropLast.start_mem_support,p₀.penultimate,Or.inl p₀.dropLast.end_mem_support,
        (p₀.adj_penultimate (Walk.not_nil_of_ne hA₂)).symm⟩
    · exact ⟨p.reverse.penultimate,Or.inr (Or.inr p.reverse.dropLast.end_mem_support),x₁,
        p₂.start_mem_support,p.reverse.adj_penultimate (Walk.not_nil_of_ne hnP)⟩
    · exact ⟨q₁.penultimate,Or.inr (Or.inl q₁.dropLast.end_mem_support),y₂,
        q₂.start_mem_support,q₁.adj_penultimate (Walk.not_nil_of_ne hy)⟩
    · exact ⟨q₀.reverse.penultimate,Or.inl q₀.reverse.dropLast.end_mem_support,A,
        Or.inr t.start_mem_support,q₀.reverse.adj_penultimate (Walk.not_nil_of_ne hA₁.symm)⟩
  let N : MinorModel twinStar G := {
    bag := bag
    connected := hConn
    disjoint := fun {i j} hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hDis i j h
      · exact (hDis j i h).symm
    contact := by
      rintro i j ⟨_,⟨hi,hj⟩ | ⟨hj,hi⟩⟩
      · exact hContact hi hj
      · obtain ⟨x,hx,y,hy,h⟩ := hContact hj hi
        exact ⟨y,hy,x,hx,h.symm⟩ }
  refine ⟨N,p₂.end_mem_support,q₂.end_mem_support,Or.inr t.end_mem_support,?_,?_⟩
  · intro i
    fin_cases i
    · exact union_subset (hl1.trans subset_union_left)
        (hQ₀.trans (subset_union_right.trans (subset_union_right.trans
          (subset_union_right.trans subset_union_right))))
    · exact union_subset (hR₀.trans (subset_union_left.trans subset_union_right))
        (union_subset (hr1.trans (subset_union_left.trans subset_union_right))
          (hP₀.trans (subset_union_left.trans (subset_union_right.trans
            (subset_union_right.trans subset_union_right)))))
    · exact hl2.trans subset_union_left
    · exact hr2.trans (subset_union_left.trans subset_union_right)
    · exact union_subset (hl0.trans subset_union_left)
        (subset_union_left.trans (subset_union_right.trans subset_union_right))
  · intro i h
    fin_cases i
    · exact (h.elim ha_L₁ hA_Q).elim
    · exact (h.elim hA_R₀ (fun h' => h'.elim ha_R₁ hA_P)).elim
    · exact (ha_L₂ h).elim
    · exact (ha_R₂ h).elim
    · rfl

/-- Two crossed legs between the two segments at a cubic branch
give a second vertex adjacent to the three neighbours of that branch.
The segment decompositions record the order of the four feet. -/
theorem addTripod_minor_of_cubic_cross [Finite U] (M : Subdivision F G)
    {a b c w : U} (hab : F.Adj a b) (hac : F.Adj a c) (haw : F.Adj a w)
    (hbc : b ≠ c) (hbw : b ≠ w) (hcw : c ≠ w)
    (hN : ∀ v, F.Adj a v → v = b ∨ v = c ∨ v = w)
    {x₁ x₂ y₁ y₂ : V}
    (p₀ : G.Walk (M.branch a) x₂) (p₁ : G.Walk x₂ x₁) (p₂ : G.Walk x₁ (M.branch b))
    (q₀ : G.Walk (M.branch a) y₁) (q₁ : G.Walk y₁ y₂) (q₂ : G.Walk y₂ (M.branch c))
    (hP : (p₀.append p₁).append p₂ = M.path hab) (hQ : (q₀.append q₁).append q₂ = M.path hac)
    (hA₂ : M.branch a ≠ x₂) (hA₁ : M.branch a ≠ y₁) (hx : x₂ ≠ x₁) (hy : y₁ ≠ y₂)
    (p : G.Walk x₁ y₁) (q : G.Walk x₂ y₂) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support)
    (hpOld : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x₁ ∨ z = y₁)
    (hqOld : ∀ z ∈ q.support, z ∈ (M.image ⊤).verts → z = x₂ ∨ z = y₂) :
    IsMinor (addTripod F ({b,c,w} : Set U)) G := by
  classical
  have sameEnd {s t : U} (has : F.Adj a s) (hat : F.Adj a t) (hst : s ≠ t) :
      vertices (M.path has) ∩ vertices (M.path hat) ⊆ {M.branch a} := by
    have hne : s(a,s) ≠ s(a,t) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h,_⟩
      · exact hst h
      · exact hat.ne h
    rintro z ⟨hs,ht⟩
    obtain ⟨v,rfl,he,he'⟩ := M.disjoint_paths has hat hne z hs ht
    have hv : v = a := by
      rcases he with h | rfl
      · exact h
      · exact (he'.elim (fun h => has.ne h.symm) hst).elim
    exact congrArg M.branch hv
  have hIn {s t : U} (h : F.Adj s t) : vertices (M.path h) ⊆ (M.image ⊤).verts :=
    fun _ hz => Or.inr ⟨s,t,h,hz⟩
  obtain ⟨L,hB,hC,hW,hBound,hA⟩ := cross_twinModel p₀ p₁ p₂ q₀ q₁ q₂ (M.path haw) p q hp hq
    (Set.disjoint_left.mpr (fun _ hp hq => hd hp hq)) (hP.symm ▸ M.isPath hab)
    (hQ.symm ▸ M.isPath hac) hA₂ hA₁ hx hy
    (by rw [hP,hQ]; exact sameEnd hab hac hbc)
    (by rw [hP]; exact sameEnd haw hab hbw.symm)
    (by rw [hQ]; exact sameEnd haw hac hcw.symm)
    (fun z hz h => hpOld z hz (h.elim (fun h => hIn hab (hP ▸ h))
      (fun h => h.elim (fun h => hIn hac (hQ ▸ h)) (fun h => hIn haw h))))
    (fun z hz h => hqOld z hz (h.elim (fun h => hIn hab (hP ▸ h))
      (fun h => h.elim (fun h => hIn hac (hQ ▸ h)) (fun h => hIn haw h))))
  apply graft_cubic_star M hab hac haw hbc hbw hcw hN L hB hC hW
  intro i z hz hzExt
  let E : Set (Sym2 U) := {s(a,b),s(a,c),s(a,w)}
  have hzM : z ∈ (M.image ⊤).verts := by
    rcases hzExt with ⟨u,_,rfl⟩ | ⟨u,v,h,hz⟩
    · exact Or.inl ⟨u,trivial,rfl⟩
    · exact Or.inr ⟨u,v,(deleteEdges_le E) h,hz⟩
  have hx₁ : x₁ ∈ (M.path hab).support := by
    rw [← hP,Walk.mem_support_append_iff]
    exact Or.inr p₂.start_mem_support
  have hx₂ : x₂ ∈ (M.path hab).support := by
    rw [← hP,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inr p₁.start_mem_support)
  have hy₁ : y₁ ∈ (M.path hac).support := by
    rw [← hQ,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inr q₁.start_mem_support)
  have hy₂ : y₂ ∈ (M.path hac).support := by
    rw [← hQ,Walk.mem_support_append_iff]
    exact Or.inr q₂.start_mem_support
  have hSeg : z ∈ (M.path hab).support ∨ z ∈ (M.path hac).support ∨ z ∈ (M.path haw).support := by
    have h := hBound i hz
    rw [hP,hQ] at h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hpOld z h hzM).elim (fun he => Or.inl (he.symm ▸ hx₁))
        (fun he => Or.inr (Or.inl (he.symm ▸ hy₁)))
    · exact (hqOld z h hzM).elim (fun he => Or.inl (he.symm ▸ hx₂))
        (fun he => Or.inr (Or.inl (he.symm ▸ hy₂)))
  have hRoot {u : U} (hau : F.Adj a u) (he : s(a,u) ∈ E) (h : z ∈ (M.path hau).support) :
      z = M.branch a ∨ z = M.branch u := by
    by_cases hA : z = M.branch a
    · exact Or.inl hA
    by_cases hU : z = M.branch u
    · exact Or.inr hU
    exact (M.exterior_internal hau E he h hA hU hzExt).elim
  have hOwned (k : Fin 5) (hk : z ∈ L.bag k) : i = k := by
    by_contra hn
    exact Set.disjoint_left.mp (L.disjoint hn) hz hk
  have hAtA (h : z = M.branch a) : i = 4 ∧ (z = M.branch a ∨ z = M.branch w) :=
    ⟨hA i (h ▸ hz),Or.inl h⟩
  rcases hSeg with h | h | h
  · rcases hRoot hab (Or.inl rfl) h with he | he
    · exact Or.inr (Or.inr (hAtA he))
    · exact Or.inl ⟨hOwned 2 (he.symm ▸ hB),he⟩
  · rcases hRoot hac (Or.inr (Or.inl rfl)) h with he | he
    · exact Or.inr (Or.inr (hAtA he))
    · exact Or.inr (Or.inl ⟨hOwned 3 (he.symm ▸ hC),he⟩)
  · rcases hRoot haw (Or.inr (Or.inr rfl)) h with he | he
    · exact Or.inr (Or.inr (hAtA he))
    · exact Or.inr (Or.inr ⟨hOwned 4 (he.symm ▸ hW),Or.inr he⟩)

/-- The two-segment case of a weakly free cross gives a split or a
cubic twin minor. The decompositions list the feet in their order on
the two segments going out from their shared branch vertex. -/
theorem split_or_cubicTwin_minor_of_cross_at_branch [Finite U] (M : Subdivision F G)
    {a b c : U} (hab : F.Adj a b) (hac : F.Adj a c) (hbc : b ≠ c)
    (hdeg : 3 ≤ (F.neighborSet a).ncard) {x₁ x₂ y₁ y₂ : V}
    (p₀ : G.Walk (M.branch a) x₂) (p₁ : G.Walk x₂ x₁) (p₂ : G.Walk x₁ (M.branch b))
    (q₀ : G.Walk (M.branch a) y₁) (q₁ : G.Walk y₁ y₂) (q₂ : G.Walk y₂ (M.branch c))
    (hP : (p₀.append p₁).append p₂ = M.path hab) (hQ : (q₀.append q₁).append q₂ = M.path hac)
    (hA₂ : M.branch a ≠ x₂) (hA₁ : M.branch a ≠ y₁) (hx : x₂ ≠ x₁) (hy : y₁ ≠ y₂)
    (hxy₁ : x₁ ≠ y₁) (hxy₂ : x₂ ≠ y₂)
    (p : G.Walk x₁ y₁) (q : G.Walk x₂ y₂) (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support)
    (hpOld : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x₁ ∨ z = y₁)
    (hqOld : ∀ z ∈ q.support, z ∈ (M.image ⊤).verts → z = x₂ ∨ z = y₂) :
    (∃ S : Split F a, IsMinor S.graph G) ∨
      (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  classical
  by_cases hl : 4 ≤ (F.neighborSet a).ncard
  · have hpx : x₁ ≠ M.branch a := by
      have h : ((p₀.append p₁).append p₂).IsPath := hP.symm ▸ M.isPath hab
      intro he
      exact h.of_append_left.ne_of_mem_support_of_append hA₂ p₀.start_mem_support
        (he ▸ p₁.end_mem_support) rfl
    have hqy : y₂ ≠ M.branch a := by
      have h : ((q₀.append q₁).append q₂).IsPath := hQ.symm ▸ M.isPath hac
      intro he
      exact h.of_append_left.ne_of_mem_support_of_append hA₁ q₀.start_mem_support
        (he ▸ q₁.end_mem_support) rfl
    have hm₁ : x₁ ∈ (M.path hab).support := hP ▸
      (Walk.mem_support_append_iff _ _).mpr (Or.inr p₂.start_mem_support)
    have hm₂ : x₂ ∈ (M.path hab).support := hP ▸
      (Walk.mem_support_append_iff _ _).mpr (Or.inl ((Walk.mem_support_append_iff _ _).mpr
        (Or.inr p₁.start_mem_support)))
    have hn₁ : y₁ ∈ (M.path hac).support := hQ ▸
      (Walk.mem_support_append_iff _ _).mpr (Or.inl ((Walk.mem_support_append_iff _ _).mpr
        (Or.inr q₁.start_mem_support)))
    have hn₂ : y₂ ∈ (M.path hac).support := hQ ▸
      (Walk.mem_support_append_iff _ _).mpr (Or.inr q₂.start_mem_support)
    obtain ⟨S,_,hS⟩ := M.split_minor_of_cross_at_large_branch hab hac hbc hl hx.symm hm₁ hm₂ hn₁ hn₂
      hpx hA₂.symm hA₁.symm hqy p q
      (fun z hz h => (hpOld z (support_prefix_mem p hxy₁ hz) h).resolve_right
        (support_prefix_ne_end p hp hxy₁ hz))
      (fun z hz h => (hqOld z (support_prefix_mem q hxy₂ hz) h).resolve_right
        (support_prefix_ne_end q hq hxy₂ hz))
    exact Or.inl ⟨S,hS⟩
  · have hCard : (F.neighborSet a).ncard = 3 := by omega
    have hsub : ({b,c} : Set U) ⊆ F.neighborSet a := by rintro _ (rfl | rfl) <;> assumption
    have hDiff : ((F.neighborSet a) \ {b,c}).ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset hsub
      rw [hCard,Set.ncard_pair hbc] at h
      omega
    obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp hDiff
    have hm : w ∈ F.neighborSet a \ {b,c} := hw.symm ▸ Set.mem_singleton w
    have hbw : b ≠ w := fun h => hm.2 (Or.inl h.symm)
    have hcw : c ≠ w := fun h => hm.2 (Or.inr h.symm)
    have hAll (v : U) (hv : F.Adj a v) : v = b ∨ v = c ∨ v = w := by
      by_cases h : v ∈ ({b,c} : Set U)
      · exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (show v ∈ ({w} : Set U) from hw ▸ ⟨hv,h⟩))
    have hEq : F.neighborSet a = {b,c,w} := by
      ext v
      constructor
      · exact hAll v
      · rintro (rfl | rfl | rfl)
        · exact hab
        · exact hac
        · exact hm.1
    have hT := M.addTripod_minor_of_cubic_cross hab hac hm.1 hbc hbw hcw hAll
      p₀ p₁ p₂ q₀ q₁ q₂ hP hQ hA₂ hA₁ hx hy p q hp hq hd hpOld hqOld
    exact Or.inr ⟨hCard,(cubicTwin_minor_addTripod a).trans (hEq.symm ▸ hT)⟩

end Paper2.Surfaces.HegdeThomas.Subdivision
