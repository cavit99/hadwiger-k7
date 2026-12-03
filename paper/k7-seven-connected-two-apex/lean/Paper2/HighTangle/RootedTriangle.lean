module

public import Paper2.HighTangle.MarkedCycle
import Paper2.Join

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem nil_support_eq_singleton {u v : V} (P : G.Walk u v) (h : P.Nil) : P.support = [u] := by
  cases P with
  | nil => rfl
  | cons _ _ => exact (Walk.not_nil_cons h).elim

/-- Three paths meeting at a common centre, and a return path between
two of their ends avoiding the centre, supply a rooted triangle minor.
The path to the unused end may be empty. -/
theorem rooted_triangle_of_three_paths_and_return [Finite V] {c : V} (x : Fin 3 → V)
    (P : ∀ i, G.Walk c (x i)) (hP : ∀ i, (P i).IsPath)
    (hd : Pairwise (fun i j => Disjoint (walkVertices (P i) \ {c}) (walkVertices (P j) \ {c})))
    {i j : Fin 3} (hn : i ≠ j) (Q : G.Walk (x i) (x j)) (hQ : Q.IsPath) (hcQ : c ∉ Q.support) :
    ∃ N : MinorModel (clique 3) G, ∀ i, x i ∈ N.bag i := by
  classical
  let tail (k : Fin 3) := walkVertices (P k) \ {c}
  let other := ⋃ k : {k : Fin 3 // k ≠ i}, tail k.val
  have first : x i ∈ tail i := ⟨(P i).end_mem_support, fun h => hcQ (h ▸ Q.start_mem_support)⟩
  have last : x j ∈ other := mem_iUnion.2
    ⟨⟨j, hn.symm⟩, (P j).end_mem_support, fun h => hcQ (h ▸ Q.end_mem_support)⟩
  obtain ⟨a, ha, b, hb, L, hL, hLQ, hLint⟩ := trim_between_vertex_sets Q hQ first last
  obtain ⟨⟨l, hli⟩, hbl⟩ := mem_iUnion.1 hb
  have hnil : ¬ L.Nil := fun h => Set.disjoint_left.1 (hd hli.symm) ha (h.eq.symm ▸ hbl)
  let C := walkVertices L.dropLast
  have hC : C ⊆ walkVertices L := by
    intro v hv
    change v ∈ L.dropLast.support at hv
    rw [Walk.support_dropLast hnil] at hv
    exact List.mem_of_mem_dropLast hv
  have hbC : b ∉ C := by
    have hs := hL.support_nodup
    rw [← L.support_dropLast_concat hnil] at hs
    exact fun h => (List.disjoint_of_nodup_append hs) h (by simp)
  have hcC : c ∉ C := fun h => hcQ (hLQ (hC h))
  have hCD (k : Fin 3) (hk : k ≠ i) : Disjoint C (tail k) := by
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    have hne : v ≠ a := fun h => Set.disjoint_left.1 (hd hk.symm) ha (h ▸ hv')
    exact Set.disjoint_left.1 hLint ⟨hC hv, fun h => h.elim hne (fun h => hbC (h ▸ hv))⟩
      (Or.inr (mem_iUnion.2 ⟨⟨k, hk⟩, hv'⟩))
  have tailData (k : Fin 3) (hk : (tail k).Nonempty) :
      (G.induce (tail k)).Connected ∧ (P k).snd ∈ tail k ∧ G.Adj c (P k).snd ∧ x k ∈ tail k := by
    have hn : ¬ (P k).Nil := fun h => by
      obtain ⟨v, hv, hv'⟩ := hk
      exact hv' (by simpa [walkVertices, nil_support_eq_singleton _ h] using hv)
    have hhead := Walk.cons_support_tail hn
    have hNot : c ∉ (P k).tail.support := by
      have h := (hP k).support_nodup
      rw [← hhead, List.nodup_cons] at h
      exact h.1
    have hEq : tail k = walkVertices (P k).tail := by
      ext v
      change (v ∈ (P k).support ∧ v ≠ c) ↔ v ∈ (P k).tail.support
      rw [← hhead, List.mem_cons]
      exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun h => ⟨Or.inr h, fun he => hNot (he ▸ h)⟩⟩
    rw [hEq]
    exact ⟨(P k).tail.connected_induce_support, (P k).tail.start_mem_support, (P k).adj_snd hn,
      (P k).tail.end_mem_support⟩
  obtain ⟨iConn, iFirst, iEdge, iRoot⟩ := tailData i ⟨a, ha⟩
  obtain ⟨lConn, lFirst, lEdge, lRoot⟩ := tailData l ⟨b, hbl⟩
  have ncnt : ({i, l} : Set (Fin 3)).ncard < (univ : Set (Fin 3)).ncard := by
    rw [ncard_pair hli.symm, ncard_univ, Nat.card_fin]
    decide
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_ncard_lt_ncard ncnt
  have hki : k ≠ i := fun h => hk (Or.inl h)
  have hkl : k ≠ l := fun h => hk (Or.inr h)
  let order : Fin 3 → Fin 3 := ![i, l, k]
  have hi : Function.Injective order := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [order] at h ⊢
    all_goals first | exact (hli h).elim | exact (hli h.symm).elim | exact (hki h).elim |
      exact (hki h.symm).elim | exact (hkl h).elim | exact (hkl h.symm).elim
  let ord := Equiv.ofBijective order ⟨hi, Finite.surjective_of_injective hi⟩
  let A₀ := tail i ∪ C
  let A₁ := tail l
  let A₂ := walkVertices (P k)
  have hA₀ : (G.induce A₀).Connected := G.induce_union_connected iConn.preconnected
    L.dropLast.connected_induce_support.preconnected ⟨a, ha, L.dropLast.start_mem_support⟩
  have hA₁ : (G.induce A₁).Connected := lConn
  have hA₂ : (G.induce A₂).Connected := (P k).connected_induce_support
  have d01 : Disjoint A₀ A₁ := disjoint_union_left.2 ⟨hd hli.symm, hCD _ hli⟩
  have d02 : Disjoint A₀ A₂ := Set.disjoint_left.2 fun v hv hv' => by
    have hnc : v ≠ c := hv.elim And.right (fun h he => hcC (he ▸ h))
    exact hv.elim (fun h => Set.disjoint_left.1 (hd hki.symm) h ⟨hv', hnc⟩)
      (fun h => Set.disjoint_left.1 (hCD _ hki) h ⟨hv', hnc⟩)
  have d12 : Disjoint A₁ A₂ := Set.disjoint_left.2 fun v hv hv' =>
    Set.disjoint_left.1 (hd hkl.symm) hv ⟨hv', hv.2⟩
  have e01 : ∃ u ∈ A₀, ∃ v ∈ A₁, G.Adj u v := ⟨L.penultimate, Or.inr (by
    change L.penultimate ∈ L.dropLast.support
    rw [Walk.support_dropLast hnil]
    exact L.penultimate_mem_dropLast_support hnil), b, hbl, L.adj_penultimate hnil⟩
  have e02 : ∃ u ∈ A₀, ∃ v ∈ A₂, G.Adj u v :=
    ⟨(P i).snd, Or.inl iFirst, c, (P k).start_mem_support, iEdge.symm⟩
  have e12 : ∃ u ∈ A₁, ∃ v ∈ A₂, G.Adj u v :=
    ⟨(P l).snd, lFirst, c, (P k).start_mem_support, lEdge.symm⟩
  have flip (X Y : Set V) (h : ∃ u ∈ X, ∃ v ∈ Y, G.Adj u v) : ∃ v ∈ Y, ∃ u ∈ X, G.Adj v u := by
    obtain ⟨u, hu, v, hv, h⟩ := h
    exact ⟨v, hv, u, hu, h.symm⟩
  let A : Fin 3 → Set V := ![A₀, A₁, A₂]
  let M : MinorModel (clique 3) G :=
    { bag := A
      connected := by
        intro i
        fin_cases i
        · exact hA₀
        · exact hA₁
        · exact hA₂
      disjoint := by
        intro i j hn
        fin_cases i <;> fin_cases j
        all_goals first | exact (hn rfl).elim | exact d01 | exact d02 | exact d12 |
          exact d01.symm | exact d02.symm | exact d12.symm
      contact := by
        intro i j hn
        change i ≠ j at hn
        fin_cases i <;> fin_cases j
        all_goals first | exact (hn rfl).elim | exact e01 | exact e02 | exact e12 |
          exact flip _ _ e01 | exact flip _ _ e02 | exact flip _ _ e12 }
  have own (p : Fin 3) : x (ord p) ∈ M.bag p := by
    fin_cases p
    · exact Or.inl iRoot
    · exact lRoot
    · exact (P k).end_mem_support
  refine ⟨⟨fun k => M.bag (ord.symm k), fun k => M.connected _,
    fun _ _ h => M.disjoint (ord.symm.injective.ne h),
    fun _ _ h => M.contact (ord.symm.injective.ne h)⟩, fun k => ?_⟩
  simpa only [ord.apply_symm_apply] using own (ord.symm k)

private theorem connected_of_positive_connectivity [Finite V] {k : ℕ}
    (hc : IsKConnected k G) (hk : 0 < k) : G.Connected := by
  rw [connected_iff]
  have hV : 0 < Nat.card V := hk.trans (hc.1 : k < Nat.card V)
  refine ⟨?_, (Nat.card_pos_iff.1 hV).1⟩
  intro a b
  by_contra hab
  let P : Set V := {v | G.Reachable a v}
  have h := hc.2 P Pᶜ ⟨a, Reachable.rfl⟩ ⟨b, hab⟩ disjoint_compl_right
    (fun x hx y hy e => hy (hx.trans e.reachable))
  rw [union_compl_self, compl_univ, ncard_empty] at h
  omega

/-- Any three distinct vertices of a two-connected graph root a triangle
minor. A first-hit path supplies a centre for three disjoint paths, and
two-connectivity supplies the return path off that centre. -/
theorem rooted_triangle_of_two_connected [Finite V] (hc : IsKConnected 2 G) (x : Fin 3 ↪ V) :
    ∃ M : MinorModel (clique 3) G, ∀ i, x i ∈ M.bag i := by
  classical
  have hconn := connected_of_positive_connectivity hc (by decide)
  obtain ⟨P⟩ := hconn.preconnected (x 0) (x 1)
  obtain ⟨Q⟩ := hconn.preconnected (x 2) (x 0)
  let p := P.toPath.val
  let q := Q.toPath.val
  let hits := (Set.toFinite (walkVertices p)).toFinset
  obtain ⟨c, hchit, hcq, hfirst⟩ := q.exists_mem_support_forall_mem_support_imp_eq hits
    ⟨x 0, Finset.mem_filter.2 ⟨(Set.toFinite (walkVertices p)).mem_toFinset.2 p.start_mem_support,
      q.end_mem_support⟩⟩
  have hcp : c ∈ p.support := (Set.toFinite (walkVertices p)).mem_toFinset.1 hchit
  let A := (p.takeUntil c hcp).reverse
  let B := p.dropUntil c hcp
  let C := (q.takeUntil c hcq).reverse
  let tailA := walkVertices A \ {c}
  let tailB := walkVertices B \ {c}
  let tailC := walkVertices C \ {c}
  have hAB : Disjoint tailA tailB := by
    have hN := P.toPath.property.support_nodup
    change p.support.Nodup at hN
    rw [← p.take_spec hcp, Walk.support_append_eq_support_dropLast_append] at hN
    refine Set.disjoint_left.2 fun v hv hw => ?_
    have hv' : v ∈ (p.takeUntil c hcp).support := by
      have h : v ∈ A.support := hv.1
      rwa [show A.support = (p.takeUntil c hcp).support.reverse from Walk.support_reverse _ , List.mem_reverse] at h
    rw [← (p.takeUntil c hcp).dropLast_support_concat, List.mem_append, List.mem_singleton] at hv'
    exact (List.disjoint_of_nodup_append hN) (hv'.resolve_right hv.2) hw.1
  have noThird (v : V) (hv : v ∈ p.support) (hw : v ∈ tailC) : False := by
    have h : v ∈ C.support := hw.1
    rw [show C.support = (q.takeUntil c hcq).support.reverse from Walk.support_reverse _, List.mem_reverse] at h
    exact hw.2 (hfirst v ((Set.toFinite (walkVertices p)).mem_toFinset.2 hv) h)
  have hAC : Disjoint tailA tailC := by
    refine Set.disjoint_left.2 fun v hv hw => noThird v (p.support_takeUntil_subset_support hcp ?_) hw
    have h : v ∈ A.support := hv.1
    rwa [show A.support = (p.takeUntil c hcp).support.reverse from Walk.support_reverse _, List.mem_reverse] at h
  have hBC : Disjoint tailB tailC := Set.disjoint_left.2 fun v hv hw =>
    noThird v (p.support_dropUntil_subset_support hcp hv.1) hw
  let arms : (i : Fin 3) → G.Walk c (x i) :=
    Fin.cases A (Fin.cases B (Fin.cases C (fun i => Fin.elim0 i)))
  have armsPath (i : Fin 3) : (arms i).IsPath := by
    fin_cases i
    · exact (P.toPath.property.takeUntil hcp).reverse
    · exact P.toPath.property.dropUntil hcp
    · exact (Q.toPath.property.takeUntil hcq).reverse
  have hd : Pairwise fun i j => Disjoint (walkVertices (arms i) \ {c}) (walkVertices (arms j) \ {c}) := by
    intro i j hn
    fin_cases i <;> fin_cases j
    all_goals first | exact (hn rfl).elim | exact hAB | exact hAC | exact hBC |
      exact hAB.symm | exact hAC.symm | exact hBC.symm
  let bad : Set (Fin 3) := {i | x i = c}
  have hbad : bad.ncard ≤ 1 := (ncard_le_one_iff (toFinite bad)).2
    (fun {_ _} h h' => x.injective (h.trans h'.symm))
  have he := ncard_add_ncard_compl bad
  rw [Nat.card_fin] at he
  obtain ⟨i, hi, j, hj, hij⟩ := (one_lt_ncard (toFinite (badᶜ : Set (Fin 3)))).1 (by omega)
  have hdel : IsKConnected 1 (delete G {c}) := by
    simpa only [ncard_singleton] using hc.delete (S := {c}) (by simp)
  have hside := connected_of_positive_connectivity hdel (by decide)
  let f : delete G {c} ↪g G := Embedding.induce _
  obtain ⟨T⟩ := hside.preconnected ⟨x i, hi⟩ ⟨x j, hj⟩
  let Q' := T.toPath.val.map f.toHom
  have noCenter : c ∉ Q'.support := by
    intro h
    have h' : c ∈ T.toPath.val.support.map f.toHom := Walk.support_map _ _ ▸ h
    obtain ⟨v, _, hv⟩ := List.mem_map.1 h'
    exact v.2 hv
  exact rooted_triangle_of_three_paths_and_return x arms armsPath hd hij Q'
    (T.toPath.property.map f.injective) noCenter

end Paper2.HighTangle
