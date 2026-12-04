module

public import Paper2.HighTangle.LowContact
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem forest_singleton_connected (G : SimpleGraph V) (v : V) :
    (G.induce {v}).Connected := by
  rw [connected_iff]
  exact ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩

/-- Three pairwise adjacent connected bags in a forest would provide a
route around the edge between two of the bags. -/
theorem acyclic_no_triangle_model (hG : G.IsAcyclic) : ¬ IsMinor (clique 3) G := by
  rintro ⟨M⟩
  obtain ⟨a, ha, b, hb, hab⟩ := M.contact (i := 0) (j := 1) (by decide)
  obtain ⟨c, hc, d, hd, hcd⟩ := M.contact (i := 0) (j := 2) (by decide)
  obtain ⟨e, he, f, hf, hef⟩ := M.contact (i := 2) (j := 1) (by decide)
  let H := G.deleteEdges {s(a, b)}
  have ha' (i : Fin 3) (hi : i ≠ 0) : a ∉ M.bag i :=
    fun h => Set.disjoint_left.1 (M.disjoint hi) h ha
  have hb' (i : Fin 3) (hi : i ≠ 1) : b ∉ M.bag i :=
    fun h => Set.disjoint_left.1 (M.disjoint hi) h hb
  have keep {u v : V} (hadj : G.Adj u v) (h : s(u, v) ≠ s(a, b)) : H.Adj u v :=
    SimpleGraph.deleteEdges_adj.2 ⟨hadj, fun hh => h hh⟩
  have stay (i : Fin 3) {u v : V} (hu : u ∈ M.bag i) (hv : v ∈ M.bag i) :
      H.Reachable u v := by
    let inc : G.induce (M.bag i) →g H := ⟨Subtype.val, fun {x y} h => keep h fun hh => by
      obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.1 hh
      · by_cases hi : i = 0
        · exact hb' i (hi.trans_ne (by decide)) (h₂ ▸ y.2)
        · exact ha' i hi (h₁ ▸ x.2)
      · by_cases hi : i = 0
        · exact hb' i (hi.trans_ne (by decide)) (h₁ ▸ x.2)
        · exact ha' i hi (h₂ ▸ y.2)⟩
    exact ((M.connected i).preconnected ⟨u, hu⟩ ⟨v, hv⟩).map inc
  have hcd' : H.Adj c d := keep hcd fun h => by
    obtain ⟨_, h⟩ | ⟨_, h⟩ := Sym2.eq_iff.1 h
    · exact hb' 2 (by decide) (h ▸ hd)
    · exact ha' 2 (by decide) (h ▸ hd)
  have hef' : H.Adj e f := keep hef fun h => by
    obtain ⟨h, _⟩ | ⟨h, _⟩ := Sym2.eq_iff.1 h
    · exact ha' 2 (by decide) (h ▸ he)
    · exact hb' 2 (by decide) (h ▸ he)
  have hbridge := isAcyclic_iff_forall_adj_isBridge.1 hG hab
  exact isBridge_iff.1 hbridge ((stay 0 ha hc).trans
    (hcd'.reachable.trans ((stay 2 hd he).trans (hef'.reachable.trans (stay 1 hf hb)))))

/-- A clique model has at most two branch sets contained entirely in an
induced forest, irrespective of the size of its receiver portion. -/
theorem at_most_two_forest_bags {k : ℕ} (M : MinorModel (clique k) G)
    (U : Set V) (hU : (G.induce U).IsAcyclic) : {i | M.bag i ⊆ U}.ncard ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := (two_lt_ncard (Set.toFinite _)).1 h
  let f : Fin 3 ↪ Fin _ := ⟨![i, j, k], by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first | rfl | (exfalso; simp_all)⟩
  have hf (l : Fin 3) : M.bag (f l) ⊆ U := by
    fin_cases l
    · exact hi
    · exact hj
    · exact hk
  let bags (l : Fin 3) : Set U := Subtype.val ⁻¹' M.bag (f l)
  apply acyclic_no_triangle_model hU
  refine ⟨⟨bags, ?_, ?_, ?_⟩⟩
  · intro l
    let into : G.induce (M.bag (f l)) →g (G.induce U).induce (bags l) :=
      ⟨fun v => ⟨⟨v, hf l v.2⟩, v.2⟩, fun h => h⟩
    apply (M.connected (f l)).map into
    rintro ⟨⟨v, _⟩, hv⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  · intro l m hlm
    exact (M.disjoint (f.injective.ne hlm)).preimage Subtype.val
  · intro l m hlm
    obtain ⟨v, hv, w, hw, hvw⟩ := M.contact (i := f l) (j := f m)
      (by simpa only [top_adj] using f.injective.ne hlm)
    exact ⟨⟨v, hf l hv⟩, hv, ⟨w, hf m hw⟩, hw, hvw⟩

private theorem initial_walk_to_boundary (U : Set V) {x y : V} (p : G.Walk x y)
    (hx : x ∈ U) (hy : y ∉ U) :
    ∃ z ∈ boundary G U, ∃ q : G.Walk x z,
      {v | v ∈ q.support} ⊆ {v | v ∈ p.support} ∧
      {v | v ∈ q.support} ⊆ U ∪ {z} := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x v y e p ih =>
    by_cases hv : v ∈ U
    · obtain ⟨z, hz, q, hsub, himage⟩ := ih hv hy
      refine ⟨z, hz, Walk.cons e q, ?_, ?_⟩
      · intro w hw
        simp only [mem_ofPred_eq, Walk.support_cons, List.mem_cons] at hw ⊢
        exact hw.imp_right (fun hw => hsub hw)
      · intro w hw
        simp only [mem_ofPred_eq, Walk.support_cons, List.mem_cons] at hw
        exact hw.elim (fun h => Or.inl (h.symm ▸ hx)) (fun hw => himage hw)
    · refine ⟨v, ⟨hv, x, hx, e.symm⟩, Walk.cons e Walk.nil, ?_, ?_⟩
      · intro w hw
        simp only [mem_ofPred_eq, Walk.support_cons, List.mem_cons, Walk.support_nil,
          List.not_mem_nil, or_false] at hw ⊢
        exact hw.imp_right (fun (h : w = v) => h.symm ▸ p.start_mem_support)
      · intro w hw
        simp only [mem_ofPred_eq, Walk.support_cons, List.mem_cons, Walk.support_nil,
          List.not_mem_nil, or_false] at hw
        exact hw.elim (fun h => Or.inl (h.symm ▸ hx)) (fun h => Or.inr h)

/-- Within a connected bag, an initial walk from a forest component to
its boundary stays in the component until it reaches its first port. -/
theorem receiver_bag_reaches_port (U B : Set V) (hB : (G.induce B).Connected)
    (hOut : ¬ B ⊆ U) {y : V} (hy : y ∈ B) (hy' : y ∈ U ∪ boundary G U) :
    ∃ p ∈ boundary G U, ∃ S ⊆ B ∩ (U ∪ boundary G U),
      (G.induce S).Connected ∧ y ∈ S ∧ p ∈ S := by
  by_cases hyU : y ∈ U
  · obtain ⟨w, hw, hwU⟩ := not_subset.1 hOut
    obtain ⟨P⟩ := hB.preconnected ⟨y, hy⟩ ⟨w, hw⟩
    let Q := P.map (Embedding.induce B).toHom
    obtain ⟨z, hz, R, hsub, hside⟩ := initial_walk_to_boundary U Q hyU hwU
    refine ⟨z, hz, {v | v ∈ R.support}, ?_, R.connected_induce_support,
      R.start_mem_support, R.end_mem_support⟩
    intro v hv
    have hvQ := hsub hv
    change v ∈ (P.map (Embedding.induce B).toHom).support at hvQ
    rw [Walk.support_map] at hvQ
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hvQ
    have hside' : (b.val ∈ U) ∨ b.val = z := hside hv
    change b.val ∈ B ∩ (U ∪ boundary G U)
    exact ⟨b.2, hside'.imp_right (fun (h : b.val = z) => h.symm ▸ hz)⟩
  · have hp : y ∈ boundary G U := hy'.resolve_left hyU
    refine ⟨y, hp, {y}, ?_, forest_singleton_connected G y, rfl, rfl⟩
    exact singleton_subset_iff.2 ⟨hy, Or.inr hp⟩

/-- In a forest, three disjoint connected sets cannot be adjacent in
pairs. -/
theorem receiver_forest_excludes_three_bags (U A B C : Set V) (hU : (G.induce U).IsAcyclic)
    (hA : A ⊆ U) (hB : B ⊆ U) (hC : C ⊆ U)
    (cA : (G.induce A).Connected) (cB : (G.induce B).Connected) (cC : (G.induce C).Connected)
    (hd₀ : Disjoint A B) (hd₁ : Disjoint A C) (hd₂ : Disjoint B C)
    (ab : ∃ v ∈ A, ∃ w ∈ B, G.Adj v w) (ac : ∃ v ∈ A, ∃ w ∈ C, G.Adj v w)
    (bc : ∃ v ∈ B, ∃ w ∈ C, G.Adj v w) : False := by
  classical
  let bags : Fin 3 → Set V := ![A, B, C]
  obtain ⟨v, hv, w, hw, e⟩ := ab
  obtain ⟨a, ha, b, hb, e₀⟩ := ac
  obtain ⟨c, hc, d, hd, e₁⟩ := bc
  let N : MinorModel (clique 3) G := {
    bag := bags
    connected := by
      intro i
      fin_cases i
      · exact cA
      · exact cB
      · exact cC
    disjoint := by
      intro i k h
      fin_cases i <;> fin_cases k
      all_goals
        first
        | contradiction
        | exact hd₀
        | exact hd₀.symm
        | exact hd₁
        | exact hd₁.symm
        | exact hd₂
        | exact hd₂.symm
    contact := by
      intro i k h
      fin_cases i <;> fin_cases k
      all_goals
        first
        | contradiction
        | exact ⟨v, hv, w, hw, e⟩
        | exact ⟨w, hw, v, hv, e.symm⟩
        | exact ⟨a, ha, b, hb, e₀⟩
        | exact ⟨b, hb, a, ha, e₀.symm⟩
        | exact ⟨c, hc, d, hd, e₁⟩
        | exact ⟨d, hd, c, hc, e₁.symm⟩ }
  have hAll : {i | N.bag i ⊆ U} = univ := eq_univ_of_forall (by
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC)
  have htwo := at_most_two_forest_bags N _ hU
  rw [hAll, ncard_univ] at htwo
  simp at htwo

/-- Two branch sets confined to the same receiver tree need at least eight
distinct ports to the four remaining bags. The forest hypothesis includes
the first, private vertex of each port arm. -/
theorem receiver_at_least_eight_ports [Finite V] (M : MinorModel (clique 6) G)
    (U : Set V) (hU : (G.induce (U ∪ boundary G U)).IsAcyclic)
    (pair : Fin 2 ↪ Fin 6) (other : Fin 4 ↪ Fin 6) (apart : Disjoint (range pair) (range other))
    (hin : ∀ i, M.bag (pair i) ⊆ U) :
    8 ≤ (boundary G U).ncard := by
  classical
  have hne (i j) : pair i ≠ other j :=
    fun h => Set.disjoint_left.1 apart ⟨i, rfl⟩ ⟨j, h.symm⟩
  have hout (j : Fin 4) : ¬ M.bag (other j) ⊆ U := by
    intro hj
    have hi : pair 0 ∉ ({pair 1, other j} : Set (Fin 6)) := by
      rintro (h | h)
      · exact (show (0 : Fin 2) ≠ 1 by decide) (pair.injective h)
      · exact hne 0 j h
    have hthree : ({pair 0, pair 1, other j} : Set (Fin 6)).ncard = 3 := by
      rw [ncard_insert_of_notMem hi, ncard_pair (hne 1 j)]
    have hs : ({pair 0, pair 1, other j} : Set (Fin 6)) ⊆
        {i | M.bag i ⊆ U ∪ boundary G U} := by
      rintro _ (rfl | rfl | rfl)
      · exact (hin 0).trans subset_union_left
      · exact (hin 1).trans subset_union_left
      · exact hj.trans subset_union_left
    have htwo := (ncard_le_ncard hs).trans (at_most_two_forest_bags M _ hU)
    rw [hthree] at htwo
    omega
  have routes (i : Fin 2) (j : Fin 4) :
      ∃ p ∈ boundary G U, ∃ S ⊆ M.bag (other j) ∩ (U ∪ boundary G U),
        (G.induce S).Connected ∧ p ∈ S ∧
        ∃ v ∈ M.bag (pair i), ∃ w ∈ S, G.Adj v w := by
    obtain ⟨v, hv, w, hw, e⟩ := M.contact (i := pair i) (j := other j)
      (by simpa only [top_adj] using hne i j)
    obtain ⟨p, hp, S, hS, hconn, hwS, hpS⟩ :=
      receiver_bag_reaches_port U (M.bag (other j)) (M.connected (other j)) (hout j) hw
        (Or.imp_right (fun hn => ⟨hn, v, hin i hv, e.symm⟩) (em (w ∈ U)))
    exact ⟨p, hp, S, hS, hconn, hpS, v, hv, w, hwS, e⟩
  choose port hport S hS hconn hmem contact using routes
  have hports (j : Fin 4) : port 0 j ≠ port 1 j := by
    intro heq
    let W := S 0 j ∪ S 1 j
    have hW : (G.induce W).Connected := induce_union_connected (hconn 0 j).preconnected
      (hconn 1 j).preconnected ⟨port 0 j, hmem 0 j, heq.symm ▸ hmem 1 j⟩
    have hWsub : W ⊆ M.bag (other j) ∩ (U ∪ boundary G U) := union_subset (hS 0 j) (hS 1 j)
    have ab := M.contact (i := pair 0) (j := pair 1)
      (by simpa only [top_adj] using pair.injective.ne (show (0 : Fin 2) ≠ 1 by decide))
    obtain ⟨a, ha, b, hb, e₀⟩ := contact 0 j
    obtain ⟨c, hc, d, hd, e₁⟩ := contact 1 j
    exact receiver_forest_excludes_three_bags _ _ _ _ hU ((hin 0).trans subset_union_left)
      ((hin 1).trans subset_union_left) (hWsub.trans inter_subset_right) (M.connected (pair 0))
      (M.connected (pair 1)) hW (M.disjoint (pair.injective.ne (by decide)))
      ((M.disjoint (hne 0 j)).mono_right (hWsub.trans inter_subset_left))
      ((M.disjoint (hne 1 j)).mono_right (hWsub.trans inter_subset_left))
      ab ⟨a, ha, b, Or.inl hb, e₀⟩ ⟨c, hc, d, Or.inr hd, e₁⟩
  let f (ij : Fin 2 × Fin 4) : boundary G U := ⟨port ij.1 ij.2, hport ij.1 ij.2⟩
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨k, l⟩ eq
    have h : port i j = port k l := congrArg Subtype.val eq
    have hjl : j = l := by
      by_contra hn
      exact Set.disjoint_left.1 (M.disjoint (other.injective.ne hn))
        (hS i j (hmem i j)).1 (h.symm ▸ (hS k l (hmem k l)).1)
    subst l
    have hik : i = k := by
      fin_cases i <;> fin_cases k
      · rfl
      · exact (hports j h).elim
      · exact (hports j h.symm).elim
      · rfl
    exact Prod.ext hik rfl
  let _ : Fintype (boundary G U) := Fintype.ofFinite _
  simpa [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective f hf

/-- Six receiver bags each seeing the deleted apex yield a seventh bag
at that apex while keeping all six original bags. -/
theorem k7_minor_of_labelled_receiver (a : V) (M : MinorModel (clique 6) (delete G {a}))
    (h : ∀ i, ∃ v ∈ M.bag i, G.Adj a v.val) : HasK7Minor G := by
  let B₀ (i : Fin 6) := Subtype.val '' M.bag i
  let B : Fin 7 → Set V := Fin.lastCases {a} B₀
  have last : B (Fin.last 6) = {a} := Fin.lastCases_last ..
  have cast (i : Fin 6) : B i.castSucc = B₀ i := Fin.lastCases_castSucc ..
  have none (i : Fin 6) : Disjoint {a} (B₀ i) := by
    refine Set.disjoint_left.2 ?_
    rintro _ hv ⟨w, _, rfl⟩
    exact w.2 hv
  have rooted (i : Fin 6) : ∃ v ∈ B₀ i, G.Adj a v := by
    obtain ⟨w, hw, e⟩ := h i
    exact ⟨w.val, ⟨w, hw, rfl⟩, e⟩
  refine ⟨⟨B, ?_, ?_, ?_⟩⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [last]
      exact forest_singleton_connected G a
    · rw [cast]
      let inc : (delete G {a}).induce (M.bag j) →g G.induce (B₀ j) :=
        ⟨fun v => ⟨v.val.val, v.val, v.2, rfl⟩, fun e => e⟩
      apply (M.connected j).map inc
      rintro ⟨v, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · intro _
      simpa only [last, cast] using none j
    · intro _
      simpa only [cast, last] using (none i).symm
    · intro h
      rw [cast, cast]
      exact disjoint_image_of_injective Subtype.val_injective
        (M.disjoint (fun e => h (congrArg Fin.castSucc e)))
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => (h.ne rfl).elim
    · rw [last, cast]
      obtain ⟨v, hv, e⟩ := rooted j
      exact fun _ => ⟨a, rfl, v, hv, e⟩
    · rw [cast, last]
      obtain ⟨v, hv, e⟩ := rooted i
      exact fun _ => ⟨v, hv, a, rfl, e.symm⟩
    · rw [cast, cast]
      intro h
      obtain ⟨u, hu, v, hv, e⟩ := M.contact (i := i) (j := j)
        (by simpa only [top_adj] using fun e : i = j => h.ne (congrArg Fin.castSucc e))
      exact ⟨u.val, ⟨u, hu, rfl⟩, v.val, ⟨v, hv, rfl⟩, e⟩

end Paper2.HighTangle
