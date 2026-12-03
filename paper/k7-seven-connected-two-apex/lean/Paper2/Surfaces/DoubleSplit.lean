module

public import Paper2.Surfaces.TriangularDisks

/-! The central paths of a double conforming split with a jump. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private abbrev tri (G : SimpleGraph V) (u v w : V) : G.Subgraph :=
  inducedSubgraph G {u,v,w}

private theorem triangle_sector {u a b : V} (ha : u ≠ a) (hb : u ≠ b)
    (h : tri G u a b ∈ TriangularDisks G) (x : V) :
    (tri G u a b).Adj u x ↔ x = a ∨ x = b := by
  constructor
  · rintro ⟨_, hx, hux⟩
    exact hx.resolve_left hux.ne.symm
  · intro hx
    exact ⟨Or.inl rfl, Or.inr hx, hx.elim
      (fun he => he.symm ▸ h.2.2 (Or.inl rfl) (Or.inr (Or.inl rfl)) ha)
      (fun he => he.symm ▸ h.2.2 (Or.inl rfl) (Or.inr (Or.inr rfl)) hb)⟩

private theorem tri_swap (G : SimpleGraph V) (u v p : V) : tri G u v p = tri G v u p :=
  congrArg (inducedSubgraph G) (by ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto)

/-- Six labelled vertices specify the four triangles around the two cut
sectors. The two central paths use (p, v_1,u_1,q) and (a,u_2,v_2,b). -/
theorem double_split_contacts [Finite V] (pts : Fin 6 ↪ V)
    (S : Split G (pts 0)) (T : Split S.graph (some (pts 1)))
    (hC : S.Along (TriangularDisks G) (inducedSubgraph G {pts 0, pts 1, pts 2}))
    (hDv : inducedSubgraph G {pts 0, pts 1, pts 3} ∈ TriangularDisks G)
    (hD : T.Along (S.disks (TriangularDisks G)) (S.lift (inducedSubgraph G {pts 0, pts 1, pts 3})))
    (hA : inducedSubgraph G {pts 0, pts 2, pts 4} ∈ TriangularDisks G)
    (hB : inducedSubgraph G {pts 1, pts 3, pts 5} ∈ TriangularDisks G)
    (hKeep : T.graph.Adj (some (some (pts 0))) (some (some (pts 1)))) :
    let J := addEdge T.graph (some none) none
    J.Adj (some (some (pts 2))) (some (some (pts 1))) ∧
    J.Adj (some (some (pts 1))) (some (some (pts 0))) ∧
    J.Adj (some (some (pts 0))) (some (some (pts 3))) ∧
    J.Adj (some (some (pts 4))) (some none) ∧
    J.Adj (some none) none ∧
    J.Adj none (some (some (pts 5))) := by
  let u := pts 0
  let v := pts 1
  let p := pts 2
  let q := pts 3
  let a := pts 4
  let b := pts 5
  change S.Along (TriangularDisks G) (tri G u v p) at hC
  change T.Along (S.disks (TriangularDisks G)) (S.lift (tri G u v q)) at hD
  change tri G u p a ∈ TriangularDisks G at hA
  change tri G v q b ∈ TriangularDisks G at hB
  change tri G u v q ∈ TriangularDisks G at hDv
  have hne {i j : Fin 6} (h : i ≠ j) : pts i ≠ pts j := pts.injective.ne h
  have huv : u ≠ v := hne (by decide)
  have hup : u ≠ p := hne (by decide)
  have huq : u ≠ q := hne (by decide)
  have hua : u ≠ a := hne (by decide)
  have hub : u ≠ b := hne (by decide)
  have hvp : v ≠ p := hne (by decide)
  have hvq : v ≠ q := hne (by decide)
  have hva : v ≠ a := hne (by decide)
  have hvb : v ≠ b := hne (by decide)
  have hpq : p ≠ q := hne (by decide)
  let C := tri G u v p
  let D := tri G u v q
  let A := tri G u p a
  let B := tri G v q b
  have hCu x : C.Adj u x ↔ x = v ∨ x = p :=
    triangle_sector huv hup hC.2.1 x
  have hDu x : D.Adj u x ↔ x = v ∨ x = q :=
    triangle_sector huv huq hDv x
  have hAu x : A.Adj u x ↔ x = p ∨ x = a :=
    triangle_sector hup hua hA x
  have hBv x : B.Adj v x ↔ x = q ∨ x = b :=
    triangle_sector hvq hvb hB x
  have hCv x : C.Adj v x ↔ x = u ∨ x = p := by
    have hmem : tri G v u p ∈ TriangularDisks G := tri_swap G u v p ▸ hC.2.1
    change (tri G u v p).Adj v x ↔ _
    rw [tri_swap G u v p]
    exact triangle_sector huv.symm hvp hmem x
  have hDvs x : D.Adj v x ↔ x = u ∨ x = q := by
    have hmem : tri G v u q ∈ TriangularDisks G := tri_swap G u v q ▸ hDv
    change (tri G u v q).Adj v x ↔ _
    rw [tri_swap G u v q]
    exact triangle_sector huv.symm hvq hmem x
  have hCD : C ≠ D := fun he => hpq (((hDu p).mp
    (he ▸ (hCu p).mpr (Or.inr rfl))).resolve_left hvp.symm)
  have hCA : C ≠ A := fun he => ((hAu v).mp (he ▸ (hCu v).mpr (Or.inl rfl))).elim hvp hva
  have hu₁ : some u ∈ T.first := T.first_edge_iff.mp hKeep.symm
  have hv₁ : v ∈ S.first := S.first_edge_iff.mp (T.subset hu₁).symm
  have hp₂ : p ∉ S.first := ((S.crosses_iff_of_sector hCu).mp hC.2.2).elim And.right
    (fun h => (h.2 hv₁).elim)
  have hq₁ : q ∈ S.first := (hC.same_side_across_edge hDv hCD
    ((hCu v).mpr (Or.inl rfl)) ((hDu v).mpr (Or.inl rfl))
      ((hDu q).mpr (Or.inr rfl))).mp hv₁
  have ha₂ : a ∉ S.first := fun ha => hp₂ ((hC.same_side_across_edge hA hCA
    ((hCu p).mpr (Or.inr rfl)) ((hAu p).mpr (Or.inl rfl))
      ((hAu a).mpr (Or.inr rfl))).mpr ha)
  have heuv : S.endpoint u v = some u := S.endpoint_of_first hv₁
  have hDu₁ : (S.lift D).Adj (some v) (some u) := by
    simpa only [S.endpoint_of_ne huv.symm, heuv] using
      S.lift_adj_of_adj D ((hDvs u).mpr (Or.inl rfl))
  have hDq : (S.lift D).Adj (some v) (some q) :=
    (S.lift_contains_original_edge D huv.symm huq.symm).mpr ((hDvs q).mpr (Or.inr rfl))
  have hCu₁ : (S.lift C).Adj (some v) (some u) := by
    simpa only [S.endpoint_of_ne huv.symm, heuv] using
      S.lift_adj_of_adj C ((hCv u).mpr (Or.inl rfl))
  have hCp : (S.lift C).Adj (some v) (some p) :=
    (S.lift_contains_original_edge C huv.symm hup.symm).mpr ((hCv p).mpr (Or.inr rfl))
  have hBq : (S.lift B).Adj (some v) (some q) :=
    (S.lift_contains_original_edge B huv.symm huq.symm).mpr ((hBv q).mpr (Or.inl rfl))
  have hBb : (S.lift B).Adj (some v) (some b) :=
    (S.lift_contains_original_edge B huv.symm hub.symm).mpr ((hBv b).mpr (Or.inr rfl))
  have hDs z : (S.lift D).Adj (some v) z ↔ z = some u ∨ z = some q := by
    rw [S.lift_adj_at_unchanged D huv.symm]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rcases (hDvs y).mp hy with rfl | rfl
      · exact Or.inl (S.endpoint_of_first hv₁)
      · exact Or.inr (S.endpoint_of_ne huq.symm)
    · rintro (rfl | rfl)
      · exact ⟨u,(hDvs u).mpr (Or.inl rfl), (S.endpoint_of_first hv₁).symm⟩
      · exact ⟨q,(hDvs q).mpr (Or.inr rfl), (S.endpoint_of_ne huq.symm).symm⟩
  have hDC' : S.lift D ≠ S.lift C := by
    intro he
    have he' : p = u ∨ p = q := by
      simpa using (hDs (some p)).mp (he.symm ▸ hCp)
    exact he'.elim hup.symm hpq
  have hDB' : S.lift D ≠ S.lift B := by
    intro he
    have he' : b = u ∨ b = q := by
      simpa using (hDs (some b)).mp (he.symm ▸ hBb)
    exact he'.elim hub.symm (hne (by decide : (5 : Fin 6) ≠ 3))
  have hq₂ : some q ∉ T.first := ((T.crosses_iff_of_sector hDs).mp hD.2.2).elim
    And.right (fun h => (h.2 hu₁).elim)
  have hp₁ : some p ∈ T.first := (hD.same_side_across_edge ⟨C,hC.2.1,rfl⟩
    hDC' hDu₁ hCu₁ hCp).mp hu₁
  have hb₂ : some b ∉ T.first := fun hb => hq₂
    ((hD.same_side_across_edge ⟨B,hB,rfl⟩ hDB' hDq hBq hBb).mpr hb)
  have hpv : T.graph.Adj (some (some v)) (some (some p)) := T.first_edge hp₁
  have huaq : S.graph.Adj (some u) (some q) := S.first_edge hq₁
  have huq' : T.graph.Adj (some (some u)) (some (some q)) := by
    simpa only [T.endpoint_of_ne (fun he => huv (Option.some.inj he)),
      T.endpoint_of_ne (fun he => hvq.symm (Option.some.inj he))] using T.adj_endpoint huaq
  have hua' : S.graph.Adj none (some a) := S.second_edge
    (A.adj_sub ((hAu a).mpr (Or.inr rfl))) ha₂
  have hua'' : T.graph.Adj (some none) (some (some a)) := by
    simpa only [T.endpoint_of_ne (Option.some_ne_none _).symm,
      T.endpoint_of_ne (fun he => hva.symm (Option.some.inj he))] using T.adj_endpoint hua'
  exact ⟨Or.inl hpv.symm, Or.inl hKeep.symm, Or.inl huq', Or.inl hua''.symm,
    Or.inr ⟨Option.some_ne_none _, Or.inl ⟨rfl,rfl⟩⟩,
    Or.inl (T.second_edge ((S.lift B).adj_sub hBb) hb₂)⟩

private instance : DecidableRel LinkAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private theorem choose_outer_neighbour {u v p q : V}
    (link : Fin 6 ≃ G.neighborSet u)
    (hlink : ∀ i j, G.Adj (link i).val (link j).val ↔ LinkAdj i j)
    (hv : G.Adj u v) (hp : G.Adj u p) (hq : G.Adj u q)
    (hvp : G.Adj v p) (hvq : G.Adj v q) (hpq : p ≠ q) :
    ∃ a, G.Adj u a ∧ G.Adj p a ∧ ¬ G.Adj v a ∧ a ≠ v ∧ a ≠ q := by
  let i := link.symm ⟨v,hv⟩
  let j := link.symm ⟨p,hp⟩
  let k := link.symm ⟨q,hq⟩
  have hi : (link i).val = v := congrArg Subtype.val (link.apply_symm_apply _)
  have hj : (link j).val = p := congrArg Subtype.val (link.apply_symm_apply _)
  have hk : (link k).val = q := congrArg Subtype.val (link.apply_symm_apply _)
  have h₁ := (hlink i j).mp (by rwa [hi,hj])
  have h₂ := (hlink i k).mp (by rwa [hi,hk])
  have hne : j ≠ k := fun h => hpq (hj.symm.trans (h ▸ hk))
  have pick : ∀ x y z : Fin 6, ¬ (LinkAdj x y ∧ LinkAdj x z ∧ y ≠ z) ∨
      ∃ t : Fin 6, LinkAdj y t ∧ ¬ LinkAdj x t ∧ t ≠ x ∧ t ≠ z := by decide
  obtain ⟨t,ht,htn,hti,htk⟩ := (pick i j k).resolve_left (not_not_intro ⟨h₁,h₂,hne⟩)
  refine ⟨(link t).val,(link t).property,?_,?_,?_,?_⟩
  · exact hj ▸ (hlink j t).mpr ht
  · exact fun h => htn ((hlink i t).mp (hi.symm ▸ h))
  · exact fun h => hti (link.injective (Subtype.ext (h.trans hi.symm)))
  · exact fun h => htk (link.injective (Subtype.ext (h.trans hk.symm)))

/-- The type 5 contacts exist for every pair of cut triangles in a graph
with chordless six-cycle links. -/
theorem double_split_contacts_of_links [Finite V]
    (links : ∀ x, ∃ link : Fin 6 ≃ G.neighborSet x,
      ∀ i j, G.Adj (link i).val (link j).val ↔ LinkAdj i j)
    {u v : V} (C D : G.Subgraph) (S : Split G u) (T : Split S.graph (some v))
    (hD₁ : D ∈ TriangularDisks G) (hne : C ≠ D)
    (hCu : C.Adj u v) (hDu : D.Adj u v)
    (hC : S.Along (TriangularDisks G) C) (hD : T.Along (S.disks (TriangularDisks G)) (S.lift D))
    (hKeep : T.graph.Adj (some (some u)) (some (some v))) :
    ∃ p q a b : V, ({p,q,a,b} : Set V).ncard = 4 ∧
      let J := addEdge T.graph (some none) none
      J.Adj (some (some p)) (some (some v)) ∧ J.Adj (some (some v)) (some (some u)) ∧
      J.Adj (some (some u)) (some (some q)) ∧ J.Adj (some (some a)) (some none) ∧
      J.Adj (some none) none ∧ J.Adj none (some (some b)) := by
  obtain ⟨p, hup, hvp, rfl⟩ := triangle_disk_with_edge hC.2.1 hCu
  obtain ⟨q, huq, hvq, rfl⟩ := triangle_disk_with_edge hD₁ hDu
  have hpq : p ≠ q := fun h => hne (congrArg (tri G u v) h)
  have huv := (Subgraph.adj_sub _ hCu).ne
  have hup' : G.Adj u p := (tri G u v p).adj_sub ((triangle_sector huv hup hC.2.1 p).mpr (Or.inr rfl))
  have huq' : G.Adj u q := (tri G u v q).adj_sub ((triangle_sector huv huq hD₁ q).mpr (Or.inr rfl))
  have hvp' : G.Adj v p := hC.2.1.2.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvp
  have hvq' : G.Adj v q := hD₁.2.2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hvq
  obtain ⟨lu, hlu⟩ := links u
  obtain ⟨lv, hlv⟩ := links v
  obtain ⟨a, hua, hpa, _, hav, haq⟩ :=
    choose_outer_neighbour lu hlu (Subgraph.adj_sub _ hCu) hup' huq' hvp' hvq' hpq
  obtain ⟨b, hvb, hqb, hub, hbu, hbp⟩ :=
    choose_outer_neighbour lv hlv (Subgraph.adj_sub _ hCu).symm hvq' hvp' huq' hup' hpq.symm
  have hab : a ≠ b := fun h => hub (h ▸ hua)
  let f : Fin 6 → V := ![u,v,p,q,a,b]
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hua.ne, hvb.ne, hpa.ne, hqb.ne, hua.ne.symm, hvb.ne.symm,
        hpa.ne.symm, hqb.ne.symm, Ne.symm]
  let pts : Fin 6 ↪ V := ⟨f,hf⟩
  refine ⟨p, q, a, b, ?_, ?_⟩
  · simp [ncard_insert_of_notMem, hpq, hpa.ne, hbp.symm, haq.symm, hqb.ne, hab]
  · exact double_split_contacts pts S T hC hD₁ hD
      (triangle_on hup' hpa hua.symm) (triangle_on hvq' hqb hvb.symm) hKeep

end Paper2.Surfaces.HegdeThomas
