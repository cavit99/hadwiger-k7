module

public import Paper2.HighTangle.Fans
public import Paper2.HighTangle.AnnulusQuotient
public import Paper2.HighTangle.PlaneShortStar
import Paper2.Join

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V}

/-- In an internally four-connected graph, a separation of the quotient
by disjoint edges can only come from deleting both ends of two of those
edges, provided their endpoints have no degree-three neighbours. -/
theorem three_connected_quotient_of_disjoint_edges [Finite V] [Finite W]
    (hc : IsKConnected 3 G) (hi : NoNontrivialThreeCut G) (p : V → W) (hp : Function.Surjective p)
    (hord : 3 < order W) (hsmall : ∀ w, (p ⁻¹' ({w} : Set W)).ncard ≤ 2)
    (hreg : ∀ w, (p ⁻¹' ({w} : Set W)).ncard = 2 → ∀ v ∈ p ⁻¹' ({w} : Set W),
      ∀ z, G.Adj z v → 4 ≤ degree G z)
    (hNoPair : ∀ w z, w ≠ z → (p ⁻¹' ({w} : Set W)).ncard = 2 →
      (p ⁻¹' ({z} : Set W)).ncard = 2 → (delete G (p ⁻¹' ({w, z} : Set W))).Connected) :
    IsKConnected 3 (quotientGraph G p) := by
  refine ⟨hord, ?_⟩
  intro A B hA hB hAB hsep
  let A' := p ⁻¹' A
  let B' := p ⁻¹' B
  let C := (A' ∪ B')ᶜ
  let S := (A ∪ B)ᶜ
  have he : C = p ⁻¹' S := by rfl
  have hA' : A'.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨v, rfl⟩ := hp a
    exact ⟨v, ha⟩
  have hB' : B'.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨v, rfl⟩ := hp b
    exact ⟨v, hb⟩
  have hAB' : Disjoint A' B' := Disjoint.preimage p hAB
  have hsep' : ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj a b := by
    intro a ha b hb e
    have hne : p a ≠ p b := fun he => Set.disjoint_left.1 hAB ha (he.symm ▸ hb)
    exact hsep (p a) ha (p b) hb ⟨hne, a, b, rfl, rfl, e⟩
  have hC : 3 ≤ C.ncard := hc.2 A' B' hA' hB' hAB' hsep'
  have disc : ¬ (delete G C).Connected := by
    intro h
    obtain ⟨a, ha⟩ := hA'
    obtain ⟨b, hb⟩ := hB'
    let a' : ↥(Cᶜ : Set V) := ⟨a, fun hn => hn (Or.inl ha)⟩
    let b' : ↥(Cᶜ : Set V) := ⟨b, fun hn => hn (Or.inr hb)⟩
    have memShore (z : ↥(Cᶜ : Set V)) : z.val ∈ A' ∨ z.val ∈ B' := Classical.not_not.1 z.2
    have keep {u v : ↥(Cᶜ : Set V)} (P : (delete G C).Walk u v) : u.val ∈ A' → v.val ∈ A' := by
      induction P with
      | nil => exact id
      | cons e _ ih =>
        intro hu
        apply ih
        exact (memShore _).resolve_right (fun h => hsep' _ hu _ h e)
    obtain ⟨P⟩ := h.preconnected a' b'
    exact Set.disjoint_left.1 hAB' (keep P ha) hb
  change 3 ≤ S.ncard
  by_contra! hS
  by_cases hs : S.ncard = 2
  · obtain ⟨w, z, hn, hz⟩ := ncard_eq_two.1 hs
    let X := p ⁻¹' ({w} : Set W)
    let Y := p ⁻¹' ({z} : Set W)
    have hXY : C = X ∪ Y := (he.trans (congrArg (preimage p) hz)).trans rfl
    have hXYcard : C.ncard ≤ X.ncard + Y.ncard := by rw [hXY]; exact ncard_union_le _ _
    have hX : X.ncard ≤ 2 := hsmall w
    have hY : Y.ncard ≤ 2 := hsmall z
    by_cases hpair : X.ncard = 2 ∧ Y.ncard = 2
    · exact disc ((he.trans (congrArg (preimage p) hz)).symm ▸ hNoPair w z hn hpair.1 hpair.2)
    have hle : C.ncard ≤ 3 := by omega
    have hsome (a : V) (hn : G.neighborSet a ⊆ C) : False := by
      have hdeg := minDegree_of_connected hc a
      have hset : G.neighborSet a = C := eq_of_subset_of_ncard_le hn (by
        change 3 ≤ (G.neighborSet a).ncard at hdeg
        omega)
      have one : X.ncard = 2 ∨ Y.ncard = 2 := by omega
      have high : 4 ≤ degree G a := by
        rcases one with hx | hy
        · obtain ⟨v, hv⟩ := hp w
          have ha : v ∈ G.neighborSet a := hset.symm ▸ (hXY.symm ▸ (show v ∈ X ∪ Y from Or.inl hv))
          exact hreg w hx v hv a ha
        · obtain ⟨v, hv⟩ := hp z
          have ha : v ∈ G.neighborSet a := hset.symm ▸ (hXY.symm ▸ (show v ∈ X ∪ Y from Or.inr hv))
          exact hreg z hy v hv a ha
      have hl := ncard_le_ncard hn
      change 4 ≤ (G.neighborSet a).ncard at high
      omega
    rcases hi A' B' hAB' hle hsep' with h | h
    · have hcard : A'.ncard = 1 := by have := (ncard_pos (toFinite A')).2 hA'; omega
      obtain ⟨a, ha⟩ := ncard_eq_one.1 hcard
      have ham : a ∈ A' := ha.symm ▸ mem_singleton a
      exact hsome a (fun z e h => h.elim (fun hz => e.ne ((mem_singleton_iff.1 (ha ▸ hz)).symm))
        (fun hz => hsep' a ham z hz e))
    · have hcard : B'.ncard = 1 := by have := (ncard_pos (toFinite B')).2 hB'; omega
      obtain ⟨b, hb⟩ := ncard_eq_one.1 hcard
      have hbm : b ∈ B' := hb.symm ▸ mem_singleton b
      exact hsome b (fun z e h => h.elim (fun hz => hsep' z hz b hbm e.symm)
        (fun hz => e.ne ((mem_singleton_iff.1 (hb ▸ hz)).symm)))
  · have h := (ncard_le_one_iff_eq (toFinite S)).1 (by omega : S.ncard ≤ 1)
    rcases h with h | ⟨w, hw⟩
    · rw [he, h, preimage_empty, ncard_empty] at hC
      omega
    · have h := hsmall w
      rw [he, hw] at hC
      omega

private theorem cycle_survivors_connected {a : V} (C : G.Walk a a) (hC : C.IsCycle) (z : V) :
    (G.induce ({v | v ∈ C.support} \ {z})).Connected := by
  classical
  by_cases hz : z ∈ C.support
  · let D := C.rotate z hz
    have hD := hC.rotate hz
    have htail : ¬ D.tail.Nil := fun h => by
      have he := Walk.length_eq_zero_iff.2 h
      rw [Walk.length_tail] at he
      have h₃ := hD.three_le_length
      change D.length - 1 = 0 at he
      change 3 ≤ D.length at h₃
      omega
    let P := D.tail.dropLast
    have hTail : D.tail.support = P.support ++ [z] := (Walk.support_dropLast_concat htail).symm
    have hSup : D.support = z :: (P.support ++ [z]) :=
      (Walk.cons_support_tail hD.not_nil).symm.trans (congrArg (List.cons z) hTail)
    have hNo : z ∉ P.support := by
      have h := hD.nodup_dropLast_support
      rw [hSup, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_append_cons, List.dropLast_singleton,
        List.append_nil] at h
      exact (List.nodup_cons.1 h).1
    have heq : ({v | v ∈ C.support} \ {z}) = {v | v ∈ P.support} := by
      ext v
      change (v ∈ C.support ∧ v ≠ z) ↔ v ∈ P.support
      rw [← (Walk.mem_support_rotate_iff C z hz), hSup, List.mem_cons, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨h, hne⟩ => (h.resolve_left hne).resolve_right hne,
        fun h => ⟨Or.inr (Or.inl h), fun he => hNo (he ▸ h)⟩⟩
    rw [heq]
    exact P.connected_induce_support
  · have heq : ({v | v ∈ C.support} \ {z}) = {v | v ∈ C.support} := by
      ext v
      exact ⟨And.left, fun h => ⟨h, fun he => hz (he ▸ h)⟩⟩
    rw [heq]
    exact C.connected_induce_support

/-- After deleting a centre, its facial rim joins its surviving neighbours
around another deleted vertex. Any vertex cofacial with neither incident
side of the centre is outside this rim. -/
theorem reach_neighbours_away_from_noncofacial_vertices [Finite V]
    (d : PlaneEmbedding G univ) (hc : IsKConnected 3 G) {x y : V} (hy : y ≠ x) {K : Set V}
    (apart : ∀ q ∈ d.faces, d.pt x ∈ frontier q → ∀ v ∈ K, d.pt v ∉ frontier q)
    {a b : V} (exa : G.Adj x a) (exb : G.Adj x b) (hay : a ≠ y) (hby : b ≠ y)
    (haK : a ∉ K) (hbK : b ∉ K) :
    let S := ({x, y} : Set V) ∪ K
    (delete G S).Reachable ⟨a, fun h => h.elim (fun h => h.elim exa.ne.symm hay) haK⟩
      ⟨b, fun h => h.elim (fun h => h.elim exb.ne.symm hby) hbK⟩ := by
  classical
  let R := ({x} : Set V)ᶜ
  let φ := induced_plane_drawing d R
  obtain ⟨faces, hfaces, _⟩ := plane_face_cycles_of_three_connected d hc
  obtain ⟨q, hq, hxq, _, hclosure⟩ := star_closure_of_deleted_face d x (hfaces ▸ faces.finite_toSet)
    ⟨a, exa⟩
  obtain ⟨q₀, hq₀, hx₀, hN⟩ := face_at_deleted_vertex d φ (fun _ => rfl) (fun _ _ _ => rfl)
    (show x ∉ R by simp [R])
  have eq := φ.eq_of_mem_faces hq₀ hq hx₀ hxq
  have hc₂ : IsKConnected 2 (G.induce R) := by
    simpa only [Paper2.delete, ncard_singleton] using hc.delete (S := {x}) (by simp)
  obtain ⟨F, hF, hcF⟩ := plane_face_cycles_of_two_connected φ hc₂
  obtain ⟨r, C, hC, htrace⟩ := hcF q (show q ∈ (F : Set (Set ℂ)) from hF.symm ▸ hq)
  let classOf (v : V) (hv : v ≠ x) : R := ⟨v, hv⟩
  have onRim (v : R) : v ∈ C.support ↔ φ.pt v ∈ frontier q := by
    rw [htrace, pt_mem_cycleImage_iff φ C hC]
    refine ⟨fun h => ?_, List.mem_of_mem_dropLast⟩
    rw [← C.dropLast_support_concat, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact h
    · rw [← C.support_dropLast hC.not_nil]
      exact C.dropLast.start_mem_support
  have hK (v : R) (hv : v ∈ C.support) : v.val ∉ K := by
    intro hk
    have hvCl : d.pt v.val ∈ closure q := frontier_subset_closure ((onRim v).1 hv)
    obtain ⟨f, hf⟩ := mem_iUnion.1 (hclosure.symm ▸ hvCl)
    have hvF : d.pt v.val ∈ frontier f.val := ⟨hf, fun hi =>
      (d.isOpen_of_mem_faces f.2.1).2.2 (interior_subset hi) (d.pt_mem_U (mem_univ _))⟩
    exact apart f.val f.2.1 f.2.2 v.val hk hvF
  let Y := classOf y hy
  let U : Set R := {v | v ∈ C.support} \ {Y}
  have hU : ((G.induce R).induce U).Connected := cycle_survivors_connected C hC Y
  let A := classOf a exa.ne.symm
  let B := classOf b exb.ne.symm
  have asurv : A ∈ U := by
    refine ⟨(onRim A).2 (eq ▸ hN A exa.symm), ?_⟩
    exact fun h => hay (congrArg Subtype.val (mem_singleton_iff.1 h))
  have bsurv : B ∈ U := by
    refine ⟨(onRim B).2 (eq ▸ hN B exb.symm), ?_⟩
    exact fun h => hby (congrArg Subtype.val (mem_singleton_iff.1 h))
  let S := ({x, y} : Set V) ∪ K
  have f (v : U) : v.val.val ∉ S := by
    rintro ((h | h) | h)
    · exact v.val.2 h
    · exact v.2.2 (Subtype.ext h)
    · exact hK v.val v.2.1 h
  let lift : (G.induce R).induce U →g delete G S := ⟨fun v => ⟨v.val.val, f v⟩, fun e => e⟩
  exact (hU.preconnected ⟨A, asurv⟩ ⟨B, bsurv⟩).map lift

/-- Two noncofacial pairs cannot separate a three-connected plane graph.
The vertex shared by the two shore neighbourhoods has a facial rim that
survives deletion of the other pair and of its own mate. -/
theorem connected_after_deleting_noncofacial_pairs [Finite V]
    (d : PlaneEmbedding G univ) (hc : IsKConnected 3 G) {u v w z : V}
    (huv : u ≠ v) (hwz : w ≠ z)
    (hnc : ∀ q ∈ d.faces, ∀ x ∈ ({u, v} : Set V), ∀ y ∈ ({w, z} : Set V),
      d.pt x ∈ frontier q → d.pt y ∉ frontier q)
    (hne : ((({u, v} : Set V) ∪ {w, z})ᶜ : Set V).Nonempty) :
    (delete G (({u, v} : Set V) ∪ {w, z})).Connected := by
  classical
  let S := ({u, v} : Set V) ∪ {w, z}
  let J := delete G S
  rw [connected_iff]
  refine ⟨?_, hne.to_subtype⟩
  intro a b
  by_contra hreach
  let comp := J.connectedComponentMk a
  let A := componentVertices comp
  let B := (Sᶜ : Set V) \ A
  have hAcom (x : A) : x.val ∈ (Sᶜ : Set V) := by
    obtain ⟨y, _, he⟩ := x.2
    exact he ▸ y.2
  have hA : A.Nonempty := ⟨a.val, a, rfl, rfl⟩
  have hB : B.Nonempty := by
    refine ⟨b.val, b.2, ?_⟩
    rintro ⟨t, ht, he⟩
    have he' : t = b := Subtype.ext he
    exact hreach (ConnectedComponent.exact (he' ▸ ht).symm)
  have sep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy e
    exact hy.1 (componentVertices_boundary_subset comp ⟨hy.2, x, hx, e.symm⟩)
  have hBA : boundary G A ⊆ S := componentVertices_boundary_subset comp
  have hBB : boundary G B ⊆ S := by
    rintro x ⟨hx, y, hy, e⟩
    by_contra h
    have hxA : x ∈ A := by
      by_contra ha
      exact hx ⟨h, ha⟩
    exact sep x hxA y hy e
  have markBoundary (P Q : Set V) (hP : P.Nonempty) (hQ : Q.Nonempty)
      (hpq : ∀ x ∈ Q, x ∉ P) (hbd : boundary G P ⊆ S) (hQout : Disjoint Q S) :
      3 ≤ (boundary G P).ncard := by
    let X := (P ∪ boundary G P)ᶜ
    have hX : X.Nonempty := hQ.mono fun x hx h => h.elim (hpq x hx)
      (fun h => Set.disjoint_left.1 hQout hx (hbd h))
    have hcut : (P ∪ X)ᶜ ⊆ boundary G P := by
      intro x hx
      by_contra h
      exact hx (Or.inr (fun h' => h'.elim (fun hp => hx (Or.inl hp)) h))
    exact (hc.2 P X hP hX (disjoint_compl_right.mono_left subset_union_left)
      (fun x hx y hy e => hy (Or.inr ⟨fun h => hy (Or.inl h), x, hx, e.symm⟩))).trans
        (ncard_le_ncard hcut)
  have ha := markBoundary A B hA hB (fun _ h => h.2) hBA
    (disjoint_compl_left.mono_left sdiff_subset)
  have hb := markBoundary B A hB hA (fun _ h h' => h'.2 h) hBB
    (disjoint_compl_left.mono_left fun x hx => hAcom ⟨x, hx⟩)
  have hS : S.ncard ≤ 4 := (ncard_union_le _ _).trans (by rw [ncard_pair huv, ncard_pair hwz])
  have hu : (boundary G A ∪ boundary G B).ncard ≤ S.ncard := ncard_le_ncard (union_subset hBA hBB)
  have hint := ncard_union_add_ncard_inter (boundary G A) (boundary G B)
  obtain ⟨c, hcA, hcB⟩ := (ncard_pos (toFinite (boundary G A ∩ boundary G B))).1 (by omega :
    0 < (boundary G A ∩ boundary G B).ncard)
  have hcS := hBA hcA
  obtain ⟨_, a₀, ha₀, ea⟩ := hcA
  obtain ⟨_, b₀, hb₀, eb⟩ := hcB
  have forbid (m : V) (K : Set V) (hm : m ≠ c) (he : S = ({c, m} : Set V) ∪ K)
      (apart : ∀ q ∈ d.faces, d.pt c ∈ frontier q → ∀ y ∈ K, d.pt y ∉ frontier q) : False := by
    have haout : a₀ ∉ S := hAcom ⟨a₀, ha₀⟩
    have hbout : b₀ ∉ S := hb₀.1
    have hay : a₀ ≠ m := fun e => haout (he ▸ Or.inl (Or.inr e))
    have hby : b₀ ≠ m := fun e => hbout (he ▸ Or.inl (Or.inr e))
    have path := reach_neighbours_away_from_noncofacial_vertices d hc hm apart ea eb hay hby
      (fun h => haout (he ▸ Or.inr h)) (fun h => hbout (he ▸ Or.inr h))
    let incl : delete G (({c, m} : Set V) ∪ K) →g J :=
      ⟨fun v => ⟨v.val, he.symm ▸ v.2⟩, fun e => e⟩
    have reach : J.Reachable ⟨a₀, haout⟩ ⟨b₀, hbout⟩ := path.map incl
    obtain ⟨p, hp, hea⟩ := ha₀
    have hpa : p = (⟨a₀, haout⟩ : ↥(Sᶜ : Set V)) := Subtype.ext hea
    exact hb₀.2 ⟨⟨b₀, hbout⟩, (ConnectedComponent.sound reach).symm.trans (hpa ▸ hp), rfl⟩
  rcases hcS with (he | he) | (he | he)
  · have eq : c = u := he
    subst c
    exact forbid v {w, z} huv.symm rfl (fun q hq hx y hy => hnc q hq u (Or.inl rfl) y hy hx)
  · have eq : c = v := he
    subst c
    exact forbid u {w, z} huv (congrArg (fun t : Set V => t ∪ {w, z}) (Set.pair_comm u v))
      (fun q hq hx y hy => hnc q hq v (Or.inr rfl) y hy hx)
  · have eq : c = w := he
    subst c
    exact forbid z {u, v} hwz.symm (union_comm ..)
      (fun q hq hx y hy hyq => hnc q hq y hy w (Or.inl rfl) hyq hx)
  · have eq : c = z := he
    subst c
    exact forbid w {u, v} hwz ((union_comm _ _).trans (congrArg (fun t : Set V => t ∪ {u, v}) (Set.pair_comm w z)))
      (fun q hq hx y hy hyq => hnc q hq y hy z (Or.inr rfl) hyq hx)

end Paper2.HighTangle
