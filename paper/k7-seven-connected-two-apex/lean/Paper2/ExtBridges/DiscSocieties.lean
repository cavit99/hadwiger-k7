module

public import Paper2.CapSociety
import GraphMinor.HP25.Society
import GraphMinor.HP25.Gap43Rural
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.RuralExtend
import GraphMinor.GM09.ArcSides

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private theorem discSociety_cross {S : DiscSociety G k}
    (h : IsCrossed G (List.ofFn S.boundary)) : S.HasCross := by
  obtain ⟨u, v, w, z, P, Q, ⟨i, j, l, m, hij, hjl, hlm, hi, hj, hl, hm⟩, hP, hQ, hdis⟩ := h
  have hbound := (List.getElem?_eq_some_iff.mp hm).1
  rw [List.length_ofFn] at hbound
  let a : Fin k := ⟨i, by omega⟩
  let b : Fin k := ⟨j, by omega⟩
  let c : Fin k := ⟨l, by omega⟩
  let d : Fin k := ⟨m, hbound⟩
  have boundaryAt (s : Fin k) {x : V} (hs : (List.ofFn S.boundary)[s.val]? = some x) :
      S.boundary s = x := by
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hs
    simpa using he
  have ha := boundaryAt a hi
  have hb := boundaryAt b hj
  have hc := boundaryAt c hl
  have hd := boundaryAt d hm
  subst ha hb hc hd
  refine ⟨a, b, c, d, P, Q, hij, hjl, hlm, hP.1, hQ.1, Set.disjoint_left.mpr hdis, ?_, ?_⟩
  · rintro x hx hxa hxc ⟨i, rfl⟩
    exact (hP.2.2.2 _ hx hxa hxc).1 (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rintro x hx hxb hxd ⟨i, rfl⟩
    exact (hQ.2.2.2 _ hx hxb hxd).1 (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem society_four_connected [Finite V] {S : DiscSociety G k}
    (hS : S.FourConnected) {hnd : (List.ofFn S.boundary).Nodup}
    {hne : List.ofFn S.boundary ≠ []} :
    (cycleSociety G (List.ofFn S.boundary) hnd hne).IsKConnected 4 := by
  intro n hn G₁ G₂ hsep
  obtain ⟨⟨⟨h₁, h₂, _, hE, _⟩, hbar⟩, hcard, hV⟩ := hsep
  let Z := G₁.vertexSet ∩ G₂.vertexSet
  have hv : ∃ v : V, v ∉ G₂.vertexSet := by
    by_contra! he
    exact hV (eq_univ_of_forall he)
  obtain ⟨v, hv⟩ := hv
  let v₀ : ↥(Zᶜ) := ⟨v, fun h => hv h.2⟩
  let C := (G.induce Zᶜ).connectedComponentMk v₀
  have closed {u w : ↥(Zᶜ)} (h : (G.induce Zᶜ).Adj u w) (hu : u.val ∉ G₂.vertexSet) :
      w.val ∉ G₂.vertexSet := by
    have hlink : (Graph.ofSimpleGraph G).IsLink s(u.val, w.val) u.val w.val := ⟨rfl, h⟩
    have hmem : s(u.val, w.val) ∈ G₁.edgeSet ∪ G₂.edgeSet := by
      rw [hE]
      exact hlink.edge_mem
    rcases hmem with he | he
    · exact fun hw => w.property ⟨((h₁.isLink_iff he).mpr hlink).right_mem, hw⟩
    · exact (hu ((h₂.isLink_iff he).mpr hlink).left_mem).elim
  obtain ⟨w, hw, j, hj⟩ := hS Z (by dsimp [Z]; omega) C
  have hpath : (G.induce Zᶜ).Reachable v₀ w := by
    exact ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hw).symm
  obtain ⟨P⟩ := hpath
  have walkClosed {a b : ↥(Zᶜ)} (P : (G.induce Zᶜ).Walk a b) :
      a.val ∉ G₂.vertexSet → b.val ∉ G₂.vertexSet := by
    induction P with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (closed h hu)
  exact walkClosed P hv (hbar (List.mem_ofFn.mpr ⟨j, hj⟩))

private theorem rural_of_complex_drawing [Finite V] (S : DiscSociety G k)
    {ν : V → ℂ} {Γ : GraphDrawing (Graph.ofSimpleGraph G) ℂ}
    (hU : Γ.drawing.U ⊆ Metric.closedBall (0 : ℂ) 1)
    (hν : ∀ v : (Graph.ofSimpleGraph G).vertexSet, (Γ.iso.vertexEquiv v).val = ν v.val)
    (θ : Fin k → ℝ) (hmono : StrictMono θ) (hturn : ∀ i j, θ i < θ j + 2 * Real.pi)
    (hpt : ∀ i, ν (S.boundary i) = (Circle.exp (θ i) : ℂ)) :
    S.Rural := by
  let f := Complex.conjLIE.trans complexPlane
  let g := complexPlane.symm
  obtain ⟨D, hDU, _, hD⟩ := GraphDrawing.transport Γ
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ.drawing.isClosed_U hU)
    hν f.continuous f.injective.injOn
  let pt (v : V) := g (vertexPt D v)
  let line (u v : V) := g '' closure (graphDrawingEdgeSet D s(u, v))
  have link {u v : V} (h : G.Adj u v) :
      (Graph.ofSimpleGraph G).IsLink s(u, v) u v := ⟨rfl, h⟩
  have hptV (v : V) : vertexPt D v ∈ D.drawing.V := by
    rw [← vertexEquiv_eq_vertexPt D ⟨v, mem_univ _⟩]
    exact (D.iso.vertexEquiv ⟨v, mem_univ _⟩).property
  let F : PlaneEmbedding G univ := {
    pt := pt
    line := line
    finite := Set.toFinite _
    injOn := fun u hu v hv eq => vertexPt_injOn D hu hv (g.injective eq)
    line_comm := fun u v => by simp only [line, Sym2.eq_swap (a := u) (b := v)]
    isLine := fun u _ v _ h =>
      IsLineWithEnds.image_of_injOn (isLineWithEnds_closure_link D (link h) h.ne)
        g.continuous.continuousOn g.injective.injOn
    inter := by
      rintro u _ v _ a _ b _ huv hab hne z ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      have hm := closure_link_inter D (link huv) (link hab) hne
        ⟨hp, g.injective hqp ▸ hq⟩
      have atBoth {w : V}
          (hw : vertexPt D w ∈ ({vertexPt D a, vertexPt D b} : Set _)) : w ∈ ({a, b} : Set V) :=
        hw.elim
          (fun h => Or.inl (vertexPt_injOn D (mem_univ _) (mem_univ _) h))
          (fun h => Or.inr (vertexPt_injOn D (mem_univ _) (mem_univ _) h))
      rcases hm.1 with hp' | hp'
      · exact ⟨u, ⟨by simp, atBoth (hp' ▸ hm.2)⟩, congrArg g hp'.symm⟩
      · exact ⟨v, ⟨by simp, atBoth (hp' ▸ hm.2)⟩, congrArg g hp'.symm⟩
    avoid := by
      rintro u _ v _ h w _ ⟨z, hz, hz'⟩
      obtain ⟨_, ends⟩ := closure_inter_V_of_isLink D (link h)
      have hp : vertexPt D w ∈ closure (graphDrawingEdgeSet D s(u, v)) ∩ D.drawing.V :=
        ⟨g.injective hz' ▸ hz, hptV w⟩
      rw [ends] at hp
      exact hp.imp (vertexPt_injOn D (mem_univ _) (mem_univ _))
        (vertexPt_injOn D (mem_univ _) (mem_univ _))
  }
  have hnorm {p : EuclideanPlane} (hp : p ∈ D.drawing.U) : ‖g p‖ ≤ 1 := by
    rw [hDU] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    simpa only [g.norm_map, f.norm_map] using mem_closedBall_zero_iff.mp (hU hz)
  refine ⟨F, ?_, θ, hmono, hturn, fun i => ?_⟩
  · rintro z (⟨v, _, rfl⟩ | hz)
    · exact hnorm (D.drawing.V_subset_U (hptV v))
    · simp only [mem_iUnion] at hz
      obtain ⟨u, _, v, _, h, p, hp, rfl⟩ := hz
      exact hnorm (closure_link_subset_U D (link h).edge_mem hp)
  · change g (vertexPt D (S.boundary i)) = _
    rw [← vertexEquiv_eq_vertexPt D ⟨S.boundary i, mem_univ _⟩, hD, hpt]
    simp only [g, f, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      Complex.conjLIE_apply, Circle.coe_exp]
    rw [← Complex.exp_conj]
    simp [mul_neg, neg_mul]

/-- The four-connected society alternative with clockwise boundary order in the unit disc. -/
theorem kntwbdtw_2_5 : KNTWbdtw_2_5 := by
  intro V _ G k S hS
  classical
  let L := List.ofFn S.boundary
  by_cases hne : L ≠ []
  · let hnd := List.nodup_ofFn_ofInjective S.boundary.injective
    let T := cycleSociety G L hnd hne
    by_cases hc : GM13.HasCross T
    · exact Or.inr (discSociety_cross (isCrossed_of_hasCross hnd hne hc))
    have hconn : T.IsKConnected 4 := society_four_connected hS
    have hnocross : ¬ ∃ P Q, T.IsCross P Q := hc
    have hnotripod : ¬ ∃ P Q R, T.IsTripod P Q R := by
      rintro ⟨P, Q, R, h⟩
      obtain ⟨A, B, hab, _⟩ := (GM09.theorem_2_3_proof T h).resolve_left hnocross
      exact hconn 3 (by decide) A B hab.1
    obtain ⟨T₀, hred⟩ := exists_isSimpleReduction T
      (fun n hn => hconn n (by omega)) hnocross hnotripod
    have hL : T.Ω.IsOrbitList L := CyclicPerm.isOrbitList_ofNodupList L hnd hne
    obtain ⟨θ, hθ⟩ := hL.exists_isValidAngle
    obtain ⟨ν, Γ, _, hbar, hU, _, hν⟩ :=
      exists_disc_drawing_of_isSimpleReduction _ T₀ T hred rfl L hL θ hθ
    have hmono : StrictMono (θ ∘ S.boundary) := by
      intro i j hij
      simpa [L] using hθ.1 i.val j.val (by simp [L]) (by simp [L]) hij
    refine Or.inl (rural_of_complex_drawing S hU hν (θ ∘ S.boundary) hmono ?_ ?_)
    · intro i j
      let z : Fin k := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
      have hi := hθ.2 i.val (by simp [L])
      have hi' : θ (S.boundary i) < θ (S.boundary z) + 2 * Real.pi := by
        simpa [L, z] using hi
      have hz : z ≤ j := Nat.zero_le _
      exact hi'.trans_le (add_le_add_left (hmono.monotone hz) _)
    · intro i
      exact hbar _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · have hk : k = 0 := by simpa [L] using hne
    subst k
    have emptyV (v : V) : False := by
      let v₀ : ↥((∅ : Set V)ᶜ) := ⟨v, by simp⟩
      obtain ⟨_, _, j, _⟩ :=
        hS ∅ (by simp) ((G.induce (∅ : Set V)ᶜ).connectedComponentMk v₀)
      exact Fin.elim0 j
    refine Or.inl ⟨{
      pt := fun _ => 0
      line := fun _ _ => ∅
      finite := toFinite _
      injOn := fun v _ _ _ _ => (emptyV v).elim
      line_comm := fun _ _ => rfl
      isLine := fun v _ => (emptyV v).elim
      inter := fun v _ => (emptyV v).elim
      avoid := fun v _ => (emptyV v).elim
    }, ?_, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rintro z (⟨v, _, _⟩ | hz)
    · exact (emptyV v).elim
    · simp at hz

end Paper2.ExtBridges
