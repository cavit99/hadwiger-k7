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

private theorem embedding_of_complex_drawing [Finite V] (S : DiscSociety G k)
    {ν : V → ℂ} {Γ : GraphDrawing (Graph.ofSimpleGraph G) ℂ}
    (hU : Γ.drawing.U ⊆ Metric.closedBall (0 : ℂ) 1)
    (hν : ∀ v : (Graph.ofSimpleGraph G).vertexSet, (Γ.iso.vertexEquiv v).val = ν v.val)
    (θ : Fin k → ℝ)
    (hpt : ∀ i, ν (S.boundary i) = (Circle.exp (θ i) : ℂ)) :
    ∃ E : PlaneEmbedding G univ, E.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧
      ∀ i, E.pt (S.boundary i) = Complex.exp (-(θ i : ℂ) * Complex.I) := by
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
  refine ⟨F, ?_, fun i => ?_⟩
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

/-- A cross-free, relatively four-connected society can be drawn with any
prescribed clockwise positions of its boundary vertices. -/
theorem rural_embedding_prescribed_angles [Finite V] (S : DiscSociety G k)
    (hk : 0 < k) (hS : S.FourConnected) (hcross : ¬ S.HasCross)
    (θ : Fin k → ℝ) (hmono : StrictMono θ) (hturn : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ E : PlaneEmbedding G univ, E.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧
      ∀ i, E.pt (S.boundary i) = Complex.exp (-(θ i : ℂ) * Complex.I) := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let L := List.ofFn S.boundary
  have hne : L ≠ [] := by simpa [L] using hk.ne'
  let hnd := List.nodup_ofFn_ofInjective S.boundary.injective
  let T := cycleSociety G L hnd hne
  have hnocross : ¬ ∃ P Q, T.IsCross P Q :=
    fun hc => hcross (discSociety_cross (isCrossed_of_hasCross hnd hne hc))
  have hconn : T.IsKConnected 4 := society_four_connected hS
  have hnotripod : ¬ ∃ P Q R, T.IsTripod P Q R := by
    rintro ⟨P, Q, R, h⟩
    obtain ⟨A, B, hab, _⟩ := (GM09.theorem_2_3_proof T h).resolve_left hnocross
    exact hconn 3 (by decide) A B hab.1
  obtain ⟨T₀, hred⟩ := exists_isSimpleReduction T
    (fun n hn => hconn n (by omega)) hnocross hnotripod
  have hL : T.Ω.IsOrbitList L := CyclicPerm.isOrbitList_ofNodupList L hnd hne
  let β := θ ∘ Function.invFun S.boundary
  have hβ (i : Fin k) : β (S.boundary i) = θ i :=
    congrArg θ (Function.leftInverse_invFun S.boundary.injective i)
  have hvalid : IsValidAngle L β := by
    constructor
    · intro i j hi hj hij
      simpa only [L, List.getElem_ofFn, hβ] using
        hmono (show (⟨i, by simpa [L] using hi⟩ : Fin k) < ⟨j, by simpa [L] using hj⟩ from hij)
    · intro i hi
      simpa only [L, List.getElem_ofFn, hβ] using hturn ⟨i, by simpa [L] using hi⟩ ⟨0, hk⟩
  obtain ⟨ν, Γ, _, hbar, hU, _, hν⟩ :=
    exists_disc_drawing_of_isSimpleReduction _ T₀ T hred rfl L hL β hvalid
  apply embedding_of_complex_drawing S hU hν θ
  intro i
  simpa only [hβ] using hbar _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- The four-connected society alternative with clockwise boundary order in the unit disc. -/
theorem kntwbdtw_2_5 : KNTWbdtw_2_5 := by
  intro V _ G k S hS
  classical
  by_cases hcross : S.HasCross
  · exact Or.inr hcross
  by_cases hk : 0 < k
  · let θ (i : Fin k) : ℝ := i.val / ((k : ℝ) + 1)
    have hden : 0 < (k : ℝ) + 1 := by positivity
    have hmono : StrictMono θ := by
      intro i j h
      exact (div_lt_div_iff_of_pos_right hden).mpr (by exact_mod_cast (show i.val < j.val from h))
    have hturn (i j : Fin k) : θ i < θ j + 2 * Real.pi := by
      have hi : θ i < 1 := (div_lt_one hden).mpr (by exact_mod_cast (show i.val < k + 1 from by omega))
      have hj : 0 ≤ θ j := div_nonneg (by positivity) hden.le
      linarith [Real.pi_gt_three]
    obtain ⟨E, hE, hpts⟩ := rural_embedding_prescribed_angles S hk hS hcross θ hmono hturn
    exact Or.inl ⟨E, hE, θ, hmono, hturn, fun i => by simp [hpts]⟩
  · have hk : k = 0 := by omega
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
