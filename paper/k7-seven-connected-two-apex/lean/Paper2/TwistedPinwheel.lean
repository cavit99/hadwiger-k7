module

public import Paper2.OffsidePinwheel

/-! Owning the rail prefixes, rung interiors and common-neighbour
connectors of a ladder whose returns swap the two rims. -/

@[expose] public section

namespace Paper2
namespace OffsidePinwheel

open Set SimpleGraph
open OrdinaryPinwheel (LadderEdge LadderVertex)
open MobiusPinwheel (rail vane hub)

variable {V : Type} {G : SimpleGraph V}

private theorem prefix_vertices {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hn : ¬ p.Nil) :
    walkVertices p.dropLast = walkVertices p \ {v} := by
  ext x
  have he := p.support_dropLast_concat hn
  have hd := hp.support_nodup
  rw [← he] at hd
  have hv : v ∉ p.dropLast.support := fun h =>
    List.disjoint_of_nodup_append hd h (by simp)
  constructor
  · intro hx
    have hSup : x ∈ p.support := he ▸ List.mem_append_left [v] hx
    exact ⟨hSup, fun h => hv (h ▸ hx)⟩
  · rintro ⟨hx, hne⟩
    change x ∈ p.support at hx
    rw [← he, List.mem_append, List.mem_singleton] at hx
    exact hx.resolve_right hne

def pathInterior {u v : V} (p : G.Walk u v) : Set V :=
  walkVertices p \ {u, v}

private theorem connected_pathInterior {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hn : ¬ p.Nil) (hI : (pathInterior p).Nonempty) :
    (G.induce (pathInterior p)).Connected := by
  obtain ⟨x, hx, hEnds⟩ := hI
  have hPrefix := prefix_vertices hp hn
  have hxP : x ∈ walkVertices p.dropLast := hPrefix.symm ▸ ⟨hx, fun e => hEnds (Or.inr e)⟩
  have hNotU : x ≠ u := fun e => hEnds (Or.inl e)
  have hn' : ¬ p.dropLast.Nil := fun hp =>
    hNotU (by
      change x ∈ p.dropLast.support at hxP
      simpa [Walk.nil_iff_support_eq.mp hp] using hxP)
  have he := p.dropLast.cons_support_tail hn'
  have hnodup := hp.dropLast.support_nodup
  rw [← he] at hnodup
  have hEq : walkVertices p.dropLast.tail = pathInterior p := by
    ext y
    constructor
    · intro hy
      have hY : y ∈ p.dropLast.support := he ▸ List.mem_cons_of_mem _ hy
      change y ∈ walkVertices p.dropLast at hY
      rw [hPrefix] at hY
      exact ⟨hY.1, fun h => h.elim
        (fun e => hnodup.notMem (e ▸ hy)) hY.2⟩
    · rintro ⟨hy, hyEnd⟩
      have hY : y ∈ walkVertices p.dropLast := hPrefix.symm ▸ ⟨hy, fun e => hyEnd (Or.inr e)⟩
      change y ∈ p.dropLast.support at hY
      rw [← he, List.mem_cons] at hY
      exact hY.resolve_left (fun e => hyEnd (Or.inl e))
  exact hEq ▸ p.dropLast.tail.connected_induce_support

private theorem pathInterior_contact {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hI : (pathInterior p).Nonempty) :
    (∃ x ∈ pathInterior p, G.Adj u x) ∧ (∃ x ∈ pathInterior p, G.Adj v x) := by
  obtain ⟨x, hx, hEnds⟩ := hI
  obtain ⟨j, hj, hLe⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have h0 : j ≠ 0 := fun he => hEnds (Or.inl (hj.symm.trans (he ▸ p.getVert_zero)))
  have hL : j ≠ p.length := fun he => hEnds (Or.inr (hj.symm.trans (he ▸ p.getVert_length)))
  have hLen : 1 < p.length := by omega
  have interior (j : ℕ) (h0 : 0 < j) (hL : j < p.length) : p.getVert j ∈ pathInterior p :=
    ⟨p.getVert_mem_support _, fun h => h.elim
      (fun e => h0.ne' ((hp.getVert_eq_start_iff hL.le).mp e))
      (fun e => hL.ne ((hp.getVert_eq_end_iff hL.le).mp e))⟩
  constructor
  · refine ⟨p.getVert 1, interior 1 (by omega) hLen, ?_⟩
    simpa only [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
  · refine ⟨p.getVert (p.length - 1), interior _ (by omega) (by omega), ?_⟩
    have h := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
    rwa [Nat.sub_add_cancel (by omega), Walk.getVert_length] at h

variable {L : OpenLadder G} {R : LadderReturns L} {hubs : Fin 2 ↪ V}
variable (M : Marks L R hubs)

namespace LadderReturns

theorem closed_ends_ne (e : LadderEdge) : e.start ≠ closedFinish R.pairing e := by
  cases e with
  | rung i => simp [LadderEdge.start, closedFinish]
  | rim s i =>
    cases i using Fin.lastCases with
    | last => intro h; have h' := congrArg Prod.snd h; rw [closedFinish, Fin.lastCases_last] at h'; exact (by decide : Fin.last 103 ≠ (0 : Fin 104)) h'
    | cast i =>
      intro h
      have h' := congrArg Prod.snd h
      rw [closedFinish, Fin.lastCases_castSucc] at h'
      exact (OpenEdge.ends_ne (.rail s i)) (congrArg (fun j => Sum.inl (s, j)) h')

theorem prefix_owner (e : LadderEdge) {x : V} (hx : x ∈ (R.closedPath e).dropLast.support) :
    x ∈ R.ClosedCover e ∧ (x ∈ range (feet L) → x = feet L e.start) := by
  have hne : ¬ (R.closedPath e).Nil :=
    fun h => R.closed_ends_ne e ((feet L).injective h.eq)
  have hx' : x ∈ walkVertices (R.closedPath e) \ {feet L (closedFinish R.pairing e)} :=
    prefix_vertices (R.closedPath_isPath e) hne ▸ hx
  have hc := R.closedPath_covered e hx'.1
  refine ⟨hc, ?_⟩
  rintro ⟨j, rfl⟩
  rcases R.foot_contact hc with h | h
  · exact congrArg (feet L) h
  · exact (hx'.2 (congrArg (feet L) h)).elim

noncomputable def rimPart (s : Fin 2) (i : Fin 104) : Set V :=
  walkVertices ((R.closedPath (.rim s i)).dropLast)

noncomputable def railBag (s : Fin 2) (i : Fin 104) : Set V :=
  R.rimPart s i ∪ if s = 0 ∧ i.val % 2 = 0 then walkVertices ((R.closedPath (.rung i)).dropLast) else ∅

theorem rim_foot (s : Fin 2) (i : Fin 104) : feet L (s, i) ∈ R.rimPart s i :=
  (R.closedPath (.rim s i)).dropLast.start_mem_support

theorem rail_foot (s : Fin 2) (i : Fin 104) : feet L (s, i) ∈ R.railBag s i :=
  Or.inl (R.rim_foot s i)

theorem railBag_connected (s : Fin 2) (i : Fin 104) : (G.induce (R.railBag s i)).Connected := by
  have hRim := (R.closedPath (.rim s i)).dropLast.connected_induce_support
  unfold railBag
  by_cases h : s = 0 ∧ i.val % 2 = 0
  · rw [ite_eq_left h]
    have hRung := (R.closedPath (.rung i)).dropLast.connected_induce_support
    apply SimpleGraph.induce_union_connected hRim.preconnected hRung.preconnected
    refine ⟨feet L (s, i), R.rim_foot s i, ?_⟩
    rw [h.1]
    exact (R.closedPath (.rung i)).dropLast.start_mem_support
  · rw [ite_eq_right h, Set.union_empty]
    exact hRim

theorem railBag_owner {s : Fin 2} {i : Fin 104} {x : V} (hx : x ∈ R.railBag s i) :
    ∃ e : LadderEdge, e.start = (s, i) ∧
      (e = .rim s i ∨ (e = .rung i ∧ i.val % 2 = 0)) ∧
      x ∈ R.ClosedCover e ∧ (x ∈ range (feet L) → x = feet L (s, i)) := by
  rcases hx with hx | hx
  · obtain ⟨hc, ho⟩ := R.prefix_owner (e := .rim s i) hx
    exact ⟨.rim s i, rfl, Or.inl rfl, hc, ho⟩
  · by_cases h : s = 0 ∧ i.val % 2 = 0
    · rw [ite_eq_left h] at hx
      obtain ⟨hc, ho⟩ := R.prefix_owner (e := .rung i) hx
      exact ⟨.rung i, by simp [LadderEdge.start, h.1], Or.inr ⟨rfl, h.2⟩, hc, fun he => by
        simpa [LadderEdge.start, h.1] using ho he⟩
    · rw [ite_eq_right h] at hx
      exact (Set.notMem_empty _ hx).elim

theorem railBag_disjoint {s t : Fin 2} {i j : Fin 104} (hne : (s, i) ≠ (t, j)) :
    Disjoint (R.railBag s i) (R.railBag t j) := by
  rw [Set.disjoint_left]
  intro x hS hT
  obtain ⟨e, he, _, hce, hSe⟩ := R.railBag_owner hS
  obtain ⟨f, hf, _, hcf, hTf⟩ := R.railBag_owner hT
  have hef : e ≠ f := fun h => hne (he.symm.trans (h.symm ▸ hf))
  have hr := R.shared_cover hef hce hcf
  exact hne ((feet L).injective ((hSe hr).symm.trans (hTf hr)))

end LadderReturns

namespace Marks

def vaneBag (i : Fin 52) : Set V :=
  walkVertices (M.contacts i).connector ∪ pathInterior (L.path (.rung (markIndex i)))

theorem mark_owns_rungInterior (i : Fin 52) :
    (M.contacts i).mark ∈ pathInterior (L.path (.rung (markIndex i))) :=
  ⟨(M.contacts i).mark_mem, fun h => h.elim (M.contacts i).mark_near (M.contacts i).mark_far⟩

theorem vane_connected (i : Fin 52) : (G.induce (M.vaneBag i)).Connected := by
  let C := M.contacts i
  let p := L.path (.rung (markIndex i))
  have hn : ¬ p.Nil := fun h => L.vertex.injective h.eq |> OpenEdge.ends_ne (.rung (markIndex i))
  have hm := M.mark_owns_rungInterior i
  have hc := connected_pathInterior (L.isPath (.rung (markIndex i))) hn ⟨C.mark, hm⟩
  exact SimpleGraph.induce_union_connected C.connector.connected_induce_support.preconnected
    hc.preconnected ⟨C.mark, C.connector.end_mem_support, hm⟩

theorem rungInterior_off_feet {i : Fin 104} {x : V}
    (hx : x ∈ pathInterior (L.path (.rung i))) : x ∉ range (feet L) := by
  rintro ⟨j, rfl⟩
  rcases L.contact (.rung i) (.inl j) hx.1 with h | h
  · exact hx.2 (Or.inl (congrArg L.vertex h))
  · exact hx.2 (Or.inr (congrArg L.vertex h))

theorem vane_off_feet {i : Fin 52} {x : V} (hx : x ∈ M.vaneBag i) :
    x ∉ range (feet L) := by
  rcases hx with hx | hx
  · by_cases h : x = (M.contacts i).mark
    · exact h.symm ▸ rungInterior_off_feet (M.mark_owns_rungInterior i)
    · rintro ⟨j, rfl⟩
      have hs : feet L j ∈ (L.path (.rung j.2)).support := by
        obtain ⟨s, k⟩ := j
        fin_cases s
        · exact (L.path (.rung k)).start_mem_support
        · exact (L.path (.rung k)).end_mem_support
      exact (M.contacts i).avoids (.rung j.2) _ hx h hs
  · exact rungInterior_off_feet hx

theorem vane_cover_label {i : Fin 52} {x : V} (hx : x ∈ M.vaneBag i)
    {e : LadderEdge} (hc : x ∈ R.ClosedCover e) : e = .rung (markIndex i) := by
  by_contra hn
  have hr : x ∈ R.ClosedCover (.rung (markIndex i)) := by
    rcases hx with hx | hx
    · by_cases he : x = (M.contacts i).mark
      · exact Or.inl ⟨.rung (markIndex i), rfl, he.symm ▸ (M.contacts i).mark_mem⟩
      · exact (M.off_closed hx he hc).elim
    · exact Or.inl ⟨.rung (markIndex i), rfl, hx.1⟩
  exact M.vane_off_feet hx (R.shared_cover hn hc hr)

theorem vane_rail_disjoint (i : Fin 52) (s : Fin 2) (j : Fin 104) :
    Disjoint (M.vaneBag i) (R.railBag s j) := by
  rw [Set.disjoint_left]
  intro x hv hr
  obtain ⟨e, _, he, hC, _⟩ := R.railBag_owner hr
  have he' := M.vane_cover_label hv hC
  rcases he with he | ⟨he, hPar⟩
  · cases he.symm.trans he'
  · have h : j = markIndex i := LadderEdge.rung.inj (he.symm.trans he')
    rw [h] at hPar
    change (2 * i.val + 1) % 2 = 0 at hPar
    omega

theorem vane_disjoint {i j : Fin 52} (hne : i ≠ j) : Disjoint (M.vaneBag i) (M.vaneBag j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hMark : markIndex i ≠ markIndex j := by
    intro h
    have h' := congrArg Fin.val h
    change 2 * i.val + 1 = 2 * j.val + 1 at h'
    exact hne (Fin.ext (by omega))
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp (M.pairwise hne) hx hy
  · have h := M.vane_cover_label (Or.inl hx) (e := .rung (markIndex j))
      (Or.inl ⟨.rung (markIndex j), rfl, hy.1⟩)
    exact hMark ((LadderEdge.rung.inj h).symm)
  · have h := M.vane_cover_label (Or.inl hy) (e := .rung (markIndex i))
      (Or.inl ⟨.rung (markIndex i), rfl, hx.1⟩)
    exact hMark (LadderEdge.rung.inj h)
  · have h := M.vane_cover_label (Or.inr hx) (e := .rung (markIndex j))
      (Or.inl ⟨.rung (markIndex j), rfl, hy.1⟩)
    exact hMark ((LadderEdge.rung.inj h).symm)

noncomputable def twistedBag : MobiusPinwheel.Vertex 104 → Set V
  | .inl (s, i) => R.railBag s i
  | .inr (.inl i) => M.vaneBag i
  | .inr (.inr a) => {hubs a}

theorem twistedBag_disjoint : Pairwise fun u v => Disjoint (M.twistedBag u) (M.twistedBag v) := by
  have hubRail (s : Fin 2) (i : Fin 104) (a : Fin 2) : Disjoint ({hubs a} : Set V) (R.railBag s i) := by
    rw [Set.disjoint_left]
    rintro _ rfl hx
    obtain ⟨e, _, _, hi, _⟩ := R.railBag_owner hx
    exact Set.disjoint_left.mp (M.hubs_off_closed e) ⟨a, rfl⟩ hi
  have hubVane (i : Fin 52) (a : Fin 2) : Disjoint ({hubs a} : Set V) (M.vaneBag i) := by
    rw [Set.disjoint_left]
    rintro _ rfl (hx | hx)
    · exact Set.disjoint_left.mp (M.contacts i).avoids_hubs hx ⟨a, rfl⟩
    · exact Set.disjoint_left.mp (M.hubs_off_open (.rung (markIndex i))) ⟨a, rfl⟩ hx.1
  rintro (⟨s, i⟩ | (i | a)) (⟨t, j⟩ | (j | b)) hne
  · exact R.railBag_disjoint (fun h => hne (congrArg Sum.inl h))
  · exact (M.vane_rail_disjoint j s i).symm
  · exact (hubRail s i b).symm
  · exact M.vane_rail_disjoint i t j
  · exact M.vane_disjoint (fun h => hne (congrArg (vane (r := 104)) h))
  · exact (hubVane i b).symm
  · exact hubRail t j a
  · exact hubVane j a
  · exact Set.disjoint_singleton.mpr (fun e => hne (congrArg (hub (r := 104)) (hubs.injective e)))

private theorem rim_step (s : Fin 2) {i j : Fin 104} (h : i.val + 1 = j.val) :
    closedFinish R.pairing (.rim s i) = (s, j) := by
  have hlt : i.val < 103 := by have := j.isLt; omega
  let k : Fin 103 := ⟨i.val, hlt⟩
  have hk : k.castSucc = i := Fin.ext rfl
  rw [← hk, closedFinish, Fin.lastCases_castSucc]
  exact congrArg (s, ·) (Fin.ext h)

private theorem rim_seam (twist : ∀ s, R.pairing s ≠ s) {s t : Fin 2} {i j : Fin 104}
    (hst : s ≠ t) (hi : i.val + 1 = 104) (hj : j.val = 0) :
    closedFinish R.pairing (.rim s i) = (t, j) := by
  have o (s t u : Fin 2) (ht : s ≠ t) (hu : u ≠ s) : u = t := by
    fin_cases s <;> fin_cases t <;> fin_cases u <;> simp_all
  have hi' : i = Fin.last 103 := Fin.ext (by change i.val = 103; omega)
  have hj' : j = 0 := Fin.ext hj
  rw [hi', hj', closedFinish, Fin.lastCases_last, o s t (R.pairing s) hst (twist s)]

theorem twisted_relation_contact (twist : ∀ s, R.pairing s ≠ s)
    {u v : MobiusPinwheel.Vertex 104} (h : MobiusPinwheel.relation u v) :
    ∃ x ∈ M.twistedBag u, ∃ y ∈ M.twistedBag v, G.Adj x y := by
  have railRim (s t : Fin 2) (i j : Fin 104) (he : closedFinish R.pairing (.rim s i) = (t, j)) :
      ∃ x ∈ M.twistedBag (rail s i), ∃ y ∈ M.twistedBag (rail t j), G.Adj x y := by
    let p := R.closedPath (.rim s i)
    have hn : ¬ p.Nil := fun hp => R.closed_ends_ne (.rim s i) ((feet L).injective hp.eq)
    refine ⟨p.penultimate, Or.inl p.dropLast.end_mem_support,
      feet L (t, j), R.rail_foot t j, ?_⟩
    exact he ▸ p.adj_penultimate hn
  rcases u with ⟨s, i⟩ | (i | a)
  · rcases v with ⟨t, j⟩ | (j | b)
    · rcases h with ⟨rfl, hij⟩ | ⟨hst, hi, hj⟩ | ⟨rfl, rfl, rfl, hp⟩
      · exact railRim s s i j (rim_step s hij)
      · exact railRim s t i j (rim_seam twist hst hi hj)
      · let p := R.closedPath (.rung i)
        have hn : ¬ p.Nil := fun hp => R.closed_ends_ne (.rung i) ((feet L).injective hp.eq)
        refine ⟨p.penultimate, Or.inr ?_, feet L (1, i), R.rail_foot 1 i, p.adj_penultimate hn⟩
        rw [ite_eq_left ⟨rfl, hp⟩]
        exact p.dropLast.end_mem_support
    · have he : i = markIndex j := Fin.ext h
      subst i
      have hm := M.mark_owns_rungInterior j
      have paths := pathInterior_contact (L.isPath (.rung (markIndex j))) ⟨_, hm⟩
      fin_cases s
      · obtain ⟨x, hx, hxAdj⟩ := paths.1
        exact ⟨_, R.rail_foot 0 _, x, Or.inr hx, hxAdj⟩
      · obtain ⟨x, hx, hxAdj⟩ := paths.2
        exact ⟨_, R.rail_foot 1 _, x, Or.inr hx, hxAdj⟩
    · exact False.elim h
  · rcases v with ⟨t, j⟩ | (j | b)
    · exact False.elim h
    · exact False.elim h
    · exact ⟨_, Or.inl (M.contacts i).connector.start_mem_support, hubs b, rfl,
        ((M.contacts i).commonAdj b).symm⟩
  · rcases v with _ | (_ | _) <;> exact False.elim h

/-- The swapped return gives an actual Möbius two-pinwheel minor. Each
rail prefix belongs to its initial foot and each marked rung interior
belongs to its own vane, together with the common-neighbour connector. -/
noncomputable def twistedModel (twist : ∀ s, R.pairing s ≠ s) :
    MinorModel (MobiusPinwheel.graph 104) G where
  bag := M.twistedBag
  disjoint := M.twistedBag_disjoint
  connected := by
    rintro (⟨s, i⟩ | (i | a))
    · exact R.railBag_connected s i
    · exact M.vane_connected i
    · change (G.induce ({hubs a} : Set V)).Connected
      have : Nonempty ↥({hubs a} : Set V) := ⟨⟨hubs a, rfl⟩⟩
      refine ⟨?_⟩
      intro x y
      have hx : x.val = hubs a := x.property
      have hy : y.val = hubs a := y.property
      rw [Subtype.ext (hx.trans hy.symm)]
  contact := by
    intro u v huv
    rcases huv.2 with h | h
    · exact M.twisted_relation_contact twist h
    · obtain ⟨y, hy, x, hx, he⟩ := M.twisted_relation_contact twist h
      exact ⟨x, hx, y, hy, he.symm⟩

include M in
theorem hasK7Minor_of_twisted (twist : ∀ s, R.pairing s ≠ s) : HasK7Minor G :=
  (MobiusPinwheel.long_hasK7Minor (r := 104) (by decide)).trans ⟨M.twistedModel twist⟩

include M in
/-- Both return parities are resolved for a contact-carrying off-side
ladder. A twisted return contradicts excluding the (K_7) minor. -/
theorem planar_of_returned [Finite V] (nt : OrdinaryPinwheel.NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G) :
    IsPlanar (delete G (range hubs)) := by
  rcases pairing_straight_or_swapped R.pairing with straight | twisted
  · exact M.planar_of_straight nt hc hfree straight
  · exact (hfree (M.hasK7Minor_of_twisted twisted)).elim

end Marks

/-- Close the off-side branch on the actual five-cut frame. The
connectors are chosen in the separated marked blocks before selecting
the exact returns. Both return parities then give planarity off the
specified stationary pair under the minor exclusion. -/
theorem planar_of_marked_frame [Finite V] {q n : ℕ} (D : RailDecomp G q (n + 1))
    (F : ReturnFrame q (n + 1)) (nt : OrdinaryPinwheel.NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (h : D.Homogeneous)
    {held nominated : Set (Fin q)} {deleted : Set V}
    (hHeld : held ⊆ D.movingRails) (hNom : nominated ⊆ held)
    (hNomSize : nominated.ncard = 2) (hDeleted : deleted ⊆ D.stationaryVertices)
    (budget : deleted.ncard + held.ncard + 2 ≤ 7) (L : OpenLadder G)
    (near : range L.near = F.nominatedVertices D nominated false)
    (far : range L.far = F.nominatedVertices D nominated true)
    (clean : ∀ e, walkVertices (L.path e) ∩ F.retainedVertices D held nominated deleted ⊆
      range L.far ∪ range L.near)
    (hubs : Fin 2 ↪ V) (hHubDeleted : range hubs ⊆ deleted)
    (contacts : ∀ i : Fin 52, MarkedContact L hubs i)
    (hPairwise : Pairwise fun i j => Disjoint (walkVertices (contacts i).connector)
      (walkVertices (contacts j).connector))
    (hConnectors : ∀ i, Disjoint (walkVertices (contacts i).connector)
      (F.retainedVertices D held nominated deleted))
    (hHubOpen : ∀ e, Disjoint (range hubs) (walkVertices (L.path e))) :
    IsPlanar (delete G (range hubs)) := by
  obtain ⟨R, hR⟩ := ladderReturns_of_frame_scoped D F hc h hHeld hNom hNomSize hDeleted budget L near far clean
  let M : Marks L R hubs := {
    contacts := contacts
    pairwise := hPairwise
    avoids_returns := fun i s => (hConnectors i).mono_right (hR s)
    hubs_off_open := hHubOpen
    hubs_off_returns := fun s => Set.disjoint_left.mpr (fun x hx hr => (hR s hr).2 (Or.inl (hHubDeleted hx))) }
  exact M.planar_of_returned nt hc hfree

end OffsidePinwheel
end Paper2
