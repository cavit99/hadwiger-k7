module

public import Paper2.SectionComponents
public import Paper2.RailExclusions

/-! The stationary-neighbour bound for a connected collection of moving
rails, using disjoint slabs of the common decomposition. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n k : ℕ}

namespace RailDecomp

/-- A connected moving collection sees at most four stationary vertices.
The last two blocks are joined by allocating the intervening rail
interval, up to but excluding its right endpoint, to the left block. -/
theorem Homogeneous.component_stationary_ncard_le_four [Finite V]
    {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous) (hn : 11 ≤ n)
    (hfree : ¬ HasK7Minor G) (j : Fin n)
    (ρ : Fin k → Fin q) (J : SimpleGraph (Fin k)) (hJ : J.Connected)
    (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    (hJadj : ∀ ⦃r s⦄, J.Adj r s →
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ r) (ρ s)) :
    (D.advancingSectionStationary
      (show j.castSucc ≤ j.succ from Nat.le_succ _) ρ).ncard ≤ 4 := by
  classical
  let S := D.advancingSectionStationary (show j.castSucc ≤ j.succ from Nat.le_succ _) ρ
  have hS : S ⊆ D.stationaryVertices :=
    D.advancingSectionStationary_subset _ ρ
  obtain ⟨i₀⟩ := hJ.nonempty
  let index (i : Fin 6) : Fin n := ⟨2 * i.val, by have := i.isLt; omega⟩
  let a (i : Fin 6) := (index i).castSucc
  let b (i : Fin 6) := (index i).succ
  have step (i : Fin 6) : a i < b i := Nat.lt_succ_self _
  have gap {i l : Fin 6} (h : i < l) : b i < a l := by
    change 2 * i.val + 1 < 2 * l.val
    change i.val < l.val at h
    omega
  have attach (x : V) (hx : x ∈ S) :
      ∃ (i : Fin k) (r : Fin q), D.Stationary r ∧ D.contact 0 r = x ∧
        D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ i) r := by
    obtain ⟨r, hr, he, i, hadj⟩ := hx
    exact ⟨i, r, hr, he, hadj⟩
  have boxes (i : Fin 6) := hD.connected_sight_block (step i) j ρ J hJ
    hmoving (fun _ _ h => hJadj h) attach
  choose box connected within contains avoids sees using boxes
  have g45 : b 4 < a 5 := gap (show (4 : Fin 6) < 5 by decide)
  obtain ⟨ext, hsub, hconn, harea, havoid, hportal, ⟨x, hx, hxy⟩, _⟩ :=
    D.extend_stationary_slice hD (step 4).le g45 (hmoving i₀)
      (connected 4) (within 4) (avoids 4)
      (contains 4 i₀ (D.route (step 4).le (ρ i₀)).end_mem_support)
  let B (i : Fin 6) := if i = 4 then ext else box i
  have stays (i : Fin 6) : box i ⊆ B i := by
    by_cases hi : i = 4
    · subst i
      simpa [B] using hsub
    · simp [B, hi]
  have hno (i : Fin 6) : Disjoint (B i) D.stationaryVertices := by
    by_cases hi : i = 4
    · subst i
      simpa [B] using havoid
    · simpa [B, hi] using avoids i
  have hpair {i l : Fin 6} (hil : i < l) : Disjoint (B i) (B l) := by
    by_cases hi : i = 4
    · subst i
      have hl : l = 5 := Fin.ext (by have := l.isLt; change 4 < l.val at hil; omega)
      subst l
      simp only [B, ite_eq_left rfl, ite_eq_right (show (5 : Fin 6) ≠ 4 by decide)]
      apply Set.disjoint_left.mpr
      intro v hv hvl
      exact Set.disjoint_left.mp hportal hv
        (D.cuts.decomposition_portal _ ▸ ⟨(harea hv).2, (within 5 hvl).1⟩)
    · let upper := if l = 4 then a 5 else b l
      have hlarea : B l ⊆ D.cuts.slab (a l) upper := by
        by_cases hl : l = 4
        · subst l
          simpa [B, upper] using harea
        · simpa [B, upper, hl] using within l
      exact hD.support_disjoint_of_gap (gap hil)
        (by simpa [B, hi] using within i) hlarea (hno i) (hno l)
  let C : StationarySight G S 6 := {
    block := B
    connected := by
      intro i
      by_cases hi : i = 4
      · subst i
        simpa [B] using hconn
      · rw [show B i = box i by simp [B, hi]]
        exact connected i
    disjoint := fun _ _ h => (lt_or_gt_of_ne h).elim hpair (fun h' => (hpair h').symm)
    avoids := fun i => (hno i).mono_right hS
    sees := by
      intro i s hs
      obtain ⟨y, hy, he⟩ := sees i s hs
      exact ⟨y, stays i hy, he⟩ }
  apply C.whole_component_bound hfree
  refine ⟨x, by simpa [C, B] using hx, D.contact (a 5) (ρ i₀), ?_, hxy⟩
  exact stays 5 (contains 5 i₀ (D.route (step 5).le (ρ i₀)).start_mem_support)



/-- The bypass uses two recorded bridges at the ends and otherwise
stays on their common outside moving rail. -/
theorem Homogeneous.rail_bypass {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b c d : Fin (n + 1)} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (j : Fin n) {r s : Fin q} (hr : ¬ D.Stationary r) (hs : ¬ D.Stationary s)
    (hadj : D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) r s) :
    ∃ (u v : V) (p : G.Walk u v), u ∈ walkVertices (D.route hab.le r) ∧
      v ∈ walkVertices (D.route hcd.le r) ∧
      walkVertices p ⊆ D.cuts.slab a b ∪ D.cuts.slab c d ∪
        walkVertices (D.route (hab.le.trans (hbc.trans hcd.le)) s) ∧
      Disjoint (walkVertices p) D.stationaryVertices := by
  let hwide : a ≤ d := hab.le.trans (hbc.trans hcd.le)
  obtain ⟨_, u, l, p, _, hu, hl, hp, hpoff⟩ := hD.bridgeAdjacent_in_slab hab j hadj
  obtain ⟨_, v, m, q, _, hv, hm, hq, hqoff⟩ := hD.bridgeAdjacent_in_slab hcd j hadj
  have hlwide : l ∈ walkVertices (D.route hwide s) :=
    D.route_support_mono hwide hab.le le_rfl (hbc.trans hcd.le) s hl
  have hmwide : m ∈ walkVertices (D.route hwide s) :=
    D.route_support_mono hwide hcd.le (hab.le.trans hbc) le_rfl s hm
  let carrier := walkVertices (D.route hwide s)
  have hcarrier : (G.induce carrier).Connected := (D.route hwide s).connected_induce_support
  obtain ⟨w⟩ := hcarrier.preconnected ⟨l, hlwide⟩ ⟨m, hmwide⟩
  let incl : G.induce carrier →g G := ⟨Subtype.val, fun h => h⟩
  let W := w.map incl
  have hW : walkVertices W ⊆ carrier := by
    intro z hz
    change z ∈ (w.map incl).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact x.property
  let P := (p.append W).append q.reverse
  have split {x : V} (hx : x ∈ walkVertices P) :
      x ∈ walkVertices p ∨ x ∈ carrier ∨ x ∈ walkVertices q := by
    rcases (Walk.mem_support_append_iff (p.append W) q.reverse).mp hx with hx | hx
    · exact ((Walk.mem_support_append_iff p W).mp hx).imp_right (fun h => Or.inl (hW h))
    · rw [Walk.support_reverse, List.mem_reverse] at hx
      exact Or.inr (Or.inr hx)
  have avoids {a' b' : Fin (n + 1)} {hab' : a' ≤ b'} {u' v' : V} {p' : G.Walk u' v'}
      (hu' : u' ∈ walkVertices (D.route hab' r)) (hv' : v' ∈ walkVertices (D.route hab' s))
      (hoff : ∀ x ∈ p'.support, x ≠ u' → x ≠ v' → ∀ i, x ∉ (D.route hab' i).support) :
      Disjoint (walkVertices p') D.stationaryVertices := by
    apply Set.disjoint_left.mpr
    intro x hx hxs
    by_cases hu : x = u'
    · exact Set.disjoint_left.mp (D.route_avoids_stationary hab' hr) (hu.symm ▸ hu') hxs
    by_cases hv : x = v'
    · exact Set.disjoint_left.mp (D.route_avoids_stationary hab' hs) (hv.symm ▸ hv') hxs
    obtain ⟨i, hi, he⟩ := hxs
    exact hoff x hx hu hv i ((hi a').trans he ▸ (D.route hab' i).start_mem_support)
  refine ⟨u, v, P, hu, hv, ?_, ?_⟩
  · intro x hx
    rcases split hx with hx | hx | hx
    · exact Or.inl (Or.inl (hp x hx))
    · exact Or.inr hx
    · exact Or.inl (Or.inr (hq x hx))
  · apply Set.disjoint_left.mpr
    intro x hx hxS
    rcases split hx with hx | hx | hx
    · exact Set.disjoint_left.mp (avoids hu hl hpoff) hx hxS
    · exact Set.disjoint_left.mp (D.route_avoids_stationary hwide hs) hx hxS
    · exact Set.disjoint_left.mp (avoids hv hm hqoff) hx hxS

private theorem stop_at_first_hit {u v : V} (p : G.Walk u v) {B : Set V}
    (hu : u ∉ B) (hv : v ∈ B) :
    ∃ (w : V) (q : G.Walk u w), w ∈ B ∧
      walkVertices q.dropLast ⊆ walkVertices p ∧ Disjoint (walkVertices q.dropLast) B := by
  classical
  have hit : ∃ n, p.getVert n ∈ B := ⟨p.length, p.getVert_length.symm ▸ hv⟩
  let first := Nat.find hit
  let q := p.take first
  have hbound : first ≤ p.length := Nat.find_min' hit (p.getVert_length.symm ▸ hv)
  have hpos : 0 < first := by
    by_contra! h
    have he : first = 0 := by omega
    have h0 : p.getVert first ∈ B := Nat.find_spec hit
    exact hu (by simpa only [he, Walk.getVert_zero] using h0)
  have len : q.length = first := by simp [q, Walk.take_length, min_eq_left hbound]
  have pos {x : V} (hx : x ∈ walkVertices q.dropLast) :
      ∃ i, i < first ∧ p.getVert i = x := by
    obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    change (q.take (q.length - 1)).getVert i = x at hi
    change i ≤ (q.take (q.length - 1)).length at hlen
    rw [Walk.take_length, len] at hlen
    have hle : i ≤ first - 1 := hlen.trans (Nat.min_le_left _ _)
    have hi' : i < first := by omega
    rw [Walk.take_getVert, len, min_eq_right hle] at hi
    change (p.take first).getVert i = x at hi
    rw [Walk.take_getVert, min_eq_right hi'.le] at hi
    exact ⟨i, hi', hi⟩
  refine ⟨p.getVert first, q, Nat.find_spec hit, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := pos hx
    exact p.getVert_mem_support i
  · apply Set.disjoint_left.mpr
    intro x hx hxB
    obtain ⟨i, hl, rfl⟩ := pos hx
    exact Nat.find_min hit hl hxB



/-- With an adjacent moving rail outside the selected connected set,
at most three stationary vertices see the set. The outside rail bypasses
the middle moving block while the two rail extensions give its contacts. -/
theorem Homogeneous.proper_stationary_ncard_le_three [Finite V]
    {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous) (hn : 11 ≤ n)
    (hfree : ¬ HasK7Minor G) (j : Fin n)
    (ρ : Fin k → Fin q) (J : SimpleGraph (Fin k)) (hJ : J.Connected)
    (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    (hJadj : ∀ ⦃r s⦄, J.Adj r s →
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ r) (ρ s))
    (i₀ : Fin k) (s : Fin q) (hs : ¬ D.Stationary s) (houter : ∀ i, ρ i ≠ s)
    (hadj : D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ i₀) s) :
    (D.advancingSectionStationary
      (show j.castSucc ≤ j.succ from Nat.le_succ _) ρ).ncard ≤ 3 := by
  classical
  let S := D.advancingSectionStationary (show j.castSucc ≤ j.succ from Nat.le_succ _) ρ
  have hS : S ⊆ D.stationaryVertices := D.advancingSectionStationary_subset _ ρ
  let index (i : Fin 6) : Fin n := ⟨2 * i.val, by have := i.isLt; omega⟩
  let a (i : Fin 6) := (index i).castSucc
  let b (i : Fin 6) := (index i).succ
  have step (i : Fin 6) : a i < b i := Nat.lt_succ_self _
  have gap {i l : Fin 6} (h : i < l) : b i < a l := by
    change 2 * i.val + 1 < 2 * l.val
    change i.val < l.val at h
    omega
  let outer (i : Fin 6) := walkVertices (D.route (step i).le s)
  have boxes (i : Fin 6) :
      ∃ X : Set V, (G.induce X).Connected ∧ X ⊆ D.cuts.slab (a i) (b i) ∧
        (∀ t, walkVertices (D.route (step i).le (ρ t)) ⊆ X) ∧
        Disjoint X (D.stationaryVertices ∪ outer i) ∧ ∀ x ∈ S, ∃ y ∈ X, G.Adj x y := by
    apply D.exists_connected_sight_block_avoiding_rail_vertices (step i).le ρ J hJ
    · exact fun _ _ h => hD.bridgeAdjacent_in_slab (step i) j (hJadj h)
    · rintro x (⟨r, hr, rfl⟩ | hx)
      · exact ⟨r, hr (a i) ▸ (D.route (step i).le r).start_mem_support⟩
      · exact ⟨s, hx⟩
    · intro t
      exact (D.route_avoids_stationary (step i).le (hmoving t)).union_right
        (D.route_disjoint (step i).le (step i).le (houter t))
    · rintro x ⟨r, hr, he, t, hx⟩
      exact ⟨t, r, (hr (a i)).trans he, (hr (b i)).trans he,
        hD.bridgeAdjacent_in_slab (step i) j hx⟩
  choose box hbox harea hcontains havoids hsees using boxes
  have avoidsStat (i : Fin 6) : Disjoint (box i) D.stationaryVertices :=
    (havoids i).mono_right Set.subset_union_left
  have gap34 : b 3 < a 4 := gap (show (3 : Fin 6) < 4 by decide)
  have gap45 : b 4 < a 5 := gap (show (4 : Fin 6) < 5 by decide)
  obtain ⟨X, hsubX, hX, hXA, hXS, hXP, ⟨x, hx, hxe⟩, _⟩ :=
    D.extend_stationary_slice hD (step 3).le gap34 (hmoving i₀) (hbox 3) (harea 3)
      (avoidsStat 3) (hcontains 3 i₀ (D.route (step 3).le (ρ i₀)).end_mem_support)
  obtain ⟨Y, hsubY, hY, hYA, hYS, hYP, ⟨y, hy, hye⟩, hYeq⟩ :=
    D.extend_stationary_slice hD (step 4).le gap45 (hmoving i₀) (hbox 4) (harea 4)
      (avoidsStat 4) (hcontains 4 i₀ (D.route (step 4).le (ρ i₀)).end_mem_support)
  let B (i : Fin 6) := if i = 3 then X else if i = 4 then Y else box i
  let upper (i : Fin 6) := if i = 3 then a 4 else if i = 4 then a 5 else b i
  have B3 : B 3 = X := by simp [B]
  have B4 : B 4 = Y := by simp [B]
  have B5 : B 5 = box 5 := by simp [B]
  have incl (i : Fin 6) : box i ⊆ B i := by
    by_cases h3 : i = 3
    · subst i
      rwa [B3]
    by_cases h4 : i = 4
    · subst i
      rwa [B4]
    · simp [B, h3, h4]
  have Barea (i : Fin 6) : B i ⊆ D.cuts.slab (a i) (upper i) := by
    by_cases h3 : i = 3
    · subst i
      simpa [B, upper] using hXA
    by_cases h4 : i = 4
    · subst i
      simpa [B, upper] using hYA
    · simpa [B, upper, h3, h4] using harea i
  have Bstat (i : Fin 6) : Disjoint (B i) D.stationaryVertices := by
    by_cases h3 : i = 3
    · subst i
      rwa [B3]
    by_cases h4 : i = 4
    · subst i
      rwa [B4]
    · simpa [B, h3, h4] using avoidsStat i
  have Bdisj {i l : Fin 6} (hil : i < l) : Disjoint (B i) (B l) := by
    suffices upper i < a l ∨
        (upper i = a l ∧ Disjoint (B i) (D.cuts.decomposition.portal (a l))) by
      rcases this with hg | ⟨he, hd⟩
      · exact hD.support_disjoint_of_gap hg (Barea i) (Barea l) (Bstat i) (Bstat l)
      · apply Set.disjoint_left.mpr
        intro x hx hxl
        exact Set.disjoint_left.mp hd hx (D.cuts.decomposition_portal _ ▸
          ⟨he ▸ (Barea i hx).2, (Barea l hxl).1⟩)
    by_cases h3 : i = 3
    · subst i
      by_cases hl : l = 4
      · subst l
        exact Or.inr ⟨by simp [upper], B3.symm ▸ hXP⟩
      · apply Or.inl
        have hval : 4 < l.val := by
          change 3 < l.val at hil
          have hne : l.val ≠ 4 := fun he => hl (Fin.ext he)
          omega
        simpa [upper, a, index] using (show 2 * 4 < 2 * l.val by omega)
    by_cases h4 : i = 4
    · subst i
      have hl : l = 5 := Fin.ext (by have := l.isLt; change 4 < l.val at hil; omega)
      subst l
      exact Or.inr ⟨by simp [upper], B4.symm ▸ hYP⟩
    · exact Or.inl (by simpa [upper, h3, h4] using gap hil)
  let C : StationarySight G S 6 := {
    block := B
    connected := by
      intro i
      by_cases h3 : i = 3
      · subst i
        rwa [B3]
      by_cases h4 : i = 4
      · subst i
        rwa [B4]
      · rw [show B i = box i by simp [B, h3, h4]]
        exact hbox i
    disjoint := fun _ _ h => (lt_or_gt_of_ne h).elim Bdisj (fun h' => (Bdisj h').symm)
    avoids := fun i => (Bstat i).mono_right hS
    sees := by
      intro i x hx
      obtain ⟨p, hp, he⟩ := hsees i x hx
      exact ⟨p, incl i hp, he⟩ }
  have gap35 : b 3 < a 5 := gap (show (3 : Fin 6) < 5 by decide)
  let hwide := (step 3).le.trans (gap35.le.trans (step 5).le)
  obtain ⟨u, v, P, hu, hv, hPr, hPstat⟩ :=
    hD.rail_bypass (step 3) gap35.le (step 5) j (hmoving i₀) hs hadj
  have hL : u ∈ B 3 := incl 3 (hcontains 3 i₀ hu)
  have hR : v ∈ B 5 := incl 5 (hcontains 5 i₀ hv)
  have hParea : walkVertices P ⊆ D.cuts.slab (a 3) (b 5) := by
    intro w hw
    rcases hPr hw with (hw | hw) | hw
    · exact D.cuts.slab_mono le_rfl (gap35.le.trans (step 5).le) hw
    · exact D.cuts.slab_mono ((step 3).le.trans gap35.le) le_rfl hw
    · exact D.route_in_slab hwide s hw
  have hPmid : Disjoint (walkVertices P) Y := by
    apply Set.disjoint_left.mpr
    intro w hw hwY
    rcases hPr hw with (hl | hr) | hs'
    · exact Set.disjoint_left.mp
        (hD.support_disjoint_of_gap gap34 (A := walkVertices P ∩ D.cuts.slab (a 3) (b 3))
          Set.inter_subset_right hYA (hPstat.mono_left Set.inter_subset_left) hYS) ⟨hw, hl⟩ hwY
    · exact Set.disjoint_left.mp hYP hwY
        (D.cuts.decomposition_portal _ ▸ ⟨(hYA hwY).2, hr.1⟩)
    · rw [hYeq] at hwY
      rcases hwY with hbox4 | hext
      · have hrestrict := D.route_support_restrict hwide (step 4).le
          ((step 3).le.trans gap34.le) (gap45.le.trans (step 5).le) s
        have hwouter : w ∈ outer 4 := by
          change w ∈ {x | x ∈ (D.route (step 4).le s).support}
          rw [← hrestrict]
          exact ⟨hs', harea 4 hbox4⟩
        exact Set.disjoint_left.mp (havoids 4) hbox4 (Or.inr hwouter)
      · let p := D.route gap45.le (ρ i₀)
        have hsupp : w ∈ p.support := by
          have hn : ¬ p.Nil := fun h => neq_of_not_stationary hD gap45 (hmoving i₀) h.eq
          rw [← Walk.support_dropLast_concat hn, List.mem_append]
          exact Or.inl hext
        exact Set.disjoint_left.mp (D.route_disjoint gap45.le hwide (houter i₀)) hsupp hs'
  obtain ⟨w, Q, hw, hQsub, hQlast⟩ :=
    stop_at_first_hit P (fun h => Set.disjoint_left.mp (Bdisj (show (3 : Fin 6) < 5 by decide)) hL h) hR
  have hQreserve : Disjoint (walkVertices Q.dropLast)
      (⋃ i : Fin 3, B (i.castLE (by decide))) := by
    apply Set.disjoint_left.mpr
    intro p hp hpr
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpr
    let l : Fin 6 := i.castLE (by decide)
    have hl : l < 3 := i.isLt
    have hiBox : B l = box l := by
      have hn3 : l ≠ 3 := hl.ne
      have hn4 : l ≠ 4 := (hl.trans (show (3 : Fin 6) < 4 by decide)).ne
      simp [B, hn3, hn4]
    have hPdisj := hD.support_disjoint_of_gap (gap hl) (harea l) hParea (avoidsStat l) hPstat
    exact Set.disjoint_left.mp hPdisj (hiBox ▸ hi) (hQsub hp)
  have e34 : ∃ x ∈ B 3, ∃ y ∈ B 4, G.Adj x y := by
    rw [B3]
    exact ⟨x, hx, D.contact (a 4) (ρ i₀),
      incl 4 (hcontains 4 i₀ (D.route (step 4).le (ρ i₀)).start_mem_support), hxe⟩
  have e45 : ∃ x ∈ B 4, ∃ y ∈ B 5, G.Adj x y := by
    rw [B4]
    exact ⟨y, hy, D.contact (a 5) (ρ i₀),
      incl 5 (hcontains 5 i₀ (D.route (step 5).le (ρ i₀)).start_mem_support), hye⟩
  exact C.proper_subset_bound hfree e34 e45 Q hL hw
    ((((hPstat.mono hQsub hS).union_right ((hPmid.mono_left hQsub).mono_right (B4 ▸ Subset.rfl))).union_right
      hQlast).union_right hQreserve)



/-- The endpoint-allowing separator condition for an advancing section
of the common decomposition. The two-rail attachment conclusion is the
structural input from the clean interval. All stationary bounds and
flanking branch sets are derived from the homogeneous rails. -/
theorem Homogeneous.no_small_section_cut [Finite V]
    {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous) (hn : 11 ≤ n)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hk : 2 ≤ k)
    {a b d : Fin (n + 1)} (hab : a < b) (hbd : b < d)
    (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    (J : SimpleGraph (Fin k)) (hJ : J.Connected) (j : Fin n)
    (hJadj : ∀ ⦃r s⦄, J.Adj r s →
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ r) (ρ s))
    (hclose : ∀ i r, D.BridgeAdjacent hab.le (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (htwo : ∀ C : D.SlabBridge hab.le, (∃ i, C.attaches (ρ i)) →
      ∃ i j : Fin k, i ≠ j ∧ ∀ r : Fin k, C.attaches (ρ r) → r = i ∨ r = j)
    (lo hi : Fin 4 → Fin (n + 1)) (hlen : ∀ i, lo i < hi i)
    (hgap : ∀ {i l : Fin 4}, i < l → hi i < lo l) (hend : hi 3 = a) :
    let R := D.asSectionRailBoundary hab.le ρ hρ (fun i => neq_of_not_stationary hD hab (hmoving i))
    ∀ Z : Set V, Z ⊆ R.vertices → Z.ncard ≤ 3 →
      ∀ C : (G.induce (R.vertices \ Z)).ConnectedComponent, ∃ v ∈ C.supp, v.val ∈ R.portals := by
  dsimp only
  intro Z hZ hZ3 C
  let B := D.asSectionBridgeBoundary hab.le ρ hρ hmoving
    (fun i => neq_of_not_stationary hD hab (hmoving i)) hclose htwo
  have hS : B.stationary.ncard ≤ 4 := by
    change (D.advancingSectionStationary hab.le ρ).ncard ≤ 4
    rw [D.advancingSectionStationary_eq_fine hab.le ρ hD hab j]
    exact hD.component_stationary_ncard_le_four hn hfree j ρ J hJ hmoving (fun _ _ h => hJadj h)
  obtain ⟨F⟩ := hD.section_flanks hab hbd ρ hρ hmoving J hJ j (fun _ _ h => hJadj h)
    lo hi hlen (fun h => hgap h) hend
  exact B.component_meets_portal hconn hfree hk hS F hZ hZ3 C

end RailDecomp

end Paper2
