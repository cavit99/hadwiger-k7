module

public import Paper2.PathFanDrawing
public import Paper2.GroupedIntervalDrawing

/-! Literal common-neighbour marks on clean grouped path sections. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ} {D : RailDecomp G q (n + 1)}

/-- Advancing contacts count enough actual host vertices in a block,
even if one only uses a single rail. -/
theorem Homogeneous.advancingSection_ncard_ge_length [Finite V] (hD : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a ≤ b) (ρ : Fin t → Fin q) (r : Fin t)
    (hmoving : ¬ D.Stationary (ρ r)) :
    b.val - a.val + 1 ≤ (D.advancingSectionVertices hab ρ).ncard := by
  let e (i : Fin (b.val - a.val + 1)) : Fin (n + 1) :=
    ⟨a.val + i.val, by have := i.isLt; have := b.isLt; change a.val ≤ b.val at hab; omega⟩
  have he (i : Fin (b.val - a.val + 1)) : a ≤ e i ∧ e i ≤ b := by
    have hi := i.isLt
    change a.val ≤ b.val at hab
    change a.val ≤ a.val + i.val ∧ a.val + i.val ≤ b.val
    omega
  let c (i : Fin (b.val - a.val + 1)) : V := D.contact (e i) (ρ r)
  have hci : Function.Injective c := by
    intro i j h
    have hel : StrictMono e := fun _ _ h => Nat.add_lt_add_left h _
    rcases lt_trichotomy i j with hlt | h | hgt
    · exact (neq_of_not_stationary hD (hel hlt) hmoving h).elim
    · exact h
    · exact (neq_of_not_stationary hD (hel hgt) hmoving h.symm).elim
  have hsub : range c ⊆ D.advancingSectionVertices hab ρ := by
    rintro x ⟨i, rfl⟩
    exact D.rail_in_advancingSection hab ρ r (D.contact_mem_route (he i).1 (he i).2 (ρ r))
  rw [← Nat.card_fin (b.val - a.val + 1), ← Set.ncard_range_of_injective hci]
  exact ncard_le_ncard hsub

/-- A retained off-rail bridge of the actual section touches two rails
by stability of the selected linkage. -/
theorem SlabBridge.exists_two_attachments {a b : Fin (n + 1)} {hab : a ≤ b}
    (ρ : Fin t → Fin q) (hρ : Function.Injective ρ)
    (hmove : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hstable : (D.asSectionRailBoundary hab ρ hρ hmove).inducedLinkage.StableBridges)
    (C : D.SlabBridge hab) (hC : ∃ i, C.attaches (ρ i)) :
    ∃ i j : Fin t, i ≠ j ∧ C.attaches (ρ i) ∧ C.attaches (ρ j) := by
  classical
  let R := D.asSectionRailBoundary hab ρ hρ hmove
  have hcar (x : C.supp) : x.val.val ∈ R.vertices :=
    D.bridge_in_advancingSection hab ρ hC ⟨x.val, x.property, rfl⟩
  let f (x : C.supp) : R.vertices := ⟨x.val.val, hcar x⟩
  let X := range f
  have hl (x : R.vertices) (hx : x ∉ R.inducedLinkage.vertices) :
      x.val ∈ D.slabOffRails hab := by
    refine ⟨D.advancingSectionVertices_within hab ρ x.property, ?_⟩
    intro hr
    obtain ⟨r, hr⟩ := D.rail_mem_of_advancingSection hab ρ x.property hr
    exact hx ((R.induced_vertices_iff x).mpr (mem_iUnion.mpr ⟨r, hr⟩))
  have hcomp : ComponentOn (G.induce R.vertices) R.inducedLinkage.verticesᶜ X := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨y, rfl⟩ h
      obtain ⟨r, hr⟩ := mem_iUnion.mp ((R.induced_vertices_iff (f y)).mp h)
      exact y.val.property.2 (mem_iUnion.mpr ⟨ρ r, hr⟩)
    · let incl : C.toSimpleGraph →g (G.induce R.vertices).induce X :=
        ⟨fun x => ⟨f x, ⟨x, rfl⟩⟩, fun h => h⟩
      apply C.connected_toSimpleGraph.map incl
      rintro ⟨x, y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro _ x ⟨y, rfl⟩ hx he
      let x' : D.slabOffRails hab := ⟨x.val, hl x hx⟩
      have hx' : x' ∈ C.supp := C.mem_supp_of_adj_mem_supp y.property he
      exact ⟨⟨x', hx'⟩, Subtype.ext rfl⟩
  let B : R.inducedLinkage.Bridge := .component X hcomp
  obtain ⟨i, hi⟩ := hC
  have hn : B.attachments.Nonempty := by
    obtain ⟨x, hx, y, hy, he⟩ := hi
    let x' : R.vertices := ⟨x, R.within i hx⟩
    exact ⟨x', ⟨f ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, he⟩,
      R.inducedLinkage.rail_subset i ((R.induced_rail_iff i x').mpr hx)⟩
  obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp (hstable i B hn)
  obtain ⟨⟨u, ⟨v, rfl⟩, huv⟩, hrail⟩ := hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp ((R.induced_vertices_iff x).mp hrail)
  have hij : i ≠ j := by
    rintro rfl
    exact hnx ((R.induced_rail_iff _ _).mpr hj)
  exact ⟨i, j, hij, hi, x.val, hj, v.val, v.property, huv⟩


/-- Label distinct members of a stationary neighbourhood by the actual
stationary rails carrying them. -/
theorem stationary_neighbour_labels [Finite V] {x : V} {S : Set V} (hS : S ⊆ D.stationaryVertices)
    {r : ℕ} (hcard : r ≤ (G.neighborSet x ∩ S).ncard) :
    ∃ l : Fin r ↪ Fin q, (∀ i, D.Stationary (l i)) ∧ ∀ i, G.Adj x (D.contact 0 (l i)) := by
  classical
  let T := G.neighborSet x ∩ S
  let := Fintype.ofFinite T
  have hc : Fintype.card (Fin r) ≤ Fintype.card T := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hs (v : T) : ∃ i : Fin q, D.Stationary i ∧ D.contact 0 i = v.val := hS v.property.2
  let l (v : T) : Fin q := (hs v).choose
  have hi : Function.Injective l := by
    intro u v h
    exact Subtype.ext ((hs u).choose_spec.2.symm.trans ((congrArg (D.contact 0) h).trans (hs v).choose_spec.2))
  exact ⟨e.trans ⟨l, hi⟩, fun i => (hs (e i)).choose_spec.1, fun i =>
    (hs (e i)).choose_spec.2.symm ▸ (e i).property.1⟩

end RailDecomp

namespace PathBlockMark

open RailDecomp SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a < b)
variable (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t)

/-- A mark records an actual common neighbour and the location needed
to turn it into a rung or an extreme-side contact. -/
def realized (M : PathBlockMark t q) : Prop :=
  ∃ x ∈ D.advancingSectionVertices hab.le ρ,
    x ∉ range (D.contact a ∘ ρ) ∪ range (D.contact b ∘ ρ) ∧
    match M with
    | .inl (tag, i, u, v) =>
      u ≠ v ∧ D.Stationary u ∧ D.Stationary v ∧ G.Adj x (D.contact 0 u) ∧ G.Adj x (D.contact 0 v) ∧
      if tag.val = 0 then x ∈ walkVertices (D.route hab.le (ρ i)) ∧ ∀ s, i ≠ sideRail ht s
      else ∃ j, railLinearNext i j ∧ ∃ C : D.SlabBridge hab.le,
        x ∈ Subtype.val '' C.supp ∧ C.attaches (ρ i) ∧ C.attaches (ρ j)
    | .inr (s, u, v, w) =>
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ D.Stationary u ∧ D.Stationary v ∧ D.Stationary w ∧
      G.Adj x (D.contact 0 u) ∧ G.Adj x (D.contact 0 v) ∧ G.Adj x (D.contact 0 w) ∧
      x ∈ walkVertices (D.route hab.le (ρ (sideRail ht s)))

/-- Obtain one of the paper's actual stationary pair/triple marks in
a drawn path block of the prescribed length. -/
theorem exists_mark_of_disc [Finite V] (input : KNTWbdtw_7_3) (hconn : IsSevenConnected G)
    (hD : D.Homogeneous) (hmoving : ∀ r, ¬ D.Stationary (ρ r))
    (hclose : ∀ i r, D.BridgeAdjacent hab.le (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (hordered : ∀ i j, D.BridgeAdjacent hab.le (ρ i) (ρ j) → railLinearNext i j ∨ railLinearNext j i)
    (hstable : (D.movingLinkage hab).StableBridges)
    (hlen : pathBlockLength t ≤ b.val - a.val)
    (disk : (hD.boundary ρ ρ.injective hmoving hab).DiscDrawing) :
    ∃ M : PathBlockMark t q, realized D hab ρ ht M := by
  let R := hD.boundary ρ ρ.injective hmoving hab
  let S := D.advancingSectionStationary hab.le ρ
  let r₀ : Fin t := ⟨0, by omega⟩
  have hsize := hD.advancingSection_ncard_ge_length hab.le ρ r₀ (hmoving r₀)
  have hlarge : (2 * t + 2) ^ 2 + 3 * (2 * t + 2) < 2 * (R.vertices.ncard + 2) + 2 := by
    change b.val - a.val + 1 ≤ R.vertices.ncard at hsize
    unfold pathBlockLength at hlen
    omega
  have hcl {x y : V} (hx : x ∈ R.vertices) (hp : x ∉ R.portals) (he : G.Adj x y) :
      y ∈ R.vertices ∪ S :=
    D.advancingSection_closed hab.le ρ ρ.injective (fun i => neq_of_not_stationary hD hab (hmoving i))
      hclose hx hp he
  have hS : S ⊆ D.stationaryVertices := D.advancingSectionStationary_subset _ ρ
  obtain ⟨x, hx, hp, h⟩ := mark_from_disc_block ht input hconn S
    (fun {_ _} hx hp he => hcl hx hp he) disk hlarge
  rcases h with ⟨hoff, hc⟩ | ⟨s, hs, hc⟩
  · obtain ⟨p, hp₁, hp₂⟩ := D.stationary_neighbour_labels hS hc
    have hne : p 0 ≠ p 1 := p.injective.ne (by decide)
    by_cases hr : x ∈ D.slabRails hab.le
    · obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab.le ρ hx hr
      refine ⟨.inl (0, i, p 0, p 1), x, hx, hp, hne, hp₁ 0, hp₁ 1, hp₂ 0, hp₂ 1, ?_⟩
      simp only [Fin.val_zero, ite_true]
      exact ⟨hi, fun s h => hoff s (h ▸ hi)⟩
    · have hcar : x ∈ D.advancingSectionVertices hab.le ρ := hx
      rcases hcar with hs | hs
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hs
        exact (hr (mem_iUnion.mpr ⟨ρ i, hi⟩)).elim
      · obtain ⟨C, hC⟩ := mem_iUnion.mp hs
        obtain ⟨hC, hxC⟩ := mem_iUnion.mp hC
        have hstab := hD.section_stable hab ρ ρ.injective hmoving hclose hstable
        obtain ⟨i, j, hij, hi, hj⟩ := C.exists_two_attachments ρ ρ.injective _ hstab hC
        have hadj := C.bridgeAdjacent hi hj (ρ.injective.ne hij)
        have mk (r s : Fin t) (hnext : railLinearNext r s)
            (hr : C.attaches (ρ r)) (hs : C.attaches (ρ s)) :
            realized D hab ρ ht (.inl (1, r, p 0, p 1)) := by
          refine ⟨x, hx, hp, hne, hp₁ 0, hp₁ 1, hp₂ 0, hp₂ 1, ?_⟩
          rw [ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
          exact ⟨s, hnext, C, hxC, hr, hs⟩
        rcases hordered i j hadj with h | h
        · exact ⟨_, mk i j h hi hj⟩
        · exact ⟨_, mk j i h hj hi⟩
  · obtain ⟨p, hp₁, hp₂⟩ := D.stationary_neighbour_labels hS hc
    exact ⟨.inr (s, p 0, p 1, p 2), x, hx, hp, p.injective.ne (by decide),
      p.injective.ne (by decide), p.injective.ne (by decide),
      hp₁ 0, hp₁ 1, hp₁ 2, hp₂ 0, hp₂ 1, hp₂ 2, hs⟩

end PathBlockMark


namespace GroupedRailSections

open SectionRailBoundary

variable {V : Type} [Finite V] {G : SimpleGraph V} {q n m g t w : ℕ}
variable (D : GroupedRailSections G q n m g)

private theorem path_connected (ht : 0 < t) (J : SimpleGraph (Fin t))
    (next : ∀ i j, railLinearNext i j → J.Adj i j) : J.Connected := by
  let u : Fin t := ⟨0, ht⟩
  have reach (k : ℕ) (hk : k < t) : J.Reachable u ⟨k, hk⟩ := by
    induction k with
    | zero => exact Reachable.rfl
    | succ k ih =>
      have h : k < t := by omega
      exact (ih h).trans ((next ⟨k, h⟩ ⟨k + 1, hk⟩ rfl).reachable)
  exact (connected_iff_exists_forall_reachable (G := J)).mpr ⟨u, fun v => reach v.val v.isLt⟩

/-- The degree-five block and pigeonhole arguments yield the same
literal mark in many well-separated portions of the actual grouped rails. -/
theorem repeated_path_mark
    (disc : KNTWbdtw_2_3) (cylinder : KNTWbdtw_2_4) (degree : KNTWbdtw_7_3)
    (hn : 11 ≤ n) (hg : 7 ≤ g) (hq : q ≤ w) (htw : t ≤ w)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (ht : 2 ≤ t)
    (start : ℕ) (hfit : start + cleanSectionCount w ≤ m)
    (ρ : Fin t ↪ Fin q) (hmoving : ∀ r, ¬ D.fine.Stationary (ρ r)) (j : Fin n)
    (J : SimpleGraph (Fin t))
    (hpath : ∀ r s, J.Adj r s ↔ railLinearNext r s ∨ railLinearNext s r)
    (hedges : ∀ r s, J.Adj r s ↔ D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) (ρ s))
    (hclose : ∀ r s, D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) s →
      s ∈ range ρ ∨ D.fine.Stationary s)
    (htwo : ∀ i : Fin m, start ≤ i.val → i.val < start + cleanSectionCount w →
      ∀ C : D.grouped.SlabBridge i.castSucc_le_succ, (∃ r, C.attaches (ρ r)) →
        ∃ r s : Fin t, r ≠ s ∧ ∀ v : Fin t, C.attaches (ρ v) → v = r ∨ v = s)
    (hnTwist : ∀ (i : Fin m), start ≤ i.val → i.val < start + cleanSectionCount w →
      ¬ (D.homogeneous.boundary ρ ρ.injective hmoving (D.increasing i.castSucc_lt_succ)).HasTwist railLinearNext)
    (hnTunnel : ∀ (i : Fin m), start ≤ i.val → i.val < start + cleanSectionCount w →
      ¬ (D.homogeneous.boundary ρ ρ.injective hmoving (D.increasing i.castSucc_lt_succ)).HasTunnel railLinearNext) :
    ∃ (lo hi : Fin (pathBlockCount w) → Fin (m + 1))
      (active : Finset (Fin (pathBlockCount w))) (M : PathBlockMark t q),
      pathBlockFrequency w < active.card ∧
      (∀ i, start + 1 + sectionGroupSize w ≤ (lo i).val ∧
        (hi i).val + sectionGroupSize w + 1 ≤ start + cleanSectionCount w) ∧
      (∀ i, (hi i).val = (lo i).val + pathBlockLength t) ∧
      (∀ ⦃i j⦄, i < j → (hi i).val + pathBlockLength t ≤ (lo j).val) ∧
      (∀ i ∈ active, ∀ h : lo i < hi i, PathBlockMark.realized D.grouped h ρ ht M) := by
  classical
  let L := cleanSectionCount w
  let e := pathBlockLength t
  have hL : 2 ≤ L := by
    unfold L cleanSectionCount
    have hbase : 2 ≤ 10 ^ 9 * (w + 2) ^ 8 := (by decide : 2 ≤ 10 ^ 9).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    exact hbase.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨a, b, hcap, hlen, hgap⟩ := spaced_pathBlocks htw (n := L - 2) le_rfl
  let shift (p : Fin (L - 2 + 1)) : Fin (m + 1) :=
    ⟨start + 1 + p.val, by have := p.isLt; omega⟩
  let lo := shift ∘ a
  let hi := shift ∘ b
  have bounds (i : Fin (pathBlockCount w)) :
      start + 1 + sectionGroupSize w ≤ (lo i).val ∧
        (hi i).val + sectionGroupSize w + 1 ≤ start + cleanSectionCount w := by
    obtain ⟨hl, hr⟩ := hcap i
    change (b i).val + sectionGroupSize w ≤ L - 2 at hr
    change start + 1 + sectionGroupSize w ≤ start + 1 + (a i).val ∧
      start + 1 + (b i).val + sectionGroupSize w + 1 ≤ start + L
    omega
  have width (i : Fin (pathBlockCount w)) : (hi i).val = (lo i).val + e := by
    change start + 1 + (b i).val = start + 1 + (a i).val + e
    exact congrArg (fun x => start + 1 + x) (hlen i) |>.trans ((Nat.add_assoc _ _ _).symm)
  have positive (i : Fin (pathBlockCount w)) : lo i < hi i := by
    have hs := width i
    have he : 0 < e := by unfold e pathBlockLength; omega
    change (lo i).val < (hi i).val
    omega
  have marks (i : Fin (pathBlockCount w)) :
      ∃ M : PathBlockMark t q, PathBlockMark.realized D.grouped (positive i) ρ ht M := by
    let l : Fin (m + 1) := ⟨(lo i).val - 1, by have := (lo i).isLt; omega⟩
    let d : Fin (m + 1) := ⟨(hi i).val + 1, by have := (bounds i).2; omega⟩
    have hl : l < lo i := by have := (bounds i).1; change (lo i).val - 1 < (lo i).val; omega
    have hr : hi i < d := Nat.lt_succ_self _
    let hab := positive i
    have stable := D.grouped_stable hab
    have arrive {u v : Fin q} (h : D.grouped.BridgeAdjacent hab.le u v) :
        D.fine.BridgeAdjacent j.castSucc_le_succ u v := by
      obtain ⟨z, _, _, h⟩ := (D.fine.bridgeAdjacent_iff_exists_fine (D.increasing hab)).mp h
      exact (D.homogeneous.bridgeAdjacent z j u v).mp h
    have hcloseFine (r : Fin t) (s : Fin q) (h : D.grouped.BridgeAdjacent hab.le (ρ r) s) :
        s ∈ range ρ ∨ D.fine.Stationary s := hclose r s (arrive h)
    have hcloseGroup (r : Fin t) (s : Fin q) (h : D.grouped.BridgeAdjacent hab.le (ρ r) s) :
        s ∈ range ρ ∨ D.grouped.Stationary s :=
      (hcloseFine r s h).imp_right (fun hs z => (hs (D.cuts z)).trans (hs (D.cuts 0)).symm)
    have ordered (r s : Fin t) (h : D.grouped.BridgeAdjacent hab.le (ρ r) (ρ s)) :
        railLinearNext r s ∨ railLinearNext s r := (hpath r s).mp ((hedges r s).mpr (arrive h))
    have inside (k : Fin m) (h₁ : lo i ≤ k.castSucc) (h₂ : k.succ ≤ hi i) :
        start ≤ k.val ∧ k.val < start + cleanSectionCount w := by
      have hlo := (bounds i).1
      have hhi := (bounds i).2
      change (lo i).val ≤ k.val at h₁
      change k.val + 1 ≤ (hi i).val at h₂
      omega
    have drawing := D.draw_grouped_interval disc cylinder hn hg hconn hfree ht hl hab hr
      ρ ρ.injective hmoving J (path_connected (by omega) J (fun r s h => (hpath r s).mpr (Or.inl h))) j
      (fun {r s} h => (hedges r s).mp h) hcloseFine
      (fun k h₁ h₂ => htwo k (inside k h₁ h₂).1 (inside k h₁ h₂).2)
      (fun k h₁ h₂ => hnTwist k (inside k h₁ h₂).1 (inside k h₁ h₂).2)
    obtain ⟨E⟩ := drawing.1 ordered (fun k h₁ h₂ => hnTunnel k (inside k h₁ h₂).1 (inside k h₁ h₂).2)
    have hwidth : pathBlockLength t ≤ (hi i).val - (lo i).val := by have := width i; omega
    exact PathBlockMark.exists_mark_of_disc D.grouped hab ρ ht degree hconn D.grouped_homogeneous
      (fun r => D.grouped_moving hab (hmoving r)) hcloseGroup ordered stable hwidth E
  choose mark hmark using marks
  obtain ⟨M, hM⟩ := frequent_spaced_pathMark htw hq mark
  refine ⟨lo, hi, Finset.univ.filter (fun i => mark i = M), M, hM, bounds, width, ?_, ?_⟩
  · intro i j hij
    have h := hgap hij
    change start + 1 + (b i).val + e ≤ start + 1 + (a j).val
    omega
  · intro i hi h
    exact (Finset.mem_filter.mp hi).2 ▸ hmark i

end GroupedRailSections

end Paper2
