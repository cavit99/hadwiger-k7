module

public import Paper2.PathRailShifts
public import Paper2.ReturnArms

/-! Shift the rail positions of disjoint paths in literal slabs of the
homogeneous path component. -/

@[expose] public section

namespace Paper2.PathRailShifts

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {p t q n : ℕ}
variable {D : RailDecomp G q (n + 1)}

/-- A smaller component window embeds in the same component of the
larger slab, including all touched off-rail bridge components. -/
theorem component_mono (rail : Fin t → Fin q)
    {a b u v : Fin (n + 1)} (hab : a ≤ b) (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) :
    D.advancingSectionVertices huv rail ⊆ D.advancingSectionVertices hab rail := by
  have off : D.slabOffRails huv ⊆ D.slabOffRails hab := by
    intro x hx
    refine ⟨D.cuts.slab_mono hau hvb hx.1, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have mem : x ∈ {x | x ∈ (D.route huv i).support} := by
      rw [← D.route_support_restrict hab huv hau hvb i]
      exact ⟨hi,hx.1⟩
    exact hx.2 (mem_iUnion.mpr ⟨i, mem⟩)
  let f := (G.induceHomOfLE off).toHom
  intro x hx
  rcases hx with h | h
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact D.rail_in_advancingSection hab rail i
      (D.route_support_mono hab huv hau hvb (rail i) hi)
  · obtain ⟨B, hB⟩ := mem_iUnion.mp h
    obtain ⟨⟨i, u, hu, z, hz, he⟩, v, hv, rfl⟩ := mem_iUnion.mp hB
    have mapped (w : D.slabOffRails huv) (hw : w ∈ B.supp) : f w ∈ (B.map f).supp := by
      change _ = B.map f
      rw [← ConnectedComponent.map_mk]
      exact congrArg (ConnectedComponent.map f) hw
    exact D.bridge_in_advancingSection hab rail
      ⟨i,u,D.route_support_mono hab huv hau hvb (rail i) hu,f z,mapped z hz,he⟩
      ⟨f v,mapped v hv,rfl⟩

/-- Keeping only a subset of the rail labels cannot introduce vertices
into the advancing section. The off-rail components use the same slab. -/
theorem component_labels_mono {r : ℕ} (rail : Fin t → Fin q) (other : Fin r → Fin q)
    {a b : Fin (n + 1)} (hab : a ≤ b) (h : range other ⊆ range rail) :
    D.advancingSectionVertices hab other ⊆ D.advancingSectionVertices hab rail := by
  rintro x (hx | hx)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := h (mem_range_self i)
    exact D.rail_in_advancingSection hab rail j (hj.symm ▸ hi)
  · obtain ⟨B,hB⟩ := mem_iUnion.mp hx
    obtain ⟨⟨i,hi⟩,hx⟩ := mem_iUnion.mp hB
    obtain ⟨j,hj⟩ := h (mem_range_self i)
    exact D.bridge_in_advancingSection hab rail ⟨j,hj.symm ▸ hi⟩ hx

/-- Each route touches an end portal only at its assigned endpoint. -/
structure Routing (D : RailDecomp G q (n + 1)) (rail : Fin t ↪ Fin q)
    (a b : Fin (n + 1)) (s d : Positions p t) where
  walk (i : Fin p) : G.Walk (D.contact a (rail (s i))) (D.contact b (rail (d i)))
  within (i : Fin p) : walkVertices (walk i) ⊆ D.cuts.slab a b \ D.stationaryVertices
  component (i : Fin p) (hab : a ≤ b) :
    walkVertices (walk i) ⊆ D.advancingSectionVertices hab rail
  onlyLeft (i : Fin p) : ∀ x ∈ walkVertices (walk i), x ∈ D.cuts.decomposition.portal a →
    x = D.contact a (rail (s i))
  onlyRight (i : Fin p) : ∀ x ∈ walkVertices (walk i), x ∈ D.cuts.decomposition.portal b →
    x = D.contact b (rail (d i))
  disjoint : Pairwise (fun i j => Disjoint (walkVertices (walk i)) (walkVertices (walk j)))

namespace Routing

variable {rail : Fin t ↪ Fin q} {a b c : Fin (n + 1)} {s d e : Positions p t}

theorem route_inside (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) {r : Fin q} (hr : ¬ D.Stationary r) :
    walkVertices (D.route hab r) ⊆ D.cuts.slab a b \ D.stationaryVertices :=
  fun _ hx => ⟨D.route_in_slab hab r hx, Set.disjoint_left.mp (D.route_avoids_stationary hab hr) hx⟩

private theorem portal_inside_slab_self (D : RailDecomp G q (n + 1)) (a : Fin (n + 1)) :
    D.cuts.decomposition.portal a ⊆ D.cuts.slab a a := by
  rw [D.cuts.decomposition_portal]
  exact fun _ h => ⟨h.2, h.1⟩

noncomputable def straight (hab : a ≤ b) (moving : ∀ i, ¬ D.Stationary (rail i)) :
    Routing D rail a b s s where
  walk i := D.route hab (rail (s i))
  within i := route_inside D hab (moving (s i))
  component i _ := D.rail_in_advancingSection hab rail (s i)
  onlyLeft _i x hx hp := D.contact_unique a _ x (D.route_support hab _ hx) hp
  onlyRight _i x hx hp := D.contact_unique b _ x (D.route_support hab _ hx) hp
  disjoint := fun _ _ hn => D.route_disjoint hab hab (fun h => hn (s.injective (rail.injective h)))

/-- Concatenate at a common portal. Earlier and later paths can share
that portal only at the contacts assigned to the same path. -/
noncomputable def append (hom : D.Homogeneous) (hab : a ≤ b) (hbc : b ≤ c)
    (W : Routing D rail a b s d) (U : Routing D rail b c d e) : Routing D rail a c s e where
  walk i := (W.walk i).append (U.walk i)
  within i := by
    intro x hx
    rcases ((W.walk i).mem_support_append_iff (U.walk i)).mp hx with hx | hx
    · obtain ⟨h,hn⟩ := W.within i hx
      exact ⟨D.cuts.slab_mono le_rfl hbc h, hn⟩
    · obtain ⟨h,hn⟩ := U.within i hx
      exact ⟨D.cuts.slab_mono hab le_rfl h, hn⟩
  component i hac := by
    intro x hx
    rcases ((W.walk i).mem_support_append_iff (U.walk i)).mp hx with hx | hx
    · exact component_mono rail hac hab le_rfl hbc (W.component i hab hx)
    · exact component_mono rail hac hbc hab le_rfl (U.component i hbc hx)
  onlyLeft i x hx hp := by
    rcases ((W.walk i).mem_support_append_iff (U.walk i)).mp hx with hx | hx
    · exact W.onlyLeft i x hx hp
    · rcases hab.eq_or_lt with rfl | hlt
      · have he := U.onlyLeft i x hx hp
        exact W.onlyLeft i x (he.symm ▸ (W.walk i).end_mem_support) hp
      · have hu := U.within i hx
        have dis := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := c) hlt
        exact (Set.disjoint_left.mp dis ⟨portal_inside_slab_self D a hp, hu.2⟩ hu).elim
  onlyRight i x hx hp := by
    rcases ((W.walk i).mem_support_append_iff (U.walk i)).mp hx with hw | hu
    · rcases hbc.eq_or_lt with rfl | hlt
      · have he := W.onlyRight i x hw hp
        exact U.onlyRight i x (he.symm ▸ (U.walk i).start_mem_support) hp
      · have hw := W.within i hw
        have dis := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := c) hlt
        exact (Set.disjoint_left.mp dis hw ⟨portal_inside_slab_self D c hp, hw.2⟩).elim
    · exact U.onlyRight i x hu hp
  disjoint := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have across {i j : Fin p} (hne : i ≠ j) (hi : x ∈ walkVertices (W.walk i))
        (hj : x ∈ walkVertices (U.walk j)) : False := by
      have hp : x ∈ D.cuts.decomposition.portal b :=
        D.cuts.decomposition_portal b ▸ ⟨(W.within i hi).1.2, (U.within j hj).1.1⟩
      exact hne (d.injective (rail.injective ((D.contact_injective b)
        ((W.onlyRight i x hi hp).symm.trans (U.onlyLeft j x hj hp)))))
    rcases ((W.walk i).mem_support_append_iff (U.walk i)).mp h₁ with h₁ | h₁ <;>
      rcases ((W.walk j).mem_support_append_iff (U.walk j)).mp h₂ with h₂ | h₂
    · exact Set.disjoint_left.mp (W.disjoint hne) h₁ h₂
    · exact across hne h₁ h₂
    · exact across hne.symm h₂ h₁
    · exact Set.disjoint_left.mp (U.disjoint hne) h₁ h₂

/-- Realise one shift in a slab with its transverse link in a strict
interior subslab. The shifted path owns both rail pieces, and all other
paths stay on their own rails. -/
theorem move (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (rail i))
    {u v : Fin (n + 1)} (hau : a < u) (huv : u < v) (hvb : v < b)
    (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent huv.le (rail i) (rail j))
    (move : Move s d) : Nonempty (Routing D rail a b s d) := by
  classical
  let hab : a ≤ b := hau.le.trans (huv.le.trans hvb.le)
  cases move with
  | stay => exact ⟨straight hab moving⟩
  | slide i next rest =>
    have adjacent' : D.BridgeAdjacent huv.le (rail (s i)) (rail (d i)) := by
      exact next.elim (adjacent _ _) (fun h => D.bridgeAdjacent_symm _ (adjacent _ _ h))
    obtain ⟨_, x, y, bridge, hpath, hx, hy, hwithin, hoff⟩ := adjacent'
    let left := D.route (hau.le.trans huv.le) (rail (s i))
    let right := D.route (huv.le.trans hvb.le) (rail (d i))
    have hxl : x ∈ left.support := D.route_support_mono _ _ hau.le le_rfl _ hx
    have hyr : y ∈ right.support := D.route_support_mono _ _ le_rfl hvb.le _ hy
    let L := left.takeUntil x hxl
    let R := right.dropUntil y hyr
    let W := (L.append bridge).append R
    have Lsub : walkVertices L ⊆ walkVertices left := fun _ h => left.support_takeUntil_subset_support hxl h
    have Rsub : walkVertices R ⊆ walkVertices right := fun _ h => right.support_dropUntil_subset_support hyr h
    have bridgeSub : walkVertices bridge ⊆ D.cuts.slab u v \ D.stationaryVertices := by
      intro z hz
      refine ⟨hwithin z hz, ?_⟩
      by_cases he₁ : z = x
      · exact he₁.symm ▸ Set.disjoint_left.mp
          (D.route_avoids_stationary huv.le (moving (s i))) hx
      · by_cases he₂ : z = y
        · exact he₂.symm ▸ Set.disjoint_left.mp
            (D.route_avoids_stationary huv.le (moving (d i))) hy
        · exact fun hs => D.portal_avoided_of_off_rails huv.le le_rfl huv.le
            (hoff z hz he₁ he₂) (D.stationaryVertices_in_portal u hs)
    have withinW : walkVertices W ⊆ D.cuts.slab a b \ D.stationaryVertices := by
      intro z hz
      rcases ((L.append bridge).mem_support_append_iff R).mp hz with hz | hz
      · rcases (L.mem_support_append_iff bridge).mp hz with hz | hz
        · obtain ⟨h,hn⟩ := route_inside D _ (moving (s i)) (Lsub hz)
          exact ⟨D.cuts.slab_mono le_rfl hvb.le h, hn⟩
        · obtain ⟨h,hn⟩ := bridgeSub hz
          exact ⟨D.cuts.slab_mono hau.le hvb.le h, hn⟩
      · obtain ⟨h,hn⟩ := route_inside D _ (moving (d i)) (Rsub hz)
        exact ⟨D.cuts.slab_mono hau.le le_rfl h, hn⟩
    have componentW : walkVertices W ⊆ D.advancingSectionVertices hab rail := by
      have bridgeCarrier : walkVertices bridge ⊆ D.advancingSectionVertices huv.le rail :=
        D.support_in_advancing_section rail huv.le bridge hpath (r := s i) (s := d i)
          hx hy (fun _ h => hwithin _ h) (fun _ hz hx hy hm => by
            obtain ⟨j,hj⟩ := mem_iUnion.mp hm
            exact hoff _ hz hx hy j hj)
      intro z hz
      rcases ((L.append bridge).mem_support_append_iff R).mp hz with hz | hz
      · rcases (L.mem_support_append_iff bridge).mp hz with hz | hz
        · exact D.rail_in_advancingSection hab rail (s i)
            (D.route_support_mono hab _ le_rfl hvb.le _ (Lsub hz))
        · exact component_mono rail hab huv.le hau.le hvb.le (bridgeCarrier hz)
      · exact D.rail_in_advancingSection hab rail (d i)
          (D.route_support_mono hab _ hau.le le_rfl _ (Rsub hz))
    have leftW : ∀ z ∈ walkVertices W, z ∈ D.cuts.decomposition.portal a →
        z = D.contact a (rail (s i)) := by
      intro z hz hp
      rcases ((L.append bridge).mem_support_append_iff R).mp hz with hz | hz
      · rcases (L.mem_support_append_iff bridge).mp hz with hz | hz
        · exact D.contact_unique a _ z (D.route_support _ _ (Lsub hz)) hp
        · have hs := bridgeSub hz
          have dis := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := v) hau
          exact (Set.disjoint_left.mp dis ⟨portal_inside_slab_self D a hp, hs.2⟩ hs).elim
      · have hr := route_inside D _ (moving (d i)) (Rsub hz)
        have dis := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := b) hau
        exact (Set.disjoint_left.mp dis ⟨portal_inside_slab_self D a hp, hr.2⟩ hr).elim
    have rightW : ∀ z ∈ walkVertices W, z ∈ D.cuts.decomposition.portal b →
        z = D.contact b (rail (d i)) := by
      intro z hz hp
      rcases ((L.append bridge).mem_support_append_iff R).mp hz with hz | hz
      · rcases (L.mem_support_append_iff bridge).mp hz with hz | hz
        · have hl := route_inside D _ (moving (s i)) (Lsub hz)
          have dis := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := b) hvb
          exact (Set.disjoint_left.mp dis hl ⟨portal_inside_slab_self D b hp, hl.2⟩).elim
        · have hs := bridgeSub hz
          have dis := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := u) (d := b) hvb
          exact (Set.disjoint_left.mp dis hs ⟨portal_inside_slab_self D b hp, hs.2⟩).elim
      · exact D.contact_unique b _ z (D.route_support _ _ (Rsub hz)) hp
    have avoidRest (j : Fin p) (hj : j ≠ i) :
        Disjoint (walkVertices W) (walkVertices (D.route hab (rail (s j)))) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      have ne₁ : rail (s i) ≠ rail (s j) := fun h => hj (s.injective (rail.injective h)).symm
      have ne₂ : rail (d i) ≠ rail (s j) := fun h =>
        hj (d.injective ((rail.injective h).trans (rest j hj).symm)).symm
      rcases ((L.append bridge).mem_support_append_iff R).mp hz with hz | hz
      · rcases (L.mem_support_append_iff bridge).mp hz with hz | hz
        · exact Set.disjoint_left.mp (D.route_disjoint _ _ ne₁) (Lsub hz) hz'
        · by_cases he₁ : z = x
          · exact Set.disjoint_left.mp (D.route_disjoint _ _ ne₁) (he₁.symm ▸ hx) hz'
          · by_cases he₂ : z = y
            · exact Set.disjoint_left.mp (D.route_disjoint _ _ ne₂) (he₂.symm ▸ hy) hz'
            · have hr : z ∈ (D.route huv.le (rail (s j))).support := by
                change z ∈ {x | x ∈ (D.route huv.le (rail (s j))).support}
                rw [← D.route_support_restrict hab huv.le hau.le hvb.le (rail (s j))]
                exact ⟨hz',hwithin z hz⟩
              exact hoff z hz he₁ he₂ _ hr
      · exact Set.disjoint_left.mp (D.route_disjoint _ _ ne₂) (Rsub hz) hz'
    let w (j : Fin p) : G.Walk (D.contact a (rail (s j))) (D.contact b (rail (d j))) :=
      if h : j = i then W.copy
        (congrArg (D.contact a ∘ rail ∘ s) h.symm) (congrArg (D.contact b ∘ rail ∘ d) h.symm)
      else (D.route hab (rail (s j))).copy rfl (congrArg (D.contact b ∘ rail) (rest j h).symm)
    have wi : walkVertices (w i) = walkVertices W := by
      unfold walkVertices w
      rw [dite_eq_left rfl, Walk.support_copy]
    have wr (j : Fin p) (hj : j ≠ i) : walkVertices (w j) =
        walkVertices (D.route hab (rail (s j))) := by
      unfold walkVertices w
      rw [dite_eq_right hj, Walk.support_copy]
    refine ⟨⟨w, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j = i
      · subst j; rw [wi]; exact withinW
      · rw [wr j h]; exact route_inside D hab (moving (s j))
    · intro j _
      by_cases h : j = i
      · subst j; rw [wi]; exact componentW
      · rw [wr j h]; exact D.rail_in_advancingSection hab rail (s j)
    · intro j z hz hp
      by_cases h : j = i
      · subst j; exact leftW z (wi ▸ hz) hp
      · have hw : z ∈ walkVertices (D.route hab (rail (s j))) := wr j h ▸ hz
        exact D.contact_unique a _ z (D.route_support hab _ hw) hp
    · intro j z hz hp
      by_cases h : j = i
      · subst j; exact rightW z (wi ▸ hz) hp
      · rw [rest j h]
        have hw : z ∈ walkVertices (D.route hab (rail (s j))) := wr j h ▸ hz
        exact D.contact_unique b _ z (D.route_support hab _ hw) hp
    · intro j k hne
      by_cases h : j = i
      · subst j; rw [wi, wr k hne.symm]; exact avoidRest k hne.symm
      · by_cases hk : k = i
        · subst k; rw [wi, wr j h]; exact (avoidRest j h).symm
        · rw [wr j h, wr k hk]
          exact D.route_disjoint _ _ (fun h => hne (s.injective (rail.injective h)))

end Routing

/-- Execute an ordered list of shifts in consecutive slabs. Each
transverse bridge has its own strict interior subslab. -/
theorem Route.realize {rail : Fin t ↪ Fin q} {m : ℕ} {s d : Positions p t}
    (R : Route m s d) (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (rail i))
    (cuts : Fin (m + 1) → Fin (n + 1)) (mono : StrictMono cuts)
    (middle : ∀ k : Fin m, ∃ (u v : Fin (n + 1))
      (_ : cuts k.castSucc < u) (huv : u < v) (_ : v < cuts k.succ),
        ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent huv.le (rail i) (rail j)) :
    Nonempty (Routing D rail (cuts 0) (cuts (Fin.last m)) s d) := by
  induction R with
  | nil s => exact ⟨Routing.straight le_rfl moving⟩
  | @step m s d e first rest ih =>
    obtain ⟨u,v,hu,huv,hv,h⟩ := middle 0
    obtain ⟨first⟩ := Routing.move hom moving hu huv hv h first
    let later (i : Fin (m + 1)) := cuts i.succ
    have later_mono : StrictMono later := fun _ _ h => mono (Fin.succ_lt_succ_iff.mpr h)
    have later_middle (i : Fin m) : ∃ (u v : Fin (n + 1))
        (_ : later i.castSucc < u) (huv : u < v) (_ : v < later i.succ),
        ∀ j k, j.val + 1 = k.val → D.BridgeAdjacent huv.le (rail j) (rail k) := by
      exact middle i.succ
    obtain ⟨last⟩ := ih later later_mono later_middle
    have a₀ : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 1 + 1)) := Fin.ext (by simp)
    have a₁ : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    have hfirst := mono.monotone (show (0 : Fin (m + 1)).castSucc ≤ (0 : Fin (m + 1)).succ
      from Fin.castSucc_lt_succ.le)
    have hlast := mono.monotone (Fin.le_last ((0 : Fin (m + 1)).succ))
    have last' : Routing D rail (cuts (0 : Fin (m + 1)).succ) (cuts (Fin.last (m + 1))) d e := by
      simpa only [later, a₁] using last
    rw [← a₀]
    exact ⟨first.append hom hfirst hlast last'⟩

/-- Any increasing placements at opposite ends of a collar on a true
path component are linked by literal disjoint routes. At most
`2t²` locations are used, each with three consecutive fine sections. -/
theorem route_collar {rail : Fin t ↪ Fin q} {a b : Fin (n + 1)} {s d : Positions p t}
    (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (rail i)) (ht : p ≤ t)
    (length : a.val + 6 * t ^ 2 ≤ b.val) (reference : Fin n)
    (adjacent : ∀ i j, i.val + 1 = j.val →
      D.BridgeAdjacent reference.castSucc_le_succ (rail i) (rail j)) :
    Nonempty (Routing D rail a b s d) := by
  let m := 2 * t ^ 2
  have space : a.val + 3 * m ≤ b.val := by
    simpa only [m, ← Nat.mul_assoc] using length
  let cuts (k : Fin (m + 1)) : Fin (n + 1) := ⟨a.val + 3 * k.val, by
    have hk := k.isLt
    have hb := b.isLt
    omega⟩
  have mono : StrictMono cuts := by
    intro i j h
    change a.val + 3 * i.val < a.val + 3 * j.val
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide)) _
  have middle (k : Fin m) : ∃ (u v : Fin (n + 1))
      (_ : cuts k.castSucc < u) (huv : u < v) (_ : v < cuts k.succ),
      ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent huv.le (rail i) (rail j) := by
    let sec : Fin n := ⟨a.val + 3 * k.val + 1, by
      have hk := k.isLt
      have hb := b.isLt
      omega⟩
    refine ⟨sec.castSucc, sec.succ, ?_, sec.castSucc_lt_succ, ?_, ?_⟩
    · change a.val + 3 * k.val < a.val + 3 * k.val + 1
      omega
    · change a.val + 3 * k.val + 1 + 1 < a.val + 3 * (k.val + 1)
      omega
    · intro i j hij
      exact (hom.bridgeAdjacent reference sec (rail i) (rail j)).mp (adjacent i j hij)
  obtain ⟨R⟩ := (route_bound ht s d).realize hom moving cuts mono middle
  have start : cuts 0 = a := Fin.ext (by simp [cuts])
  have finish : cuts (Fin.last m) ≤ b := space
  have start_le : a ≤ cuts (Fin.last m) := start ▸ mono.monotone (Fin.zero_le _)
  exact ⟨(start ▸ R).append hom start_le finish (Routing.straight finish moving)⟩

end Paper2.PathRailShifts
