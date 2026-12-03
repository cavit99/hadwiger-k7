module

public import Paper2.BridgeNormalisation
public import Paper2.RailStationary

/-! Stitching rerouted rail segments with their fixed portal contacts. -/

@[expose] public section

namespace Paper2

open GraphMinor Set SimpleGraph

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

/-- Replacement walks in every section with their original portal ends. -/
structure SectionPaths (D : RailDecomp G q (n + 1)) where
  path : ∀ (j : Fin n) (r : Fin q), G.Walk (D.contact j.castSucc r) (D.contact j.succ r)
  isPath : ∀ j r, (path j r).IsPath
  inside : ∀ j r, walkVertices (path j r) ⊆ D.cuts.slab j.castSucc j.succ
  disjoint : ∀ j, Pairwise fun r s => Disjoint (walkVertices (path j r)) (walkVertices (path j s))

namespace SectionPaths

variable {D : RailDecomp G q (n + 1)} (P : D.SectionPaths)

private theorem portal_unique {j : Fin n} {k : Fin (n + 1)} (hk : k = j.castSucc ∨ k = j.succ)
    {r : Fin q} {x : V} (hx : x ∈ walkVertices (P.path j r))
    (hkx : x ∈ D.cuts.decomposition.portal k) : x = D.contact k r := by
  obtain ⟨s, hxs⟩ := D.covers_portal k x hkx
  have hsp : x ∈ walkVertices (P.path j s) := by
    rw [← hxs]
    rcases hk with rfl | rfl
    · exact (P.path j s).start_mem_support
    · exact (P.path j s).end_mem_support
  by_cases he : r = s
  · simpa [he] using hxs.symm
  · exact (Set.disjoint_left.mp (P.disjoint j he) hx hsp).elim

private theorem on_old_rail_if_on_portal {j : Fin n} {k : Fin (n + 1)} {r : Fin q} {x : V}
    (hx : x ∈ walkVertices (P.path j r)) (hp : x ∈ D.cuts.decomposition.portal k) :
    x ∈ (D.rail r).walk.support := by
  obtain h | h := le_or_gt k j.castSucc
  · have hx' : x ∈ D.cuts.decomposition.portal j.castSucc := by
      rw [D.cuts.decomposition_portal] at hp ⊢
      exact ⟨D.cuts.left_mono h hp.1, (P.inside j r hx).1⟩
    rw [P.portal_unique (Or.inl rfl) hx hx']
    exact (D.contact_mem j.castSucc r).1
  · have h' : j.succ ≤ k := by exact h
    have hx' : x ∈ D.cuts.decomposition.portal j.succ := by
      rw [D.cuts.decomposition_portal] at hp ⊢
      exact ⟨(P.inside j r hx).2, D.cuts.right_anti h' hp.2⟩
    rw [P.portal_unique (Or.inr rfl) hx hx']
    exact (D.contact_mem j.succ r).1

def initialWalk (r : Fin q) (k : Fin (n + 1)) : G.Walk (D.contact 0 r) (D.contact k r) :=
  Fin.induction Walk.nil (fun j rest => rest.append (P.path j r)) k

@[simp] theorem prefix_zero (r : Fin q) : P.initialWalk r 0 = Walk.nil := by
  simp [initialWalk]

@[simp] theorem prefix_succ (r : Fin q) (j : Fin n) :
    P.initialWalk r j.succ = (P.initialWalk r j.castSucc).append (P.path j r) := by
  simp [initialWalk]

private theorem prefix_witness (r : Fin q) (k : Fin (n + 1)) {x : V}
    (hx : x ∈ walkVertices (P.initialWalk r k)) :
    x = D.contact 0 r ∨ ∃ j : Fin n, j.succ ≤ k ∧ x ∈ walkVertices (P.path j r) := by
  induction k using Fin.induction with
  | zero =>
      left
      simpa [walkVertices] using hx
  | succ j ih =>
      change x ∈ (P.initialWalk r j.succ).support at hx
      rw [P.prefix_succ] at hx
      rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
      · rcases ih hx with h | ⟨i, hi, hp⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, hi.trans (Fin.castSucc_le_succ j), hp⟩
      · exact Or.inr ⟨j, le_rfl, hx⟩

private theorem prefix_on_left (r : Fin q) (k : Fin (n + 1)) :
    walkVertices (P.initialWalk r k) ⊆ D.cuts.left k := by
  intro x hx
  rcases P.prefix_witness r k hx with rfl | ⟨j, hj, hx⟩
  · have hp := (D.contact_mem 0 r).2
    rw [D.cuts.decomposition_portal] at hp
    exact D.cuts.left_mono (Fin.zero_le _) hp.1
  · exact D.cuts.left_mono hj (P.inside j r hx).2

theorem prefix_isPath (r : Fin q) (k : Fin (n + 1)) : (P.initialWalk r k).IsPath := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
      rw [P.prefix_succ, Walk.isPath_append]
      refine ⟨ih, (P.isPath j r).tail, ?_⟩
      intro x hx hy
      have hp : x ∈ D.cuts.decomposition.portal j.castSucc := by
        rw [D.cuts.decomposition_portal]
        exact ⟨P.prefix_on_left r j.castSucc hx, (P.inside j r
          (List.mem_of_mem_tail hy)).1⟩
      have he := P.portal_unique (Or.inl rfl) (List.mem_of_mem_tail hy) hp
      have hn := (P.isPath j r).support_nodup
      rw [← (P.path j r).cons_tail_support] at hn
      exact (List.nodup_cons.mp hn).1 (he ▸ hy)

theorem prefix_on_old_rail_if_on_portal
    (r : Fin q) (j k : Fin (n + 1)) {x : V}
    (hx : x ∈ walkVertices (P.initialWalk r j)) (hp : x ∈ D.cuts.decomposition.portal k) :
    x ∈ (D.rail r).walk.support := by
  rcases P.prefix_witness r j hx with rfl | ⟨i, _, hi⟩
  · exact (D.contact_mem 0 r).1
  · exact P.on_old_rail_if_on_portal hi hp

theorem prefix_disjoint {r s : Fin q} (hrs : r ≠ s) (k : Fin (n + 1)) :
    Disjoint (walkVertices (P.initialWalk r k)) (walkVertices (P.initialWalk s k)) := by
  induction k using Fin.induction with
  | zero =>
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      simp [walkVertices] at hx hy
      exact hrs (D.contact_injective 0 (hx.symm.trans hy))
  | succ j ih =>
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      change x ∈ (P.initialWalk r j.succ).support at hx
      change x ∈ (P.initialWalk s j.succ).support at hy
      rw [P.prefix_succ] at hx hy
      rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx <;>
        rcases (Walk.mem_support_append_iff _ _).mp hy with hy | hy
      · exact Set.disjoint_left.mp ih hx hy
      · have hp : x ∈ D.cuts.decomposition.portal j.castSucc := by
          rw [D.cuts.decomposition_portal]
          exact ⟨P.prefix_on_left r j.castSucc hx, (P.inside j s hy).1⟩
        exact Set.disjoint_left.mp (D.disjoint hrs)
          (P.prefix_on_old_rail_if_on_portal r j.castSucc j.castSucc hx hp)
          (P.on_old_rail_if_on_portal hy hp)
      · have hp : x ∈ D.cuts.decomposition.portal j.castSucc := by
          rw [D.cuts.decomposition_portal]
          exact ⟨P.prefix_on_left s j.castSucc hy, (P.inside j r hx).1⟩
        exact Set.disjoint_left.mp (D.disjoint hrs) (P.on_old_rail_if_on_portal hx hp)
          (P.prefix_on_old_rail_if_on_portal s j.castSucc j.castSucc hy hp)
      · exact Set.disjoint_left.mp (P.disjoint j hrs) hx hy

theorem prefix_factor (r : Fin q) {a b : Fin (n + 1)} (hab : a ≤ b) :
    ∃ p : G.Walk (D.contact a r) (D.contact b r), P.initialWalk r b = (P.initialWalk r a).append p := by
  induction b using Fin.induction with
  | zero =>
      have he : a = 0 := le_antisymm hab (Fin.zero_le _)
      subst a
      exact ⟨Walk.nil, by simp⟩
  | succ j ih =>
      by_cases he : a = j.succ
      · subst a
        exact ⟨Walk.nil, by simp⟩
      have ha : a ≤ j.castSucc := by
        have hb : a.val ≤ j.val + 1 := hab
        have hne : a.val ≠ j.val + 1 := fun he' => he (Fin.ext he')
        exact Nat.le_of_lt_succ (lt_of_le_of_ne hb hne)
      obtain ⟨p, hp⟩ := ih ha
      exact ⟨p.append (P.path j r), by rw [P.prefix_succ, hp, Walk.append_assoc]⟩

theorem prefix_length_mono (r : Fin q) : Monotone (fun k => (P.initialWalk r k).length) := by
  intro a b hab
  obtain ⟨p, hp⟩ := P.prefix_factor r hab
  change (P.initialWalk r a).length ≤ (P.initialWalk r b).length
  rw [hp, Walk.length_append]
  exact Nat.le_add_right _ _

theorem prefix_contact (r : Fin q) {a b : Fin (n + 1)} (hab : a ≤ b) :
    (P.initialWalk r b).getVert (P.initialWalk r a).length = D.contact a r := by
  obtain ⟨p, hp⟩ := P.prefix_factor r hab
  rw [hp, Walk.getVert_append']
  simp

private theorem prefix_position [DecidableEq V] (r : Fin q) {a b : Fin (n + 1)} (hab : a ≤ b) :
    (P.initialWalk r b).support.idxOf (D.contact a r) = (P.initialWalk r a).length := by
  have he := P.prefix_contact r hab
  have hm : D.contact a r ∈ (P.initialWalk r b).support := he ▸ (P.initialWalk r b).getVert_mem_support _
  have hl : (P.initialWalk r b).support.idxOf (D.contact a r) ≤ (P.initialWalk r b).length := by
    have := List.idxOf_lt_length_of_mem hm
    rw [Walk.length_support] at this
    omega
  exact (P.prefix_isPath r b).getVert_injOn hl (P.prefix_length_mono r hab)
    (((P.initialWalk r b).getVert_support_idxOf hm).trans he.symm)

/-- Replace every section path and concatenate at the original contacts. -/
def stitch : RailDecomp G q (n + 1) where
  cuts := D.cuts
  proper := D.proper
  first := D.cuts.decomposition.portal 0
  last := D.cuts.decomposition.portal (Fin.last n)
  rail r := {
    first := D.contact 0 r
    last := D.contact (Fin.last n) r
    walk := P.initialWalk r (Fin.last n)
    isPath := P.prefix_isPath r _
    first_mem := (D.contact_mem _ r).2
    last_mem := (D.contact_mem _ r).2 }
  disjoint _ _ h := P.prefix_disjoint h (Fin.last n)
  contact := D.contact
  contact_mem j r :=
    ⟨P.prefix_contact r (Fin.le_last j) ▸ (P.initialWalk r (Fin.last n)).getVert_mem_support _,
      (D.contact_mem j r).2⟩
  contact_unique j r x hx hp :=
    D.contact_unique j r x (P.prefix_on_old_rail_if_on_portal r (Fin.last n) j hx hp) hp
  covers_portal := D.covers_portal
  ordered := by
    intro _ r a b hab
    change (P.initialWalk r (Fin.last n)).support.idxOf (D.contact a r) ≤
      (P.initialWalk r (Fin.last n)).support.idxOf (D.contact b r)
    rw [P.prefix_position r (Fin.le_last a), P.prefix_position r (Fin.le_last b)]
    exact P.prefix_length_mono r hab


theorem stitch_position (r : Fin q) (j : Fin (n + 1)) :
    P.stitch.position r j = (P.initialWalk r j).length := by
  classical
  exact P.prefix_position r (Fin.le_last j)

theorem route_stitch (r : Fin q) (j : Fin n) :
    P.stitch.route (Fin.castSucc_le_succ j) r = P.path j r := by
  have shape : P.stitch.position r j.succ =
      P.stitch.position r j.castSucc + (P.path j r).length := by
    rw [P.stitch_position, P.stitch_position, P.prefix_succ, Walk.length_append]
  have hlength : (P.stitch.route (Fin.castSucc_le_succ j) r).length = (P.path j r).length := by
    rw [RailDecomp.route_length, shape]
    omega
  apply Walk.ext_getVert_le_length hlength
  intro k hk
  have he : k ≤ P.stitch.position r j.succ - P.stitch.position r j.castSucc := by
    rwa [← RailDecomp.route_length P.stitch (Fin.castSucc_le_succ j) r]
  rw [RailDecomp.route_getVert _ _ _ he]
  obtain ⟨tail, htail⟩ := P.prefix_factor r (Fin.le_last j.succ)
  change (P.initialWalk r (Fin.last n)).getVert (P.stitch.position r j.castSucc + k) =
    (P.path j r).getVert k
  have hwithin : (P.initialWalk r j.castSucc).length + k ≤ (P.initialWalk r j.succ).length := by
    rw [P.prefix_succ, Walk.length_append]
    omega
  rw [P.stitch_position, htail, Walk.getVert_append', ite_eq_left hwithin, P.prefix_succ,
    Walk.getVert_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]

end SectionPaths

/-- The moving rail indices, as determined by the portal contacts. -/
abbrev Moving (D : RailDecomp G q (n + 1)) :=
  {r : Fin q // ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r}

theorem not_moving_constant {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    {r : Fin q} (hr : ¬ ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r) :
    ∀ a b, D.contact a r = D.contact b r :=
  (h.stationary_or_advancing r).resolve_right hr

theorem moving_not_stationary (D : RailDecomp G q (n + 1)) (j : Fin n) (r : D.Moving) :
    ¬ D.Stationary r.val :=
  fun h => r.property j ((h j.castSucc).trans (h j.succ).symm)

theorem route_edges_in_section (D : RailDecomp G q (n + 1))
    {a b : Fin (n + 1)} (hab : a < b) (r : D.Moving) :
    (D.route hab.le r.val).edgeSet ⊆ (railSection G (D.cuts.slab a b \ D.stationaryVertices)).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
      have hu := (D.route hab.le r.val).fst_mem_support_of_mem_edges he
      have hv := (D.route hab.le r.val).snd_mem_support_of_mem_edges he
      exact ⟨⟨D.route_in_slab hab.le r.val hu,
        Set.disjoint_left.mp (D.route_avoids_stationary hab.le
          (D.moving_not_stationary ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩ r)) hu⟩,
        ⟨D.route_in_slab hab.le r.val hv, Set.disjoint_left.mp (D.route_avoids_stationary hab.le
          (D.moving_not_stationary ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩ r)) hv⟩,
        (D.route hab.le r.val).edges_subset_edgeSet he⟩

/-- The original moving segments in a slab after deleting the stationary
vertices. Its edge set consists of real edges of the host. -/
noncomputable def movingLinkage (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a < b) :
    RailLinkage (railSection G (D.cuts.slab a b \ D.stationaryVertices))
      (fun r : D.Moving => D.contact a r.val) (fun r : D.Moving => D.contact b r.val) where
  path r := (D.route hab.le r.val).transfer _ (fun e he => D.route_edges_in_section hab r he)
  isPath r := (D.route_isPath hab.le r.val).transfer _
  advances r := by
    intro he
    let j : Fin n := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    exact (D.advancing_iff_exists_fine hab.le r.val).2 ⟨j, le_rfl, hab, r.property j⟩ he
  disjoint r s hrs := by
    simpa [walkVertices] using D.route_disjoint hab.le hab.le (fun he => hrs (Subtype.ext he))

@[simp] theorem movingLinkage_rail (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a < b) (r : D.Moving) : (D.movingLinkage hab).rail r =
      walkVertices (D.route hab.le r.val) := by
  simp [movingLinkage, RailLinkage.rail, walkVertices]

@[simp] theorem movingLinkage_edgeSet (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a < b) (r : D.Moving) : ((D.movingLinkage hab).path r).edgeSet =
      (D.route hab.le r.val).edgeSet := by
  simp [movingLinkage]


theorem movingLinkage_exit {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    {a b : Fin (n + 1)} {u v : V}
    (hu : u ∈ D.cuts.slab a b \ D.stationaryVertices)
    (hp : u ∉ railPortals (fun r : D.Moving => D.contact a r.val)
      (fun r : D.Moving => D.contact b r.val)) (huv : G.Adj u v) :
    v ∈ D.cuts.slab a b := by
  have outside (k : Fin (n + 1)) (hk : k = a ∨ k = b) : u ∉ D.cuts.decomposition.portal k := by
    intro hk'
    obtain ⟨r, hr⟩ := D.covers_portal k u hk'
    by_cases hm : ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r
    · apply hp
      refine Set.mem_iUnion.mpr ⟨(⟨r, hm⟩ : D.Moving), ?_⟩
      rw [← hr]
      rcases hk with rfl | rfl <;> simp [railEnds]
    · exact hu.2 ⟨r, fun j => not_moving_constant h hm j 0, (not_moving_constant h hm k 0).symm.trans hr⟩
  exact D.cuts.slab_contains_neighbour hu.1 (outside a (Or.inl rfl))
    (outside b (Or.inr rfl)) huv

/-- Replace all moving segments by the chosen section linkages. Stationary
segments use just their original common vertex. -/
noncomputable def ofMovingLinkages {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    (R : ∀ j : Fin n, RailLinkage (railSection G (D.cuts.slab j.castSucc j.succ \ D.stationaryVertices))
      (fun r : D.Moving => D.contact j.castSucc r.val)
      (fun r : D.Moving => D.contact j.succ r.val)) : D.SectionPaths := by
  classical
  let move (r : Fin q) : Prop := ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r
  let P (j : Fin n) (r : Fin q) : G.Walk (D.contact j.castSucc r) (D.contact j.succ r) :=
    if m : move r then (R j).path ⟨r, m⟩ |>.mapLe (railSection_le _ _)
    else (Walk.nil : G.Walk (D.contact j.castSucc r) (D.contact j.castSucc r)).copy rfl
      (not_moving_constant h m j.castSucc j.succ)
  have hMoving (j : Fin n) (r : Fin q) (hr : move r) :
      walkVertices (P j r) = (R j).rail ⟨r, hr⟩ := by
    unfold P
    rw [dite_eq_left hr]
    simp [walkVertices, RailLinkage.rail]
  have hNot (j : Fin n) (r : Fin q) (hr : ¬ move r) :
      walkVertices (P j r) = {D.contact j.castSucc r} := by
    unfold P
    rw [dite_eq_right hr]
    ext x
    simp [walkVertices]
  have hStat (j : Fin (n + 1)) (r : Fin q) (hr : ¬ move r) :
      D.contact j r ∈ D.stationaryVertices :=
    ⟨r, fun k => not_moving_constant h hr k 0, (not_moving_constant h hr j 0).symm⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro j r
    by_cases hr : move r
    · unfold P
      rw [dite_eq_left hr]
      exact ((R j).isPath ⟨r, hr⟩).mapLe _
    · unfold P
      rw [dite_eq_right hr, Walk.isPath_copy]
      exact Walk.IsPath.nil
  · intro j r x hx
    by_cases hr : move r
    · rw [hMoving j r hr] at hx
      exact ((R j).rail_in_section ⟨r, hr⟩ hx).1
    · rw [hNot j r hr] at hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact D.cuts.portal_subset_slab le_rfl (Fin.castSucc_le_succ j) (D.contact_mem _ r).2
  · intro j r s hrs
    refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    by_cases hr : move r <;> by_cases hs : move s
    · rw [hMoving j r hr] at hx
      rw [hMoving j s hs] at hy
      exact Set.disjoint_left.mp ((R j).disjoint (fun he => hrs (congrArg Subtype.val he))) hx hy
    · rw [hMoving j r hr] at hx
      rw [hNot j s hs] at hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact ((R j).rail_in_section ⟨r, hr⟩ hx).2 (hStat _ _ hs)
    · rw [hNot j r hr] at hx
      rw [hMoving j s hs] at hy
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ((R j).rail_in_section ⟨s, hs⟩ hy).2 (hStat _ _ hr)
    · rw [hNot j r hr] at hx
      rw [hNot j s hs] at hy
      exact hrs (D.contact_injective j.castSucc
        ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)))

theorem ofMovingLinkages_path {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    (R : ∀ j : Fin n, RailLinkage (railSection G (D.cuts.slab j.castSucc j.succ \ D.stationaryVertices))
      (fun r : D.Moving => D.contact j.castSucc r.val)
      (fun r : D.Moving => D.contact j.succ r.val))
    (j : Fin n) (r : D.Moving) :
    (ofMovingLinkages h R).path j r.val = ((R j).path r).mapLe (railSection_le _ _) := by
  classical
  rcases r with ⟨r, hr⟩
  unfold ofMovingLinkages
  simp [hr]

theorem movingLinkage_stitch {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    (R : ∀ j : Fin n, RailLinkage (railSection G (D.cuts.slab j.castSucc j.succ \ D.stationaryVertices))
      (fun r : D.Moving => D.contact j.castSucc r.val)
      (fun r : D.Moving => D.contact j.succ r.val)) (j : Fin n) :
    ((ofMovingLinkages h R).stitch.movingLinkage j.castSucc_lt_succ) = R j := by
  classical
  apply RailLinkage.ext
  funext r
  apply Walk.ext_support
  unfold movingLinkage
  rw [Walk.support_transfer, SectionPaths.route_stitch]
  rw [ofMovingLinkages_path h R j (show D.Moving from r)]
  exact Walk.support_mapLe_eq_support _ _

/-- Apply the local bridge theorem in every section of a homogeneous
chain and stitch the resulting segments into disjoint rails. -/
theorem normalise (D : RailDecomp G q (n + 1)) [Finite V] (h : D.Homogeneous)
    (input : KNTWbdtw_2_1) (hG : IsSevenConnected G)
    (hTwo : ∀ r : D.Moving, ∃ s, r ≠ s)
    (hStationary : ∀ (j : Fin n) (r : D.Moving),
      ((D.movingLinkage j.castSucc_lt_succ).stationaryNeighbours G
        (D.cuts.slab j.castSucc j.succ) D.stationaryVertices r).ncard ≤ 4) :
    ∃ P : D.SectionPaths, ∀ j : Fin n,
      (P.stitch.movingLinkage j.castSucc_lt_succ).StableBridges := by
  classical
  have localNormalisation (j : Fin n) := (D.movingLinkage j.castSucc_lt_succ).normalise_section
    input hG hTwo (fun {_ _} => movingLinkage_exit h) (hStationary j)
  choose R hR using localNormalisation
  use ofMovingLinkages h R
  intro j
  rw [movingLinkage_stitch]
  exact hR j


/-- The local bridge formulation implies the corresponding recurrent-pair
record of the full rail family. -/
theorem stationaryBridge_of_movingLinkage {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    (j : Fin n) (r : D.Moving) {v : V}
    (hv : v ∈ (D.movingLinkage j.castSucc_lt_succ).stationaryNeighbours G
        (D.cuts.slab j.castSucc j.succ) D.stationaryVertices r) :
    ∃ s : Fin q, D.Stationary s ∧ D.contact 0 s = v ∧
      D.BridgeAdjacent (Fin.castSucc_le_succ j) r.val s := by
  let L := D.movingLinkage j.castSucc_lt_succ
  obtain ⟨⟨s, hs, rfl⟩, t, ht, p, hp, hP, hAway⟩ := hv
  have hrt : r.val ≠ s := fun he => D.moving_not_stationary j r (he ▸ hs)
  have hS : D.contact 0 s ∈ (D.route (Fin.castSucc_le_succ j) s).support := by
    change D.contact 0 s ∈ {x : V | x ∈ (D.route (Fin.castSucc_le_succ j) s).support}
    rw [D.stationary_route_support _ hs]
    simp
  refine ⟨s, hs, rfl, hrt, t, D.contact 0 s, p.reverse, hp.reverse,
    ?_, hS, ?_, ?_⟩
  · simpa [walkVertices] using ht
  · intro x hx
    exact hP (by simpa [Walk.support_reverse, walkVertices] using hx)
  · intro x hx hxt hxS k hxk
    have hxo := hAway x (by simpa [Walk.support_reverse, walkVertices] using hx) hxS hxt
    by_cases hm : ∀ l : Fin n, D.contact l.castSucc k ≠ D.contact l.succ k
    · apply hxo
      right
      apply L.rail_subset ⟨k, hm⟩
      change x ∈ (D.movingLinkage j.castSucc_lt_succ).rail ⟨k, hm⟩
      rw [movingLinkage_rail]
      exact hxk
    · apply hxo
      left
      have hs₀ : D.Stationary k := fun l => not_moving_constant h hm l 0
      have hxκ : x ∈ {z : V | z ∈ (D.route (Fin.castSucc_le_succ j) k).support} := hxk
      rw [D.stationary_route_support _ hs₀] at hxκ
      exact ⟨k, hs₀, (Set.mem_singleton_iff.1 hxκ).symm⟩


/-- Every fine rail edge remains on the rail obtained by taking a larger
interval of that same rail. -/
theorem route_edgeSet_mono (D : RailDecomp G q (n + 1)) {a b c d : Fin (n + 1)}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : a ≤ c) (hb : d ≤ b) (r : Fin q) :
    (D.route hcd r).edgeSet ⊆ (D.route hab r).edgeSet := by
  classical
  intro e he
  induction e using Sym2.ind with
  | h u v =>
      obtain ⟨k, hk, he⟩ := ((D.route hcd r).mk_mem_edges_iff_exists).mp he
      let off := D.position r c - D.position r a
      have ha' : D.position r a ≤ D.position r c := D.ordered r ha
      have hb' : D.position r d ≤ D.position r b := D.ordered r hb
      have hc' : D.position r c ≤ D.position r d := D.ordered r hcd
      rw [D.route_length] at hk
      have hk₀ : k ≤ D.position r d - D.position r c := by omega
      have hk₁ : k + 1 ≤ D.position r d - D.position r c := by omega
      have h₀ : off + k ≤ D.position r b - D.position r a := by dsimp [off]; omega
      have h₁ : off + k + 1 ≤ D.position r b - D.position r a := by dsimp [off]; omega
      have hShift₀ : D.position r a + (off + k) = D.position r c + k := by dsimp [off]; omega
      have hShift₁ : D.position r a + (off + k + 1) = D.position r c + (k + 1) := by
        dsimp [off]
        omega
      apply ((D.route hab r).mk_mem_edges_iff_exists).mpr
      refine ⟨off + k, by rw [D.route_length]; omega, ?_⟩
      rw [D.route_getVert hab r h₀, D.route_getVert hab r h₁, hShift₀, hShift₁]
      rwa [D.route_getVert hcd r hk₀, D.route_getVert hcd r hk₁] at he

private theorem railSection_nested {S T : Set V} (h : S ⊆ T) :
    railSection (railSection G T) S = railSection G S := by
  ext u v
  change u ∈ S ∧ v ∈ S ∧ (u ∈ T ∧ v ∈ T ∧ G.Adj u v) ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v
  exact ⟨fun ⟨hu, hv, _, _, huv⟩ => ⟨hu, hv, huv⟩, fun ⟨hu, hv, huv⟩ =>
    ⟨hu, hv, h hu, h hv, huv⟩⟩

private theorem cast_linkage_rail {A B : SimpleGraph V} {u v : ι → V}
    (h : A = B) (L : RailLinkage A u v) (r : ι) :
    (h ▸ L : RailLinkage B u v).rail r = L.rail r := by
  cases h
  rfl

private theorem cast_linkage_edgeSet {A B : SimpleGraph V} {u v : ι → V}
    (h : A = B) (L : RailLinkage A u v) (r : ι) :
    ((h ▸ L : RailLinkage B u v).path r).edgeSet = (L.path r).edgeSet := by
  cases h
  rfl

private theorem cast_linkage_stable_iff {A B : SimpleGraph V} {u v : ι → V}
    (h : A = B) (L : RailLinkage A u v) :
    (h ▸ L : RailLinkage B u v).StableBridges ↔ L.StableBridges := by
  cases h
  rfl

/-- Stability remains valid on every amalgamated slab with its actual
coarse moving paths. The classification is all that is needed from the
original homogenisation, since proper rerouting fixes the contacts. -/
theorem stableBridges_movingLinkage (D : RailDecomp G q (n + 1))
    (hClass : ∀ r : Fin q, D.Stationary r ∨ ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r)
    (hFine : ∀ j : Fin n, (D.movingLinkage j.castSucc_lt_succ).StableBridges)
    {a b : Fin (n + 1)} (hab : a < b) :
    (D.movingLinkage hab).StableBridges := by
  let L := D.movingLinkage hab
  let H := railSection G (D.cuts.slab a b \ D.stationaryVertices)
  let Part := {j : Fin n // a ≤ j.castSucc ∧ j.succ ≤ b}
  let area (j : Part) := D.cuts.slab j.val.castSucc j.val.succ \ D.stationaryVertices
  have sub (j : Part) : area j ⊆ D.cuts.slab a b \ D.stationaryVertices :=
    fun _ h => ⟨D.cuts.slab_mono j.2.1 j.2.2 h.1, h.2⟩
  have graphEq (j : Part) : railSection G (area j) = railSection H (area j) :=
    (railSection_nested (sub j)).symm
  let fine (j : Part) : RailLinkage (railSection H (area j))
      (fun r : D.Moving => D.contact j.val.castSucc r.val)
      (fun r : D.Moving => D.contact j.val.succ r.val) :=
    graphEq j ▸ D.movingLinkage j.val.castSucc_lt_succ
  have edgeCover ⦃u v : V⦄ (e : H.Adj u v) : ∃ j, u ∈ area j ∧ v ∈ area j := by
    obtain ⟨j, hja, hjb, hu, hv⟩ := D.cuts.edge_in_fine_slab hab e.1.1 e.2.1.1 e.2.2
    exact ⟨⟨j, hja, hjb⟩, ⟨hu, e.1.2⟩, ⟨hv, e.2.1.2⟩⟩
  have earlier (j k : Part) (hjk : j.val < k.val) :
      area j ∩ area k ⊆ L.vertices := by
    rintro x ⟨hj, hk⟩
    have hjk' : j.val.succ ≤ k.val.castSucc := hjk
    have hx : x ∈ D.cuts.decomposition.portal j.val.succ := by
      rw [D.cuts.decomposition_portal]
      exact ⟨hj.1.2, D.cuts.right_anti hjk' hk.1.1⟩
    obtain ⟨r, he⟩ := D.covers_portal j.val.succ x hx
    rcases hClass r with hr | hr
    · exact (hj.2 ⟨r, hr, (hr _).symm.trans he⟩).elim
    · apply L.rail_subset ⟨r, hr⟩
      have hleft := j.2.1.trans (Fin.castSucc_le_succ j.val)
      exact (D.movingLinkage_rail hab ⟨r, hr⟩).symm ▸
        (show x ∈ walkVertices (D.route hab.le r) from
          he ▸ D.contact_mem_route hleft j.2.2 r)
  have overlap ⦃j k : Part⦄ (hjk : j ≠ k) : area j ∩ area k ⊆ L.vertices := by
    intro x hx
    rcases lt_or_gt_of_ne (fun e : j.val = k.val => hjk (Subtype.ext e)) with h | h
    · exact earlier j k h hx
    · exact earlier k j h ⟨hx.2, hx.1⟩
  have railRestrict (j : Part) (r : D.Moving) :
      (fine j).rail r = L.rail r ∩ area j := by
    rw [show (fine j).rail r = (D.movingLinkage j.val.castSucc_lt_succ).rail r from
      cast_linkage_rail (graphEq j) (D.movingLinkage j.val.castSucc_lt_succ) r]
    have hsub := (D.movingLinkage j.val.castSucc_lt_succ).rail_in_section r
    rw [D.movingLinkage_rail] at hsub ⊢
    change walkVertices (D.route (Fin.castSucc_le_succ j.val) r.val) = L.rail r ∩ area j
    have he := D.route_support_restrict hab.le (Fin.castSucc_le_succ j.val) j.2.1 j.2.2 r.val
    ext x
    constructor
    · intro hx
      have hx' := (show walkVertices (D.route hab.le r.val) ∩
        D.cuts.slab j.val.castSucc j.val.succ =
          walkVertices (D.route (Fin.castSucc_le_succ j.val) r.val) from he).symm ▸ hx
      exact ⟨(D.movingLinkage_rail hab r).symm ▸ hx'.1, hsub hx⟩
    · rintro ⟨hx, hx'⟩
      exact (show walkVertices (D.route hab.le r.val) ∩
        D.cuts.slab j.val.castSucc j.val.succ =
          walkVertices (D.route (Fin.castSucc_le_succ j.val) r.val) from he) ▸
        And.intro (D.movingLinkage_rail hab r ▸ hx) hx'.1
  have edgeRestrict (j : Part) (r : D.Moving) :
      ((fine j).path r).edgeSet ⊆ (L.path r).edgeSet := by
    rw [show ((fine j).path r).edgeSet = ((D.movingLinkage j.val.castSucc_lt_succ).path r).edgeSet from
      cast_linkage_edgeSet (graphEq j) (D.movingLinkage j.val.castSucc_lt_succ) r]
    change ((D.movingLinkage j.val.castSucc_lt_succ).path r).edgeSet ⊆
      ((D.movingLinkage hab).path r).edgeSet
    rw [D.movingLinkage_edgeSet, D.movingLinkage_edgeSet]
    exact D.route_edgeSet_mono hab.le (Fin.castSucc_le_succ j.val) j.2.1 j.2.2 r.val
  exact L.stableBridges_of_refinement fine edgeCover overlap railRestrict edgeRestrict
    (fun j => (cast_linkage_stable_iff (graphEq j) (D.movingLinkage j.val.castSucc_lt_succ)).mpr
      (hFine j.val))


/-- Selecting two or more cuts preserves each stationary label. -/
theorem stationary_select_iff (D : RailDecomp G q (n + 1)) {k : ℕ} (hk : 1 ≤ k)
    (hClass : ∀ r : Fin q, D.Stationary r ∨ ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r)
    (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e) (r : Fin q) :
    (D.select e he).Stationary r ↔ D.Stationary r := by
  refine ⟨fun hs => ?_, fun hs j => (hs (e j)).trans (hs (e 0)).symm⟩
  rcases hClass r with hr | hr
  · exact hr
  let j : Fin k := ⟨0, hk⟩
  have hj : e j.castSucc < e j.succ := he j.castSucc_lt_succ
  let p : Fin n := ⟨(e j.castSucc).val, Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ (e j.succ).isLt)⟩
  have hu : D.contact (e j.castSucc) r ≠ D.contact (e j.succ) r :=
    (D.advancing_iff_exists_fine hj.le r).2 ⟨p, le_rfl, hj, hr p⟩
  exact (hu ((hs j.castSucc).trans (hs j.succ).symm)).elim

theorem stationaryVertices_select (D : RailDecomp G q (n + 1)) {k : ℕ} (hk : 1 ≤ k)
    (hClass : ∀ r : Fin q, D.Stationary r ∨ ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r)
    (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e) :
    (D.select e he).stationaryVertices = D.stationaryVertices := by
  ext x
  constructor
  · rintro ⟨r, hr, hx⟩
    have hr' := (D.stationary_select_iff hk hClass e he r).mp hr
    exact ⟨r, hr', (hr' (e 0)).symm.trans hx⟩
  · rintro ⟨r, hr, hx⟩
    exact ⟨r, (D.stationary_select_iff hk hClass e he r).mpr hr, (hr (e 0)).trans hx⟩

theorem advancing_select_iff (D : RailDecomp G q (n + 1)) {k : ℕ} (hk : 1 ≤ k)
    (hClass : ∀ r : Fin q, D.Stationary r ∨ ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r)
    (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e) (r : Fin q) :
    (∀ j : Fin k, (D.select e he).contact j.castSucc r ≠ (D.select e he).contact j.succ r) ↔
      ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r := by
  refine ⟨fun moving => ?_, fun moving j => ?_⟩
  · rcases hClass r with hr | hr
    · let j : Fin k := ⟨0, hk⟩
      exact (moving j ((hr (e j.castSucc)).trans (hr (e j.succ)).symm)).elim
    · exact hr
  · have hj : e j.castSucc < e j.succ := he j.castSucc_lt_succ
    let p : Fin n := ⟨(e j.castSucc).val, Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ (e j.succ).isLt)⟩
    exact (D.advancing_iff_exists_fine hj.le r).2 ⟨p, le_rfl, hj, moving p⟩

/-- Transport stability on the original slab to the corresponding slab in
a selected cut sequence. Both slabs use the same host vertices, moving
path edges, and stationary deletions. -/
theorem stableBridges_select (D : RailDecomp G q (n + 1)) {k : ℕ}
    (hClass : ∀ r : Fin q, D.Stationary r ∨ ∀ j : Fin n, D.contact j.castSucc r ≠ D.contact j.succ r)
    (e : Fin (k + 1) → Fin (n + 1)) (he : StrictMono e)
    {a b : Fin (k + 1)} (hab : a < b)
    (hStable : (D.movingLinkage (he hab)).StableBridges) :
    ((D.select e he).movingLinkage hab).StableBridges := by
  have hk : 1 ≤ k := by
    have ha : a.val < b.val := hab
    have hb := b.isLt
    omega
  let D' := D.select e he
  let label : D'.Moving ≃ D.Moving := {
    toFun r := ⟨r.val, (D.advancing_select_iff hk hClass e he r.val).mp r.property⟩
    invFun r := ⟨r.val, (D.advancing_select_iff hk hClass e he r.val).mpr r.property⟩
    left_inv r := Subtype.ext rfl
    right_inv r := Subtype.ext rfl }
  let H := railSection G (D.cuts.slab (e a) (e b) \ D.stationaryVertices)
  let H' := railSection G (D'.cuts.slab a b \ D'.stationaryVertices)
  have hg : H' = H := by
    change railSection G (D.cuts.slab (e a) (e b) \ (D.select e he).stationaryVertices) = H
    rw [D.stationaryVertices_select hk hClass e he]
  let M : RailLinkage H (fun r : D'.Moving => D'.contact a r.val)
      (fun r : D'.Moving => D'.contact b r.val) := hg ▸ D'.movingLinkage hab
  have hM : M.StableBridges := by
    refine (D.movingLinkage (he hab)).stableBridges_of_same_rails M label (fun r => ?_) (fun r => ?_) hStable
    · have h₁ := cast_linkage_rail hg (D'.movingLinkage hab) r
      change M.rail r = _ at h₁
      rw [h₁, D'.movingLinkage_rail, D.movingLinkage_rail]
      rfl
    · have h₁ := cast_linkage_edgeSet hg (D'.movingLinkage hab) r
      change (M.path r).edgeSet = _ at h₁
      rw [h₁, D'.movingLinkage_edgeSet, D.movingLinkage_edgeSet]
      rfl
  exact (cast_linkage_stable_iff hg (D'.movingLinkage hab)).mp hM

end RailDecomp

end Paper2
