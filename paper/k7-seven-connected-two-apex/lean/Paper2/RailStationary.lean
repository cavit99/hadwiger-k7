module

public import Paper2.RailRecords

@[expose] public section

namespace Paper2

open Set SimpleGraph

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

/-- A label that represents one vertex throughout the selected cuts. -/
def Stationary (D : RailDecomp G q (n + 1)) (r : Fin q) : Prop :=
  ∀ j, D.contact j r = D.contact 0 r

def stationaryVertices (D : RailDecomp G q (n + 1)) : Set V :=
  D.contact 0 '' {r | D.Stationary r}

theorem stationaryVertices_in_portal (D : RailDecomp G q (n + 1)) (j : Fin (n + 1)) :
    D.stationaryVertices ⊆ D.cuts.decomposition.portal j := by
  rintro _ ⟨r, hr, rfl⟩
  exact (hr j) ▸ (D.contact_mem j r).2

theorem stationaryVertices_in_slab (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) : D.stationaryVertices ⊆ D.cuts.slab a b :=
  (D.stationaryVertices_in_portal a).trans (D.cuts.portal_subset_slab le_rfl hab)

theorem stationary_contact_of_equal {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a < b) (r : Fin q) (he : D.contact a r = D.contact b r) :
    D.Stationary r := by
  rcases hD.stationary_or_advancing r with h | h
  · exact fun j => h j 0
  · let i : Fin n := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    exact (((D.advancing_iff_exists_fine hab.le r).2 ⟨i, le_rfl, hab, h i⟩) he).elim

theorem neq_of_not_stationary {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a < b) {r : Fin q} (hr : ¬ D.Stationary r) :
    D.contact a r ≠ D.contact b r :=
  fun he => hr (stationary_contact_of_equal hD hab r he)

theorem stationary_route_support (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) {r : Fin q} (hr : D.Stationary r) :
    {x | x ∈ (D.route hab r).support} = {D.contact 0 r} := by
  have hlen : (D.route hab r).length = 0 := by
    classical
    rw [D.route_length]
    change List.idxOf (D.contact b r) _ - List.idxOf (D.contact a r) _ = 0
    rw [hr a, hr b, Nat.sub_self]
  have hsup : (D.route hab r).support = [D.contact a r] := by
    have h := (D.route hab r).start_mem_support
    have hl := (D.route hab r).length_support
    generalize (D.route hab r).support = l at h hl ⊢
    cases l with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, hlen, Nat.zero_add, Nat.succ_inj] at hl
      rw [List.length_eq_zero_iff.1 hl] at h ⊢
      exact congrArg (fun v => [v]) (List.mem_singleton.1 h).symm
  ext x
  simp [hsup, hr a]

/-- Two separated slabs intersect only at stationary vertices, even if the
cut sequence repeats some portal vertices. -/
theorem slabs_inter_disjoint_off_stationary {D : RailDecomp G q (n + 1)}
    (hD : D.Homogeneous) {a b c d : Fin (n + 1)} (hbc : b < c) :
    Disjoint (D.cuts.slab a b \ D.stationaryVertices) (D.cuts.slab c d \ D.stationaryVertices) := by
  apply Set.disjoint_left.2
  intro x hx hy
  have hp (j : Fin (n + 1)) (hb : b ≤ j) (hc : j ≤ c) :
      x ∈ D.cuts.decomposition.portal j := by
    rw [D.cuts.decomposition_portal]
    exact ⟨D.cuts.left_mono hb hx.1.2, D.cuts.right_anti hc hy.1.1⟩
  obtain ⟨r, hr⟩ := D.covers_portal b x (hp b le_rfl hbc.le)
  obtain ⟨s, hs⟩ := D.covers_portal c x (hp c hbc.le le_rfl)
  have hrs : r = s := by
    by_contra hn
    exact Set.disjoint_left.1 (D.disjoint hn) (hr ▸ (D.contact_mem b r).1)
      (hs ▸ (D.contact_mem c s).1)
  subst s
  have hstat := stationary_contact_of_equal hD hbc r (hr.trans hs.symm)
  exact hx.2 ⟨r, hstat, (hstat b).symm.trans hr⟩

/-- A moving segment has no stationary vertices. -/
theorem route_avoids_stationary (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) {r : Fin q} (hr : ¬ D.Stationary r) :
    Disjoint {x | x ∈ (D.route hab r).support} D.stationaryVertices := by
  apply Set.disjoint_left.2
  rintro x hx ⟨s, hs, rfl⟩
  exact Set.disjoint_left.1 (D.disjoint (fun he : r = s => hr (he.symm ▸ hs)))
    (D.route_support hab r hx) (D.contact_mem 0 s).1

end RailDecomp

end Paper2
