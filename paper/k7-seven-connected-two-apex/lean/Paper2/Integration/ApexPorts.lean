module

public import Paper2.HandoffLifting
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace Paper2.Integration

open SimpleGraph Set

/-- The incidence of an edge at a deleted template vertex. -/
abbrev ApexPort {U : Type} (H : SimpleGraph U) (B : Set U) :=
  {p : H.Dart // p.fst ∈ B}

/-- The twice-subdivided template with the original apices removed,
suppressing the unnecessary subdivision vertices on retained edges. -/
def apexPortGraph {U : Type} (H : SimpleGraph U) (B : Set U) :
    SimpleGraph (↥Bᶜ ⊕ ApexPort H B) where
  Adj p q := match p, q with
    | .inl x, .inl y => H.Adj x.val y.val
    | .inl x, .inr b => x.val = b.val.snd
    | .inr a, .inl y => y.val = a.val.snd
    | .inr a, .inr b => a.val.fst = b.val.snd ∧ a.val.snd = b.val.fst
  symm := ⟨by
    rintro (x | a) (y | b) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.2.symm, h.1.symm⟩⟩
  loopless := ⟨by
    rintro (x | a) h
    · exact h.ne rfl
    · exact a.val.adj.ne h.1⟩

theorem apexPort_card_le {U : Type} [Finite U] (H : SimpleGraph U) (B : Set U) :
    Nat.card (ApexPort H B) ≤ 2 * edgeCount H := by
  classical
  let : Fintype U := Fintype.ofFinite U
  calc
    _ ≤ Nat.card H.Dart := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = _ := by
      rw [Nat.card_eq_fintype_card, H.dart_card_eq_twice_card_edges]
      simp only [edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

/-- Restore the original apex bags, assigning each port bag to the
apex at the initial end of that port. The specified port contacts
make the enlarged bags connected. -/
theorem minor_of_apexPort_model {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    {A : Set V} {B : Set U} (apex : B ↪ A)
    (M : MinorModel (apexPortGraph H B) G)
    (houtside : ∀ q, M.bag q ⊆ Aᶜ)
    (hcontact : ∀ p : ApexPort H B, ∃ v ∈ M.bag (.inr p),
      G.Adj (apex ⟨p.val.fst, p.property⟩).val v) :
    IsMinor H G := by
  classical
  let qBag (p : ApexPort H B) := M.bag (.inr p)
  let place (x : U) (hx : x ∈ B) : V := (apex ⟨x, hx⟩).val
  let second (x : U) := ⋃ p : {p : ApexPort H B // p.val.fst = x}, qBag p.val
  let bag (x : U) : Set V := if hx : x ∈ B then insert (place x hx) (second x)
    else M.bag (.inl ⟨x, hx⟩)
  have bin {x : U} (hx : x ∈ B) : bag x = insert (place x hx) (second x) := dite_eq_left hx
  have bout {x : U} (hx : x ∉ B) : bag x = M.bag (.inl ⟨x, hx⟩) := dite_eq_right hx
  have port_in {x : U} (hx : x ∈ B) (p : ApexPort H B) (hp : p.val.fst = x) :
      qBag p ⊆ bag x := by
    rw [bin hx]
    exact fun _ hu => Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩, hu⟩)
  have old_in {x : U} (hx : x ∉ B) : M.bag (.inl ⟨x, hx⟩) ⊆ bag x := (bout hx).symm.subset
  have disjoint_bags {x y : U} (hxy : x ≠ y) : Disjoint (bag x) (bag y) := by
    have both (hx : x ∈ B) (hy : y ∈ B) : Disjoint (bag x) (bag y) := by
      rw [bin hx, bin hy]
      apply Set.disjoint_left.mpr
      rintro v (rfl | hv) (he | hw)
      · exact hxy (congrArg Subtype.val (apex.injective (Subtype.ext he)))
      · obtain ⟨p, hp⟩ := mem_iUnion.mp hw
        exact houtside (.inr p.val) hp (apex ⟨x, hx⟩).property
      · obtain ⟨p, hp⟩ := mem_iUnion.mp hv
        exact houtside (.inr p.val) hp (he.symm ▸ (apex ⟨y, hy⟩).property)
      · obtain ⟨p, hp⟩ := mem_iUnion.mp hv
        obtain ⟨q, hq⟩ := mem_iUnion.mp hw
        have hpq : p.val ≠ q.val := fun h =>
          hxy (p.property.symm.trans (congrArg (fun z : ApexPort H B => z.val.fst) h |>.trans q.property))
        exact Set.disjoint_left.mp (M.disjoint (fun h => hpq (Sum.inr.inj h))) hp hq
    have mixed {a b : U} (ha : a ∈ B) (hb : b ∉ B) : Disjoint (bag a) (bag b) := by
      rw [bin ha, bout hb]
      apply Set.disjoint_left.mpr
      rintro v (rfl | hv) hw
      · exact houtside (.inl ⟨b, hb⟩) hw (apex ⟨a, ha⟩).property
      · obtain ⟨p, hp⟩ := mem_iUnion.mp hv
        exact Set.disjoint_left.mp (M.disjoint Sum.inr_ne_inl) hp hw
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · exact both hx hy
    · exact mixed hx hy
    · exact (mixed hy hx).symm
    · rw [bout hx, bout hy]
      exact M.disjoint (fun h => hxy (congrArg Subtype.val (Sum.inl.inj h)))
  refine ⟨⟨bag, ?_, fun _ _ => disjoint_bags, ?_⟩⟩
  · intro x
    by_cases hx : x ∈ B
    · rw [bin hx]
      refine (connected_iff_exists_forall_reachable (G := G.induce (insert (place x hx) (second x)))).mpr
        ⟨⟨place x hx, Or.inl rfl⟩, ?_⟩
      rintro ⟨v, rfl | hv⟩
      · exact Reachable.rfl
      · obtain ⟨p, hp⟩ := mem_iUnion.mp hv
        obtain ⟨w, hw, he⟩ := hcontact p.val
        have ha : place p.val.val.fst p.val.property = place x hx :=
          congrArg Subtype.val (congrArg apex (Subtype.ext p.property))
        have adj : G.Adj (place x hx) w := ha ▸ he
        let inc := G.induceHomOfLE (show qBag p.val ⊆ insert (place x hx) (second x)
          from fun _ h => Or.inr (mem_iUnion.mpr ⟨p, h⟩))
        have hadj : (G.induce (insert (place x hx) (second x))).Adj
            ⟨place x hx, Or.inl rfl⟩ (inc ⟨w, hw⟩) := adj
        exact hadj.reachable.trans
          (((M.connected (.inr p.val)).preconnected ⟨w, hw⟩ ⟨v, hp⟩).map inc.toHom)
    · rw [bout hx]
      exact M.connected _
  · intro x y hxy
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · let p : ApexPort H B := ⟨⟨(x, y), hxy⟩, hx⟩
      let q : ApexPort H B := ⟨⟨(y, x), hxy.symm⟩, hy⟩
      obtain ⟨u, hu, v, hv, hadj⟩ := M.contact (i := .inr p) (j := .inr q) (show x = x ∧ y = y from ⟨rfl, rfl⟩)
      exact ⟨u, port_in hx p rfl hu, v, port_in hy q rfl hv, hadj⟩
    · let p : ApexPort H B := ⟨⟨(x, y), hxy⟩, hx⟩
      obtain ⟨u, hu, v, hv, hadj⟩ := M.contact (i := .inr p) (j := .inl ⟨y, hy⟩) rfl
      exact ⟨u, port_in hx p rfl hu, v, old_in hy hv, hadj⟩
    · let q : ApexPort H B := ⟨⟨(y, x), hxy.symm⟩, hy⟩
      obtain ⟨u, hu, v, hv, hadj⟩ := M.contact (i := .inl ⟨x, hx⟩) (j := .inr q) rfl
      exact ⟨u, old_in hx hu, v, port_in hy q rfl hv, hadj⟩
    · obtain ⟨u, hu, v, hv, hadj⟩ := M.contact (i := .inl ⟨x, hx⟩) (j := .inl ⟨y, hy⟩) hxy
      exact ⟨u, old_in hx hu, v, old_in hy hv, hadj⟩

end Paper2.Integration
