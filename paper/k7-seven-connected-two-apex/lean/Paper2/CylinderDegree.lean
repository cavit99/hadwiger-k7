module

public import Paper2.CylindricalPortion
public import Paper2.Elementary
public import Paper2.CleanInterval

/-! Euler's degree bounds for a drawn cylindrical portion. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

def boundary : Set V := range (P.portal 0) ∪ range (P.portal (Fin.last m))

def interior : Set V := P.core.verts \ P.boundary

theorem portal_subset_core (i : Fin (m + 1)) : range (P.portal i) ⊆ P.core.verts := by
  apply Fin.lastCases (motive := fun i => range (P.portal i) ⊆ P.core.verts) _ _ i
  · let j : Fin m := ⟨m - 1, by have := P.length_pos; omega⟩
    have he : j.succ = Fin.last m := Fin.ext (by
      have := P.length_pos
      change m - 1 + 1 = m
      omega)
    rw [← he]
    exact (P.right_portal j).trans (fun _ h => P.vertex_of_layer j h)
  · intro j
    exact (P.left_portal j).trans (fun _ h => P.vertex_of_layer j h)

theorem boundary_subset_core : P.boundary ⊆ P.core.verts :=
  union_subset (P.portal_subset_core 0) (P.portal_subset_core (Fin.last m))

theorem boundary_ncard_le [Finite V] : P.boundary.ncard ≤ 2 * t := by
  unfold boundary
  refine (ncard_union_le _ _).trans_eq ?_
  rw [Set.ncard_range_of_injective (P.portal 0).injective,
    Set.ncard_range_of_injective (P.portal (Fin.last m)).injective, Nat.card_fin]
  omega

theorem boundary_preimage_ncard_le [Finite V] :
    (Subtype.val ⁻¹' P.boundary : Set P.core.verts).ncard ≤ 2 * t := by
  let B : Set P.core.verts := Subtype.val ⁻¹' P.boundary
  have he : Subtype.val '' B = P.boundary := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, P.boundary_subset_core hx⟩, hx, rfl⟩
  change B.ncard ≤ _
  rw [← Set.ncard_image_of_injective B Subtype.val_injective, he]
  exact P.boundary_ncard_le

theorem core_le_deleted : P.core ≤ (⊤ : G.Subgraph).induce Sᶜ :=
  P.union_deleted ▸ le_sup_left

theorem core_disjoint_deleted : Disjoint P.core.verts S := by
  rw [Set.disjoint_left]
  intro v hv
  exact P.core_le_deleted.1 hv

theorem interior_not_mem_exterior {x : V} (hx : x ∈ P.interior) : x ∉ P.exterior.verts := by
  intro he
  apply hx.2
  rw [boundary, ← P.exterior_portals]
  exact ⟨hx.1, he⟩

theorem adj_in_core_of_not_deleted {x y : V} (hx : x ∈ P.interior) (hy : y ∉ S)
    (hxy : G.Adj x y) : P.core.Adj x y := by
  have h : ((⊤ : G.Subgraph).induce Sᶜ).Adj x y :=
    ⟨Set.disjoint_left.1 P.core_disjoint_deleted hx.1, hy, hxy⟩
  have h' : (P.core ⊔ P.exterior).Adj x y := P.union_deleted.symm ▸ h
  exact h'.resolve_right fun he => P.interior_not_mem_exterior hx he.fst_mem

theorem order_core_lower [Finite V] : (m + 1) * t ≤ order P.core.verts := by
  let f : Fin (m + 1) × Fin t → P.core.verts :=
    fun ⟨i, j⟩ => ⟨P.portal i j, P.portal_subset_core i ⟨j, rfl⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨k, l⟩ he
    have eq : P.portal i j = P.portal k l := congrArg Subtype.val he
    have hik : i = k := by
      by_contra hne
      exact Set.disjoint_left.1 (P.disjoint_portals hne) ⟨j, rfl⟩ ⟨l, eq.symm⟩
    subst k
    exact Prod.ext rfl ((P.portal i).injective eq)
  simpa [order, Nat.card_prod] using Nat.card_le_card_of_injective f hinj

theorem core_planar [Finite V] (E : DrawnCylindricalPortion P) : IsPlanar P.core.coe := by
  classical
  let d := E.embedding
  refine ⟨{
    pt := d.pt ∘ Subtype.val
    line := fun u v => d.line u.val v.val
    finite := finite_univ
    injOn := fun u hu v hv he => Subtype.ext (d.injOn u.2 v.2 he)
    line_comm := fun u v => d.line_comm u.val v.val
    isLine := fun u _ v _ e => d.isLine u.val u.2 v.val v.2 e
    inter := ?_
    avoid := ?_ }⟩
  · intro u _ v _ x _ y _ huv hxy hn z hz
    have he : s(u.val, v.val) ≠ s(x.val, y.val) :=
      fun he => hn (Sym2.map.injective Subtype.val_injective he)
    obtain ⟨a, ⟨hab, hcd⟩, ea⟩ := d.inter u.val u.2 v.val v.2 x.val x.2 y.val y.2 huv hxy he hz
    have a_in : a ∈ P.core.verts := by
      rcases hab with rfl | h
      · exact u.2
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact v.2
    have pull (b c : P.core.verts) (h : a ∈ ({b.val, c.val} : Set V)) :
        (⟨a, a_in⟩ : P.core.verts) ∈ ({b, c} : Set P.core.verts) := by
      rcases h with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h))
    exact ⟨⟨a, a_in⟩, ⟨pull u v hab, pull x y hcd⟩, ea⟩
  · intro u _ v _ e w _ h
    exact (d.avoid u.val u.2 v.val v.2 e w.val w.2 h).imp Subtype.ext Subtype.ext

/-- An interior vertex loses only its neighbours among the deleted vertices. -/
theorem degree_le_core_add_deleted_neighbors [Finite V] (x : P.core.verts)
    (hx : x.val ∉ P.boundary) :
    degree G x.val ≤ degree P.core.coe x + (G.neighborSet x.val ∩ S).ncard := by
  let f : P.core.verts → V := Subtype.val
  have hinj := Set.ncard_image_of_injective (P.core.coe.neighborSet x)
    (f := f) Subtype.val_injective
  have hsub : G.neighborSet x.val ⊆ f '' P.core.coe.neighborSet x ∪ (G.neighborSet x.val ∩ S) := by
    intro y he
    by_cases hy : y ∈ S
    · exact Or.inr ⟨he, hy⟩
    · have adj := P.adj_in_core_of_not_deleted ⟨x.2, hx⟩ hy he
      exact Or.inl ⟨⟨y, adj.snd_mem⟩, adj, rfl⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans_eq (by
    rw [hinj]
    rfl))

/-- The contact-free case of Theorem 5.3(1). -/
theorem no_long_contact_free [Finite V] (ext : BoundedTwExternalInputs)
    (hG : IsSevenConnected G) (E : DrawnCylindricalPortion P) (hm : 13 ≤ m)
    (no_contacts : ∀ x ∈ P.interior, ∀ a ∈ S, ¬ G.Adj x a) : False := by
  classical
  let := Fintype.ofFinite P.core.verts
  let B : Set P.core.verts := Subtype.val ⁻¹' P.boundary
  have hB : B.ncard ≤ 2 * t := P.boundary_preimage_ncard_le
  have low : ∀ x ∈ (Set.toFinite Bᶜ).toFinset, 7 ≤ degree P.core.coe x := by
    intro x hx
    have hnot : x.val ∉ P.boundary := (Set.toFinite Bᶜ).mem_toFinset.mp hx
    have hdeg := P.degree_le_core_add_deleted_neighbors x hnot
    have hz : G.neighborSet x.val ∩ S = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro a ⟨ha, hS⟩
      exact no_contacts _ ⟨x.2, hnot⟩ _ hS ha
    rw [hz, Set.ncard_empty, Nat.add_zero] at hdeg
    exact (hG.minDegree x.val).trans hdeg
  have hlow : 7 * (order P.core.verts - 2 * t) ≤ 2 * edgeCount P.core.coe := by
    rw [← sum_degree]
    have hcomp : order P.core.verts - 2 * t ≤ Bᶜ.ncard := by
      rw [Set.ncard_compl]
      exact Nat.sub_le_sub_left hB _
    calc
      _ ≤ 7 * Bᶜ.ncard := Nat.mul_le_mul_left _ hcomp
      _ = (∑ _x ∈ (Set.toFinite Bᶜ).toFinset, 7) := by
        rw [Finset.sum_const, ← Set.ncard_eq_toFinset_card]
        simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ (Set.toFinite Bᶜ).toFinset, degree P.core.coe x := Finset.sum_le_sum low
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have horder := P.order_core_lower
  have ht := P.circumference
  have hlarge : 14 * t ≤ order P.core.verts := by
    exact (Nat.mul_le_mul_right _ (show 14 ≤ m + 1 by omega)).trans horder
  have upper := (ext.Euler P.core.coe (by omega) (P.core_planar E)).1
  omega

/-- The interior vertices which miss the single vertex deleted in Case 4. -/
def missedApex (a : V) : Set P.core.verts :=
  {x | x.val ∉ P.boundary ∧ ¬ G.Adj x.val a}

theorem missedApex_ncard [Finite V] (ext : BoundedTwExternalInputs) (hG : IsSevenConnected G)
    (E : DrawnCylindricalPortion P) (a : V) (hS : S = {a}) :
    (P.missedApex a).ncard ≤ 12 * t - 12 := by
  classical
  let := Fintype.ofFinite P.core.verts
  let B : Set P.core.verts := Subtype.val ⁻¹' P.boundary
  let I := (Set.toFinite Bᶜ).toFinset
  let M := (Set.toFinite (P.missedApex a)).toFinset
  have hB : B.ncard ≤ 2 * t := P.boundary_preimage_ncard_le
  have hI : order P.core.verts - 2 * t ≤ I.card := by
    change _ ≤ (Set.toFinite Bᶜ).toFinset.card
    rw [← Set.ncard_eq_toFinset_card, Set.ncard_compl]
    exact Nat.sub_le_sub_left hB _
  have hM : M ⊆ I := by
    intro x hx
    exact (Set.toFinite Bᶜ).mem_toFinset.mpr
      ((Set.toFinite (P.missedApex a)).mem_toFinset.mp hx).1
  have low : ∀ x ∈ I, 6 + (if x ∈ M then 1 else 0) ≤ degree P.core.coe x := by
    intro x hx
    have hnot : x.val ∉ P.boundary := (Set.toFinite Bᶜ).mem_toFinset.mp hx
    have hdeg := P.degree_le_core_add_deleted_neighbors x hnot
    have ht := hG.minDegree x.val
    by_cases hm : x ∈ M
    · rw [ite_eq_left hm]
      have hMiss := ((Set.toFinite (P.missedApex a)).mem_toFinset.mp hm).2
      have hz : G.neighborSet x.val ∩ S = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro y ⟨hy, hyS⟩
        rw [hS, Set.mem_singleton_iff] at hyS
        exact hMiss (hyS ▸ hy)
      rw [hz, Set.ncard_empty, Nat.add_zero] at hdeg
      omega
    · rw [ite_eq_right hm]
      have hS' : S.ncard = 1 := by simp [hS]
      have hc : (G.neighborSet x.val ∩ S).ncard ≤ 1 := by
        rw [← hS']
        exact Set.ncard_le_ncard inter_subset_right
      omega
  have hsum : 6 * I.card + M.card ≤ 2 * edgeCount P.core.coe := by
    rw [← sum_degree]
    calc
      _ = (∑ x ∈ I, (6 + if x ∈ M then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        have he : I.filter (· ∈ M) = M := by
          ext x
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hM h, h⟩⟩
        rw [he, Finset.sum_const, Finset.sum_const]
        simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ I, degree P.core.coe x := Finset.sum_le_sum low
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have ht := P.circumference
  have hm := P.length_pos
  have horder := (Nat.mul_le_mul_right t (show 2 ≤ m + 1 by omega)).trans P.order_core_lower
  have upper := (ext.Euler P.core.coe (by omega) (P.core_planar E)).1
  rw [Set.ncard_eq_toFinset_card]
  change M.card ≤ _
  omega

private theorem close_layer_indices {i j : Fin m} {x : V}
    (hi : x ∈ (P.layer i).verts) (hj : x ∈ (P.layer j).verts) :
    i.val ≤ j.val + 1 := by
  by_contra! h
  exact Set.disjoint_left.mp (P.separated j i (show j.val + 1 < i.val from h)) hj hi

/-- The endpoint portals are absent from layers with two layers left on
either side. -/
theorem middle_layer_interior {i : Fin m} (hl : 2 ≤ i.val) (hr : i.val + 2 < m)
    {x : V} (hx : x ∈ (P.layer i).verts) : x ∈ P.interior := by
  refine ⟨P.vertex_of_layer i hx, ?_⟩
  rintro (h | h)
  · let j : Fin m := ⟨0, by have := P.length_pos; omega⟩
    have hj := P.left_portal j h
    have hle := P.close_layer_indices hx hj
    change i.val ≤ 0 + 1 at hle
    omega
  · let j : Fin m := ⟨m - 1, by have := P.length_pos; omega⟩
    have he : j.succ = Fin.last m := Fin.ext (by
      have := P.length_pos
      change m - 1 + 1 = m
      omega)
    have hj := P.right_portal j (he.symm ▸ h)
    have hle := P.close_layer_indices hj hx
    change m - 1 ≤ i.val + 1 at hle
    omega

/-- In Case 4 the length and Euler bounds give forty-one consecutive layers
with every vertex adjacent to the unique deleted vertex. The block leaves
the paper's required tail length on both ends. -/
theorem exists_clean_apex_block [Finite V] (ext : BoundedTwExternalInputs) (hG : IsSevenConnected G)
    (E : DrawnCylindricalPortion P) (a : V) (hS : S = {a})
    (hlen : 1000 * (t + 1) ^ 3 ≤ m) :
    let d := t ^ 2 + 3 * t + 4
    ∃ b : ℕ, d ≤ b ∧ b + 41 + d ≤ m ∧
      ∀ i : Fin m, b ≤ i.val → i.val < b + 41 →
        ∀ x ∈ (P.layer i).verts, G.Adj x a := by
  classical
  let d := t ^ 2 + 3 * t + 4
  change ∃ b : ℕ, d ≤ b ∧ b + 41 + d ≤ m ∧
    ∀ i : Fin m, b ≤ i.val → i.val < b + 41 → ∀ x ∈ (P.layer i).verts, G.Adj x a
  let n := m - 2 * d
  let shift (i : Fin n) : Fin m := ⟨d + i.val, by have := i.isLt; dsimp [n] at *; omega⟩
  let M := (Set.toFinite (P.missedApex a)).toFinset
  let hits (x : P.core.verts) := (Finset.univ : Finset (Fin n)).filter
    (fun i => x.val ∈ (P.layer (shift i)).verts)
  let bad := M.biUnion hits
  have hcard (x : P.core.verts) : (hits x).card ≤ 2 := by
    let parity (i : Fin n) : Fin 2 := ⟨i.val % 2, by omega⟩
    have h := Finset.card_le_card_of_injOn parity
      (s := hits x) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (by
        intro i hi j hj h
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have h₁ := P.close_layer_indices hi' hj'
        have h₂ := P.close_layer_indices hj' hi'
        change d + i.val ≤ d + j.val + 1 at h₁
        change d + j.val ≤ d + i.val + 1 at h₂
        have hv := congrArg Fin.val h
        change i.val % 2 = j.val % 2 at hv
        exact Fin.ext (by omega))
    simpa using h
  have hM : M.card ≤ 12 * t - 12 := by
    rw [← Set.ncard_eq_toFinset_card]
    exact P.missedApex_ncard ext hG E a hS
  have hB : bad.card ≤ 24 * t := by
    calc
      _ ≤ ∑ x ∈ M, (hits x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ M, 2 := Finset.sum_le_sum (fun x _ => hcard x)
      _ ≤ _ := by
        rw [Finset.sum_const]
        change M.card * 2 ≤ 24 * t
        omega
  have hnum : 41 * (24 * t + 1) + 2 * d ≤ 1000 * (t + 1) ^ 3 := by
    dsimp [d]
    simp only [pow_succ, pow_zero, one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  have hgood : (bad.card + 1) * 41 ≤ n := by
    dsimp [n]
    omega
  obtain ⟨b, hb, clean⟩ := exists_clean_interval bad hgood
  refine ⟨d + b, by omega, by dsimp [n] at hb; omega, ?_⟩
  intro i hi₁ hi₂ x hx
  by_contra hmiss
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hin := P.middle_layer_interior (by omega) (by dsimp [n] at hb; omega) hx
  let j : Fin n := ⟨i.val - d, by omega⟩
  have hshift : shift j = i := Fin.ext (by change d + (i.val - d) = i.val; omega)
  have hc := clean j (by change b ≤ i.val - d; omega) (by change i.val - d < b + 41; omega)
  apply hc
  refine Finset.mem_biUnion.mpr ⟨⟨x, hin.1⟩, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  · exact (Set.toFinite (P.missedApex a)).mem_toFinset.mpr ⟨hin.2, hmiss⟩
  · rwa [hshift]

end CylindricalPortion
end Paper2
