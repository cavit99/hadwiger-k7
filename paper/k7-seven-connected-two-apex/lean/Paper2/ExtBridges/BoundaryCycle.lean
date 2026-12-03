module

public import Paper2.ExtBridges.PanelDrawings
public import Paper2.ExtBridges.PanelArcs
import GraphMinor.GM07.CuffOrder
import GraphMinor.HP25.Embedding
import GraphMinor.HP25.Rib
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Finset.Sort

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.HP25 GraphMinor.Surface Set Metric SimpleGraph

variable {V : Type} {G C : SimpleGraph V}

/-- Add prescribed edges on arcs that meet the old drawing and each
other only at their allowed endpoints. Existing copies of those edges
are drawn on the prescribed arcs. -/
theorem add_boundary_arcs (E : PlaneEmbedding G univ)
    (A : V → V → Set ℂ) (comm : ∀ u v, A u v = A v u)
    (arc : ∀ u v, C.Adj u v → IsLineWithEnds (A u v) (E.pt u) (E.pt v))
    (contact : ∀ u v, C.Adj u v → A u v ∩ E.U ⊆ {E.pt u, E.pt v})
    (meet : ∀ u v x y, C.Adj u v → C.Adj x y → s(u, v) ≠ s(x, y) →
      A u v ∩ A x y ⊆ E.pt '' (({u, v} : Set V) ∩ {x, y})) :
    ∃ F : PlaneEmbedding (G ⊔ C) univ, F.pt = E.pt ∧
      (∀ u v, C.Adj u v → F.line u v = A u v) ∧
      F.U ⊆ E.U ∪ ⋃ u, ⋃ v, ⋃ (_ : C.Adj u v), A u v := by
  classical
  let L (u v : V) := if C.Adj u v then A u v else E.line u v
  have hyes {u v : V} (h : C.Adj u v) : L u v = A u v := ite_eq_left h
  have hno {u v : V} (h : ¬ C.Adj u v) : L u v = E.line u v := ite_eq_right h
  have pair_of_contact {u v : V} (h : C.Adj u v) {z : ℂ} (hz : z ∈ A u v) (hz' : z ∈ E.U) :
      ∃ x ∈ ({u, v} : Set V), E.pt x = z := by
    rcases contact u v h ⟨hz, hz'⟩ with he | he
    · exact ⟨u, Or.inl rfl, he.symm⟩
    · exact ⟨v, Or.inr rfl, he.symm⟩
  let F : PlaneEmbedding (G ⊔ C) univ := {
    pt := E.pt
    line := L
    finite := E.finite
    injOn := E.injOn
    line_comm := by
      intro u v
      by_cases h : C.Adj u v
      · rw [hyes h, hyes h.symm, comm]
      · rw [hno h, hno (fun h' => h h'.symm), E.line_comm]
    isLine := by
      intro u _ v _ h
      by_cases hc : C.Adj u v
      · rw [hyes hc]
        exact arc u v hc
      · rw [hno hc]
        exact E.isLine u trivial v trivial (h.resolve_right hc)
    inter := by
      rintro u _ v _ x _ y _ h₁ h₂ hn z ⟨hz₁, hz₂⟩
      by_cases hc₁ : C.Adj u v <;> by_cases hc₂ : C.Adj x y
      · obtain ⟨w, hw, he⟩ := meet u v x y hc₁ hc₂ hn ⟨hyes hc₁ ▸ hz₁, hyes hc₂ ▸ hz₂⟩
        exact ⟨w, hw, he⟩
      · have hxy := h₂.resolve_right hc₂
        have hzxy := hno hc₂ ▸ hz₂
        obtain ⟨w, hw, rfl⟩ := pair_of_contact hc₁ (hyes hc₁ ▸ hz₁)
          (E.line_subset_U trivial trivial hxy hzxy)
        exact ⟨w, ⟨hw, E.avoid x trivial y trivial hxy w trivial hzxy⟩, rfl⟩
      · have huv := h₁.resolve_right hc₁
        have hzuv := hno hc₁ ▸ hz₁
        obtain ⟨w, hw, rfl⟩ := pair_of_contact hc₂ (hyes hc₂ ▸ hz₂)
          (E.line_subset_U trivial trivial huv hzuv)
        exact ⟨w, ⟨E.avoid u trivial v trivial huv w trivial hzuv, hw⟩, rfl⟩
      · exact E.inter u trivial v trivial x trivial y trivial
          (h₁.resolve_right hc₁) (h₂.resolve_right hc₂) hn ⟨hno hc₁ ▸ hz₁, hno hc₂ ▸ hz₂⟩
    avoid := by
      intro u _ v _ h x _ hx
      by_cases hc : C.Adj u v
      · obtain ⟨w, hw, he⟩ := pair_of_contact hc (hyes hc ▸ hx) (E.pt_mem_U (mem_univ x))
        exact E.injOn trivial trivial he ▸ hw
      · exact E.avoid u trivial v trivial (h.resolve_right hc) x trivial (hno hc ▸ hx) }
  refine ⟨F, rfl, fun _ _ => hyes, ?_⟩
  rintro z (⟨u, hu, rfl⟩ | hz)
  · exact Or.inl (E.pt_mem_U hu)
  simp only [mem_iUnion] at hz
  obtain ⟨u, _, v, _, huv, hz⟩ := hz
  change z ∈ L u v at hz
  by_cases h : C.Adj u v
  · exact Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨h, hyes h ▸ hz⟩⟩⟩)
  · exact Or.inl (E.line_subset_U trivial trivial (huv.resolve_right h) (hno h ▸ hz))

private theorem equal_angles_of_same_clockwisePoint {a b t : ℝ}
    (ha : a ∈ Icc t (t + 2 * Real.pi)) (hb : b ∈ Icc t (t + 2 * Real.pi))
    (h : clockwisePoint a = clockwisePoint b) :
    a = b ∨ (a = t ∧ b = t + 2 * Real.pi) ∨ (a = t + 2 * Real.pi ∧ b = t) := by
  have h' : Circle.exp (-a) = Circle.exp (-b) := Subtype.ext (by
    simpa only [Circle.coe_exp, Complex.ofReal_neg, clockwisePoint] using h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h'
  have hpi : 0 < 2 * Real.pi := by positivity
  have h₀ : -(2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) := by linarith [ha.2, hb.1]
  have h₁ : (m : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by linarith [ha.1, hb.2]
  have hl' : (-1 : ℝ) ≤ (m : ℝ) := by
    apply le_of_mul_le_mul_right _ hpi
    linarith
  have hu' : (m : ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ hpi
    linarith
  have hl : -1 ≤ m := by exact_mod_cast hl'
  have hu : m ≤ 1 := by exact_mod_cast hu'
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl
  · push_cast at hm
    exact Or.inr (Or.inr ⟨by linarith [ha.2, hb.1], by linarith [ha.2, hb.1]⟩)
  · push_cast at hm
    exact Or.inl (by linarith)
  · push_cast at hm
    exact Or.inr (Or.inl ⟨by linarith [ha.1, hb.2], by linarith [ha.1, hb.2]⟩)

private theorem full_turn_image (t : ℝ) :
    clockwisePoint '' Icc t (t + 2 * Real.pi) = sphere (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨u, _, rfl⟩
    simp [clockwisePoint, Complex.norm_exp]
  · intro hz
    let c : Circle := ⟨z, hz⟩
    have hπ : 0 < 2 * Real.pi := by positivity
    have hsurj : Circle.exp '' Ioc (-(t + 2 * Real.pi)) (-t) = univ := by
      rw [show -t = -(t + 2 * Real.pi) + 2 * Real.pi by ring,
        Circle.periodic_exp.image_Ioc hπ, Circle.exp_surjective.range_eq]
    obtain ⟨a, ha, he⟩ := (show c ∈ Circle.exp '' Ioc (-(t + 2 * Real.pi)) (-t) from hsurj ▸ mem_univ c)
    refine ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
    simpa only [clockwisePoint, Complex.ofReal_neg, neg_neg, Circle.coe_exp] using congrArg Subtype.val he

/-- Real angle lifts of the actual boundary vertices, in clockwise order. -/
theorem exists_ordered_boundary_angles [Finite V] (E : PlaneEmbedding G univ) :
    let X : Set V := {v | ‖E.pt v‖ = 1}
    ∃ (x : Fin X.ncard ↪ V) (θ : Fin X.ncard → ℝ), range x = X ∧ StrictMono θ ∧
      (∀ i j, θ i < θ j + 2 * Real.pi) ∧ ∀ i, E.pt (x i) = clockwisePoint (θ i) := by
  classical
  intro X
  let := Fintype.ofFinite X
  let z (v : X) : Circle := ⟨E.pt v, mem_sphere_zero_iff_norm.mpr v.property⟩
  let angle : X ↪ ℝ := ⟨fun v => -(z v).val.arg, by
    intro u v h
    have h' := congrArg Circle.exp (neg_injective h)
    rw [Circle.exp_arg, Circle.exp_arg] at h'
    exact Subtype.ext (E.injOn trivial trivial (congrArg Subtype.val h'))⟩
  let F := (Finset.univ : Finset X).map angle
  have hF : F.card = X.ncard := by
    rw [Finset.card_map, Finset.card_univ, Set.fintypeCard_eq_ncard]
  let iso : Fin X.ncard ≃o F := F.orderIsoOfFin hF
  have hx (i : Fin X.ncard) : ∃ v : X, angle v = (iso i).val := by
    obtain ⟨v, _, he⟩ := Finset.mem_map.mp (iso i).property
    exact ⟨v, he⟩
  let q (i : Fin X.ncard) : X := (hx i).choose
  have hq (i : Fin X.ncard) : angle (q i) = (iso i).val := (hx i).choose_spec
  let x : Fin X.ncard ↪ V := ⟨fun i => (q i).val, by
    intro i j h
    exact iso.injective (Subtype.ext ((hq i).symm.trans ((congrArg angle
      (Subtype.ext h : q i = q j)).trans (hq j))))⟩
  let θ (i : Fin X.ncard) : ℝ := (iso i).val
  refine ⟨x, θ, ?_, fun _ _ h => iso.strictMono h, ?_, ?_⟩
  · refine subset_antisymm (by rintro _ ⟨i, rfl⟩; exact (q i).property) ?_
    intro v hv
    let w : X := ⟨v, hv⟩
    have hm : angle w ∈ F := Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩
    let i := iso.symm ⟨angle w, hm⟩
    have he : angle (q i) = angle w := (hq i).trans (congrArg Subtype.val (iso.apply_symm_apply _))
    exact ⟨i, congrArg Subtype.val (angle.injective he)⟩
  · intro i j
    rw [show θ i = angle (q i) from (hq i).symm, show θ j = angle (q j) from (hq j).symm]
    change -(z (q i)).val.arg < -(z (q j)).val.arg + 2 * Real.pi
    linarith [Complex.neg_pi_lt_arg (z (q i)).val, Complex.arg_le_pi (z (q j)).val]
  · intro i
    rw [show θ i = angle (q i) from (hq i).symm]
    have he := congrArg Subtype.val (Circle.exp_arg (z (q i)))
    change E.pt (q i).val = clockwisePoint (-(z (q i)).val.arg)
    simpa only [Circle.coe_exp, clockwisePoint, Complex.ofReal_neg, neg_neg] using he.symm

private theorem circlePoint_turn (t : ℝ) :
    clockwisePoint (t + 2 * Real.pi) = clockwisePoint t := by
  have h := congrArg Subtype.val (Circle.exp_add_two_pi (-(t + 2 * Real.pi)))
  rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at h
  simpa only [Circle.coe_exp, Complex.ofReal_neg, clockwisePoint] using h.symm

/-- A disk drawing with at least three boundary vertices can be
augmented by the cycle around the boundary, preserving the boundary vertices. -/
theorem add_disc_boundary_cycle [Finite V] (E : PlaneEmbedding G univ)
    (hE : E.U ⊆ closedBall (0 : ℂ) 1)
    (hm : 3 ≤ {v | ‖E.pt v‖ = 1}.ncard) :
    ∃ (H : SimpleGraph V) (F : PlaneEmbedding H univ) (L : List V) (f : Set ℂ),
      G ≤ H ∧ (∀ v, ‖F.pt v‖ = 1 ↔ ‖E.pt v‖ = 1) ∧ IsCycleList H L ∧ {v | v ∈ L} = {v | ‖E.pt v‖ = 1} ∧
      f ∈ F.faces ∧ (¬ Bornology.IsBounded f) ∧ frontier f = F.cycleImage L ∧
      frontier f = sphere (0 : ℂ) 1 := by
  classical
  let X : Set V := {v | ‖E.pt v‖ = 1}
  let m := X.ncard
  change 3 ≤ m at hm
  obtain ⟨x, θ, hx, hθ, hturn, hpt⟩ := exists_ordered_boundary_angles E
  let S : DiscSociety G m := ⟨x⟩
  have hpt' (i : Fin m) : E.pt (S.boundary i) = Complex.exp (-(θ i : ℂ) * Complex.I) := hpt i
  obtain ⟨E₀, hE₀, hpt₀, hcontacts⟩ := shrink_to_marked_contacts S E hE θ hpt'
  let i₀ : Fin m := ⟨0, by omega⟩
  let v (n : ℕ) := x ⟨n % m, Nat.mod_lt _ (by omega)⟩
  let a (n : ℕ) := if h : n < m then θ ⟨n, h⟩ else θ i₀ + 2 * Real.pi
  have a_at (i : Fin m) : a i.val = θ i := dite_eq_left i.isLt
  have a₀ : a 0 = θ i₀ := a_at i₀
  have a_last : a m = a 0 + 2 * Real.pi := by rw [a₀]; exact dite_eq_right (Nat.lt_irrefl m)
  have v_at {n : ℕ} (hn : n < m) : v n = x ⟨n, hn⟩ := by
    apply congrArg x
    exact Fin.ext (Nat.mod_eq_of_lt hn)
  have v_last : v m = v 0 := by simp [v]
  have mono {p q : ℕ} (hpq : p < q) (hq : q ≤ m) : a p < a q := by
    by_cases h : q < m
    · rw [a_at ⟨p, hpq.trans h⟩, a_at ⟨q, h⟩]
      exact hθ hpq
    · obtain rfl : q = m := by omega
      rw [a_at ⟨p, hpq⟩, a_last, a₀]
      exact hturn _ _
  have mono_le {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ m) : a p ≤ a q :=
    hpq.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (mono h hq).le)
  have idx_le {p q : ℕ} (hp : p ≤ m) (he : a p ≤ a q) : p ≤ q :=
    le_of_not_gt (fun h => (not_le_of_gt (mono h hp)) he)
  have pt (n : ℕ) (hn : n ≤ m) : E₀.pt (v n) = clockwisePoint (a n) := by
    by_cases h : n < m
    · rw [v_at h, a_at ⟨n, h⟩]
      exact hpt₀ _
    · obtain rfl : n = m := by omega
      rw [v_last, a_last, circlePoint_turn, v_at i₀.isLt, a₀]
      exact hpt₀ i₀
  let I (n : ℕ) := Icc (a n) (a (n + 1))
  have inTurn {n : ℕ} (hn : n < m) : I n ⊆ Icc (a 0) (a 0 + 2 * Real.pi) :=
    Icc_subset_Icc (mono_le (Nat.zero_le n) hn.le) (a_last ▸ mono_le hn le_rfl)
  have noFull (n : ℕ) (hn : n < m) : ¬ (a n = a 0 ∧ a (n + 1) = a m) := by
    rintro ⟨h₀, h₁⟩
    have he := idx_le hn.le h₀.le
    have hf := idx_le le_rfl h₁.ge
    omega
  let P (n : ℕ) := clockwiseArc (a n) (a (n + 1))
  have Psub (n : ℕ) (hn : n < m) : P n ⊆ sphere (0 : ℂ) 1 := by
    rw [← full_turn_image (a 0)]
    exact image_mono (inTurn hn)
  have Plines (n : ℕ) (hn : n < m) : IsLineWithEnds (P n) (E₀.pt (v n)) (E₀.pt (v (n + 1))) := by
    rw [pt n hn.le, pt (n + 1) hn]
    exact GM09.IsLineWithEnds.image_of_injOn (GM07.isLine_Icc (mono (Nat.lt_succ_self n) hn))
      (show Continuous clockwisePoint by unfold clockwisePoint; fun_prop).continuousOn (by
        intro u hu w hw he
        rcases equal_angles_of_same_clockwisePoint (inTurn hn hu) (inTurn hn hw) he with h | h | h
        · exact h
        · have h₁ := (inTurn hn hu).1
          have h₂ := (inTurn hn hw).2
          exfalso
          exact noFull n hn ⟨by linarith [hu.1, h.1, (mono_le (Nat.zero_le n) hn.le)],
            by linarith [hw.2, h.2, (mono_le hn le_rfl), a_last]⟩
        · exfalso
          exact noFull n hn ⟨by linarith [hw.1, h.2, (mono_le (Nat.zero_le n) hn.le)],
            by linarith [hu.2, h.1, (mono_le hn le_rfl), a_last]⟩)
  have hit {n j : ℕ} (hn : n < m) (hj : j ≤ m) (hh : clockwisePoint (a j) ∈ P n) :
      v j = v n ∨ v j = v (n + 1) := by
    obtain ⟨u, hu, he⟩ := hh
    have hj' : a j ∈ Icc (a 0) (a 0 + 2 * Real.pi) :=
      ⟨mono_le (Nat.zero_le _) hj, a_last ▸ mono_le hj le_rfl⟩
    rcases equal_angles_of_same_clockwisePoint (inTurn hn hu) hj' he with h | h | h
    · have h₀ := idx_le hn.le (h ▸ hu.1)
      have h₁ := idx_le hj (h ▸ hu.2)
      obtain rfl | rfl : j = n ∨ j = n + 1 := by omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have h₀ := idx_le hn.le (h.1 ▸ hu.1)
      have h₁ := idx_le le_rfl (a_last.symm ▸ h.2.ge)
      obtain rfl : j = m := by omega
      obtain rfl : n = 0 := by omega
      exact Or.inl v_last
    · have h₀ := idx_le hj h.2.le
      have h₁ := idx_le le_rfl (a_last.symm ▸ h.1 ▸ hu.2)
      obtain rfl : j = 0 := by omega
      have he' : n + 1 = m := by omega
      exact Or.inr (he' ▸ v_last.symm)
  have intersect {n j : ℕ} (hn : n < m) (hj : j < m) (hne : n ≠ j) :
      P n ∩ P j ⊆ E₀.pt '' (({v n, v (n + 1)} : Set V) ∩ {v j, v (j + 1)}) := by
    rintro _ ⟨⟨t, ht, rfl⟩, u, hu, he⟩
    rcases equal_angles_of_same_clockwisePoint (inTurn hn ht) (inTurn hj hu) he.symm with h | h | h
    · subst u
      rcases lt_or_gt_of_ne hne with hl | hl
      · have heq : t = a j := le_antisymm (ht.2.trans (mono_le hl hj.le)) hu.1
        refine ⟨v j, ⟨?_, Or.inl rfl⟩, by rw [pt j hj.le, heq]⟩
        exact (hit hn hj.le (heq ▸ ⟨t, ht, rfl⟩)).elim Or.inl Or.inr
      · have heq : t = a n := le_antisymm (hu.2.trans (mono_le hl hn.le)) ht.1
        refine ⟨v n, ⟨Or.inl rfl, ?_⟩, by rw [pt n hn.le, heq]⟩
        exact (hit hj hn.le (heq ▸ ⟨t, hu, rfl⟩)).elim Or.inl Or.inr
    · have hn₀ : n = 0 := by have := idx_le hn.le (h.1 ▸ ht.1); omega
      have hjm : j + 1 = m := by have := idx_le le_rfl (a_last.symm ▸ h.2 ▸ hu.2); omega
      exact ⟨v 0, ⟨Or.inl (congrArg v hn₀).symm, Or.inr (hjm ▸ v_last.symm)⟩, by rw [pt 0 (by omega), h.1]⟩
    · have hj₀ : j = 0 := by have := idx_le hj.le (h.2 ▸ hu.1); omega
      have hnm : n + 1 = m := by have := idx_le le_rfl (a_last.symm ▸ h.1 ▸ ht.2); omega
      exact ⟨v 0, ⟨Or.inr (hnm ▸ v_last.symm), Or.inl (congrArg v hj₀).symm⟩, by
        rw [pt 0 (by omega), h.1, circlePoint_turn]⟩
  have probe {n j : ℕ} (h : v n = v j) : n % m = j % m :=
    congrArg Fin.val (x.injective h)
  have unique {n j : ℕ} (hn : n < m) (hj : j < m)
      (he : s(v n, v (n + 1)) = s(v j, v (j + 1))) : n = j := by
    rcases Sym2.eq_iff.mp he with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · simpa only [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hj] using probe h₁
    · have h₁' := probe h₁
      have h₂' := probe h₂
      rw [Nat.mod_eq_of_lt hn] at h₁'
      rw [Nat.mod_eq_of_lt hj] at h₂'
      have hr {i : ℕ} (h : i < m) : (i + 1) % m = i + 1 ∨ (i + 1 = m ∧ (i + 1) % m = 0) := by
        by_cases h' : i + 1 < m
        · exact Or.inl (Nat.mod_eq_of_lt h')
        · have he' : i + 1 = m := by omega
          exact Or.inr ⟨he', by rw [he', Nat.mod_self]⟩
      rcases hr hn with hh | ⟨hh, hh'⟩ <;> rcases hr hj with hhh | ⟨hhh, hhh'⟩ <;> omega
  have consecutive_ne {n : ℕ} (hn : n < m) : v n ≠ v (n + 1) := by
    intro he
    have hh := probe he
    rw [Nat.mod_eq_of_lt hn] at hh
    by_cases h : n + 1 < m
    · rw [Nat.mod_eq_of_lt h] at hh
      omega
    · rw [show n + 1 = m by omega, Nat.mod_self] at hh
      omega
  let C : SimpleGraph V := {
    Adj := fun u w => ∃ n < m, s(u, w) = s(v n, v (n + 1))
    symm := ⟨fun u w ⟨n, hn, h⟩ => ⟨n, hn, Sym2.eq_swap.trans h⟩⟩
    loopless := ⟨fun u ⟨n, hn, h⟩ => by
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact consecutive_ne hn (h₁.symm.trans h₂)
      · exact consecutive_ne hn (h₂.symm.trans h₁)⟩ }
  let A (u w : V) := if h : C.Adj u w then P h.choose else ∅
  have arcEq {u w : V} {n : ℕ} (hn : n < m) (he : s(u, w) = s(v n, v (n + 1))) :
      A u w = P n := by
    have hd : C.Adj u w := ⟨n, hn, he⟩
    rw [show A u w = P hd.choose from dite_eq_left hd,
      unique hd.choose_spec.1 hn (hd.choose_spec.2.symm.trans he)]
  have arcComm (u w : V) : A u w = A w u := by
    by_cases h : C.Adj u w
    · obtain ⟨n, hn, he⟩ := h
      rw [arcEq hn he, arcEq hn (Sym2.eq_swap.trans he)]
    · have h' : ¬ C.Adj w u := fun hh => h hh.symm
      simp only [A, dite_eq_right h, dite_eq_right h']
  obtain ⟨F, hpF, hfF, hUF⟩ := add_boundary_arcs (C := C) E₀ A arcComm (by
    rintro u w ⟨n, hn, he⟩
    rw [arcEq hn he]
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Plines n hn
    · exact (Plines n hn).symm) (by
    rintro u w ⟨n, hn, he⟩ z ⟨hz, hzOld⟩
    rw [arcEq hn he] at hz
    have hzContacts : z ∈ E₀.pt '' range S.boundary := by
      rw [← hcontacts]
      exact ⟨hzOld, Psub n hn hz⟩
    obtain ⟨w₀, ⟨j, rfl⟩, rfl⟩ := hzContacts
    have he' := hit hn j.isLt.le (by
      rw [a_at j]
      change Complex.exp (-(θ j : ℂ) * Complex.I) ∈ P n
      rwa [← hpt₀ j])
    rw [v_at j.isLt] at he'
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he'.elim (fun h => Or.inl (congrArg E₀.pt h)) (fun h => Or.inr (congrArg E₀.pt h))
    · exact he'.elim (fun h => Or.inr (congrArg E₀.pt h)) (fun h => Or.inl (congrArg E₀.pt h))) (by
    rintro u w y z ⟨n, hn, he⟩ ⟨j, hj, he'⟩ hne
    have hnj : n ≠ j := fun h => hne (he.trans (h ▸ he'.symm))
    rw [arcEq hn he, arcEq hj he']
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simpa only [pair_comm, union_comm] using intersect hn hj hnj)
  let L := List.ofFn x
  have hpairs {y z : V} : (y, z) ∈ L.zip (L.rotate 1) ↔ ∃ i < m, (y, z) = (v i, v (i + 1)) := by
    constructor
    · intro h
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
      have hi' : i < m := by simpa [L, List.length_zip] using hi
      refine ⟨i, hi', he.symm.trans ?_⟩
      simp only [List.getElem_zip, List.getElem_rotate, L, List.getElem_ofFn, List.length_ofFn]
      rw [v_at hi']
    · rintro ⟨i, hi, hh⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      have hi' : i < (L.zip (L.rotate 1)).length := by simpa [L] using hi
      convert List.getElem_mem hi' using 1
      simp only [List.getElem_zip, List.getElem_rotate, L, List.getElem_ofFn, List.length_ofFn]
      rw [v_at hi]
  have hL : IsCycleList (G ⊔ C) L := by
    refine ⟨by simpa [L] using hm, List.nodup_ofFn_ofInjective x.injective, ?_⟩
    rintro ⟨y, z⟩ h
    obtain ⟨i, hi, he⟩ := hpairs.mp h
    exact Or.inr ⟨i, hi, congrArg (fun t : V × V => s(t.1, t.2)) he⟩
  have hCircle : F.cycleImage L = sphere (0 : ℂ) 1 := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      obtain ⟨⟨y, w⟩, h, hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨i, hi, he⟩ := hpairs.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have ha : C.Adj (v i) (v (i + 1)) := ⟨i, hi, rfl⟩
      exact Psub i hi (arcEq hi rfl ▸ hfF _ _ ha ▸ hz)
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := (full_turn_image (a 0)).symm ▸ hz
      have hcov (n : ℕ) (hn : n ≤ m) (htn : t ≤ a n) :
          t = a 0 ∨ ∃ i < n, t ∈ I i := by
        induction n with
        | zero => exact Or.inl (le_antisymm htn ht.1)
        | succ n ih =>
          by_cases h : t ≤ a n
          · exact (ih (by omega) h).imp id (fun ⟨i, hi, hh⟩ => ⟨i, by omega, hh⟩)
          · exact Or.inr ⟨n, by omega, (lt_of_not_ge h).le, htn⟩
      have hh : ∃ i < m, clockwisePoint t ∈ P i := by
        rcases hcov m le_rfl (a_last.symm ▸ ht.2) with he | ⟨i, hi, hti⟩
        · exact ⟨0, by omega, t, ⟨he.ge, he.symm ▸ (mono (by decide) (by omega)).le⟩, rfl⟩
        · exact ⟨i, hi, t, hti, rfl⟩
      obtain ⟨i, hi, hz⟩ := hh
      have ha : C.Adj (v i) (v (i + 1)) := ⟨i, hi, rfl⟩
      exact mem_iUnion₂.mpr ⟨_, hpairs.mpr ⟨i, hi, rfl⟩, (hfF _ _ ha).symm ▸ (arcEq hi rfl).symm ▸ hz⟩
  have hDisk : F.U ⊆ closedBall (0 : ℂ) 1 := by
    apply hUF.trans
    rintro z (hz | hz)
    · exact hE₀ hz
    · simp only [mem_iUnion] at hz
      obtain ⟨u, w, h, hz'⟩ := hz
      obtain ⟨i, hi, he⟩ := h
      exact sphere_subset_closedBall (Psub i hi (arcEq hi he ▸ hz'))
  have hsU : sphere (0 : ℂ) 1 ⊆ F.U := hCircle ▸ F.cycleImage_subset_U hL (fun _ _ => mem_univ _)
  obtain ⟨f, hf, hfu⟩ := F.exists_unbounded_face
  have houter : f = (closedBall (0 : ℂ) 1)ᶜ := by
    have hOpen := F.isOpen_of_mem_faces hf
    obtain ⟨p, hpf, hp⟩ := not_subset.mp (fun h => hfu (Metric.isBounded_closedBall.subset h))
    have hout : (closedBall (0 : ℂ) 1)ᶜ ⊆ f :=
      F.subset_face hf (isPreconnected_compl_closedBall 1 (by norm_num))
        (compl_subset_compl.mpr hDisk) hp hpf
    refine Subset.antisymm ?_ hout
    refine hOpen.2.1.isPreconnected.subset_left_of_subset_union (v := Metric.ball (0 : ℂ) 1)
      Metric.isClosed_closedBall.isOpen_compl Metric.isOpen_ball ?_ ?_ ⟨p, hpf, hp⟩
    · exact Set.disjoint_left.mpr (fun _ ho hi => ho (ball_subset_closedBall hi))
    · intro w hw
      by_cases hc : w ∈ closedBall (0 : ℂ) 1
      · right
        have hb := mem_closedBall_zero_iff.mp hc
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_ne hb (fun he => hOpen.2.2 hw (hsU (mem_sphere_zero_iff_norm.mpr he)))
      · exact Or.inl hc
  refine ⟨G ⊔ C, F, L, f, le_sup_left, ?_, hL, ?_, hf, hfu, ?_, ?_⟩
  · intro u
    rw [hpF, ← mem_sphere_zero_iff_norm]
    constructor
    · intro hu
      have he : E₀.pt u ∈ E₀.pt '' range S.boundary := by
        rw [← hcontacts]
        exact ⟨E₀.pt_mem_U (mem_univ u), hu⟩
      obtain ⟨w, hw, h⟩ := he
      have hmem : u ∈ range x := E₀.injOn trivial trivial h ▸ hw
      rw [hx] at hmem
      exact hmem
    · intro hu
      have h : u ∈ range x := by rw [hx]; exact hu
      obtain ⟨i, rfl⟩ := h
      rw [hpt₀ i]
      simp [Complex.norm_exp]
  · rw [← hx]
    ext u
    exact List.mem_ofFn
  · rw [houter, frontier_compl, frontier_closedBall' (0 : ℂ) 1, hCircle]
  · rw [houter, frontier_compl, frontier_closedBall' (0 : ℂ) 1]

end Paper2.ExtBridges
