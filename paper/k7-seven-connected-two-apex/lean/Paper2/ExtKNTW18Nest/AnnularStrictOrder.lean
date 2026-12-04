module

public import Paper2.ExtKNTW18Nest.AnnularBankOrder
import Paper2.ExtKNTW18Nest.PinchedAnnulus
import GraphMinor.GM08.Section6

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

private theorem strictMono_with_two_ends {α : Type} [LinearOrder α] {p : ℕ}
    (z : Fin p → α) {a c : α} (hz : StrictMono z) (hac : a < c)
    (hl : ∀ i, a < z i) (hr : ∀ i, z i < c) :
    StrictMono (Fin.cons a (Fin.snoc z c)) := by
  apply Fin.strictMono_cons.mpr
  constructor
  · refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Fin.snoc_last] using hac
    · simpa only [Fin.snoc_castSucc] using hl i
  · intro i j hij
    refine Fin.lastCases (fun hj => ?_) (fun j hj => ?_) j hij
    · refine Fin.lastCases (fun hi => (lt_irrefl _ hi).elim) (fun i _ => ?_) i hj
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hr i
    · refine Fin.lastCases (fun hi => ((Fin.le_last j.castSucc).not_gt hi).elim) (fun i hi => ?_) i hj
      simpa only [Fin.snoc_castSucc] using hz (Fin.castSucc_lt_castSucc_iff.mp hi)

/-- The old bank including both copies of an endpoint at the slit. -/
def splitBankPoints {α : Type} {p : ℕ} (a c : α) (x : Fin p → α) : Fin (p + 2) → α :=
  Fin.cons a (Fin.snoc x c)

/-- Identifying the two slit copies recovers the original old order. -/
theorem splitBankPoints_original {α : Type} {p : ℕ} (t : Fin (p + 1) → α) (i : Fin (p + 1)) :
    splitBankPoints (t 0) (t 0) (t ∘ Fin.succ) i.castSucc = t i := by
  refine Fin.cases rfl (fun j => ?_) i
  simp [splitBankPoints, Fin.castSucc_succ]

/-- Reversing the split bank and identifying the two slit copies
reverses the old order while keeping its first vertex. -/
theorem splitBankPoints_reversed {α : Type} {p : ℕ} (t : Fin (p + 1) → α) (i : Fin (p + 1)) :
    splitBankPoints (t 0) (t 0) (t ∘ Fin.succ) (Fin.rev i.castSucc) = t (-i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [splitBankPoints]
  · rw [Fin.rev_castSucc, Fin.rev_succ]
    simp only [splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc, Function.comp_apply]
    apply congrArg t
    apply Fin.ext
    rw [Fin.val_succ, Fin.val_rev, Fin.val_neg']
    simp only [Fin.val_succ]
    have hj := j.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Either ordering of the split bank projects the final copy back
to the first old vertex. -/
theorem splitBankPoints_last {α : Type} {p : ℕ} (a : α) (x : Fin p → α)
    (τ : Fin (p + 2) → Fin (p + 2)) (hτ : τ = id ∨ τ = Fin.rev) :
    splitBankPoints a a x (τ (Fin.last (p + 1))) = a := by
  rcases hτ with rfl | rfl
  · rw [show Fin.last (p + 1) = (Fin.last p).succ from rfl]
    simp [splitBankPoints]
  · simp [splitBankPoints]

/-- Adjoin both lifts of the old slit foot to the old bank. Its
interior enumeration keeps its projected order. The two copies may
be interchanged to match this orientation. -/
theorem extend_opened_split_bank_order {p : ℕ} (b u v : Circle) (x : Fin p → Circle)
    (hends : (b.angleDiff u < b.angleDiff v ∧
      ∀ i, b.angleDiff u < b.angleDiff (x i) ∧ b.angleDiff (x i) < b.angleDiff v) ∨
      (b.angleDiff v < b.angleDiff u ∧
      ∀ i, b.angleDiff v < b.angleDiff (x i) ∧ b.angleDiff (x i) < b.angleDiff u))
    (hmono : StrictMono (fun i => b.angleDiff (x i)) ∨ StrictAnti (fun i => b.angleDiff (x i))) :
    ∃ a c : Circle, (a = u ∧ c = v ∨ a = v ∧ c = u) ∧
      (StrictMono (fun i => b.angleDiff (splitBankPoints a c x i)) ∨
        StrictAnti (fun i => b.angleDiff (splitBankPoints a c x i))) := by
  have hcompose (a c : Circle) (i : Fin (p + 2)) :
      b.angleDiff (splitBankPoints a c x i) =
        splitBankPoints (b.angleDiff a) (b.angleDiff c) (fun j => b.angleDiff (x j)) i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp only [splitBankPoints, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]
  have build {a c : Circle} (h : b.angleDiff a < b.angleDiff c)
      (hi : ∀ i, b.angleDiff a < b.angleDiff (x i) ∧ b.angleDiff (x i) < b.angleDiff c)
      (hcoord : a = u ∧ c = v ∨ a = v ∧ c = u)
      (hcoord' : c = u ∧ a = v ∨ c = v ∧ a = u) :
      ∃ a c : Circle, (a = u ∧ c = v ∨ a = v ∧ c = u) ∧
        (StrictMono (fun i => b.angleDiff (splitBankPoints a c x i)) ∨
          StrictAnti (fun i => b.angleDiff (splitBankPoints a c x i))) := by
    rcases hmono with hm | hm
    · refine ⟨a, c, hcoord, Or.inl ?_⟩
      intro i j hij
      change b.angleDiff (splitBankPoints a c x i) < b.angleDiff (splitBankPoints a c x j)
      rw [hcompose, hcompose]
      exact strictMono_with_two_ends _ hm h (fun i => (hi i).1) (fun i => (hi i).2) hij
    · refine ⟨c, a, hcoord', Or.inr ?_⟩
      intro i j hij
      change b.angleDiff (splitBankPoints c a x j) < b.angleDiff (splitBankPoints c a x i)
      rw [hcompose, hcompose]
      exact strictMono_with_two_ends (α := ℝᵒᵈ) _ hm h
        (fun i => (hi i).2) (fun i => (hi i).1) hij
  rcases hends with ⟨h, hI⟩ | ⟨h, hI⟩
  · exact build h hI (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  · exact build h hI (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

/-- A bank's lifted points are connected in the opened boundary
chart because the projection identifies them with a punctured circle. -/
theorem connected_opened_punctured_bank {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} {B : Set Y} (hC : IsOArc C) (ζ : Circle ≃ₜ B) (f : Y → X) (a : X)
    (e : (f ⁻¹' (C \ {a}) : Set Y) ≃ₜ (C \ {a} : Set X)) (hfB : f ⁻¹' (C \ {a}) ⊆ B) :
    IsConnected {z : Circle | f (ζ z).1 ∈ C \ {a}} := by
  let I := f ⁻¹' (C \ {a})
  have hsource : IsConnected (C \ {a}) := by
    obtain ⟨x, hx, hxa⟩ := hC.exists_ne a
    exact ⟨⟨x, hx, hxa⟩, GM08.isPreconnected_oArc_sdiff_singleton hC a⟩
  let : ConnectedSpace ↑(C \ {a}) := isConnected_iff_connectedSpace.mp hsource
  let : ConnectedSpace I := e.symm.surjective.connectedSpace e.symm.continuous
  let g (x : I) := ζ.symm ⟨x.1, hfB x.2⟩
  have hg : Continuous g := ζ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hrange : range g = {z : Circle | f (ζ z).1 ∈ C \ {a}} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change f (ζ (ζ.symm ⟨x.1, hfB x.2⟩)).1 ∈ C \ {a}
      rw [ζ.apply_symm_apply]
      exact x.2
    · intro hz
      exact ⟨⟨(ζ z).1, hz⟩, ζ.symm_apply_apply z⟩
  exact hrange ▸ isConnected_range hg

/-- Lift a finite bank enumeration along the projection. The lifted
range is the full preimage of the original range. -/
theorem lift_punctured_bank_enumeration {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} {B : Set Y} (φ : Circle ≃ₜ C) (ζ : Circle ≃ₜ B) (f : Y → X) (a : Circle)
    (e : (f ⁻¹' (C \ {(φ a).1}) : Set Y) ≃ₜ (C \ {(φ a).1} : Set X))
    (he : ∀ w, (e w).1 = f w.1) (hF : f ⁻¹' (C \ {(φ a).1}) ⊆ B)
    {n : ℕ} (x : Fin n → Circle) (hx : Function.Injective x) (ha : ∀ i, x i ≠ a) :
    ∃ (u : Fin n → Y) (z : Fin n → Circle), Function.Injective u ∧
      (∀ i, (ζ (z i)).1 = u i) ∧ (∀ i, f (u i) = (φ (x i)).1) ∧
      range u = f ⁻¹' range (fun i => (φ (x i)).1) := by
  let A := C \ {(φ a).1}
  let pt (i : Fin n) : A := ⟨(φ (x i)).1, (φ (x i)).2, fun h =>
    ha i (φ.injective (Subtype.ext (mem_singleton_iff.mp h)))⟩
  let fromOld (i : Fin n) := e.symm (pt i)
  let u (i : Fin n) := (fromOld i).1
  let z (i : Fin n) := ζ.symm ⟨u i, hF (fromOld i).2⟩
  have hu (i : Fin n) : f (u i) = (φ (x i)).1 :=
    (he (fromOld i)).symm.trans (congrArg Subtype.val (e.apply_symm_apply (pt i)))
  have hi : Function.Injective u := fun i j h =>
    hx (φ.injective (Subtype.ext ((hu i).symm.trans ((congrArg f h).trans (hu j)))))
  refine ⟨u, z, hi, fun i => congrArg Subtype.val (ζ.apply_symm_apply _), hu, ?_⟩
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (hu i).symm⟩
  · rintro ⟨i, hwi⟩
    have hw : w ∈ f ⁻¹' A := mem_preimage.mpr (hwi ▸ (pt i).2)
    have heq : e ⟨w, hw⟩ = e (fromOld i) := Subtype.ext
      ((he ⟨w, hw⟩).trans (hwi.symm.trans ((hu i).symm.trans (he (fromOld i)).symm)))
    exact ⟨i, congrArg Subtype.val (e.injective heq).symm⟩

private theorem orient_lifted_annular_banks {Y : Type} [TopologicalSpace Y] {B : Set Y}
    (ζ : Circle ≃ₜ B) (b : Circle) {Ω : CyclicPerm Y}
    (hag : SetAgreesWithOArcHomeo (fun y : Y => {y}) Ω B ζ)
    {p q : ℕ} (s : Fin (p + 1) → Y) (r : Fin (q + 1) → Y)
    (hs : ∀ i, s i ∈ Ω.bar) (hr : ∀ i, r i ∈ Ω.bar)
    (x' : Fin (p + 1) → Circle) (y' : Fin (q + 1) → Circle)
    (hx : ∀ i, (ζ (x' i)).1 = s i) (hy : ∀ i, (ζ (y' i)).1 = r i)
    (hangleI : StrictMono (fun i => b.angleDiff (x' i)) ∨ StrictAnti (fun i => b.angleDiff (x' i)))
    (hangleO : StrictMono (fun i => b.angleDiff (y' i)) ∨ StrictAnti (fun i => b.angleDiff (y' i)))
    (hsep : (∀ i j, b.angleDiff (x' i) < b.angleDiff (y' j)) ∨
      (∀ i j, b.angleDiff (y' j) < b.angleDiff (x' i))) :
    ∃ τ : Fin (p + 1) → Fin (p + 1), (τ = id ∨ τ = Fin.rev) ∧
      (∀ {i j u v}, i < j → v < u → Ω.Crosses (r i) (s (τ u)) (r j) (s (τ v))) ∧
      ∀ {i u v w}, u < v → v < w → Ω.Crosses (s (τ u)) (s (τ w)) (r i) (s (τ v)) := by
  have hsingle : ∀ {v u w : Y}, u ∈ ({v} : Set Y) → w ∈ ({v} : Set Y) → u = w :=
    fun hu hw => (mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hw).symm
  have hrev : StrictAnti (Fin.rev : Fin (p + 1) → Fin (p + 1)) :=
    fun _ _ h => Fin.rev_lt_rev.mpr h
  have hsepR : (∀ i j, b.angleDiff (x' (Fin.rev i)) < b.angleDiff (y' j)) ∨
      (∀ i j, b.angleDiff (y' j) < b.angleDiff (x' (Fin.rev i))) :=
    hsep.imp (fun h i j => h (Fin.rev i) j) (fun h i j => h (Fin.rev i) j)
  rcases hangleI with hi | hi <;> rcases hangleO with ho | ho
  · refine ⟨Fin.rev, Or.inr rfl, ?_⟩
    exact ordered_bank_crosses_reverse hsingle hag (s ∘ Fin.rev) r (fun i => hs (Fin.rev i)) hr
      (x' ∘ Fin.rev) y' (fun i => mem_singleton_iff.mpr (hx (Fin.rev i)))
      (fun i => mem_singleton_iff.mpr (hy i)) (hi.comp_strictAnti hrev) ho hsepR
  · refine ⟨id, Or.inl rfl, ?_⟩
    exact ordered_bank_crosses hsingle hag s r hs hr x' y'
      (fun i => mem_singleton_iff.mpr (hx i)) (fun i => mem_singleton_iff.mpr (hy i)) hi ho hsep
  · refine ⟨id, Or.inl rfl, ?_⟩
    exact ordered_bank_crosses_reverse hsingle hag s r hs hr x' y'
      (fun i => mem_singleton_iff.mpr (hx i)) (fun i => mem_singleton_iff.mpr (hy i)) hi ho hsep
  · refine ⟨Fin.rev, Or.inr rfl, ?_⟩
    exact ordered_bank_crosses hsingle hag (s ∘ Fin.rev) r (fun i => hs (Fin.rev i)) hr
      (x' ∘ Fin.rev) y' (fun i => mem_singleton_iff.mpr (hx (Fin.rev i)))
      (fun i => mem_singleton_iff.mpr (hy i)) (hi.comp hrev) ho hsepR

/-- Match both finite banks across an opening at which the original
inner bank has no vertex. The outer order stays fixed. The inner
order may have to be reversed to obtain the two crossing tests. -/
theorem opened_annular_no_split_orders {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C K : Set X} {B : Set Y} (φ : Circle ≃ₜ C) (ψ : Circle ≃ₜ K) (ζ : Circle ≃ₜ B)
    (f : Y → X) (a c b : Circle)
    (eI : (f ⁻¹' (C \ {(φ a).1}) : Set Y) ≃ₜ (C \ {(φ a).1} : Set X))
    (eO : (f ⁻¹' (K \ {(ψ c).1}) : Set Y) ≃ₜ (K \ {(ψ c).1} : Set X))
    (heI : ∀ w, (eI w).1 = f w.1) (heO : ∀ w, (eO w).1 = f w.1)
    (hI : f ⁻¹' (C \ {(φ a).1}) ⊆ B) (hO : f ⁻¹' (K \ {(ψ c).1}) ⊆ B)
    (hIoff : f (ζ b).1 ∉ C \ {(φ a).1}) (hOoff : f (ζ b).1 ∉ K \ {(ψ c).1})
    (hdis : Disjoint C K)
    {Ω : CyclicPerm Y} (hag : SetAgreesWithOArcHomeo (fun y : Y => {y}) Ω B ζ)
    {p q : ℕ} (s : Fin (p + 1) → Y) (r : Fin (q + 1) → Y)
    (hs : ∀ i, s i ∈ Ω.bar) (hr : ∀ i, r i ∈ Ω.bar)
    (x x' : Fin (p + 1) → Circle) (y y' : Fin (q + 1) → Circle)
    (hx : ∀ i, (ζ (x' i)).1 = s i) (hy : ∀ i, (ζ (y' i)).1 = r i)
    (hxa : ∀ i, x i ≠ a) (hyc : ∀ i, y i ≠ c)
    (hxp : ∀ i, f (s i) = (φ (x i)).1) (hyp : ∀ i, f (r i) = (ψ (y i)).1)
    (hxs : StrictMono (fun i => a.angleDiff (x i))) (hys : StrictMono (fun i => c.angleDiff (y i))) :
    ∃ τ : Fin (p + 1) → Fin (p + 1), (τ = id ∨ τ = Fin.rev) ∧
      (∀ {i j u v}, i < j → v < u → Ω.Crosses (r i) (s (τ u)) (r j) (s (τ v))) ∧
      ∀ {i u v w}, u < v → v < w → Ω.Crosses (s (τ u)) (s (τ w)) (r i) (s (τ v)) := by
  let I : Set Circle := {z : Circle | f (ζ z).1 ∈ C \ {(φ a).1}}
  let O : Set Circle := {z : Circle | f (ζ z).1 ∈ K \ {(ψ c).1}}
  have hd : Disjoint I O := Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp hdis hx.1 hy.1
  have hin (i : Fin (p + 1)) : x' i ∈ I := by
    change f (ζ (x' i)).1 ∈ C \ {(φ a).1}
    rw [hx, hxp]
    exact ⟨(φ (x i)).2, fun h => hxa i (φ.injective (Subtype.ext (mem_singleton_iff.mp h)))⟩
  have hout (i : Fin (q + 1)) : y' i ∈ O := by
    change f (ζ (y' i)).1 ∈ K \ {(ψ c).1}
    rw [hy, hyp]
    exact ⟨(ψ (y i)).2, fun h => hyc i (ψ.injective (Subtype.ext (mem_singleton_iff.mp h)))⟩
  have hsep : (∀ i j, b.angleDiff (x' i) < b.angleDiff (y' j)) ∨
      (∀ i j, b.angleDiff (y' j) < b.angleDiff (x' i)) := by
    have hIcon := connected_opened_punctured_bank ⟨φ⟩ ζ f (φ a).1 eI hI
    have hOcon := connected_opened_punctured_bank ⟨ψ⟩ ζ f (ψ c).1 eO hO
    rcases separated_bank_angle_orders hIcon hOcon hd hIoff hOoff with h | h
    · exact Or.inl fun i j => h _ (hin i) _ (hout j)
    · exact Or.inr fun i j => h _ (hin i) _ (hout j)
  have hangleI : StrictMono (fun i => b.angleDiff (x' i)) ∨ StrictAnti (fun i => b.angleDiff (x' i)) := by
    rcases punctured_bank_order_under_projection φ ζ f a b eI heI hI hIoff with h | h
    · exact Or.inl fun i j hij => h (hxa i) (hxa j) ((congrArg f (hx i)).trans (hxp i))
        ((congrArg f (hx j)).trans (hxp j)) (hxs hij)
    · exact Or.inr fun i j hij => h (hxa i) (hxa j) ((congrArg f (hx i)).trans (hxp i))
        ((congrArg f (hx j)).trans (hxp j)) (hxs hij)
  have hangleO : StrictMono (fun i => b.angleDiff (y' i)) ∨ StrictAnti (fun i => b.angleDiff (y' i)) := by
    rcases punctured_bank_order_under_projection ψ ζ f c b eO heO hO hOoff with h | h
    · exact Or.inl fun i j hij => h (hyc i) (hyc j) ((congrArg f (hy i)).trans (hyp i))
        ((congrArg f (hy j)).trans (hyp j)) (hys hij)
    · exact Or.inr fun i j hij => h (hyc i) (hyc j) ((congrArg f (hy i)).trans (hyp i))
        ((congrArg f (hy j)).trans (hyp j)) (hys hij)
  exact orient_lifted_annular_banks ζ b hag s r hs hr x' y' hx hy hangleI hangleO hsep

/-- Lift every original frontier vertex through an annular opening
whose slit avoids all drawing vertices. The lifted ranges partition
the opened boundary and their selected orders give the bridge tests. -/
theorem exists_lifted_annular_no_split_orders {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C K L S : Set X} {B : Set Y} (φ : Circle ≃ₜ C) (ψ : Circle ≃ₜ K) (ζ : Circle ≃ₜ B)
    (f : Y → X) (a c b : Circle)
    (eI : (f ⁻¹' (C \ {(φ a).1}) : Set Y) ≃ₜ (C \ {(φ a).1} : Set X))
    (eO : (f ⁻¹' (K \ {(ψ c).1}) : Set Y) ≃ₜ (K \ {(ψ c).1} : Set X))
    (heI : ∀ w, (eI w).1 = f w.1) (heO : ∀ w, (eO w).1 = f w.1)
    (hB : B = f ⁻¹' (C ∪ K ∪ L)) (hb : f (ζ b).1 ∈ L)
    (hLC : L ∩ C = {(φ a).1}) (hLK : L ∩ K = {(ψ c).1})
    (hdis : Disjoint C K) (hSL : Disjoint S L)
    {Ω : CyclicPerm Y} (hΩ : Ω.bar = (f ⁻¹' S) ∩ B)
    (hag : SetAgreesWithOArcHomeo (fun y : Y => {y}) Ω B ζ)
    {p q : ℕ} (x : Fin (p + 1) → Circle) (y : Fin (q + 1) → Circle)
    (hxr : range (fun i => (φ (x i)).1) = S ∩ C) (hyr : range (fun i => (ψ (y i)).1) = S ∩ K)
    (hxs : StrictMono (fun i => a.angleDiff (x i))) (hys : StrictMono (fun i => c.angleDiff (y i))) :
    ∃ (s : Fin (p + 1) → Y) (r : Fin (q + 1) → Y) (τ : Fin (p + 1) → Fin (p + 1)),
      (τ = id ∨ τ = Fin.rev) ∧ Function.Injective s ∧ Function.Injective r ∧
      Ω.bar = range s ∪ range r ∧ Disjoint (range s) (range r) ∧
      (∀ j, f (s j) = (φ (x (τ j))).1) ∧ (∀ j, f (r j) = (ψ (y j)).1) ∧
      (∀ {i j u v}, i < j → v < u → Ω.Crosses (r i) (s u) (r j) (s v)) ∧
      ∀ {i u v w}, u < v → v < w → Ω.Crosses (s u) (s w) (r i) (s v) := by
  have hxa (j : Fin (p + 1)) : x j ≠ a := by
    intro h
    have hS : (φ (x j)).1 ∈ S := (hxr ▸ mem_range_self j : (φ (x j)).1 ∈ S ∩ C).1
    have hL : (φ a).1 ∈ L := (hLC.symm ▸ mem_singleton _ : (φ a).1 ∈ L ∩ C).1
    exact Set.disjoint_left.mp hSL hS (h.symm ▸ hL)
  have hyc (j : Fin (q + 1)) : y j ≠ c := by
    intro h
    have hS : (ψ (y j)).1 ∈ S := (hyr ▸ mem_range_self j : (ψ (y j)).1 ∈ S ∩ K).1
    have hL : (ψ c).1 ∈ L := (hLK.symm ▸ mem_singleton _ : (ψ c).1 ∈ L ∩ K).1
    exact Set.disjoint_left.mp hSL hS (h.symm ▸ hL)
  have hI : f ⁻¹' (C \ {(φ a).1}) ⊆ B :=
    hB.symm ▸ preimage_mono (sdiff_subset.trans (subset_union_left.trans subset_union_left))
  have hO : f ⁻¹' (K \ {(ψ c).1}) ⊆ B :=
    hB.symm ▸ preimage_mono (sdiff_subset.trans (subset_union_right.trans subset_union_left))
  obtain ⟨s₀, x', hs₀i, hx, hs₀p, hs₀r⟩ := lift_punctured_bank_enumeration φ ζ f a eI heI hI x
    (fun _ _ h => hxs.injective (congrArg a.angleDiff h)) hxa
  obtain ⟨r, y', hri, hy, hrp, hrr⟩ := lift_punctured_bank_enumeration ψ ζ f c eO heO hO y
    (fun _ _ h => hys.injective (congrArg c.angleDiff h)) hyc
  rw [hxr] at hs₀r
  rw [hyr] at hrr
  have hpart : Ω.bar = range s₀ ∪ range r := by
    rw [hΩ, hB, hs₀r, hrr]
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_union]
    constructor
    · rintro ⟨hz, (hc | hk) | hl⟩
      · exact Or.inl ⟨hz, hc⟩
      · exact Or.inr ⟨hz, hk⟩
      · exact (Set.disjoint_left.mp hSL hz hl).elim
    · rintro (⟨hz, hc⟩ | ⟨hz, hk⟩)
      · exact ⟨hz, Or.inl (Or.inl hc)⟩
      · exact ⟨hz, Or.inl (Or.inr hk)⟩
  have hsep : Disjoint (range s₀) (range r) := by
    rw [hs₀r, hrr]
    exact (hdis.mono inter_subset_right inter_subset_right).preimage f
  obtain ⟨τ, hτ, hcross1, hcross2⟩ := opened_annular_no_split_orders φ ψ ζ f a c b
    eI eO heI heO hI hO (fun hx => hx.2 (hLC ▸ ⟨hb, hx.1⟩))
    (fun hy => hy.2 (hLK ▸ ⟨hb, hy.1⟩)) hdis hag s₀ r
    (fun j => hpart ▸ Or.inl (mem_range_self j)) (fun j => hpart ▸ Or.inr (mem_range_self j))
    x x' y y' hx hy hxa hyc hs₀p hrp hxs hys
  have hτb : Function.Bijective τ := hτ.elim (fun h => h.symm ▸ Function.bijective_id)
    (fun h => h.symm ▸ Fin.rev_bijective)
  have hrange : range (s₀ ∘ τ) = range s₀ := by rw [range_comp, hτb.2.range_eq, image_univ]
  exact ⟨s₀ ∘ τ, r, τ, hτ, hs₀i.comp hτb.1, hri, hrange.symm ▸ hpart, hrange.symm ▸ hsep,
    fun j => hs₀p (τ j), hrp, hcross1, hcross2⟩

/-- Lift an old bank whose slit ends at a vertex. The two lifts of
that vertex are placed at the ends of the old bank. The outer bank
keeps its original clockwise enumeration. -/
theorem exists_lifted_annular_split_orders {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C K L S : Set X} {B : Set Y} (φ : Circle ≃ₜ C) (ψ : Circle ≃ₜ K) (ζ : Circle ≃ₜ B)
    (f : Y → X) (a c b u v : Circle)
    (eI : (f ⁻¹' (C \ {(φ a).1}) : Set Y) ≃ₜ (C \ {(φ a).1} : Set X))
    (eO : (f ⁻¹' (K \ {(ψ c).1}) : Set Y) ≃ₜ (K \ {(ψ c).1} : Set X))
    (heI : ∀ w, (eI w).1 = f w.1) (heO : ∀ w, (eO w).1 = f w.1)
    (hB : B = f ⁻¹' (C ∪ K ∪ L)) (hb : f (ζ b).1 ∈ L)
    (hLC : L ∩ C = {(φ a).1}) (hLK : L ∩ K = {(ψ c).1})
    (hdis : Disjoint C K) (hSL : S ∩ L ⊆ {(φ a).1}) (haS : (φ a).1 ∈ S)
    (hpair : f ⁻¹' ({(φ a).1} : Set X) = {(ζ u).1, (ζ v).1})
    (hangles :
      (b.angleDiff u < b.angleDiff v ∧
        (∀ z, f (ζ z).1 ∈ C \ {(φ a).1} →
          b.angleDiff u < b.angleDiff z ∧ b.angleDiff z < b.angleDiff v) ∧
        (∀ z, f (ζ z).1 ∈ K \ {(ψ c).1} → b.angleDiff v < b.angleDiff z)) ∨
      (b.angleDiff v < b.angleDiff u ∧
        (∀ z, f (ζ z).1 ∈ C \ {(φ a).1} →
          b.angleDiff v < b.angleDiff z ∧ b.angleDiff z < b.angleDiff u) ∧
        (∀ z, f (ζ z).1 ∈ K \ {(ψ c).1} → b.angleDiff z < b.angleDiff v)))
    {Ω : CyclicPerm Y} (hΩ : Ω.bar = (f ⁻¹' S) ∩ B)
    (hag : SetAgreesWithOArcHomeo (fun y : Y => {y}) Ω B ζ)
    {p q : ℕ} (x : Fin p → Circle) (y : Fin (q + 1) → Circle)
    (hxr : range (fun i => (φ (x i)).1) = (S ∩ C) \ {(φ a).1})
    (hyr : range (fun i => (ψ (y i)).1) = S ∩ K)
    (hxs : StrictMono (fun i => a.angleDiff (x i))) (hys : StrictMono (fun i => c.angleDiff (y i))) :
    ∃ (s : Fin (p + 2) → Y) (r : Fin (q + 1) → Y) (τ : Fin (p + 2) → Fin (p + 2)),
      (τ = id ∨ τ = Fin.rev) ∧ Function.Injective s ∧ Function.Injective r ∧
      Ω.bar = range s ∪ range r ∧ Disjoint (range s) (range r) ∧
      (∀ j, f (s j) = (φ (splitBankPoints a a x (τ j))).1) ∧ (∀ j, f (r j) = (ψ (y j)).1) ∧
      (∀ {i j u v}, i < j → v < u → Ω.Crosses (r i) (s u) (r j) (s v)) ∧
      ∀ {i u v w}, u < v → v < w → Ω.Crosses (s u) (s w) (r i) (s v) := by
  have hxa (j : Fin p) : x j ≠ a := by
    have hm := hxr ▸ (mem_range_self j : (φ (x j)).1 ∈ range (fun i => (φ (x i)).1))
    exact fun h => hm.2 (mem_singleton_iff.mpr (congrArg (fun z => (φ z).1) h))
  have hyc (j : Fin (q + 1)) : y j ≠ c := by
    intro h
    have hyS : (ψ c).1 ∈ S := (h ▸ hyr ▸ mem_range_self j : (ψ c).1 ∈ S ∩ K).1
    have hyL : (ψ c).1 ∈ L := (hLK.symm ▸ mem_singleton _ : (ψ c).1 ∈ L ∩ K).1
    have hca : (ψ c).1 = (φ a).1 := mem_singleton_iff.mp (hSL ⟨hyS, hyL⟩)
    exact Set.disjoint_left.mp hdis ((φ a).2) (hca ▸ (ψ c).2)
  have hI : f ⁻¹' (C \ {(φ a).1}) ⊆ B :=
    hB.symm ▸ preimage_mono (sdiff_subset.trans (subset_union_left.trans subset_union_left))
  have hO : f ⁻¹' (K \ {(ψ c).1}) ⊆ B :=
    hB.symm ▸ preimage_mono (sdiff_subset.trans (subset_union_right.trans subset_union_left))
  obtain ⟨s₀, x', _, hx, hs₀p, hs₀r⟩ := lift_punctured_bank_enumeration φ ζ f a eI heI hI x
    (fun _ _ h => hxs.injective (congrArg a.angleDiff h)) hxa
  obtain ⟨r, y', hri, hy, hrp, hrr⟩ := lift_punctured_bank_enumeration ψ ζ f c eO heO hO y
    (fun _ _ h => hys.injective (congrArg c.angleDiff h)) hyc
  rw [hxr] at hs₀r
  rw [hyr] at hrr
  have hIoff : f (ζ b).1 ∉ C \ {(φ a).1} := fun hz => hz.2 (hLC ▸ ⟨hb, hz.1⟩)
  have hOoff : f (ζ b).1 ∉ K \ {(ψ c).1} := fun hz => hz.2 (hLK ▸ ⟨hb, hz.1⟩)
  have hangleI : StrictMono (fun i => b.angleDiff (x' i)) ∨ StrictAnti (fun i => b.angleDiff (x' i)) := by
    rcases punctured_bank_order_under_projection φ ζ f a b eI heI hI hIoff with h | h
    · exact Or.inl fun i j hij => h (hxa i) (hxa j) ((congrArg f (hx i)).trans (hs₀p i))
        ((congrArg f (hx j)).trans (hs₀p j)) (hxs hij)
    · exact Or.inr fun i j hij => h (hxa i) (hxa j) ((congrArg f (hx i)).trans (hs₀p i))
        ((congrArg f (hx j)).trans (hs₀p j)) (hxs hij)
  have hangleO : StrictMono (fun i => b.angleDiff (y' i)) ∨ StrictAnti (fun i => b.angleDiff (y' i)) := by
    rcases punctured_bank_order_under_projection ψ ζ f c b eO heO hO hOoff with h | h
    · exact Or.inl fun i j hij => h (hyc i) (hyc j) ((congrArg f (hy i)).trans (hrp i))
        ((congrArg f (hy j)).trans (hrp j)) (hys hij)
    · exact Or.inr fun i j hij => h (hyc i) (hyc j) ((congrArg f (hy i)).trans (hrp i))
        ((congrArg f (hy j)).trans (hrp j)) (hys hij)
  have hx'I (i : Fin p) : f (ζ (x' i)).1 ∈ C \ {(φ a).1} := by
    rw [hx, hs₀p]
    exact ⟨(φ (x i)).2, fun h => hxa i (φ.injective (Subtype.ext (mem_singleton_iff.mp h)))⟩
  have hy'O (j : Fin (q + 1)) : f (ζ (y' j)).1 ∈ K \ {(ψ c).1} := by
    rw [hy, hrp]
    exact ⟨(ψ (y j)).2, fun h => hyc j (ψ.injective (Subtype.ext (mem_singleton_iff.mp h)))⟩
  obtain ⟨u', v', huv', hseq⟩ := extend_opened_split_bank_order b u v x'
    (hangles.imp (fun h => ⟨h.1, fun i => h.2.1 _ (hx'I i)⟩)
      (fun h => ⟨h.1, fun i => h.2.1 _ (hx'I i)⟩)) hangleI
  let z := splitBankPoints u' v' x'
  let s (i : Fin (p + 2)) := (ζ (z i)).1
  have hsi : Function.Injective s := fun _ _ he => hseq.elim
    (fun h => h.injective (congrArg b.angleDiff (ζ.injective (Subtype.ext he))))
    (fun h => h.injective (congrArg b.angleDiff (ζ.injective (Subtype.ext he))))
  have hends : f (ζ u').1 = (φ a).1 ∧ f (ζ v').1 = (φ a).1 := by
    have hu : f (ζ u).1 = (φ a).1 := mem_singleton_iff.mp (mem_preimage.mp (hpair.symm ▸ Or.inl rfl))
    have hv : f (ζ v).1 = (φ a).1 := mem_singleton_iff.mp (mem_preimage.mp (hpair.symm ▸ Or.inr rfl))
    rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  have hsp (i : Fin (p + 2)) : f (s i) = (φ (splitBankPoints a a x i)).1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hends.1
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [s, z, splitBankPoints, Fin.cons_succ, Fin.snoc_last] using hends.2
      · simp only [s, z, splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc, hx, hs₀p]
  have hsr : range s = f ⁻¹' (S ∩ C) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      rw [mem_preimage, hsp]
      refine Fin.cases ⟨haS, (φ a).2⟩ (fun j => ?_) i
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [splitBankPoints, Fin.cons_succ, Fin.snoc_last] using
          (show (φ a).1 ∈ S ∩ C from ⟨haS, (φ a).2⟩)
      · simpa only [splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc] using
          (hxr ▸ mem_range_self i : (φ (x i)).1 ∈ (S ∩ C) \ {(φ a).1}).1
    · intro hw
      by_cases hxa : f w = (φ a).1
      · have hw' : w ∈ ({(ζ u').1, (ζ v').1} : Set Y) := by
          have he : w ∈ f ⁻¹' ({(φ a).1} : Set X) := mem_preimage.mpr (mem_singleton_iff.mpr hxa)
          rw [hpair] at he
          rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he
          · rwa [pair_comm]
        rcases hw' with h | h
        · exact ⟨0, h.symm⟩
        · exact ⟨(Fin.last p).succ, by
            simpa only [s, z, splitBankPoints, Fin.cons_succ, Fin.snoc_last] using h.symm⟩
      · obtain ⟨i, rfl⟩ : w ∈ range s₀ := hs₀r.symm ▸ (show w ∈ f ⁻¹' ((S ∩ C) \ {(φ a).1}) from ⟨hw, hxa⟩)
        exact ⟨i.castSucc.succ, by
          simpa only [s, z, splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc] using hx i⟩
  have hpart : Ω.bar = range s ∪ range r := by
    rw [hΩ, hB, hsr, hrr]
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_union]
    constructor
    · rintro ⟨hz, (hc | hk) | hl⟩
      · exact Or.inl ⟨hz, hc⟩
      · exact Or.inr ⟨hz, hk⟩
      · exact Or.inl ⟨hz, (mem_singleton_iff.mp (hSL ⟨hz, hl⟩)).symm ▸ (φ a).2⟩
    · rintro (⟨hz, hc⟩ | ⟨hz, hk⟩)
      · exact ⟨hz, Or.inl (Or.inl hc)⟩
      · exact ⟨hz, Or.inl (Or.inr hk)⟩
  have hsep : Disjoint (range s) (range r) := by
    rw [hsr, hrr]
    exact (hdis.mono inter_subset_right inter_subset_right).preimage f
  have hangSep : (∀ i j, b.angleDiff (z i) < b.angleDiff (y' j)) ∨
      (∀ i j, b.angleDiff (y' j) < b.angleDiff (z i)) := by
    have hsepU : (∀ j, b.angleDiff u < b.angleDiff (y' j) ∧ b.angleDiff v < b.angleDiff (y' j) ∧
        ∀ i, b.angleDiff (x' i) < b.angleDiff (y' j)) ∨
        (∀ j, b.angleDiff (y' j) < b.angleDiff u ∧ b.angleDiff (y' j) < b.angleDiff v ∧
        ∀ i, b.angleDiff (y' j) < b.angleDiff (x' i)) := by
      rcases hangles with ⟨h, hI, hO⟩ | ⟨h, hI, hO⟩
      · exact Or.inl fun j => ⟨h.trans (hO _ (hy'O j)), hO _ (hy'O j),
          fun i => (hI _ (hx'I i)).2.trans (hO _ (hy'O j))⟩
      · exact Or.inr fun j => ⟨(hO _ (hy'O j)).trans h, hO _ (hy'O j),
          fun i => (hO _ (hy'O j)).trans (hI _ (hx'I i)).1⟩
    rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsepU with h | h
    · exact Or.inl fun i j => Fin.cases (h j).1
        (Fin.lastCases (by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_last] using (h j).2.1)
          (fun k => by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc] using (h j).2.2 k)) i
    · exact Or.inr fun i j => Fin.cases (h j).1
        (Fin.lastCases (by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_last] using (h j).2.1)
          (fun k => by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc] using (h j).2.2 k)) i
    · exact Or.inl fun i j => Fin.cases (h j).2.1
        (Fin.lastCases (by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_last] using (h j).1)
          (fun k => by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc] using (h j).2.2 k)) i
    · exact Or.inr fun i j => Fin.cases (h j).2.1
        (Fin.lastCases (by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_last] using (h j).1)
          (fun k => by simpa only [z, splitBankPoints, Fin.cons_succ, Fin.snoc_castSucc] using (h j).2.2 k)) i
  obtain ⟨τ, hτ, hcross1, hcross2⟩ := orient_lifted_annular_banks ζ b hag s r
    (fun j => hpart ▸ Or.inl (mem_range_self j)) (fun j => hpart ▸ Or.inr (mem_range_self j))
    z y' (fun _ => rfl) hy hseq hangleO hangSep
  have hτb : Function.Bijective τ := hτ.elim (fun h => h.symm ▸ Function.bijective_id)
    (fun h => h.symm ▸ Fin.rev_bijective)
  have hrange : range (s ∘ τ) = range s := by rw [range_comp, hτb.2.range_eq, image_univ]
  exact ⟨s ∘ τ, r, τ, hτ, hsi.comp hτb.1, hri, hrange.symm ▸ hpart, hrange.symm ▸ hsep,
    fun j => hsp (τ j), hrp, hcross1, hcross2⟩

end Paper2.ExtKNTW18Nest
