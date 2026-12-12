import C21.Linkage
import C21.QuasiContraction

/-! The rooted star on a finite induced subgraph (Lemma 3.1). -/

namespace C21.Graph.LocalRooted

open Finset

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- At most `|T|` roots need be excluded to reach every vertex of `T` through
`T` from each remaining root. We remove one connected component at a time. -/
private theorem reachFromRoots (Z T : Finset V)
    (degree : ∀ v ∈ T, Z.card ≤ ((Z ∪ T).filter (H.Adj v)).card + 1) :
    ∃ E : Finset V, E.card ≤ T.card ∧ ∀ z ∈ Z, z ∉ E →
      ∀ v ∈ T, Within H (· ∈ insert z T) z v := by
  classical
  by_cases empty : T = ∅
  · subst T
    exact ⟨∅,le_rfl,by simp⟩
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let D := T.filter (fun v => Within H (· ∈ T) a v)
  have memD {v} : v ∈ D ↔ Within H (· ∈ T) a v :=
    Finset.mem_filter.trans ⟨And.right,fun h => ⟨h.finish,h⟩⟩
  have aD : a ∈ D := memD.mpr (.refl ha)
  have subD : D ⊆ T := Finset.filter_subset _ _
  have split := Finset.card_sdiff_add_card_eq_card subD
  have pos := Finset.card_pos.mpr ⟨a,aD⟩
  have smaller : (T \ D).card < T.card := by omega
  have closed {u v} (hu : u ∈ D) (hv : v ∈ T) (e : H.Adj u v) : v ∈ D :=
    memD.mpr ((memD.mp hu).step e hv)
  have degree' (v) (hv : v ∈ T \ D) :
      Z.card ≤ ((Z ∪ (T \ D)).filter (H.Adj v)).card + 1 := by
    obtain ⟨vt,vd⟩ := Finset.mem_sdiff.mp hv
    have sub : (Z ∪ T).filter (H.Adj v) ⊆ (Z ∪ (T \ D)).filter (H.Adj v) := by
      intro u hu
      obtain ⟨either,e⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨?_,e⟩
      rcases Finset.mem_union.mp either with uz|ut
      · exact Finset.mem_union_left _ uz
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ut,fun ud => vd (closed ud vt e.symm)⟩)
    exact (degree v vt).trans (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  obtain ⟨E,sizeE,rest⟩ := reachFromRoots Z (T \ D) degree'
  let N := Z.filter (H.Adj a)
  have subN : N ⊆ Z := Finset.filter_subset _ _
  have countN := Finset.card_sdiff_add_card_eq_card subN
  have sub : (Z ∪ T).filter (H.Adj a) ⊆ N ∪ D.erase a := by
    intro u hu
    obtain ⟨either,e⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp either with uz|ut
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨uz,e⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e.ne.symm,closed aD ut e⟩)
  have cap := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have erase := Finset.card_erase_add_one aD
  have enough := degree a ha
  have missed : (Z \ N).card ≤ D.card := by omega
  refine ⟨E ∪ (Z \ N),(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro z hz good v hv
  have zN : z ∈ N := by
    by_contra h
    exact good (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz,h⟩))
  by_cases vd : v ∈ D
  · have first : Within H (· ∈ insert z T) z a :=
      (Within.refl (Finset.mem_insert_self _ _)).step (Finset.mem_filter.mp zN).2.symm
        (Finset.mem_insert_of_mem ha)
    exact first.trans ((memD.mp vd).mono fun _ h => Finset.mem_insert_of_mem h)
  · exact (rest z hz (fun h => good (Finset.mem_union_left _ h)) v (Finset.mem_sdiff.mpr ⟨hv,vd⟩)).mono
      (fun _ h => Finset.insert_subset_insert z (Finset.sdiff_subset : T \ D ⊆ T) h)
termination_by T.card

/-- A version in which the degree of each exceptional root counts only
neighbours outside `X`, so edges within `X` may be present. -/
theorem rootedStarOfOutsideDegrees (W Z X : Finset V) (zw : Z ⊆ W) (xz : X ⊆ Z)
    (order : W.card + X.card < 2 * Z.card)
    (regular : ∀ v ∈ W, v ∉ X → Z.card ≤ (W.filter (H.Adj v)).card + 1)
    (exceptional : ∀ v ∈ X, Z.card ≤ ((W \ X).filter (H.Adj v)).card + X.card) :
    ∃ z ∈ Z \ X, (∀ u ∈ insert z (W \ Z), ∀ v ∈ insert z (W \ Z),
      Within H (· ∈ insert z (W \ Z)) u v) ∧
      ∀ r ∈ Z, r ≠ z → ∃ w ∈ insert z (W \ Z), H.Adj w r := by
  classical
  let T := W \ Z
  have cover : Z ∪ T = W := Finset.union_sdiff_of_subset zw
  obtain ⟨E,sizeE,reach⟩ := reachFromRoots H Z T (by
    intro v hv
    rw [cover]
    obtain ⟨vw,vz⟩ := Finset.mem_sdiff.mp hv
    exact regular v vw (fun vx => vz (xz vx)))
  have split : T.card + Z.card = W.card := Finset.card_sdiff_add_card_eq_card zw
  have roots := Finset.card_sdiff_add_card_eq_card xz
  obtain ⟨z,hz,good⟩ : ∃ z ∈ Z \ X, z ∉ E := by
    by_contra! missing
    have bound := Finset.card_le_card missing
    omega
  obtain ⟨zz,zx⟩ := Finset.mem_sdiff.mp hz
  have paths (u) (hu : u ∈ insert z T) : Within H (· ∈ insert z T) z u := by
    rcases Finset.mem_insert.mp hu with rfl|ut
    · exact .refl (Finset.mem_insert_self _ _)
    · exact reach z zz good u ut
  refine ⟨z,hz,fun u hu v hv => (paths u hu).reverse.trans (paths v hv),?_⟩
  intro r hr ne
  by_contra! fail
  have absent {w} (h : H.Adj r w) : w ∉ T :=
    fun wt => fail w (Finset.mem_insert_of_mem wt) h.symm
  have inZ {w} (h : H.Adj r w) (hw : w ∈ W) : w ∈ Z := by
    by_contra outside
    exact absent h (Finset.mem_sdiff.mpr ⟨hw,outside⟩)
  have no : ¬H.Adj r z := fun h => fail z (Finset.mem_insert_self _ _) h.symm
  by_cases rx : r ∈ X
  · have sub : (W \ X).filter (H.Adj r) ⊆ Z \ X := by
      intro w hw
      obtain ⟨wset,e⟩ := Finset.mem_filter.mp hw
      obtain ⟨ww,wx⟩ := Finset.mem_sdiff.mp wset
      exact Finset.mem_sdiff.mpr ⟨inZ e ww,wx⟩
    have enough := exceptional r rx
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    exact no (Finset.mem_filter.mp (eq.symm ▸ hz)).2
  · have sub : W.filter (H.Adj r) ⊆ Z.erase r := by
      intro w hw
      obtain ⟨ww,e⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨e.ne.symm,inZ e ww⟩
    have erase := Finset.card_erase_add_one hr
    have enough := regular r (zw hr) rx
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have ze : z ∈ Z.erase r := Finset.mem_erase.mpr ⟨ne.symm,zz⟩
    exact no (Finset.mem_filter.mp (eq.symm ▸ ze)).2

/-- Lemma 3.1 for an arbitrary finite induced host `W`. The size of the root
set plays the role of `k`. -/
theorem rootedStar (W Z X : Finset V) (zw : Z ⊆ W) (xz : X ⊂ Z)
    (independent : ∀ x ∈ X, ∀ y ∈ X, ¬H.Adj x y)
    (order : W.card + X.card < 2 * Z.card)
    (regular : ∀ v ∈ W, v ∉ X → Z.card - 1 ≤ (W.filter (H.Adj v)).card)
    (exceptional : ∀ v ∈ X, Z.card - X.card ≤ (W.filter (H.Adj v)).card) :
    ∃ z ∈ Z \ X, (∀ u ∈ insert z (W \ Z), ∀ v ∈ insert z (W \ Z),
      Within H (· ∈ insert z (W \ Z)) u v) ∧
      ∀ r ∈ Z, r ≠ z → ∃ w ∈ insert z (W \ Z), H.Adj w r := by
  apply rootedStarOfOutsideDegrees H W Z X zw (Finset.ssubset_iff_subset_ne.mp xz).1 order
  · intro v hv h
    have := regular v hv h
    omega
  · intro v hv
    have eq : (W \ X).filter (H.Adj v) = W.filter (H.Adj v) := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hx => independent v hv w hx h.2⟩,h.2⟩⟩
    rw [eq]
    have := exceptional v hv
    omega

end C21.Graph.LocalRooted
