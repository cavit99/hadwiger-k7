module

public import Paper2.Integration.CappedSegregation
public import Paper2.Surfaces.TWDepth
import GraphMinor.GM09.CircleCut
import GraphMinor.GM09.Section11d
import GraphMinor.GM17.PasteCuff
import GraphMinor.GM17.VortexPortrayal
import GraphMinor.Surface.PlaneOrientation
import GraphMinor.Surface.SurfaceGraph
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Paper2.Integration

open SimpleGraph Set Function GraphMinor Surface GM09 GM11 GM14 Topology Surfaces

/-- A finite natural order on a circle, together with cuts for its fences.
We use the planar circle theorem on the standard unit circle. -/
private theorem circleOrderWithCuts {S V : Type} [TopologicalSpace S]
    {C : Set S} (φ : Circle ≃ₜ C) (point : V → S) {B : Set V}
    (hB : B.Finite) (hne : B.Nonempty) (hinj : InjOn point B)
    (hp : ∀ v ∈ B, point v ∈ C) :
    ∃ Ω : CyclicPerm V, Ω.bar = B ∧ IsNaturalOrderFrom point Ω C ∧
      ∀ A D : Set V, Ω.IsFence A D → A.Nonempty → D.Nonempty →
        ∃ u v : S, u ∉ point '' B ∧ v ∉ point '' B ∧
          ∀ J : Set S, IsPreconnected J → J ⊆ C →
            (J ∩ point '' A).Nonempty → (J ∩ point '' D).Nonempty →
            u ∈ J ∨ v ∈ J := by
  classical
  let ψ := circleHomeomorphSubBdClosedUnitDisc
  let e := φ.symm.trans ψ
  let q (x : V) : EuclideanPlane :=
    if h : point x ∈ C then (e ⟨point x,h⟩).val else 0
  have hq (x : V) (hx : x ∈ B) : q x = (e ⟨point x,hp x hx⟩).val := by
    simp [q,hp x hx]
  have hqi : InjOn q B := by
    intro x hx y hy h
    rw [hq x hx, hq y hy] at h
    exact hinj hx hy (congrArg Subtype.val (e.injective (Subtype.ext h)))
  obtain ⟨L, θ, hnd, hL, hset, hθ, hAngle⟩ :=
    exists_sorted_list ψ hB hne hqi (fun x hx => hq x hx ▸ (e ⟨point x,hp x hx⟩).2)
  let Ω := CyclicPerm.ofNodupList L hnd hL
  have hbar : Ω.bar = B := hset
  have hEq (x : V) (hx : x ∈ B) : (φ (Circle.exp (θ x))).val = point x := by
    have h := (hAngle x hx).trans (hq x hx)
    have he : e (φ (Circle.exp (θ x))) = e ⟨point x,hp x hx⟩ :=
      Subtype.ext (by simpa [e] using h)
    exact congrArg Subtype.val (e.injective he)
  refine ⟨Ω,hbar,⟨⟨φ⟩,φ,?_,?_⟩,?_⟩
  · exact fun x hx => hp x (hbar ▸ hx)
  · intro a b c hc
    obtain ⟨t₁,t₂,t₃,h₁,h₂,h₃,ha,hb,hc'⟩ :=
      exists_angles_of_isClockwise3 (CyclicPerm.isOrbitList_ofNodupList L hnd hL) hθ
        (T := fun x => {point x}) (f := fun t => (φ (Circle.exp t)).val)
        (fun t => by simp only [circle_exp_add_two_pi])
        (fun x hx => mem_singleton_iff.mpr (hEq x (hbar ▸ hx))) hc
    exact ⟨t₁,t₂,t₃,h₁,h₂,h₃,mem_singleton_iff.mp ha,mem_singleton_iff.mp hb,
      mem_singleton_iff.mp hc'⟩
  · intro A D hF hA hD
    obtain ⟨u,s₁,s₂,v,s₃,s₄,h₁,h₂,h₃,h₄,h₅,h₆,htA,htD⟩ :=
      exists_fence_angles hnd hL hθ hF hA hD
    let f (t : ℝ) := (ψ (Circle.exp t)).val
    have cut := exists_isCircleCut ψ h₁ h₂ h₃ h₄ h₅ h₆
    have putA (x : V) (hx : x ∈ A) : q x ∈ f '' Icc s₁ s₂ := by
      obtain ⟨t,ht,he⟩ := htA x hx
      exact ⟨t,ht, (congrArg (fun z => (ψ z).val) he).trans (hAngle x (hbar ▸ hF.1 hx))⟩
    have putD (x : V) (hx : x ∈ D) : q x ∈ f '' Icc s₃ s₄ := by
      obtain ⟨t,ht,he⟩ := htD x hx
      exact ⟨t,ht, (congrArg (fun z => (ψ z).val) he).trans (hAngle x (hbar ▸ hF.2.1 hx))⟩
    have cover : A ∪ D = B := hF.2.2.2.1.trans hbar
    have avoid {t : ℝ} (hA : f t ∉ f '' Icc s₁ s₂) (hD : f t ∉ f '' Icc s₃ s₄) :
        (φ (Circle.exp t)).val ∉ point '' B := by
      rintro ⟨x,hx,he⟩
      have he' : q x = f t :=
        calc
          q x = (e ⟨point x,hp x hx⟩).val := hq x hx
          _ = (e (φ (Circle.exp t))).val :=
            congrArg (fun z => (e z).val) (Subtype.ext he)
          _ = f t := by simp [e,f]
      rcases cover.symm ▸ hx with hx' | hx'
      · exact hA (he' ▸ putA x hx')
      · exact hD (he' ▸ putD x hx')
    refine ⟨(φ (Circle.exp v)).val,(φ (Circle.exp u)).val,
      avoid cut.p_X cut.p_Y,avoid cut.q_X cut.q_Y,?_⟩
    intro J hJ hJC hJA hJD
    let K : Set C := Subtype.val ⁻¹' J
    have hK_image : Subtype.val '' K = J := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x,hJC hx⟩,hx,rfl⟩
    have hK : IsPreconnected K :=
      IsInducing.subtypeVal.isPreconnected_image.mp (hK_image ▸ hJ)
    let g (z : C) := (e z).val
    have hg : Continuous g := continuous_subtype_val.comp e.continuous
    by_contra! h
    apply cut.sep (g '' K) (hK.image g hg.continuousOn) (by
      rintro _ ⟨z,_,rfl⟩
      exact (e z).2)
    · rintro ⟨z,hz,he⟩
      have hz' : z = φ (Circle.exp v) := e.injective (Subtype.ext (he.trans (by simp [e])))
      exact h.1 (hz' ▸ hz)
    · rintro ⟨z,hz,he⟩
      have hz' : z = φ (Circle.exp u) := e.injective (Subtype.ext (he.trans (by simp [e])))
      exact h.2 (hz' ▸ hz)
    · obtain ⟨_,hx,⟨a,ha,rfl⟩⟩ := hJA
      have haB : a ∈ B := hbar ▸ hF.1 ha
      exact ⟨q a,⟨⟨point a,hp a haB⟩,hx,(hq a haB).symm⟩,putA a ha⟩
    · obtain ⟨_,hx,⟨a,ha,rfl⟩⟩ := hJD
      have haB : a ∈ B := hbar ▸ hF.2.1 ha
      exact ⟨q a,⟨⟨point a,hp a haB⟩,hx,(hq a haB).symm⟩,putD a ha⟩

private theorem segmentFence {V : Type} {Ω : CyclicPerm V} {A : Set V}
    (hA : twSegment Ω A) : Ω.IsFence A (Ω.bar \ A) := by
  refine ⟨hA.1,sdiff_subset,disjoint_sdiff_right,union_sdiff_cancel hA.1,?_⟩
  intro a ha c hc _ b hb d hd _ h
  rcases h with h | h
  · exact hA.2 ha hc hb.2 hd.2 h
  · exact hA.2 ha hc hd.2 hb.2
      (Ω.isClockwise4_rotate (Ω.isClockwise4_rotate (Ω.isClockwise4_rotate h)))

private theorem exists_change {P : ℕ → Prop} {a b : ℕ}
    (hab : a ≤ b) (h : ¬ (P a ↔ P b)) :
    ∃ k, a ≤ k ∧ k < b ∧ ¬ (P k ↔ P (k + 1)) := by
  classical
  by_contra! h'
  have stable (b : ℕ) (hab : a ≤ b) :
      (∀ k, a ≤ k → k < b → (P k ↔ P (k+1))) → (P a ↔ P b) := by
    induction b, hab using Nat.le_induction with
    | base => intro _; rfl
    | succ b hab ih =>
      intro hs
      exact (ih (fun k hk hk' => hs k hk (by omega))).trans (hs b hab (by omega))
  exact h (stable b hab h')

/-- Each path between the two sides of a fence crosses a cut in the cuff
enumeration. At most two cuts suffice, because the boundary gaps have
disjoint interiors. -/
theorem depthOfCuffIntervals {S V : Type} [TopologicalSpace S]
    {C : Set S} (φ : Circle ≃ₜ C) (point : V → S)
    {G : SimpleGraph V} {n d : ℕ} (f : Fin n → V)
    (hne : (range f).Nonempty) (hinj : InjOn point (range f))
    (hC : ∀ x ∈ range f, point x ∈ C)
    (J : Fin (n-1) → Set S)
    (arcs : ∀ i, IsPreconnected (J i) ∧ J i ⊆ C ∧
      point (f ⟨i.val, by have := i.isLt; omega⟩) ∈ J i ∧
      point (f ⟨i.val + 1, by have := i.isLt; omega⟩) ∈ J i)
    (meet : ∀ i j, i ≠ j → J i ∩ J j ⊆ point '' range f)
    (width : ∀ e : ℕ, e ≤ n → ¬ HasDisjointPaths G
      (f '' {i | i.val < e}) (f '' {i | e ≤ i.val}) (d+1)) :
    ∃ Ω : CyclicPerm V, Ω.bar = range f ∧ IsNaturalOrderFrom point Ω C ∧
      twDepthAtMost G Ω (2*d) := by
  classical
  obtain ⟨Ω,hbar,hOrder,hCuts⟩ := circleOrderWithCuts φ point (finite_range f) hne hinj hC
  refine ⟨Ω,hbar,hOrder,twDepthAtMost_of_complementary_intervals ?_⟩
  intro A hA
  rintro ⟨P,hP⟩
  let B := Ω.bar \ A
  obtain ⟨u,v,hu,hv,hCut⟩ := hCuts A B (segmentFence hA)
    ⟨(P ⟨0,by omega⟩).first,(P ⟨0,by omega⟩).first_mem⟩
    ⟨(P ⟨0,by omega⟩).last,(P ⟨0,by omega⟩).last_mem⟩
  let side (j : ℕ) : Prop := ∃ hj : j < n, f ⟨j,hj⟩ ∈ A
  have side_iff (i : Fin n) : side i.val ↔ f i ∈ A :=
    ⟨fun ⟨_,hi⟩ => hi,fun hi => ⟨i.isLt,hi⟩⟩
  let changes (k : Fin (n-1)) : Prop := ¬ (side k.val ↔ side (k.val+1))
  have cover (k : Fin (n-1)) (hk : changes k) : u ∈ J k ∨ v ∈ J k := by
    let i : Fin n := ⟨k.val,by have := k.isLt; omega⟩
    let j : Fin n := ⟨k.val+1,by have := k.isLt; omega⟩
    have hi : f i ∈ Ω.bar := hbar ▸ mem_range_self i
    have hj : f j ∈ Ω.bar := hbar ▸ mem_range_self j
    have hk' : ¬ (f i ∈ A ↔ f j ∈ A) :=
      fun he => hk ((side_iff i).trans (he.trans (side_iff j).symm))
    have atEnd : (f i ∈ A ∧ f j ∈ B) ∨ (f j ∈ A ∧ f i ∈ B) := by
      by_cases h : f i ∈ A
      · exact Or.inl ⟨h,hj,fun hj' => hk' ⟨fun _ => hj',fun _ => h⟩⟩
      · exact Or.inr ⟨by by_contra hj'; exact hk' ⟨fun hi' => False.elim (h hi'),
          fun hj'' => False.elim (hj' hj'')⟩,hi,h⟩
    obtain ⟨hconn,hsub,hstart,hend⟩ := arcs k
    rcases atEnd with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact hCut _ hconn hsub ⟨_,hstart,mem_image_of_mem _ ha⟩
        ⟨_,hend,mem_image_of_mem _ hb⟩
    · exact hCut _ hconn hsub ⟨_,hend,mem_image_of_mem _ ha⟩
        ⟨_,hstart,mem_image_of_mem _ hb⟩
  let cut {k : Fin (n-1)} (_ : changes k) : Bool := if u ∈ J k then false else true
  have cutInj {i j : Fin (n-1)} {hi : changes i} {hj : changes j}
      (he : cut hi = cut hj) : i = j := by
    by_contra hn
    by_cases hui : u ∈ J i
    · have huj : u ∈ J j := by simpa [cut,hui] using he
      exact hu (meet i j hn ⟨hui,huj⟩)
    · have huj : u ∉ J j := by simpa [cut,hui] using he
      exact hv (meet i j hn ⟨(cover i hi).resolve_left hui,(cover j hj).resolve_left huj⟩)
  let nPaths := 2*d+1
  have crosses (i : Fin nPaths) : ∃ k, changes k ∧
      ((((P i).first ∈ f '' {j | j.val < k.val+1}) ∧
        (P i).last ∈ f '' {j | k.val+1 ≤ j.val}) ∨
       ((P i).last ∈ f '' {j | j.val < k.val+1}) ∧
        (P i).first ∈ f '' {j | k.val+1 ≤ j.val}) := by
    obtain ⟨a,ha⟩ := (show (P i).first ∈ range f from hbar ▸ hA.1 (P i).first_mem)
    obtain ⟨b,hb⟩ := (show (P i).last ∈ range f from hbar ▸ (P i).last_mem.1)
    have hsa : side a.val := (side_iff a).mpr (ha ▸ (P i).first_mem)
    have hsb : ¬ side b.val := fun h => (P i).last_mem.2 (hb ▸ (side_iff b).mp h)
    rcases le_total a.val b.val with hab | hba
    · obtain ⟨k,hak,hkb,hk⟩ := exists_change hab (fun h => hsb (h.mp hsa))
      exact ⟨⟨k,by have := b.isLt; omega⟩,hk,Or.inl
        ⟨⟨a,by change a.val < k+1; omega,ha⟩,b,by change k+1 ≤ b.val; omega,hb⟩⟩
    · obtain ⟨k,hbk,hka,hk⟩ := exists_change hba (fun h => hsb (h.mpr hsa))
      exact ⟨⟨k,by have := a.isLt; omega⟩,hk,Or.inr
        ⟨⟨b,by change b.val < k+1; omega,hb⟩,a,by change k+1 ≤ a.val; omega,ha⟩⟩
  choose k hk hdir using crosses
  let bit (i : Fin nPaths) : Bool := cut (hk i)
  have fiber (b : Bool) : Fintype.card {i // bit i = b} ≤ d := by
    by_contra! hb
    let e : Fin (d+1) ↪ {i // bit i = b} :=
      (Fin.castLEEmb (n := d+1) (m := Fintype.card {i // bit i = b}) (by omega)).trans
        (Fintype.equivFin _).symm.toEmbedding
    let ix (i : Fin (d+1)) : Fin nPaths := (e i).val
    let t := k (ix ⟨0,by omega⟩)
    have ht (i : Fin (d+1)) : k (ix i) = t :=
      cutInj (hi := hk (ix i)) (hj := hk (ix ⟨0,by omega⟩))
        ((e i).prop.trans (e ⟨0,by omega⟩).prop.symm)
    have fwd (i : Fin (d+1)) :
        ∃ q : PathFromTo G (f '' {j | j.val < t.val+1}) (f '' {j | t.val+1 ≤ j.val}),
          {x | x ∈ q.walk.support} ⊆ {x | x ∈ (P (ix i)).walk.support} := by
      have hd := hdir (ix i)
      rw [ht i] at hd
      rcases hd with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨⟨_,_,_,(P (ix i)).isPath,ha,hb⟩,Subset.rfl⟩
      · exact ⟨⟨_,_,(P (ix i)).walk.reverse,(P (ix i)).isPath.reverse,ha,hb⟩,
          fun x hx => by simpa using hx⟩
    choose q hq using fwd
    apply width (t.val+1) (by have := t.isLt; omega)
    exact ⟨q,fun i j hij => (hP (fun h => hij (e.injective (Subtype.ext h)))).mono (hq i) (hq j)⟩
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv bit)
  rw [Fintype.card_sigma,Fintype.card_fin] at hcard
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) (fun b _ => fiber b)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul] at hle
  omega

namespace CappedArrangement

open GM17

variable {V : Type} [Finite V] {G : SimpleGraph V} {η T} (A : CappedArrangement G η T)

attribute [local instance] CappedArrangement.topology

/-- The transported natural order and transaction depth of each exceptional
society. A path is charged to a linear cuff cut, with at most two cuts
needed for any one fence. -/
theorem cuffDepth {S : Type} [TopologicalSpace S] (ψ : A.Space ≃ₜ S)
    (i : A.ActivePart) (hi : i ∉ A.ordinaryParts) :
    ∃ Ω : CyclicPerm (A.apexSegregation.society i).verts,
      Ω.bar = Subtype.val ⁻¹' A.apexSegregation.boundary i ∧
      IsNaturalOrderFrom ((ψ ∘ A.segregation.point) ∘ Subtype.val) Ω
        (discBd (ψ '' A.segregation.disc i.val)) ∧
      twDepthAtMost (A.apexSegregation.society i).coe Ω (2*(2*A.width+2)) := by
  classical
  let : T2Space A.Space := A.hausdorff
  let D := A.segregation.disc i.val
  have hD : IsClosedDisc (ψ '' D) :=
    (A.segregation.disc_closed i.val i.property).image ψ.continuous.continuousOn
      ψ.symm.continuous.continuousOn (fun x _ => ψ.symm_apply_apply x) |>.1
  obtain ⟨φ⟩ := hD.isOArc_discBd
  have hPlane : discBd (ψ '' D) = ψ '' discBd D := discBd_image ψ.isEmbedding _
  obtain ⟨idx,hIdx⟩ := i
  cases idx with
  | none =>
    refine ⟨GM09.emptyCyclicPerm,rfl,⟨⟨φ⟩,φ,fun _ hx => hx.elim,?_⟩,?_⟩
    · intro x y z h
      exact ((CyclicPerm.isClockwise3_iff.mp h).2.2.2.1 : x ∈ (∅ : Set _)).elim
    · intro X Y hX _ _ m L _
      by_contra! hm
      exact (hX.1 (L.first_mem ⟨0,by omega⟩)).elim
  | some idx =>
    cases idx with
    | inl c => exact (hi ⟨c,rfl⟩).elim
    | inr Θ =>
      obtain ⟨n,C,J,hRange,hJ,hInter,hWidth⟩ := A.segregation.vortex Θ
      let i : A.ActivePart := ⟨some (.inr Θ),hIdx⟩
      let q : Fin n → V := A.portrayal.nodeVertex ∘ C.node
      have hQ : range q = A.apexSegregation.boundary i := hRange
      let f (j : Fin n) : (A.apexSegregation.society i).verts :=
        ⟨q j,A.apexSegregation.boundary_subset i (hQ ▸ mem_range_self j)⟩
      have hbar : range f = Subtype.val ⁻¹' A.apexSegregation.boundary i := by
        ext x
        constructor
        · rintro ⟨j,rfl⟩
          change q j ∈ A.apexSegregation.boundary i
          exact hQ ▸ mem_range_self j
        · intro hx
          obtain ⟨j,hj⟩ := hQ.symm ▸ (show x.val ∈ A.apexSegregation.boundary i from hx)
          exact ⟨j,Subtype.ext hj⟩
      let point (x : (A.apexSegregation.society i).verts) := ψ (A.segregation.point x.val)
      have hPt : point '' range f = ψ '' (A.segregation.point '' range q) := by
        rw [← image_comp, ← range_comp, ← range_comp]
        rfl
      have hInj : InjOn point (range f) := by
        intro x hx y hy he
        obtain ⟨a,rfl⟩ := hx
        obtain ⟨b,rfl⟩ := hy
        have hNode (j : Fin n) : q j ∈ A.portrayal.nodeVertex '' A.portrayal.Γ.N :=
          ⟨C.node j, (C.range_node ▸ mem_range_self j :
            C.node j ∈ A.portrayal.Γ.N ∩ Θ.val).1,rfl⟩
        exact Subtype.ext (A.segregation.point_injective (hNode a) (hNode b) (ψ.injective he))
      have hOn (x : (A.apexSegregation.society i).verts) (hx : x ∈ range f) :
          point x ∈ discBd (ψ '' D) := by
        obtain ⟨j,rfl⟩ := hx
        rw [hPlane]
        exact mem_image_of_mem ψ ((hJ j).2.1 (Surface.IsLineWithEnds.left_mem (hJ j).1))
      let r (j : Fin (n-1)) : Fin n := ⟨j.val,by have := j.isLt; omega⟩
      have hr : Injective r := fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
      have hArc (j : Fin (n-1)) :
          IsPreconnected (ψ '' J (r j)) ∧ ψ '' J (r j) ⊆ discBd (ψ '' D) ∧
            point (f ⟨j.val,by have := j.isLt; omega⟩) ∈ ψ '' J (r j) ∧
            point (f ⟨j.val+1,by have := j.isLt; omega⟩) ∈ ψ '' J (r j) := by
        have hL := (hJ (r j)).1
        refine ⟨(GM17.IsLineWithEnds.isPreconnected hL).image ψ ψ.continuous.continuousOn,
          hPlane.symm ▸ image_mono (hJ (r j)).2.1,
          mem_image_of_mem ψ (Surface.IsLineWithEnds.left_mem hL),?_⟩
        apply mem_image_of_mem ψ
        have hsucc : cyclicSucc (by have := C.two_le; omega) (r j) =
            (⟨j.val+1,by have := j.isLt; omega⟩ : Fin n) := by
          apply Fin.ext
          change (j.val + 1) % n = j.val + 1
          exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
        exact hsucc ▸ Surface.IsLineWithEnds.right_mem hL
      have hMeet (j k : Fin (n-1)) (hjk : j ≠ k) :
          (ψ '' J (r j)) ∩ (ψ '' J (r k)) ⊆ point '' range f := by
        rw [hPt, show range q = ExtDT2014.portrayalPartBoundary A.portrayal (.inr Θ) from hRange,
          ← image_inter ψ.injective]
        exact image_mono (hInter _ _ (hr.ne hjk))
      have hWidth' (e : ℕ) (he : e ≤ n) : ¬ HasDisjointPaths
          (A.apexSegregation.society i).coe (f '' {j | j.val < e})
            (f '' {j | e ≤ j.val}) (2*A.width+2+1) := by
        rintro ⟨P,hP⟩
        let ι : (A.apexSegregation.society i).coe →g
            (A.segregation.graph i.val).skeleton := ⟨Subtype.val,fun h => h⟩
        apply hWidth 0 e he
        refine ⟨fun j => ⟨(P j).first.val,(P j).last.val,(P j).walk.map ι,
          (Walk.isPath_map_iff_of_injective (f := ι) (p := (P j).walk)
            Subtype.val_injective).mpr (P j).isPath,?_,?_⟩,?_⟩
        · obtain ⟨k,hk,h⟩ := (P j).first_mem
          exact ⟨k,⟨Nat.zero_le _,hk⟩,congrArg Subtype.val h⟩
        · obtain ⟨k,hk,h⟩ := (P j).last_mem
          exact ⟨k,Or.inr hk,congrArg Subtype.val h⟩
        · intro j k hjk
          apply Set.disjoint_left.mpr
          intro x hx hy
          change x ∈ ((P j).walk.map ι).support at hx
          change x ∈ ((P k).walk.map ι).support at hy
          obtain ⟨y,hy',hyx⟩ := List.mem_map.mp (Walk.support_map (f := ι) _ ▸ hx)
          obtain ⟨z,hz',hzx⟩ := List.mem_map.mp (Walk.support_map (f := ι) _ ▸ hy)
          have hyz : y = z := Subtype.ext (hyx.trans hzx.symm)
          exact Set.disjoint_left.mp (hP hjk) hy' (hyz.symm ▸ hz')
      have hn := C.two_le
      obtain ⟨Ω,hΩ,hOrder,hDepth⟩ := depthOfCuffIntervals φ point f
        ⟨f ⟨0,by omega⟩,mem_range_self _⟩ hInj hOn (fun j => ψ '' J (r j)) hArc hMeet hWidth'
      exact ⟨Ω,hΩ.trans hbar,hOrder,hDepth⟩

end CappedArrangement

end Paper2.Integration
