module

public import Paper2.ExtLinkages.KomanGeometry
public import Paper2.Surfaces.ArcDrawing
public import Paper2.Surfaces.SquareQuotients
public import Paper2.Surfaces.Templates
import GraphMinor.Surface.ArcTools
import GraphMinor.Surface.SurfacePull
import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Paper2.Integration.Koman

open GraphMinor Surface Set Topology SimpleGraph
open Paper2.Surfaces
open Paper2.ExtLinkages.Koman

theorem squareRel_iff (p q : Square) :
    squareRel p q ↔ Relation.EqvGen kleinSide p q := by
  rw [klein_eqv_iff]
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  have opp (a b : Interval) : opposite a.val b.val ↔ OnSide a ∧ b = unitInterval.symm a := by
    constructor
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
      · have ha' : a = 0 := Subtype.ext ha
        have hb' : b = 1 := Subtype.ext hb
        simp [ha', hb', OnSide]
      · have ha' : a = 1 := Subtype.ext ha
        have hb' : b = 0 := Subtype.ext hb
        simp [ha', hb', OnSide]
    · rintro ⟨ha,rfl⟩
      rcases ha with ha | ha <;> subst a <;> norm_num [opposite]
  have flip (a b : Interval) : a.val + b.val = 1 ↔ b = unitInterval.symm a := by
    rw [Subtype.ext_iff, unitInterval.coe_symm_eq]
    constructor <;> intro h <;> linarith
  have sameCorner (a b : Interval) (ha : OnSide a) (hb : OnSide b) :
      b = a ∨ b = unitInterval.symm a := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  constructor
  · rintro (h | ⟨h,hop⟩ | ⟨h,hop⟩ | ⟨hp,hq⟩)
    · exact ⟨false,false,by simp,by simp,h.symm⟩
    · obtain ⟨hx,hu⟩ := (opp x u).mp hop
      exact ⟨true,false,fun _ => hx,by simp,Prod.ext hu h.symm⟩
    · obtain ⟨hy,hv⟩ := (opp y v).mp hop
      exact ⟨false,true,by simp,fun _ => hy,Prod.ext ((flip x u).mp h) hv⟩
    · have hx : OnSide x := hp.1.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
      have hy : OnSide y := hp.2.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
      have hu : OnSide u := hq.1.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
      have hv : OnSide v := hq.2.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
      rcases sameCorner x u hx hu with hx' | hx' <;>
        rcases sameCorner y v hy hv with hy' | hy'
      · exact ⟨false,false,by simp,by simp,Prod.ext hx' hy'⟩
      · exact ⟨true,true,fun _ => hx,fun _ => hy,Prod.ext hx' hy'⟩
      · exact ⟨true,false,fun _ => hx,by simp,Prod.ext hx' hy'⟩
      · exact ⟨false,true,by simp,fun _ => hy,Prod.ext hx' hy'⟩
  · rintro ⟨h,v,hx,hy,he⟩
    rw [he]
    cases h <;> cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl
        ⟨(flip x (unitInterval.symm x)).mpr rfl, (opp y (unitInterval.symm y)).mpr ⟨hy rfl,rfl⟩⟩))
    · exact Or.inr (Or.inl ⟨rfl,(opp x (unitInterval.symm x)).mpr ⟨hx rfl,rfl⟩⟩)
    · right; right; right
      have hx' : x = 0 ∨ x = 1 := hx rfl
      have hy' : y = 0 ∨ y = 1 := hy rfl
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> norm_num [corner, kleinFlip]

/-- Identify the annular coordinates used by Koman with the square quotient. -/
noncomputable def kleinCoordinates : SurfaceKind.klein.Space ≃ₜ KleinBottle := by
  change Quotient (Relation.EqvGen.setoid kleinSide) ≃ₜ KleinBottle
  let f : Quotient (Relation.EqvGen.setoid kleinSide) → Quotient squareSetoid :=
    Quotient.map' id (fun p q h => (squareRel_iff p q).mpr h)
  let g : Quotient squareSetoid → Quotient (Relation.EqvGen.setoid kleinSide) :=
    Quotient.map' id (fun p q h => (squareRel_iff p q).mp h)
  have hf : Continuous f := isQuotientMap_quotient_mk'.continuous_iff.mpr
    continuous_quotient_mk'
  have hg : Continuous g := isQuotientMap_quotient_mk'.continuous_iff.mpr
    continuous_quotient_mk'
  exact (Homeomorph.mk ⟨f,g,fun q => Quotient.inductionOn q (fun _ => rfl),
    fun q => Quotient.inductionOn q (fun _ => rfl)⟩ hf hg).trans squareHomeomorph

private def InStrip (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 576 ∧ 0 ≤ p.2 ∧ p.2 ≤ 24

private instance : DecidablePred InStrip := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private def sameSite (p q : Point) : Prop :=
  q.2 = p.2 ∧ (q.1 = p.1 ∨ q.1 = p.1 - 576 ∨ q.1 = p.1 + 576 ∨
    (p.2 = 0 ∨ p.2 = 24) ∧ (q.1 = p.1 - 288 ∨ q.1 = p.1 + 288))

private instance (p q : Point) : Decidable (sameSite p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem clip_coords {z : ℝ × ℝ} (h : z ∈ stripRegion) : stripPoint (clip z) = z := by
  apply Prod.ext
  · exact congrArg Subtype.val (projIcc_of_mem (by norm_num) h.1)
  · exact congrArg Subtype.val (projIcc_of_mem (by norm_num) h.2)

private theorem realPoint_mem_strip {p : Point} (hp : InStrip p) :
    realPoint p ∈ stripRegion := by
  change ((0 : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ 576) ∧ ((0 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ 24)
  exact ⟨⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2.1⟩,
    ⟨by exact_mod_cast hp.2.2.1, by exact_mod_cast hp.2.2.2⟩⟩

/-- A labelled point in the square model, read in Koman's strip coordinates. -/
noncomputable def sitePoint (p : Point) : SurfaceKind.klein.Space :=
  kleinCoordinates.symm (project (realPoint p))

private theorem sitePoint_eq_iff {p q : Point} (hp : InStrip p) (hq : InStrip q) :
    sitePoint p = sitePoint q ↔ sameSite p q := by
  have hc := clip_coords (realPoint_mem_strip hp)
  have hd := clip_coords (realPoint_mem_strip hq)
  have hp₁ : ((clip (realPoint p)).1 : ℝ) = p.1 := congrArg Prod.fst hc
  have hp₂ : ((clip (realPoint p)).2 : ℝ) = p.2 := congrArg Prod.snd hc
  have hq₁ : ((clip (realPoint q)).1 : ℝ) = q.1 := congrArg Prod.fst hd
  have hq₂ : ((clip (realPoint q)).2 : ℝ) = q.2 := congrArg Prod.snd hd
  rw [sitePoint, sitePoint, kleinCoordinates.symm.injective.eq_iff]
  change Quotient.mk stripSetoid (clip (realPoint p)) =
    Quotient.mk stripSetoid (clip (realPoint q)) ↔ _
  rw [Quotient.eq]
  change rel (clip (realPoint p)) (clip (realPoint q)) ↔ _
  unfold rel onCuff
  rw [hp₁,hp₂,hq₁,hq₂]
  have hy : (q.2 : ℝ) = (p.2 : ℝ) ↔ q.2 = p.2 := Int.cast_inj
  have hcuff : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 24 ↔ p.2 = 0 ∨ p.2 = 24 := by
    constructor
    · rintro (h | h)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    · rintro (h | h)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
  rw [hy,hcuff]
  constructor
  · rintro ⟨hy,k,hx,hk⟩
    have hx' : q.1 = p.1 + 288 * k := by exact_mod_cast hx
    obtain ⟨hp₀, hp₁, _, _⟩ := hp
    obtain ⟨hq₀, hq₁, _, _⟩ := hq
    refine ⟨hy, ?_⟩
    rcases hk with ⟨j,hj⟩ | h
    · omega
    · omega
  · rintro ⟨hy,h | h | h | ⟨h,h' | h'⟩⟩
    · exact ⟨hy,0,by exact_mod_cast (show q.1 = p.1 + 288 * 0 by omega), Or.inl ⟨0,rfl⟩⟩
    · exact ⟨hy,-2,by exact_mod_cast (show q.1 = p.1 + 288 * (-2) by omega),
        Or.inl ⟨-1,by decide⟩⟩
    · exact ⟨hy,2,by exact_mod_cast (show q.1 = p.1 + 288 * 2 by omega),
        Or.inl ⟨1,by decide⟩⟩
    · exact ⟨hy,-1,by exact_mod_cast (show q.1 = p.1 + 288 * (-1) by omega),Or.inr h⟩
    · exact ⟨hy,1,by exact_mod_cast (show q.1 = p.1 + 288 * 1 by omega),Or.inr h⟩

/-- A drawn edge follows one segment or two with a shared bend. -/
private structure Route where
  first : Segment
  continuation : Option Point

private def Route.start (r : Route) : Point := r.first.1

private def Route.finish (r : Route) : Point := r.continuation.getD r.first.2

private def Route.segments (r : Route) : List Segment :=
  r.first :: (r.continuation.map fun v => (r.first.2,v)).toList

private def Route.sites (r : Route) : List Point :=
  r.first.1 :: r.first.2 :: r.continuation.toList

private theorem Route.endpoints_mem (r : Route) {S : Segment} (hS : S ∈ r.segments) :
    S.1 ∈ r.sites ∧ S.2 ∈ r.sites := by
  rcases r with ⟨S₀,_ | z⟩ <;> simp [Route.segments, Route.sites] at hS ⊢
  · subst S
    simp
  · rcases hS with rfl | rfl <;> simp

private theorem Route.start_mem (r : Route) : r.start ∈ r.sites := by
  simp [Route.start, Route.sites]

private theorem Route.finish_mem (r : Route) : r.finish ∈ r.sites := by
  rcases r with ⟨S,_ | z⟩ <;> simp [Route.finish, Route.sites]

private def commonRoutes : List Route :=
  ((common.take 17).map fun S => ⟨S,none⟩) ++
    [⟨((0,0),(72,3)),some (144,0)⟩,⟨((216,0),(288,3)),some (360,0)⟩]

private def cutRoutes : List Route :=
  commonRoutes ++ ((cutSegments.drop 21).map fun S => ⟨S,none⟩)

private def deletedRoutes : List Route :=
  commonRoutes ++ ((deletedSegments.drop 21).map fun S => ⟨S,none⟩)

private def cutPos : Fin 11 → Point :=
  ![(144,0),(0,24),(216,0),(96,24),(0,0),(72,0),(192,24),(468,6),(474,6),(480,8),(464,8)]

private def deletedPos : Fin 7 → Point :=
  ![(144,0),(0,24),(0,0),(72,0),(216,0),(96,24),(192,24)]

private def cutEnds : Fin 23 → Fin 11 × Fin 11 :=
  ![(4,5),(5,0),(0,2),(2,4),(1,3),(3,6),(6,1),(4,1),(4,3),(4,6),(0,6),(2,6),
    (5,6),(5,1),(5,3),(0,3),(2,1),(4,0),(2,5),(0,7),(9,1),(2,8),(10,3)]

private def deletedEnds : Fin 20 → Fin 7 × Fin 7 :=
  ![(2,3),(3,0),(0,4),(4,2),(1,5),(5,6),(6,1),(2,1),(2,5),(2,6),(0,6),(4,6),
    (3,6),(3,1),(3,5),(0,5),(4,1),(2,0),(4,3),(4,5)]

private def allIn {α : Type} (xs : List α) (P : α → Prop) : Prop := ∀ a ∈ xs, P a

private instance {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P] :
    Decidable (allIn xs P) := List.decidableBAll P xs

private def edgeSpec {n m : ℕ} (ends : Fin m → Fin n × Fin n) (x y : Fin n) : Prop :=
  ∃ i, pair (ends i).1 (ends i).2 x y

private instance {n m : ℕ} (ends : Fin m → Fin n × Fin n) (x y : Fin n) :
    Decidable (edgeSpec ends x y) := inferInstanceAs (Decidable (∃ i, pair (ends i).1 (ends i).2 x y))

private instance : DecidableRel kleinMissing.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private instance (u v : Fin 11) : Decidable (kleinCutRelation u v) := by
  unfold kleinCutRelation
  infer_instance

private instance : DecidableRel kleinCut.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private noncomputable def segmentCurve (S : Segment) : Set SurfaceKind.klein.Space :=
  (kleinCoordinates.symm ∘ project) '' trace S

private noncomputable def routeCurve (r : Route) : Set SurfaceKind.klein.Space :=
  ⋃ S ∈ r.segments, segmentCurve S

private structure LayoutRecipe {n m : ℕ} (G : SimpleGraph (Fin n))
    (site : Fin n → Point) (route : Fin m → Route) (ends : Fin m → Fin n × Fin n)
    (raw : List Segment) : Prop where
  raw_source : raw = cutSegments ∨ raw = deletedSegments
  site_inside : ∀ i, InStrip (site i)
  sites_distinct : ∀ i j, sameSite (site i) (site j) → i = j
  incidence : ∀ u v, G.Adj u v ↔ edgeSpec ends u v
  unique_edge : ∀ i j, pair (ends i).1 (ends i).2 (ends j).1 (ends j).2 → i = j
  ends_distinct : ∀ i, (ends i).1 ≠ (ends i).2
  no_isolated : ∀ u, ∃ i, u = (ends i).1 ∨ u = (ends i).2
  start_correct : ∀ i, sameSite (route i).start (site (ends i).1)
  finish_correct : ∀ i, sameSite (route i).finish (site (ends i).2)
  inside : ∀ i, allIn (route i).sites InStrip
  raw_mem : ∀ i, allIn (route i).segments (· ∈ raw)
  separate_segments : ∀ i j, i ≠ j → allIn (route i).segments (· ∉ (route j).segments)
  separate_at_bends : ∀ i j, i ≠ j →
    allIn (route i).sites (fun p => allIn (route j).sites (fun q =>
      sameSite p q → p = (route i).start ∨ p = (route i).finish))
  bend : ∀ i, allIn (route i).continuation.toList (fun z =>
    (route i).first ≠ ((route i).first.2,z) ∧
      ¬ sameSite (route i).first.1 z ∧
      ¬ sameSite (route i).first.1 (route i).first.2 ∧
      ¬ sameSite (route i).first.2 z)

private abbrev cutRoute (i : Fin 23) : Route := cutRoutes.get i
private abbrev deletedRoute (i : Fin 20) : Route := deletedRoutes.get i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem cutRecipe : LayoutRecipe kleinCut cutPos cutRoute cutEnds cutSegments where
  raw_source := Or.inl rfl
  site_inside := by decide
  sites_distinct := by decide
  incidence := by decide
  unique_edge := by decide
  ends_distinct := by decide
  no_isolated := by decide
  start_correct := by decide
  finish_correct := by decide
  inside := by decide
  raw_mem := by decide
  separate_segments := by decide
  separate_at_bends := by decide
  bend := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem deletedRecipe : LayoutRecipe kleinMissing deletedPos deletedRoute deletedEnds deletedSegments where
  raw_source := Or.inr rfl
  site_inside := by decide
  sites_distinct := by decide
  incidence := by decide
  unique_edge := by decide
  ends_distinct := by decide
  no_isolated := by decide
  start_correct := by decide
  finish_correct := by decide
  inside := by decide
  raw_mem := by decide
  separate_segments := by decide
  separate_at_bends := by decide
  bend := by decide

private theorem segment_line {raw : List Segment} (hs : raw = cutSegments ∨ raw = deletedSegments)
    {S : Segment} (hS : S ∈ raw) :
    IsLineWithEnds (segmentCurve S) (sitePoint S.1) (sitePoint S.2) := by
  let : T2Space KleinBottle := kleinCoordinates.symm.isEmbedding.t2Space
  have hd := IsLineWithEnds.map_of_embedding kleinCoordinates.symm.isEmbedding (edgePath_arc hs hS)
  rw [image_image] at hd
  exact hd

private theorem segment_inter_endpoints {raw : List Segment}
    (hs : raw = cutSegments ∨ raw = deletedSegments)
    {S T : Segment} (hS : S ∈ raw) (hT : T ∈ raw) (hne : S ≠ T) {x : SurfaceKind.klein.Space}
    (hx : x ∈ segmentCurve S ∩ segmentCurve T) :
    (x = sitePoint S.1 ∨ x = sitePoint S.2) ∧ (x = sitePoint T.1 ∨ x = sitePoint T.2) := by
  obtain ⟨⟨u,hu,rfl⟩,v,hv,he⟩ := hx
  obtain ⟨h₁,h₂⟩ := quotient_segments_meet_at_ends hs hS hT hne hu hv
    (kleinCoordinates.symm.injective he.symm)
  exact ⟨h₁.imp (congrArg _) (congrArg _),
    h₂.imp (fun h => he.symm.trans (congrArg _ h)) (fun h => he.symm.trans (congrArg _ h))⟩

set_option maxHeartbeats 1500000 in
private theorem route_line {n m : ℕ} {G : SimpleGraph (Fin n)} {site route ends raw}
    (R : LayoutRecipe (m := m) G site route ends raw) (i : Fin m) :
    IsLineWithEnds (routeCurve (route i)) (sitePoint (site (ends i).1)) (sitePoint (site (ends i).2)) := by
  have hs := (sitePoint_eq_iff (R.inside i _ (route i).start_mem) (R.site_inside _)).mpr
    (R.start_correct i)
  have ht := (sitePoint_eq_iff (R.inside i _ (route i).finish_mem) (R.site_inside _)).mpr
    (R.finish_correct i)
  rw [← hs, ← ht]
  have hmem := R.raw_mem i
  have hins := R.inside i
  have hb := R.bend i
  generalize hr : route i = r at hmem hins hb ⊢
  rcases r with ⟨S,_ | z⟩
  · simpa [routeCurve, Route.segments, Route.start, Route.finish] using
      segment_line R.raw_source (hmem _ (by simp [Route.segments]))
  · have hmS : S ∈ raw := hmem _ (by simp [Route.segments])
    have hmT : (S.2,z) ∈ raw := hmem _ (by simp [Route.segments])
    obtain ⟨hne,hEnds,hab,hbc⟩ := hb z (by simp)
    have hA : InStrip S.1 := hins _ (by simp [Route.sites])
    have hB : InStrip S.2 := hins _ (by simp [Route.sites])
    have hC : InStrip z := hins _ (by simp [Route.sites])
    have hmeet : segmentCurve S ∩ segmentCurve (S.2,z) = {sitePoint S.2} := by
      apply subset_antisymm
      · intro x hx
        obtain ⟨ha,hb⟩ := segment_inter_endpoints R.raw_source hmS hmT hne hx
        refine mem_singleton_iff.mpr (ha.resolve_left fun he => ?_)
        rcases hb with h | h
        · exact hab ((sitePoint_eq_iff hA hB).mp (he.symm.trans h))
        · exact hEnds ((sitePoint_eq_iff hA hC).mp (he.symm.trans h))
      · rintro x rfl
        obtain ⟨e,_,h₁⟩ := segment_line R.raw_source hmS
        obtain ⟨f,h₀,_⟩ := segment_line R.raw_source hmT
        exact ⟨h₁ ▸ (e 1).property,h₀ ▸ (f 0).property⟩
    have hcurve : routeCurve ⟨S,some z⟩ = segmentCurve S ∪ segmentCurve (S.2,z) := by
      ext x
      constructor
      · intro hx
        obtain ⟨T,hT,hxT⟩ := mem_iUnion₂.mp hx
        have hT' : T = S ∨ T = (S.2,z) := by simpa [Route.segments] using hT
        rcases hT' with rfl | rfl
        · exact Or.inl hxT
        · exact Or.inr hxT
      · rintro (hx | hx)
        · exact mem_iUnion₂.mpr ⟨S,by simp [Route.segments],hx⟩
        · exact mem_iUnion₂.mpr ⟨(S.2,z),by simp [Route.segments],hx⟩
    change IsLineWithEnds (routeCurve ⟨S,some z⟩) (sitePoint S.1) (sitePoint z)
    rw [hcurve]
    exact IsLineWithEnds.union (x := sitePoint S.2) (segment_line R.raw_source hmS)
      (segment_line R.raw_source hmT) hmeet

private theorem routes_meet_at_ends {n m : ℕ} {G : SimpleGraph (Fin n)} {site route ends raw}
    (R : LayoutRecipe (m := m) G site route ends raw) {i j : Fin m} (hij : i ≠ j)
    {x : SurfaceKind.klein.Space} (hx : x ∈ routeCurve (route i) ∩ routeCurve (route j)) :
    x = sitePoint (site (ends i).1) ∨ x = sitePoint (site (ends i).2) := by
  obtain ⟨S,hS,hxS⟩ := mem_iUnion₂.mp hx.1
  obtain ⟨T,hT,hxT⟩ := mem_iUnion₂.mp hx.2
  have hne : S ≠ T := fun h => R.separate_segments i j hij S hS (h ▸ hT)
  obtain ⟨ha,hb⟩ := segment_inter_endpoints R.raw_source (R.raw_mem i S hS)
    (R.raw_mem j T hT) hne ⟨hxS,hxT⟩
  have left : ∃ p ∈ (route i).sites, x = sitePoint p :=
    ha.elim (fun h => ⟨S.1,((route i).endpoints_mem hS).1,h⟩)
      (fun h => ⟨S.2,((route i).endpoints_mem hS).2,h⟩)
  have right : ∃ p ∈ (route j).sites, x = sitePoint p :=
    hb.elim (fun h => ⟨T.1,((route j).endpoints_mem hT).1,h⟩)
      (fun h => ⟨T.2,((route j).endpoints_mem hT).2,h⟩)
  obtain ⟨p,hp,hp'⟩ := left
  obtain ⟨q,hq,hq'⟩ := right
  have he := (sitePoint_eq_iff (R.inside i p hp) (R.inside j q hq)).mp (hp'.symm.trans hq')
  rcases R.separate_at_bends i j hij p hp q hq he with he | he
  · rw [he] at hp' hp
    exact Or.inl (hp'.trans ((sitePoint_eq_iff (R.inside i _ hp) (R.site_inside _)).mpr
      (R.start_correct i)))
  · rw [he] at hp' hp
    exact Or.inr (hp'.trans ((sitePoint_eq_iff (R.inside i _ hp) (R.site_inside _)).mpr
      (R.finish_correct i)))

private theorem site_incidence {n m : ℕ} {G : SimpleGraph (Fin n)} {site route ends raw}
    (R : LayoutRecipe (m := m) G site route ends raw) (i : Fin m) (v : Fin n)
    (hv : sitePoint (site v) ∈ routeCurve (route i)) :
    sitePoint (site v) = sitePoint (site (ends i).1) ∨ sitePoint (site v) = sitePoint (site (ends i).2) := by
  obtain ⟨j,hj⟩ := R.no_isolated v
  by_cases he : i = j
  · subst j
    exact hj.imp (congrArg (sitePoint ∘ site)) (congrArg (sitePoint ∘ site))
  · have hother : sitePoint (site v) ∈ routeCurve (route j) := by
      obtain ⟨f,h₀,h₁⟩ := route_line R j
      rcases hj with rfl | rfl
      · exact h₀ ▸ (f 0).property
      · exact h₁ ▸ (f 1).property
    exact routes_meet_at_ends R he ⟨hv,hother⟩

private theorem arcInterior_ne_ends {t : unitInterval} (ht : t ∈ arcInterior) :
    t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · rintro rfl
    exact (lt_irrefl (0 : ℝ)) ht.1
  · rintro rfl
    exact (lt_irrefl (1 : ℝ)) ht.2

private theorem drawing_of_recipe {n m : ℕ} {G : SimpleGraph (Fin n)} {site route ends raw}
    (R : LayoutRecipe (m := m) G site route ends raw) :
    ∃ D : SimpleDrawing .klein G,
      (∀ v, (D.vertex v).val = sitePoint (site v)) ∧
      D.drawing.U = range (sitePoint ∘ site) ∪ ⋃ i, routeCurve (route i) := by
  classical
  let edgeAt (i : Fin m) : G.edgeSet :=
    ⟨s((ends i).1,(ends i).2),G.mem_edgeSet.mpr ((R.incidence _ _).mpr ⟨i,Or.inl ⟨rfl,rfl⟩⟩)⟩
  have hinj : Function.Injective edgeAt := by
    intro i j h
    exact (R.unique_edge j i (Sym2.eq_iff.mp (congrArg Subtype.val h))).symm
  have hsurj : Function.Surjective edgeAt := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨i,hi⟩ := (R.incidence _ _).mp (G.mem_edgeSet.mp he)
      exact ⟨i,Subtype.ext ((Sym2.eq_iff.mpr hi).symm)⟩
  let index := (Equiv.ofBijective edgeAt ⟨hinj,hsurj⟩).symm
  choose curve h₀ h₁ using fun e : G.edgeSet => route_line R (index e)
  let A : ArcLayout .klein (fun (v : Fin n) (e : G.edgeSet) => v ∈ e.val) := {
    point := ⟨sitePoint ∘ site,fun i j h =>
      R.sites_distinct i j ((sitePoint_eq_iff (R.site_inside _) (R.site_inside _)).mp h)⟩
    first e := (ends (index e)).1
    last e := (ends (index e)).2
    incident v e := by
      have he := congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofBijective edgeAt ⟨hinj,hsurj⟩) e)
      change s((ends (index e)).1,(ends (index e)).2) = e.val at he
      rw [← he,Sym2.mem_iff]
    arc e t := (curve e t).val
    continuous e := continuous_subtype_val.comp (curve e).continuous
    injective e _ _ h := (curve e).injective (Subtype.ext h)
    at_first := h₀
    at_last := h₁
    avoids_vertices := by
      intro e
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,rfl⟩ ⟨v,he⟩
      change sitePoint (site v) = ((curve e) t).val at he
      have hv : sitePoint (site v) ∈ routeCurve (route (index e)) := by
        rw [he]
        exact (curve e t).property
      rcases site_incidence R _ _ hv with h | h
      · have ht0 : t = 0 := (curve e).injective (Subtype.ext (he.symm.trans (h.trans (h₀ e).symm)))
        exact (arcInterior_ne_ends ht).1 ht0
      · have ht1 : t = 1 := (curve e).injective (Subtype.ext (he.symm.trans (h.trans (h₁ e).symm)))
        exact (arcInterior_ne_ends ht).2 ht1
    disjoint := by
      intro e g heg
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,rfl⟩ ⟨s,_,he⟩
      change ((curve g) s).val = ((curve e) t).val at he
      have hh := routes_meet_at_ends R (index.injective.ne heg)
        ⟨(curve e t).property,he ▸ (curve g s).property⟩
      rcases hh with h | h
      · have ht0 : t = 0 := (curve e).injective (Subtype.ext (h.trans (h₀ e).symm))
        exact (arcInterior_ne_ends ht).1 ht0
      · have ht1 : t = 1 := (curve e).injective (Subtype.ext (h.trans (h₁ e).symm))
        exact (arcInterior_ne_ends ht).2 ht1 }
  refine ⟨A.toLabelledDrawing,fun _ => rfl,?_⟩
  change range (sitePoint ∘ site) ∪ ⋃ e, range (fun t => (curve e t).val) = _
  congr 1
  have hRange (e : G.edgeSet) : range (fun t => (curve e t).val) = routeCurve (route (index e)) :=
    subset_antisymm (fun _ ⟨t,ht⟩ => ht ▸ (curve e t).property)
      (fun x hx => ⟨(curve e).symm ⟨x,hx⟩,congrArg Subtype.val ((curve e).apply_symm_apply ⟨x,hx⟩)⟩)
  simp only [hRange]
  exact index.surjective.iUnion_comp (fun i => routeCurve (route i))

/-- The deleted-edge Koman template, with bends suppressed. -/
theorem kleinMissing_drawing : Nonempty (SimpleDrawing .klein kleinMissing) := by
  obtain ⟨D,_,_⟩ := drawing_of_recipe deletedRecipe
  exact ⟨D⟩

/-- The cut Koman drawing and the labels of its four ports in perimeter order. -/
theorem kleinCut_drawing :
    ∃ D : SimpleDrawing .klein kleinCut,
      (∀ i : Fin 4, (D.vertex (Fin.natAdd 7 i)).val = sitePoint (rim[i.val]?.getD (0,0))) ∧
      D.drawing.U = kleinCoordinates.symm '' (⋃ S ∈ {S | S ∈ cutSegments}, project '' trace S) := by
  obtain ⟨D,hV,hU⟩ := drawing_of_recipe cutRecipe
  refine ⟨D,fun i => (hV _).trans ?_,?_⟩
  · fin_cases i <;> rfl
  have hcover : allIn cutSegments (fun S => ∃ i : Fin 23, S ∈ (cutRoute i).segments) := by decide
  have hv : range (sitePoint ∘ cutPos) ⊆ ⋃ i, routeCurve (cutRoute i) := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨i,hi | hi⟩ := cutRecipe.no_isolated v
    · obtain ⟨f,h₀,_⟩ := route_line cutRecipe i
      refine mem_iUnion.mpr ⟨i,?_⟩
      change sitePoint (cutPos v) ∈ routeCurve (cutRoute i)
      rw [hi,← h₀]
      exact (f 0).property
    · obtain ⟨f,_,h₁⟩ := route_line cutRecipe i
      refine mem_iUnion.mpr ⟨i,?_⟩
      change sitePoint (cutPos v) ∈ routeCurve (cutRoute i)
      rw [hi,← h₁]
      exact (f 1).property
  rw [hU, union_eq_right.mpr hv]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨S,hS,z,hz,rfl⟩ := mem_iUnion₂.mp hi
    exact ⟨project z,mem_iUnion₂.mpr ⟨S,cutRecipe.raw_mem i S hS,z,hz,rfl⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨S,hS,z,hz,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,hi⟩ := hcover S hS
    exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨S,hi,z,hz,rfl⟩⟩

end Paper2.Integration.Koman
