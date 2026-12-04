module

public import Paper2.HighTangle.TorsoExistence
public import Paper2.HighTangle.AnchoredFan
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A bramble supported on the indicated vertices, with hitting order at
least `k`. The union of two connected members is connected exactly when
the members touch. -/
def HasBrambleOn (G : SimpleGraph V) (K : Set V) (k : ℕ) : Prop :=
  ∃ F : Set (Set V), (∀ U ∈ F, U ⊆ K ∧ (G.induce U).Connected) ∧
    (∀ U ∈ F, ∀ W ∈ F, (G.induce (U ∪ W)).Connected) ∧
    ∀ Z : Set V, Z.ncard < k → ∃ U ∈ F, Disjoint Z U

theorem HasBrambleOn.le_ncard {K : Set V} {k : ℕ} (h : HasBrambleOn G K k) : k ≤ K.ncard := by
  obtain ⟨F, hF, _, hmiss⟩ := h
  by_contra! hk
  obtain ⟨U, hU, hd⟩ := hmiss K hk
  obtain ⟨v⟩ := (hF U hU).2.nonempty
  exact Set.disjoint_left.1 hd ((hF U hU).1 v.2) v.2

private theorem connected_image_of_embedding {X : Type} {H : SimpleGraph X}
    (f : H ↪g G) {A : Set X} (hA : (H.induce A).Connected) :
    (G.induce (f '' A)).Connected := by
  let map : H.induce A →g G.induce (f '' A) :=
    ⟨fun a => ⟨f a.val, a.val, a.2, rfl⟩, fun h => f.toHom.map_adj h⟩
  exact hA.map map (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

/-- An induced inclusion carries the bramble and its support without
changing its hitting order. -/
theorem HasBrambleOn.map_induced [Finite V] {A : Set V} {K : Set A} {k : ℕ}
    (h : HasBrambleOn (G.induce A) K k) : HasBrambleOn G (Subtype.val '' K) k := by
  obtain ⟨P, hP, hPQ, horder⟩ := h
  let f : G.induce A ↪g G := Embedding.induce A
  let image (U : Set A) : Set V := f '' U
  refine ⟨image '' P, ?_, ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact ⟨image_mono (hP U hU).1, connected_image_of_embedding f (hP U hU).2⟩
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨W, hW, rfl⟩
    have hc := connected_image_of_embedding f (hPQ U hU W hW)
    rw [image_union] at hc
    exact hc
  · intro Z hZ
    have hle : (f ⁻¹' Z).ncard ≤ Z.ncard := by
      rw [← ncard_image_of_injective _ f.injective]
      exact ncard_le_ncard (image_preimage_subset _ _)
    obtain ⟨U, hU, hDis⟩ := horder (f ⁻¹' Z) (hle.trans_lt hZ)
    refine ⟨image U, ⟨U, hU, rfl⟩, Set.disjoint_left.2 ?_⟩
    rintro _ hx ⟨y, hy, rfl⟩
    exact Set.disjoint_left.1 hDis hx hy

/-- Deleting vertices disjoint from a positive-order bramble leaves all
its members in one component, with the same lower bound on the order. -/
theorem HasBrambleOn.component_after_deletion {K D : Set V} {k : ℕ}
    (h : HasBrambleOn G K k) (hk : 0 < k) (hd : Disjoint K D) :
    ∃ C : (delete G D).ConnectedComponent,
      HasBrambleOn (G.induce (componentVertices C)) (Subtype.val ⁻¹' K) k := by
  obtain ⟨P, hP, hPQ, horder⟩ := h
  obtain ⟨U, hU, _⟩ := horder ∅ (by simpa using hk)
  obtain ⟨r⟩ := (hP U hU).2.nonempty
  let J := delete G D
  let x : ↥(Dᶜ : Set V) := ⟨r.val, fun hx => Set.disjoint_left.1 hd ((hP U hU).1 r.2) hx⟩
  let C := J.connectedComponentMk x
  let R := componentVertices C
  have hstay (W : Set V) (hW : W ∈ P) : W ⊆ R := by
    intro v hv
    let incl : G.induce (W ∪ U) →g J :=
      ⟨fun u => ⟨u.val, fun hz => Set.disjoint_left.1 hd
        (show u.val ∈ K from u.2.elim (fun h => (hP W hW).1 h) (fun h => (hP U hU).1 h)) hz⟩, fun e => e⟩
    have p := ((hPQ W hW U hU).preconnected ⟨v, Or.inl hv⟩ ⟨r.val, Or.inr r.2⟩).map incl
    exact ⟨_, ConnectedComponent.sound p, rfl⟩
  have connRestrict {L : Set V} (hL : L ⊆ R) (h : (G.induce L).Connected) :
      ((G.induce R).induce (Subtype.val ⁻¹' L)).Connected := by
    let f : G.induce L →g (G.induce R).induce (Subtype.val ⁻¹' L) :=
      ⟨fun v => ⟨⟨v.val, hL v.2⟩, v.2⟩, fun e => e⟩
    exact h.map f (by rintro ⟨⟨v, _⟩, hv⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  let f (W : Set V) : Set R := Subtype.val ⁻¹' W
  refine ⟨C, f '' P, ?_, ?_, ?_⟩
  · rintro _ ⟨W, hW, rfl⟩
    exact ⟨preimage_mono (hP W hW).1, connRestrict (hstay W hW) (hP W hW).2⟩
  · rintro _ ⟨W, hW, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact connRestrict (union_subset (hstay W hW) (hstay Y hY)) (hPQ W hW Y hY)
  · intro Z hZ
    obtain ⟨W, hW, hd⟩ := horder (Subtype.val '' Z) (by rwa [ncard_image_of_injective _ Subtype.val_injective])
    exact ⟨f W, ⟨W, hW, rfl⟩, Set.disjoint_left.2 fun x hx hxu => Set.disjoint_left.1 hd ⟨x, hx, rfl⟩ hxu⟩

/-- When a side is discarded, any connected set meeting the retained
side remains connected after the adhesion is completed. -/
theorem connected_restrict_to_completed_shore {D S U : Set V}
    (hconn : (G.induce U).Connected) (hkeep : (U \ D).Nonempty)
    (hb : boundary G D ⊆ S) :
    ((completeAdhesion G Dᶜ S).induce (Subtype.val ⁻¹' U)).Connected := by
  let L : Set ↥(Dᶜ : Set V) := Subtype.val ⁻¹' U
  let J := (completeAdhesion G Dᶜ S).induce L
  let vertex (v : U) (hv : v.val ∉ D) : L := ⟨⟨v.val, hv⟩, v.2⟩
  have clique {a b : L} (ha : a.val.val ∈ S) (hb : b.val.val ∈ S) : J.Reachable a b := by
    by_cases h : a = b
    · subst b
      exact Reachable.rfl
    · exact (show J.Adj a b from ⟨fun he => h (Subtype.ext he), Or.inr ⟨ha, hb⟩⟩).reachable
  let survive (a : L) (v : U) := (∀ hv : v.val ∉ D, J.Reachable a (vertex v hv)) ∧
    (v.val ∈ D → ∃ s : L, s.val.val ∈ S ∧ J.Reachable a s)
  have along {a : L} {v w : U} (P : (G.induce U).Walk v w) : survive a v → survive a w := by
    induction P with
    | nil => exact id
    | @cons v w t e _ ih =>
      intro hv
      apply ih
      have evw : G.Adj v.val w.val := e
      refine ⟨fun hW => ?_, fun hD => ?_⟩
      · by_cases hvD : v.val ∈ D
        · obtain ⟨s, hs, hr⟩ := hv.2 hvD
          exact hr.trans (clique hs (hb ⟨hW, v.val, hvD, evw.symm⟩))
        · exact (hv.1 hvD).trans ((show J.Adj (vertex v hvD) (vertex w hW) from
            ⟨fun he => evw.ne (congrArg (fun a : ↥(Dᶜ : Set V) => a.val) he), Or.inl evw⟩).reachable)
      · by_cases hvD : v.val ∈ D
        · exact hv.2 hvD
        · exact ⟨vertex v hvD, hb ⟨hvD, w.val, hD, evw⟩, hv.1 hvD⟩
  rw [connected_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, haD⟩, haU⟩ ⟨⟨b, hbD⟩, hbU⟩
    obtain ⟨P⟩ := hconn.preconnected (⟨a, haU⟩ : U) ⟨b, hbU⟩
    exact (along (a := ⟨⟨a, haD⟩, haU⟩) P ⟨fun _ => Reachable.rfl, fun h => (haD h).elim⟩).1 hbD
  · obtain ⟨a, haU, haD⟩ := hkeep
    exact ⟨⟨⟨a, haD⟩, haU⟩⟩

/-- One of the two clique-completed sides retains the bramble order. -/
theorem HasBrambleOn.completed_shore {K A B : Set V} {k : ℕ}
    (h : HasBrambleOn G K k) (hAB : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    HasBrambleOn (completeAdhesion G Aᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K) k ∨
      HasBrambleOn (completeAdhesion G Bᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K) k := by
  classical
  have hA : boundary G A ⊆ (A ∪ B)ᶜ := by
    rintro x ⟨hx, y, hy, e⟩ (ha | hb)
    · exact hx ha
    · exact hsep y hy x hb e.symm
  have hB : boundary G B ⊆ (A ∪ B)ᶜ := by
    rintro x ⟨hx, y, hy, e⟩ (ha | hb)
    · exact hsep x ha y hy e
    · exact hx hb
  obtain ⟨F, hF, ht, hz⟩ := h
  have project (D : Set V) (hb : boundary G D ⊆ (A ∪ B)ᶜ)
      (hstay : ∀ U ∈ F, (U \ D).Nonempty) :
      HasBrambleOn (completeAdhesion G Dᶜ (A ∪ B)ᶜ) (Subtype.val ⁻¹' K) k := by
    let f (U : Set V) : Set ↥(Dᶜ : Set V) := Subtype.val ⁻¹' U
    refine ⟨f '' F, ?_, ?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ⟨preimage_mono (hF U hU).1, connected_restrict_to_completed_shore (hF U hU).2 (hstay U hU) hb⟩
    · rintro _ ⟨U, hU, rfl⟩ _ ⟨W, hW, rfl⟩
      have hne : ((U ∪ W) \ D).Nonempty := (hstay U hU).mono (sdiff_subset_sdiff_left subset_union_left)
      exact connected_restrict_to_completed_shore (ht U hU W hW) hne hb
    · intro Z hZ
      obtain ⟨U, hU, hd⟩ := hz (Subtype.val '' Z) (by rwa [ncard_image_of_injective _ Subtype.val_injective])
      exact ⟨f U, ⟨U, hU, rfl⟩, Set.disjoint_left.2 fun x hx hxu => Set.disjoint_left.1 hd ⟨x, hx, rfl⟩ hxu⟩
  by_cases ha : ∃ U ∈ F, U ⊆ A
  · obtain ⟨U, hU, hUA⟩ := ha
    refine Or.inr (project B hB fun W hW => ?_)
    by_contra hw
    have hWB : W ⊆ B := fun x hx => not_not.1 (fun hxB => hw ⟨x, hx, hxB⟩)
    obtain ⟨u⟩ := (hF U hU).2.nonempty
    obtain ⟨w⟩ := (hF W hW).2.nonempty
    obtain ⟨v, hv, hvB⟩ := boundary_meets_connected_set (ht U hU W hW)
      ⟨w.val, Or.inr w.2, hWB w.2⟩
      ⟨u.val, Or.inl u.2, fun hB => Set.disjoint_left.1 hAB (hUA u.2) hB⟩
    exact (hB hvB) (hv.elim (fun h => Or.inl (hUA h)) (fun h => Or.inr (hWB h)))
  · exact Or.inl (project A hA fun U hU => not_subset.1 (fun h => ha ⟨U, hU, h⟩))

/-- An anchored internally four-connected torso retains at least `k`
literal vertices from the support of a bramble of order `k`. -/
theorem exists_anchored_torso_of_bramble [Finite V] {K : Set V} {k : ℕ} (hk : 4 ≤ k)
    (h : HasBrambleOn G K k) : ∃ L ⊆ K, k ≤ L.ncard ∧ Nonempty (AnchoredTorso G L) := by
  exact exists_anchored_torso_of_shore_selection K k hk (fun H S => HasBrambleOn H S k)
    (fun _ _ h => h.le_ncard) (fun _ _ _ _ h hab _ hs => h.completed_shore hab hs) h

/-- Lifting rows and columns through a square-grid model gives a bramble
whose order is at least the grid width. -/
theorem bramble_on_square_grid_minor [Finite V] {w : ℕ} (hw : 0 < w) (K : Set V)
    (M : MinorModel (pathGraph w □ pathGraph w) G) (hK : ∀ v, M.bag v ⊆ K) :
    HasBrambleOn G K w := by
  let P := pathGraph w
  let Q := P □ P
  let row (i : Fin w) : Set (Fin w × Fin w) := {v | v.1 = i}
  let col (i : Fin w) : Set (Fin w × Fin w) := {v | v.2 = i}
  let R (i : Fin w) := M.liftSet (row i)
  let C (i : Fin w) := M.liftSet (col i)
  have hP : P.Connected := connected_pathGraph.2 (Nat.ne_of_gt hw)
  have hR (i : Fin w) : (G.induce (R i)).Connected := by
    apply connected_liftSet M
    let f : P →g Q.induce (row i) := ⟨fun j => ⟨(i, j), rfl⟩, fun e => boxProd_adj_right.2 e⟩
    exact hP.map f (by rintro ⟨⟨p, q⟩, h⟩; exact ⟨q, Subtype.ext (Prod.ext h.symm rfl)⟩)
  have hC (i : Fin w) : (G.induce (C i)).Connected := by
    apply connected_liftSet M
    let f : P →g Q.induce (col i) := ⟨fun j => ⟨(j, i), rfl⟩, fun e => boxProd_adj_left.2 e⟩
    exact hP.map f (by rintro ⟨⟨p, q⟩, h⟩; exact ⟨p, Subtype.ext (Prod.ext rfl h.symm)⟩)
  have cross (i j : Fin w) : (R i ∩ C j).Nonempty := by
    obtain ⟨v⟩ := (M.connected (i, j)).nonempty
    exact ⟨v.val, ⟨(i, j), rfl, v.2⟩, ⟨(i, j), rfl, v.2⟩⟩
  have hRd : Pairwise fun i j => Disjoint (R i) (R j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro v ⟨x, hx, hvx⟩ ⟨y, hy, hvy⟩
    have hxi : x.1 = i := hx
    have hxy : x ≠ y := fun e => hij (hxi.symm.trans ((congrArg Prod.fst e).trans hy))
    exact Set.disjoint_left.1 (M.disjoint hxy) hvx hvy
  have hCd : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro v ⟨x, hx, hvx⟩ ⟨y, hy, hvy⟩
    have hxi : x.2 = i := hx
    have hxy : x ≠ y := fun e => hij (hxi.symm.trans ((congrArg Prod.snd e).trans hy))
    exact Set.disjoint_left.1 (M.disjoint hxy) hvx hvy
  let f (p : Fin w × Fin w) := R p.1 ∪ C p.2
  have conn (p : Fin w × Fin w) : (G.induce (f p)).Connected :=
    induce_union_connected (hR p.1).preconnected (hC p.2).preconnected (cross p.1 p.2)
  refine ⟨range f, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨fun _ h => h.elim (fun ⟨v, _, hv⟩ => hK v hv) (fun ⟨v, _, hv⟩ => hK v hv), conn p⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    obtain ⟨x, hx, hx'⟩ := cross p.1 q.2
    exact induce_union_connected (conn p).preconnected (conn q).preconnected ⟨x, Or.inl hx, Or.inr hx'⟩
  · intro Z hZ
    obtain ⟨i, hi⟩ := exists_disjoint_member_of_small_set hRd hZ
    obtain ⟨j, hj⟩ := exists_disjoint_member_of_small_set hCd hZ
    exact ⟨f (i, j), mem_range_self _, disjoint_union_right.2 ⟨hi.symm, hj.symm⟩⟩

end Paper2.HighTangle
