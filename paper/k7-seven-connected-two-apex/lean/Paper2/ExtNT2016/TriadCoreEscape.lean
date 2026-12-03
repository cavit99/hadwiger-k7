module

public import Paper2.ExtNT2016.RetainedJump
public import Paper2.ExtNT2016.LocalVaneProtection
public import Paper2.ExtNT2016.TriadLocalisation

/-! The jump arising when an escape leaves the tripod outside the
retained ladder, rather than the retained tripod. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- An escape from the exterior core of a local triad to the ladder
beyond its star produces a jump whose first foot lies in the star. -/
theorem exists_jump_of_triad_core_escape (s : Fin 2) (i : Fin 104)
    (hHub : Disjoint (range hubs) S.carrier.verts) {x y z : V}
    (hxs : x ∈ (S.path (.rim s i)).support) (hys : y ∈ (S.path (.rim s (i + 1))).support)
    (hzs : z ∈ (S.path (.rung (i + 1))).support)
    (htriad : ∀ F : LadderFace, ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S))
    (D : Set V) (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ) (hconn : (G.induce D).Connected)
    (hattach : ∀ u ∈ ({x, y, z} : Set V), ∃ d ∈ D, G.Adj u d)
    {t w : V} (ht : t ∈ D) (hw : w ∈ S.carrier.verts) (hwStar : w ∉ starVertices S (s, i + 1))
    (Q : G.Walk t w) (hq : Q.IsPath) (havoid : ∀ a ∈ Q.support, a ≠ t → a ∉ D)
    (hqOff : ∀ a ∈ Q.support, a ≠ w → a ∉ S.carrier.verts)
    (hqHub : ∀ a ∈ Q.support, a ∉ range hubs) :
    ∃ u, ∃ P : OffLadderPath S u w, (¬ Cofacial S u w) ∧ u ∈ starVertices S (s, i + 1) ∧
      ∀ a ∈ P.walk.support, a ∉ range hubs := by
  classical
  have hstar (u : V) (hu : u ∈ ({x, y, z} : Set V)) : u ∈ starVertices S (s, i + 1) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨.rim s i, Or.inr rfl, hxs⟩
    · exact ⟨.rim s (i + 1), Or.inl rfl, hys⟩
    · refine ⟨.rung (i + 1), ?_, hzs⟩
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
  have exists_jump_foot : ∃ u ∈ ({x, y, z} : Set V), ¬ Cofacial S u w := by
    by_contra! h
    have reverse {a b : V} (ha : Cofacial S a b) : Cofacial S b a := by
      obtain ⟨F, ha, hb⟩ := ha
      exact ⟨F, hb, ha⟩
    have H := cofacial_with_triad_mem_star S s i hxs hys hzs htriad
      (reverse (h x (by simp))) (reverse (h y (by simp))) (reverse (h z (by simp)))
    apply hwStar
    rcases H with H | H | H
    · exact ⟨.rim s i, Or.inr rfl, H⟩
    · exact ⟨.rim s (i + 1), Or.inl rfl, H⟩
    · refine ⟨.rung (i + 1), ?_, H⟩
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
  obtain ⟨u, hu, hncf⟩ := exists_jump_foot
  have huS : u ∈ S.carrier.verts := by
    obtain ⟨e, _, he⟩ := hstar u hu
    exact segment_subset S e he
  obtain ⟨d, hd, hdu⟩ := hattach u hu
  obtain ⟨p⟩ := hconn.preconnected ⟨d, hd⟩ ⟨t, ht⟩
  let f : G.induce D →g G := (Embedding.induce D).toHom
  let q : G.Walk d t := p.toPath.val.map f
  have hqD : ∀ v ∈ q.support, v ∈ D := by
    intro v hv
    change v ∈ (p.toPath.val.map f).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact a.property
  let P : G.Walk u t := q.cons hdu
  have hP : P.IsPath := (p.toPath.property.map Subtype.val_injective).cons
    (fun hu => hD (hqD u hu) (Or.inl huS))
  have hpC {a : V} (ha : a ∈ P.support) : a = u ∨ a ∈ D := by
    change a ∈ u :: q.support at ha
    exact (List.mem_cons.mp ha).imp id (hqD a)
  have hPnot : ¬ P.Nil := Walk.not_nil_cons
  have hQnot : ¬ Q.Nil := fun hn => hD (hn.eq ▸ ht) (Or.inl hw)
  have hdisj : P.support.dropLast.Disjoint Q.support := by
    intro a ha hb
    rw [← Walk.support_dropLast hPnot] at ha
    obtain ⟨hPa, hat⟩ : a ∈ P.support ∧ a ≠ t := by
      have he := P.support_dropLast_concat hPnot
      refine ⟨he ▸ List.mem_append_left _ ha, fun he' => ?_⟩
      exact List.disjoint_of_nodup_append (he.symm ▸ hP.support_nodup) ha
        (List.mem_singleton.mpr he')
    rcases hpC hPa with hau | haD
    · subst a
      have huw : u ≠ w := fun h => hwStar (h ▸ hstar u hu)
      exact hqOff u hb huw huS
    · exact havoid a hb hat haD
  let W := P.append Q
  have hlong : 1 < W.length := by
    change (q.cons hdu |>.append Q).length > 1
    rw [Walk.length_append, Walk.length_cons]
    have := Nat.pos_of_ne_zero (fun h => hQnot (Walk.length_eq_zero_iff.mp h))
    omega
  refine ⟨u, ⟨W,
    (Walk.isPath_append' P Q).mpr ⟨hP.dropLast, hq, hdisj⟩, huS, hw,
    fun h => (by have := h.length_eq_zero; omega), ?_, fun h => (by omega)⟩
      , hncf, hstar u hu, ?_⟩
  · intro a ha hau haw
    rcases (Walk.mem_support_append_iff P Q).mp ha with ha | ha
    · exact fun hS => hD ((hpC ha).resolve_left hau) (Or.inl hS)
    · exact hqOff a ha haw
  · intro a ha hz
    rcases (Walk.mem_support_append_iff P Q).mp ha with ha | ha
    · rcases hpC ha with rfl | haD
      · exact Set.disjoint_left.mp hHub hz huS
      · exact hD haD (Or.inr hz)
    · exact hqHub a ha hz

/-- With the nonincident vanes retained, the escape jump gives a
seven-clique minor. -/
theorem hasK7Minor_of_triad_core_escape (s : Fin 2) (i : Fin 104)
    (B : RetainedVanes S hubs (nonincidentMarks (s, i + 1))) {x y z : V}
    (hxs : x ∈ (S.path (.rim s i)).support) (hys : y ∈ (S.path (.rim s (i + 1))).support)
    (hzs : z ∈ (S.path (.rung (i + 1))).support)
    (htriad : ∀ F : LadderFace, ¬ (x ∈ F.boundary S ∧ y ∈ F.boundary S ∧ z ∈ F.boundary S))
    (D : Set V) (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ) (hconn : (G.induce D).Connected)
    (hattach : ∀ u ∈ ({x, y, z} : Set V), ∃ d ∈ D, G.Adj u d)
    {t w : V} (ht : t ∈ D) (hw : w ∈ S.carrier.verts) (hwStar : w ∉ starVertices S (s, i + 1))
    (Q : G.Walk t w) (hq : Q.IsPath) (havoid : ∀ a ∈ Q.support, a ≠ t → a ∉ D)
    (hqOff : ∀ a ∈ Q.support, a ≠ w → a ∉ S.carrier.verts)
    (hqHub : ∀ a ∈ Q.support, a ∉ range hubs) : HasK7Minor G := by
  obtain ⟨u, P, hcf, hstar, hP⟩ := exists_jump_of_triad_core_escape s i B.outside
    hxs hys hzs htriad D hD hconn hattach ht hw hwStar Q hq havoid hqOff hqHub
  obtain ⟨A⟩ := exists_railJumpFeet S P.start_mem hw hcf
  exact hasK7Minor_of_retained_jump B (omitted_nonincidentMarks _) P A hcf hP
    (fun k => jumpFoot_on_star_avoids_retained_mark _ hstar k)

end Paper2.ExtNT2016
