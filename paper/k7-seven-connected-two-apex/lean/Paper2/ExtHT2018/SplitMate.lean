module

public import Paper2.ExtHT2018.SplitFlip

/-! Descent when the second split acts on the second copy of a vertex. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Split

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {v : U} (S : Split F v)

theorem flip_flip : S.flip.flip = S := by
  have hFirst : S.flip.flip.first = S.first := by
    ext x
    change (x ∈ F.neighborSet v ∧ x ∉ F.neighborSet v \ S.first) ↔ x ∈ S.first
    exact ⟨fun hx => by by_contra hn; exact hx.2 ⟨hx.1,hn⟩, fun hx => ⟨S.subset hx, fun h => h.2 hx⟩⟩
  generalize S.flip.flip = T at hFirst ⊢
  cases S
  cases T
  cases hFirst
  rfl

theorem flip_adj_iff [DecidableEq U] (a b : Option U) :
    S.flip.graph.Adj a b ↔ S.graph.Adj (Equiv.swap none (some v) a) (Equiv.swap none (some v) b) := by
  constructor
  · intro h
    change S.graph.Adj (S.flipHom a) (S.flipHom b)
    exact S.flipHom.map_adj h
  intro h
  have h' : S.flip.flip.graph.Adj (Equiv.swap none (some v) a) (Equiv.swap none (some v) b) :=
    (S.flip_flip).symm ▸ h
  have hh := S.flip.flipHom.map_adj h'
  change S.flip.graph.Adj (Equiv.swap none (some v) (Equiv.swap none (some v) a))
    (Equiv.swap none (some v) (Equiv.swap none (some v) b)) at hh
  simpa only [Equiv.swap_apply_self] using hh

private theorem flip_lift_adj [DecidableEq U] (C : F.Subgraph) {a b : Option U}
    (h : (S.flip.lift C).Adj a b) :
    (S.lift C).Adj (Equiv.swap none (some v) a) (Equiv.swap none (some v) b) := by
  rcases h with ⟨x,y,hxy,rfl,rfl⟩ | ⟨hc,he⟩
  · rw [S.flip_endpoint (C.adj_sub hxy), S.flip_endpoint (C.adj_sub hxy).symm]
    exact S.lift_adj_of_adj C hxy
  · have hc' := (S.flip_crosses_iff C).mp hc
    rcases he with he | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact he.elim
    · exact Or.inr ⟨hc', Or.inr ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩⟩
    · exact Or.inr ⟨hc', Or.inr ⟨by simp, Or.inl ⟨by simp, by simp⟩⟩⟩

theorem flip_lift_adj_iff [DecidableEq U] (C : F.Subgraph) {a b : Option U} :
    (S.flip.lift C).Adj a b ↔
      (S.lift C).Adj (Equiv.swap none (some v) a) (Equiv.swap none (some v) b) := by
  refine ⟨S.flip_lift_adj C, fun h => ?_⟩
  have h' : (S.flip.flip.lift C).Adj (Equiv.swap none (some v) a) (Equiv.swap none (some v) b) :=
    S.flip_flip.symm ▸ h
  simpa only [Equiv.swap_apply_self] using S.flip.flip_lift_adj C h'

private theorem flip_lift_vert [DecidableEq U] (C : F.Subgraph) {a : Option U}
    (h : a ∈ (S.flip.lift C).verts) : Equiv.swap none (some v) a ∈ (S.lift C).verts := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := h
  change Equiv.swap none (some v) (S.flip.endpoint x y) ∈ (S.lift C).verts
  rw [S.flip_endpoint (C.adj_sub hxy)]
  exact ⟨(x,y),hxy,rfl⟩

private theorem flip_lift_vert_iff [DecidableEq U] (C : F.Subgraph) {a : Option U} :
    a ∈ (S.flip.lift C).verts ↔ Equiv.swap none (some v) a ∈ (S.lift C).verts := by
  refine ⟨S.flip_lift_vert C, fun h => ?_⟩
  have h' : Equiv.swap none (some v) a ∈ (S.flip.flip.lift C).verts := S.flip_flip.symm ▸ h
  simpa only [Equiv.swap_apply_self] using S.flip.flip_lift_vert C h'

/-- Relabel a split at the second copy as a split at the first copy of
the shore-reversed graph. -/
noncomputable def atFlippedFirst (T : Split S.graph none) : Split S.flip.graph (some v) := by
  classical
  let e := Equiv.swap (none : Option U) (some v)
  have hmap {a : Option U} : a ∈ S.flip.graph.neighborSet (some v) ↔ e a ∈ S.graph.neighborSet none := by
    simpa only [e, mem_neighborSet, Equiv.swap_apply_right] using S.flip_adj_iff (some v) a
  have hcard (A : Set (Option U)) : (e ⁻¹' A).ncard = A.ncard := by
    rw [← ncard_image_of_injective _ e.injective, e.image_preimage A]
  refine ⟨e ⁻¹' T.first, fun x hx => hmap.mpr (T.subset hx), ?_, ?_⟩
  · rw [hcard]
    exact T.first_size
  · have he : S.flip.graph.neighborSet (some v) \ e ⁻¹' T.first = e ⁻¹' (S.graph.neighborSet none \ T.first) := by
      ext a
      exact and_congr hmap Iff.rfl
    rw [he,hcard]
    exact T.second_size

private theorem atFlippedFirst_first [DecidableEq U] (T : Split S.graph none) {a : Option U} :
    a ∈ (S.atFlippedFirst T).first ↔ Equiv.swap none (some v) a ∈ T.first := by
  classical
  simp only [atFlippedFirst, mem_preimage, Equiv.swap_apply_def]
  by_cases h : a = none <;> by_cases h' : a = some v <;> simp [h,h']

private theorem atFlippedFirst_endpoint [DecidableEq U] (T : Split S.graph none) (a b : Option U) :
    Option.map (Equiv.swap none (some v)) ((S.atFlippedFirst T).endpoint a b) =
      T.endpoint (Equiv.swap none (some v) a) (Equiv.swap none (some v) b) := by
  classical
  by_cases ha : a = some v
  · subst a
    rw [Equiv.swap_apply_right]
    have hFirst := S.atFlippedFirst_first T (a := b)
    by_cases hb : b ∈ (S.atFlippedFirst T).first
    · rw [(S.atFlippedFirst T).endpoint_of_first hb, T.endpoint_of_first (hFirst.mp hb)]
      simp
    · have he : (S.atFlippedFirst T).endpoint (some v) b = none := ite_eq_left ⟨rfl,hb⟩
      have he' : T.endpoint none (Equiv.swap none (some v) b) = none :=
        ite_eq_left ⟨rfl,fun h => hb (hFirst.mpr h)⟩
      rw [he,he']
      rfl
  · have ha' : Equiv.swap none (some v) a ≠ none := fun h =>
      ha ((Equiv.swap none (some v)).injective (h.trans (Equiv.swap_apply_right _ _).symm))
    rw [(S.atFlippedFirst T).endpoint_of_ne ha, T.endpoint_of_ne ha']
    rfl

theorem atFlippedFirst_isMinor (T : Split S.graph none) :
    IsMinor (S.atFlippedFirst T).graph T.graph := by
  classical
  let e := Equiv.swap (none : Option U) (some v)
  let f : (S.atFlippedFirst T).graph →g T.graph := {
    toFun := Option.map e
    map_rel' := by
      intro a b h
      have hlink : T.graph.Adj (some none) none := Or.inl
        (Or.inr ⟨Option.some_ne_none _,Or.inl ⟨rfl,rfl⟩⟩)
      rcases h with (h | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) |
        ⟨_, ⟨x,y,hxy,rfl,rfl⟩ | ⟨x,y,hxy,rfl,rfl⟩⟩
      · exact h.elim
      · simpa [e] using hlink
      · simpa [e] using hlink.symm
      · rw [S.atFlippedFirst_endpoint T, S.atFlippedFirst_endpoint T]
        exact T.adj_endpoint ((S.flip_adj_iff x y).mp hxy)
      · rw [S.atFlippedFirst_endpoint T, S.atFlippedFirst_endpoint T]
        exact (T.adj_endpoint ((S.flip_adj_iff x y).mp hxy)).symm }
  have hf : Function.Injective f := by
    intro a b he
    change Option.map e a = Option.map e b at he
    cases a <;> cases b <;> simp only [Option.map_none, Option.map_some, Option.some.injEq] at he ⊢
    · cases he
    · cases he
    · exact e.injective he
  exact ⟨MinorModel.ofHom f hf⟩

private theorem atFlippedFirst_crosses_iff [DecidableEq U] (T : Split S.graph none) (C : F.Subgraph) :
    (S.atFlippedFirst T).Crosses (S.flip.lift C) ↔ T.Crosses (S.lift C) := by
  classical
  let e := Equiv.swap (none : Option U) (some v)
  have hE (a : Option U) : e (e a) = a := Equiv.swap_apply_self _ _ _
  have hFirst {a : Option U} : a ∈ (S.atFlippedFirst T).first ↔ e a ∈ T.first :=
    S.atFlippedFirst_first T
  have hAdj {a : Option U} : (S.flip.lift C).Adj (some v) a ↔ (S.lift C).Adj none (e a) := by
    simpa only [e,Equiv.swap_apply_right] using S.flip_lift_adj_iff C (a := some v) (b := a)
  constructor
  · rintro ⟨a,ha,b,hb,hva,hvb⟩
    exact ⟨e a,hFirst.mp ha,e b,fun h => hb (hFirst.mpr h),hAdj.mp hva,hAdj.mp hvb⟩
  · rintro ⟨a,ha,b,hb,hva,hvb⟩
    exact ⟨e a,hFirst.mpr (by simpa only [hE] using ha),e b,fun h => hb (hE b ▸ hFirst.mp h),
      hAdj.mpr (by simpa only [hE] using hva),hAdj.mpr (by simpa only [hE] using hvb)⟩

theorem conforming_of_atFlippedFirst (T : Split S.graph none) {D : Disks F}
    (h : (S.atFlippedFirst T).Conforming (S.flip.disks D)) : T.Conforming (S.disks D) := by
  classical
  let e := Equiv.swap (none : Option U) (some v)
  have hE (a : Option U) : e (e a) = a := Equiv.swap_apply_self _ _ _
  obtain ⟨_,⟨C,hC,rfl⟩,_,⟨P,hP,rfl⟩,_,hc,hp,honly,hInt⟩ := h
  have hc' := (S.atFlippedFirst_crosses_iff T C).mp hc
  have hp' := (S.atFlippedFirst_crosses_iff T P).mp hp
  have he : (S.lift C).verts ∩ (S.lift P).verts = {none} := by
    ext a
    constructor
    · intro ha
      have hmem (Q : F.Subgraph) (h : a ∈ (S.lift Q).verts) : e a ∈ (S.flip.lift Q).verts := by
        apply (S.flip_lift_vert_iff Q).mpr
        change e (e a) ∈ (S.lift Q).verts
        simpa only [hE] using h
      have h' : e a ∈ (S.flip.lift C).verts ∩ (S.flip.lift P).verts := ⟨hmem C ha.1,hmem P ha.2⟩
      rw [hInt] at h'
      exact e.injective ((Set.mem_singleton_iff.mp h').trans (Equiv.swap_apply_left _ _).symm)
    · rintro (rfl : a = none)
      obtain ⟨_,_,_,_,hc'',_⟩ := hc'
      obtain ⟨_,_,_,_,hp'',_⟩ := hp'
      exact ⟨hc''.fst_mem,hp''.fst_mem⟩
  have hCP : S.lift C ≠ S.lift P := by
    intro h
    obtain ⟨x,_,_,_,hc'',_⟩ := hc'
    have hx : x ∈ (S.lift C).verts ∩ (S.lift P).verts := ⟨hc''.snd_mem,h ▸ hc''.snd_mem⟩
    rw [he] at hx
    exact ((S.lift C).adj_sub hc'').ne (Set.mem_singleton_iff.mp hx).symm
  refine ⟨_, ⟨C,hC,rfl⟩, _, ⟨P,hP,rfl⟩, hCP, hc', hp', ?_, he⟩
  rintro _ ⟨Q,hQ,rfl⟩ h
  have reflect {A B : F.Subgraph} (he : S.flip.lift A = S.flip.lift B) :
      S.lift A = S.lift B := by
    apply Subgraph.ext
    · ext a
      have ha := S.flip_lift_vert_iff A (a := e a)
      have hb := S.flip_lift_vert_iff B (a := e a)
      rw [he] at ha
      have h : e (e a) ∈ (S.lift A).verts ↔ e (e a) ∈ (S.lift B).verts := ha.symm.trans hb
      simpa only [hE] using h
    · funext a b
      apply propext
      have ha := S.flip_lift_adj_iff A (a := e a) (b := e b)
      have hb := S.flip_lift_adj_iff B (a := e a) (b := e b)
      rw [he] at ha
      have h : (S.lift A).Adj (e (e a)) (e (e b)) ↔ (S.lift B).Adj (e (e a)) (e (e b)) :=
        ha.symm.trans hb
      simpa only [hE] using h
  exact (honly (S.flip.lift Q) ⟨Q,hQ,rfl⟩ ((S.atFlippedFirst_crosses_iff T Q).mpr h)).imp
    reflect reflect

end Paper2.Surfaces.HegdeThomas.Split
