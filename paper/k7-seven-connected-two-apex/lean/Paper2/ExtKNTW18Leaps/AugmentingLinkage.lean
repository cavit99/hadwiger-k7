module

public import GraphMinor.GM09.Section2d
import GraphMinor.GM11.Forest

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type}

/-- The vertices of an ordered linkage, indexed from its source ends
to its target ends. -/
structure OrderedLinkage (G : Graph V E) (A B : Set V) (n : ℕ) where
  length : Fin n → ℕ
  vertex : (i : Fin n) → Fin (length i + 1) → V
  mem_graph : ∀ i j, vertex i j ∈ V(G)
  mem_source : ∀ i j, vertex i j ∈ A ↔ j = 0
  mem_target : ∀ i j, vertex i j ∈ B ↔ j = Fin.last (length i)

namespace OrderedLinkage

variable {G : Graph V E} {A B : Set V} {n : ℕ}

theorem last_support {a b : V} (W : GraphWalk G a b) :
    W.support.getLast W.support_ne_nil = b := by
  induction W with
  | nil => simp
  | cons _ W ih => simpa [List.getLast_cons W.support_ne_nil] using ih

/-- Index the supplied walks in their traversal order. -/
theorem of_disjoint_walks {P F : Fin n → Graph V E} {a b : Fin n → V}
    (W : ∀ i, GraphWalk (F i) (a i) (b i))
    (hP : ∀ i, IsFromToPathWithEnds G (P i) A B (a i) (b i))
    (hsimple : ∀ i, (W i).IsSimple)
    (hverts : ∀ i, V(P i) = {v | v ∈ (W i).support})
    (hdis : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    ∃ R : OrderedLinkage G A B n,
      (∀ i, range (R.vertex i) = V(P i)) ∧
      (∀ i, List.ofFn (R.vertex i) = (W i).support) ∧
      Function.Injective (fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2) := by
  let pos (i : Fin n) (j : Fin ((W i).length + 1)) :=
    (W i).support.get (Fin.cast (GraphMinor.GM11.length_support (W i)).symm j)
  have hpos (i : Fin n) (j : Fin ((W i).length + 1)) : pos i j ∈ V(P i) := by
    rw [hverts i]
    exact List.get_mem ..
  have inj (i : Fin n) : Function.Injective (pos i) :=
    ((List.nodup_iff_injective_get.mp (hsimple i)).comp (Fin.cast_injective _))
  have first (i : Fin n) : pos i 0 = a i := by
    refine Eq.trans ?_ (W i).head_support
    rw [List.head_eq_getElem_zero]
    rfl
  have last (i : Fin n) : pos i (Fin.last ((W i).length)) = b i := by
    refine Eq.trans ?_ (last_support (W i))
    rw [List.getLast_eq_getElem]
    unfold pos
    congr 1
    simp [Fin.ext_iff, GraphMinor.GM11.length_support]
  let R : OrderedLinkage G A B n :=
    { length := fun i => (W i).length
      vertex := pos
      mem_graph := fun i j => (hP i).1.le.vertexSet_mono (hpos i j)
      mem_source := fun i j =>
        ⟨fun h => inj i ((hP i).eq_left_of_mem_X (hpos i j) h |>.trans (first i).symm),
          fun h => by rw [h, first]; exact (hP i).left_mem_X⟩
      mem_target := fun i j =>
        ⟨fun h => inj i ((hP i).eq_right_of_mem_Y (hpos i j) h |>.trans (last i).symm),
          fun h => by rw [h, last]; exact (hP i).right_mem_Y⟩ }
  refine ⟨R, fun i => subset_antisymm ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hpos i j
  · intro x hx
    rw [hverts i] at hx
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨Fin.cast (GraphMinor.GM11.length_support (W i)) j, by simp [R, pos]⟩
  · intro i
    refine List.ext_get ?_ ?_
    · simp [R, GraphMinor.GM11.length_support]
    · intro k hk hk'
      rw [List.get_ofFn]
      rfl
  · rintro ⟨i, j⟩ ⟨k, l⟩ h
    change pos i j = pos k l at h
    have hik : i = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) (hpos i j) (h.symm ▸ hpos k l)
    subst k
    cases inj i h
    rfl

/-- The order certificates come from the actual path walks, and the
positions collectively enumerate the vertex sets of the linkage. -/
theorem of_disjoint_paths {P : Fin n → Graph V E} {a b : Fin n → V}
    (hP : ∀ i, IsFromToPathWithEnds G (P i) A B (a i) (b i))
    (hdis : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    ∃ R : OrderedLinkage G A B n,
      (∀ i, range (R.vertex i) = V(P i)) ∧
      (∀ i, ∃ W : GraphWalk (P i) (a i) (b i),
        W.IsSimple ∧ List.ofFn (R.vertex i) = W.support) ∧
      Function.Injective (fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2) := by
  choose W hsimple hverts _ using fun i => (hP i).1.2
  obtain ⟨R, hrange, horder, hinj⟩ := of_disjoint_walks W hP hsimple hverts hdis
  exact ⟨R, hrange, fun i => ⟨W i, hsimple i, horder i⟩, hinj⟩

/-- Forward steps use graph edges or pass through unused vertices.
A backward step traverses a nonempty segment of a linkage path. -/
inductive ResidualStep (R : OrderedLinkage G A B n) : V × Bool → V × Bool → Prop
  | forward {u v} : G.Adj u v → ResidualStep R (u, true) (v, false)
  | unused {v} : (∀ i j, R.vertex i j ≠ v) → ResidualStep R (v, false) (v, true)
  | backward (i) {p q : Fin (R.length i + 1)} :
      p < q → ResidualStep R (R.vertex i q, false) (R.vertex i p, true)

/-- A residual walk joins unused terminals unless there is a separation
meeting each linkage path at one vertex. The cut vertex on each path is
its last reachable input, or the source end when none are reachable. -/
theorem residual_walk_or_separation (R : OrderedLinkage G A B n)
    (hA : A ⊆ V(G)) (hB : B ⊆ V(G))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) =>
      R.vertex p.1 p.2) :
    (∃ a ∈ A, ∃ b ∈ B, (∀ i j, R.vertex i j ≠ a) ∧ (∀ i j, R.vertex i j ≠ b) ∧
      Relation.ReflTransGen R.ResidualStep (a, true) (b, true)) ∨
    ∃ L M, IsGraphSeparation G L M ∧ A ⊆ V(L) ∧ B ⊆ V(M) ∧
      (V(L) ∩ V(M)).ncard ≤ n := by
  classical
  by_cases hex : ∃ a ∈ A, ∃ b ∈ B, (∀ i j, R.vertex i j ≠ a) ∧
      (∀ i j, R.vertex i j ≠ b) ∧
      Relation.ReflTransGen R.ResidualStep (a, true) (b, true)
  · exact Or.inl hex
  right
  let reachable (p : V × Bool) :=
    ∃ a ∈ A, (∀ i j, R.vertex i j ≠ a) ∧
      Relation.ReflTransGen R.ResidualStep (a, true) p
  have advance {p q} (hp : reachable p) (hpq : R.ResidualStep p q) : reachable q := by
    obtain ⟨a, ha, hf, hw⟩ := hp
    exact ⟨a, ha, hf, hw.tail hpq⟩
  let inputs (i : Fin n) : Finset (Fin (R.length i + 1)) :=
    Finset.univ.filter fun j => j = 0 ∨ reachable (R.vertex i j, false)
  have mem_inputs {i j} : j ∈ inputs i ↔ j = 0 ∨ reachable (R.vertex i j, false) := by
    simp [inputs]
  let cut (i : Fin n) : Fin (R.length i + 1) :=
    (inputs i).max' ⟨0, mem_inputs.mpr (Or.inl rfl)⟩
  have le_cut {i j} (h : reachable (R.vertex i j, false)) : j ≤ cut i :=
    (inputs i).le_max' _ (mem_inputs.mpr (Or.inr h))
  have earlier {i j} (h : j < cut i) : reachable (R.vertex i j, true) := by
    rcases mem_inputs.mp ((inputs i).max'_mem _) with hzero | hr
    · rw [show cut i = 0 from hzero] at h
      exact (Fin.not_lt_zero _ h).elim
    · exact advance hr (.backward i h)
  let C := range fun i => R.vertex i (cut i)
  have hC : C ⊆ V(G) := by rintro _ ⟨i, rfl⟩; exact R.mem_graph i (cut i)
  have avoid_source {x} (hx : x ∈ A) (hxc : x ∉ C) :
      reachable (x, true) ∧ ∀ i j, R.vertex i j = x → j < cut i := by
    by_cases hused : ∃ i j, R.vertex i j = x
    · obtain ⟨i, j, rfl⟩ := hused
      have hz : j = 0 := (R.mem_source i j).mp hx
      have hlt : j < cut i := lt_of_le_of_ne (hz.symm ▸ Fin.zero_le _) (fun h =>
        hxc ⟨i, congrArg (R.vertex i) h.symm⟩)
      exact ⟨earlier hlt, fun i' j' h => by
        obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp (hinj h)
        exact hlt⟩
    · have hu : ∀ i j, R.vertex i j ≠ x := fun i j hij => hused ⟨i, j, hij⟩
      exact ⟨⟨x, hx, hu, .refl⟩, fun i j h => (hu i j h).elim⟩
  have advance_avoiding {x y} (hxy : G.Adj x y) (hyc : y ∉ C) (hx : reachable (x, true)) :
      reachable (y, true) ∧ ∀ i j, R.vertex i j = y → j < cut i := by
    have hy := advance hx (.forward hxy)
    have before (i) (j) (h : R.vertex i j = y) : j < cut i :=
      lt_of_le_of_ne (le_cut (h.symm ▸ hy))
        (fun he => hyc ⟨i, (congrArg (R.vertex i) he).symm.trans h⟩)
    by_cases hused : ∃ i j, R.vertex i j = y
    · obtain ⟨i, j, rfl⟩ := hused
      exact ⟨earlier (before i j rfl), before⟩
    · exact ⟨advance hy (.unused fun i j h => hused ⟨i, j, h⟩), before⟩
  have finish {y} (hy : y ∈ B)
      (hr : reachable (y, true) ∧ ∀ i j, R.vertex i j = y → j < cut i) : False := by
    have hfree (i) (j) (he : R.vertex i j = y) : False := by
      have hlast : j = Fin.last (R.length i) := (R.mem_target i j).mp (he.symm ▸ hy)
      exact not_lt_of_ge (hlast.symm ▸ Fin.le_last _) (hr.2 i j he)
    obtain ⟨a, ha, hf, hw⟩ := hr.1
    exact hex ⟨a, ha, y, hy, hf, hfree, hw⟩
  have walk_avoiding {x y} (Q : GraphWalk G x y)
      (hc : ∀ z ∈ Q.support, z ∉ C)
      (hr : reachable (x, true) ∧ ∀ i j, R.vertex i j = x → j < cut i) :
      reachable (y, true) ∧ ∀ i j, R.vertex i j = y → j < cut i := by
    induction Q with
    | nil => exact hr
    | @cons x z y e hlink W ih =>
      exact ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
        (advance_avoiding ⟨e, hlink⟩ (hc z (List.mem_cons_of_mem _ W.start_mem_support)) hr.1)
  obtain ⟨L, M, hsep, _, hAL, hBM, hmeet⟩ :=
    exists_graphSeparation_of_vertexSeparator hA hB hC (by
      intro x hx y hy Q
      by_contra! havoid
      exact finish hy (walk_avoiding Q havoid (avoid_source hx (havoid x Q.start_mem_support))))
  refine ⟨L, M, hsep, hAL, hBM, ?_⟩
  rw [hmeet]
  have hinj' : Function.Injective fun i => R.vertex i (cut i) :=
    fun {i j} h => congrArg Sigma.fst (hinj (a₁ := ⟨i, cut i⟩) (a₂ := ⟨j, cut j⟩) h)
  simp [C, ncard_range_of_injective hinj']

/-- The linkage and its two terminal sets are the vertices that a
forward segment may meet only at its ends. -/
def frame (R : OrderedLinkage G A B n) : Set V :=
  (A ∪ B) ∪ ⋃ i, range (R.vertex i)

private theorem mem_frame (R : OrderedLinkage G A B n) (i : Fin n)
    (j : Fin (R.length i + 1)) : R.vertex i j ∈ R.frame :=
  Or.inr (mem_iUnion.mpr ⟨i, mem_range_self j⟩)

/-- A forward segment of an augmentation, with all frame contacts
at its ends. -/
def Bridge (R : OrderedLinkage G A B n) (x y : V) : Prop :=
  ∃ P, IsGraphPathWithEnds G P x y ∧
    ∀ v ∈ V(P), v ≠ x → v ≠ y → v ∉ R.frame

/-- A forward segment followed by a nonempty step backwards
along one linkage path. -/
def BridgeBack (R : OrderedLinkage G A B n) (x y : V) : Prop :=
  ∃ (i : Fin n) (p q : Fin (R.length i + 1)),
    p < q ∧ R.Bridge x (R.vertex i q) ∧ y = R.vertex i p

/-- Split residual reachability into successive frame paths and
strict backward steps. Free source and target contacts can be removed
from the interior of each frame path. -/
theorem bridge_walk_of_residual_walk (R : OrderedLinkage G A B n)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hbG : b ∈ V(G))
    (hfa : ∀ i j, R.vertex i j ≠ a) (hfb : ∀ i j, R.vertex i j ≠ b)
    (h : Relation.ReflTransGen R.ResidualStep (a, true) (b, true)) :
    ∃ x ∈ A, ∃ y ∈ B, (∀ i j, R.vertex i j ≠ x) ∧ (∀ i j, R.vertex i j ≠ y) ∧
      ∃ z, Relation.ReflTransGen R.BridgeBack x z ∧ R.Bridge z y := by
  let closed (v : V) :=
    ∃ x ∈ A, (∀ i j, R.vertex i j ≠ x) ∧ Relation.ReflTransGen R.BridgeBack x v
  let opened (v : V) := ∃ z, closed z ∧ ∃ W : GraphWalk G z v,
    ∀ x ∈ W.support, x ≠ z → x ≠ v → x ∉ R.frame
  let done := ∃ x ∈ A, ∃ y ∈ B, (∀ i j, R.vertex i j ≠ x) ∧ (∀ i j, R.vertex i j ≠ y) ∧
    ∃ z, Relation.ReflTransGen R.BridgeBack x z ∧ R.Bridge z y
  have start {v} (hv : v ∈ A) (hu : ∀ i j, R.vertex i j ≠ v) : closed v :=
    ⟨v, hv, hu, .refl⟩
  have back {i} {p q : Fin (R.length i + 1)} (hpq : p < q)
      (hv : opened (R.vertex i q)) : closed (R.vertex i p) := by
    obtain ⟨z, ⟨x, hx, hfx, hc⟩, W, havoid⟩ := hv
    obtain ⟨P, hP, hVP, _⟩ := exists_isGraphPathWithEnds_of_walk W
    exact ⟨x, hx, hfx, hc.tail ⟨i, p, q, hpq, ⟨P, hP,
      fun v hv => havoid v (hVP hv)⟩, rfl⟩⟩
  have finish {y} (hy : y ∈ B) (hf : ∀ i j, R.vertex i j ≠ y) (hv : opened y) : done := by
    obtain ⟨z, ⟨x, hx, hfx, hc⟩, W, havoid⟩ := hv
    obtain ⟨P, hP, hVP, _⟩ := exists_isGraphPathWithEnds_of_walk W
    exact ⟨x, hx, y, hy, hfx, hf, z, hc, P, hP, fun v hv => havoid v (hVP hv)⟩
  let certificate (p : V × Bool) :=
    done ∨ if p.2 then closed p.1 ∨ (opened p.1 ∧ p.1 ∉ R.frame) else opened p.1
  have step {p q} (hpq : R.ResidualStep p q) (hp : certificate p) :
      certificate q := by
    rcases hp with hd | hc
    · exact Or.inl hd
    cases hpq with
    | @forward u v hadj =>
      obtain ⟨e, he⟩ := hadj
      let W : GraphWalk G u v := .cons he (.nil he.right_mem)
      refine Or.inr ?_
      change opened v
      change closed u ∨ (opened u ∧ u ∉ R.frame) at hc
      rcases hc with hclosed | ⟨hopen, hu⟩
      · exact ⟨u, hclosed, W, fun x hx hxu hxv => by
          simp [W, hxu, hxv] at hx⟩
      · obtain ⟨z, hz, L, hL⟩ := hopen
        refine ⟨z, hz, L.append W, fun x hx hxz hxv => ?_⟩
        rcases (GraphWalk.mem_support_append _ _).mp hx with hxL | hxW
        · by_cases hxu : x = u
          · exact hxu.symm ▸ hu
          · exact hL _ hxL hxz hxu
        · have hxu : x = u := by simpa [W, hxv] using hxW
          exact hxu.symm ▸ hu
    | @unused v hfree =>
      change opened v at hc
      by_cases hvA : v ∈ A
      · exact Or.inr (Or.inl (start hvA hfree))
      by_cases hvB : v ∈ B
      · exact Or.inl (finish hvB hfree hc)
      exact Or.inr (Or.inr ⟨hc, by
        rintro ((hA | hB) | hR)
        · exact hvA hA
        · exact hvB hB
        · obtain ⟨i, j, hij⟩ := mem_iUnion.mp hR
          exact hfree i j hij⟩)
    | backward i hpq =>
      exact Or.inr (Or.inl (back hpq hc))
  have all {p} (hp : Relation.ReflTransGen R.ResidualStep (a, true) p) :
      certificate p := by
    induction hp with
    | refl => exact Or.inr (Or.inl (start ha hfa))
    | tail _ hpq ih => exact step hpq ih
  rcases all h with hd | (hclosed | ⟨_, havoid⟩)
  · exact hd
  · obtain ⟨x, hx, _, hc⟩ := hclosed
    rcases hc.cases_tail with rfl | ⟨z, _, i, p, q, hpq, hP, he⟩
    · exact finish hb hfb ⟨b, ⟨b, hx, hfb, .refl⟩, .nil hbG, by simp⟩
    · exact (hfb i p he.symm).elim
  · exact (havoid (Or.inl (Or.inr hb))).elim

end OrderedLinkage

open OrderedLinkage

/-- A separation of order at most the size of a prescribed linkage is the
only obstruction to a residual augmentation. A vertex common to both
terminal sets can support a trivial path. -/
theorem bridge_augmentation_or_separation {G : Graph V E} {A B : Set V} {n : ℕ}
    {P : Fin n → Graph V E} {a b : Fin n → V}
    (hP : ∀ i, IsFromToPathWithEnds G (P i) A B (a i) (b i))
    (hdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hA : A ⊆ V(G)) (hB : B ⊆ V(G)) :
    (∃ R : OrderedLinkage G A B n, (∀ i, range (R.vertex i) = V(P i)) ∧
      (∀ i, ∃ W : GraphWalk (P i) (a i) (b i),
        W.IsSimple ∧ List.ofFn (R.vertex i) = W.support) ∧
      Function.Injective (fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2) ∧
      ∃ x ∈ A, ∃ y ∈ B, (∀ i j, R.vertex i j ≠ x) ∧ (∀ i j, R.vertex i j ≠ y) ∧
        ∃ z, Relation.ReflTransGen R.BridgeBack x z ∧ R.Bridge z y) ∨
    ∃ L M, IsGraphSeparation G L M ∧ A ⊆ V(L) ∧ B ⊆ V(M) ∧
      (V(L) ∩ V(M)).ncard ≤ n := by
  obtain ⟨R, hR, horder, hinj⟩ := of_disjoint_paths hP hdis
  rcases R.residual_walk_or_separation hA hB hinj with
    ⟨x, hx, y, hy, hfx, hfy, hw⟩ | hsep
  · exact Or.inl ⟨R, hR, horder, hinj, R.bridge_walk_of_residual_walk hx hy (hB hy) hfx hfy hw⟩
  · exact Or.inr hsep

/-- Society connectivity supplies an augmentation when the source set
contains the boundary and the target set is larger than the linkage.
The forward paths avoid the frame in their interiors. -/
theorem bridge_augmentation_of_connected {S : Society V E} {A B : Set V} {n : ℕ}
    {P : Fin n → Graph V E} {a b : Fin n → V}
    (hP : ∀ i, IsFromToPathWithEnds S.G (P i) A B (a i) (b i))
    (hdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (_hAB : Disjoint A B) (hA : A ⊆ V(S.G)) (hB : B ⊆ V(S.G)) (hΩ : S.Ω.bar ⊆ A)
    (hconnect : S.IsKConnected (n + 1)) (hsize : n < B.ncard) :
    ∃ R : OrderedLinkage S.G A B n, (∀ i, range (R.vertex i) = V(P i)) ∧
      (∀ i, ∃ W : GraphWalk (P i) (a i) (b i),
        W.IsSimple ∧ List.ofFn (R.vertex i) = W.support) ∧
      ∃ x ∈ A, ∃ y ∈ B, (∀ i j, R.vertex i j ≠ x) ∧ (∀ i j, R.vertex i j ≠ y) ∧
        ∃ z, Relation.ReflTransGen R.BridgeBack x z ∧ R.Bridge z y := by
  rcases bridge_augmentation_or_separation hP hdis hA hB with
    ⟨R, hR, horder, _, haug⟩ | ⟨L, M, hsep, hAL, hBM, hcard⟩
  · exact ⟨R, hR, horder, haug⟩
  have hproper : V(L) ≠ V(S.G) := by
    intro he
    have hf : (V(L) ∩ V(M)).Finite :=
      S.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono)
    have hbound := ncard_le_ncard (subset_inter (he.symm ▸ hB) hBM) hf
    omega
  exact (hconnect ((V(L) ∩ V(M)).ncard) (by omega) M L
    ⟨⟨IsGraphSeparation.symm hsep, hΩ.trans hAL⟩, by rw [inter_comm], hproper⟩).elim

end Paper2.ExtKNTW18Leaps
