module

public import Paper2.Surfaces.ArrangementDiscs
public import Paper2.CylinderBagPartition
import GraphMinor.GM11.CitedResults

@[expose] public section

namespace Paper2.Integration

open GraphMinor SimpleGraph Set Surfaces

/-- Assemble the rooted clique models of ordinary societies into a rooted
linked-skeleton model. Every vertex of an ordinary society belongs to a
bag indexed by a boundary label of that society. -/
theorem linkedSkeleton_covers_ordinary {V I : Type} [Finite V] {G : SimpleGraph V}
    {A : Set V} {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
    (P : S.Placed ordinary s) :
    ∃ M : MinorModel P.graph.underlying G,
      (∀ v, M.bag v ⊆ Aᶜ) ∧ (∀ v : P.vertices, v.val ∈ M.bag v) ∧
      ∀ i ∈ ordinary, ∀ x ∈ (S.society i).verts,
        ∃ v : P.vertices, v.val ∈ S.boundary i ∧ x ∈ M.bag v := by
  classical
  have prepared (i : ordinary) :
      ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i.val)) (S.society i.val).coe,
        (∀ x : S.boundary i.val, (⟨x.val, S.boundary_subset i.val x.property⟩ :
          (S.society i.val).verts) ∈ M.bag x) ∧ (⋃ b, M.bag b) = univ := by
    have hb : (S.boundary i.val).Nonempty := by
      rcases P.repr_ordinary i.val i.property with ⟨x, hx, _⟩ | ⟨hn, _⟩ | ⟨hn, _, _, _⟩
      · exact ⟨x, hx.symm ▸ rfl⟩
      · exact (ncard_pos (toFinite _)).mp (by omega)
      · exact (ncard_pos (toFinite _)).mp (by omega)
    let : Nonempty (S.boundary i.val) := hb.to_subtype
    obtain ⟨M, hM⟩ := P.linked i.val i.property
    obtain ⟨N, hN, hcover⟩ := M.extend_partition (P.linked_connected i.val i.property)
    exact ⟨N, fun b => hN b (hM b), hcover⟩
  choose N roots cover using prepared
  let bag (v : P.vertices) : Set V :=
    {x | ∃ (i : ordinary) (hv : v.val ∈ S.boundary i.val)
         (hx : x ∈ (S.society i.val).verts), ⟨x, hx⟩ ∈ (N i).bag ⟨v.val, hv⟩}
  have hroot (v : P.vertices) : v.val ∈ bag v := by
    obtain ⟨i, hi, hv⟩ := (P.vertex_mem v.val).mp v.property
    exact ⟨⟨i, hi⟩, hv, S.boundary_subset i hv, roots ⟨i, hi⟩ ⟨v.val, hv⟩⟩
  have owner (i : ordinary) {x y : V} (hy : y ∈ S.boundary i.val)
      (hx : x ∈ S.boundary i.val) (hmem : (⟨x, S.boundary_subset i.val hx⟩ :
        (S.society i.val).verts) ∈ (N i).bag ⟨y, hy⟩) : x = y := by
    by_contra h
    exact disjoint_left.mp ((N i).disjoint (fun he => h (congrArg Subtype.val he)))
      (roots i ⟨x, hx⟩) hmem
  let M : MinorModel P.graph.underlying G := {
    bag := bag
    connected := by
      intro v
      refine (connected_iff_exists_forall_reachable (G := G.induce (bag v))).mpr
        ⟨⟨v.val, hroot v⟩, ?_⟩
      rintro ⟨x, ⟨i, hv, hx, hbag⟩⟩
      let b : S.boundary i.val := ⟨v.val, hv⟩
      let embed : ((S.society i.val).coe.induce ((N i).bag b)) →g G.induce (bag v) :=
        ⟨fun z => ⟨z.val.val, i, hv, z.val.property, z.property⟩,
          fun h => (S.society i.val).adj_sub h⟩
      let root : (N i).bag b := ⟨⟨v.val, S.boundary_subset i.val hv⟩, roots i b⟩
      exact ((N i).connected b).preconnected root ⟨⟨x, hx⟩, hbag⟩ |>.map embed
    disjoint := by
      intro u v huv
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨i, hu, hxi, hbi⟩ ⟨j, hv, hxj, hbj⟩
      by_cases hij : i = j
      · subst j
        exact disjoint_left.mp ((N i).disjoint
          (fun he => huv (Subtype.ext (congrArg (fun b : S.boundary i.val => b.val) he))))
          hbi hbj
      · have he : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        have hbi' : x ∈ S.boundary i.val := S.shared he ⟨hxi, hxj⟩
        have hbj' : x ∈ S.boundary j.val := S.shared he.symm ⟨hxj, hxi⟩
        exact huv (Subtype.ext ((owner i hu hbi' hbi).symm.trans (owner j hv hbj' hbj)))
    contact := by
      intro u v huv
      have contact (e : P.Edge) : ∃ x ∈ bag (P.graph.left e), ∃ y ∈ bag (P.graph.right e), G.Adj x y := by
        let i : ordinary := ⟨P.owner e, P.ordinary_owner e⟩
        obtain ⟨x, hx, y, hy, hxy⟩ :=
          (N i).contact (i := ⟨(P.graph.left e).val, (P.ends e).1⟩)
            (j := ⟨(P.graph.right e).val, (P.ends e).2⟩)
            (fun h => P.graph.loopless e (Subtype.ext (congrArg (fun b : S.boundary i.val => b.val) h)))
        exact ⟨x.val, ⟨i, (P.ends e).1, x.property, hx⟩,
          y.val, ⟨i, (P.ends e).2, y.property, hy⟩, (S.society i.val).adj_sub hxy⟩
      rcases huv.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact contact e
      · obtain ⟨x, hx, y, hy, hxy⟩ := contact e
        exact ⟨y, hy, x, hx, hxy.symm⟩ }
  refine ⟨M, ?_, hroot, ?_⟩
  · rintro v x ⟨i, _, hx, _⟩
    exact fun h => disjoint_left.mp (S.verts_outside i.val) hx h
  · intro i hi x hx
    let j : ordinary := ⟨i, hi⟩
    have hm : (⟨x, hx⟩ : (S.society i).verts) ∈ ⋃ b, (N j).bag b := by
      rw [cover j]
      trivial
    obtain ⟨v, hv⟩ := mem_iUnion.mp hm
    exact ⟨⟨v.val, (P.vertex_mem v.val).mpr ⟨i, hi, v.property⟩⟩,
      v.property, j, v.property, hx, hv⟩

/-- Each boundary vertex of an ordinary society is within metric distance
two of its representing atom. -/
theorem ordinary_boundary_distance {V I : Type} [Finite V] {G : SimpleGraph V}
    {A : Set V} {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind} [T2Space s.Space]
    (hs : Surface.IsClosedSurface s.Space) (hc : ConnectedSpace s.Space)
    (P : S.Placed ordinary s) (τ : RespectfulTangle P.drawing.drawing)
    (d : Set s.Space → Set s.Space → ℕ)
    (hm : GM14.HasTangleMetric P.drawing.drawing τ.order τ.orientation d)
    {i : I} (hi : i ∈ ordinary) (v : P.vertices) (hv : v.val ∈ S.boundary i) :
    d {(P.drawing.vertex v).val} (P.repr i) ≤ 2 := by
  obtain ⟨_, hself, _, _, _, hregion, hedge⟩ :=
    GM11.gm15_theorem_9_1 P.drawing.drawing τ.order τ.orientation d hs hc hm
  have incident (hcard : 1 < (S.boundary i).ncard) :
      ∃ e, P.owner e = i ∧ (P.drawing.vertex v).val ∈ closure (P.drawing.edge e).val := by
    obtain ⟨w, hw, hne⟩ := exists_ne_of_one_lt_ncard hcard v.val
    let w' : P.vertices := ⟨w, (P.vertex_mem w).mpr ⟨i, hi, hw⟩⟩
    obtain ⟨e, ⟨he, hends⟩, _⟩ :=
      P.each_pair v w' hi hv hw (fun h => hne (congrArg Subtype.val h).symm)
    exact ⟨e, he, (P.drawing.incident v e).mpr
      (Sym2.mem_iff.mp (hends.symm ▸ Sym2.mem_mk_left v w'))⟩
  rcases P.repr_ordinary i hi with ⟨x, hx, hr⟩ | ⟨hn, hr⟩ | ⟨hn, hR, _, hr⟩
  · have he : v.val = x := by simpa only [hx, mem_singleton_iff] using hv
    rw [hr, ← he, P.point_drawn]
    exact (hself _ (Or.inl (Or.inl ⟨_, (P.drawing.vertex v).property, rfl⟩))).le.trans (by decide)
  · obtain ⟨e, he, hv'⟩ := incident (by omega)
    rw [hr e he]
    exact hedge _ (P.drawing.vertex v).property _ (P.drawing.edge e).property hv'
  · obtain ⟨e, he, hv'⟩ := incident (by omega)
    have hfront : (P.drawing.vertex v).val ∈ frontier (P.repr i) :=
      hr.symm ▸ mem_iUnion₂.mpr ⟨e, he, hv'⟩
    exact (hregion ⟨_, (P.drawing.edge e).property⟩ _ (P.drawing.vertex v).property _ hR
      (frontier_subset_closure hfront)).trans (by decide)

/-- The radius after at most the specified number of representative deletions. -/
def clusterThreshold (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | n + 1, r => clusterThreshold f n (r + f r)

private theorem le_clusterThreshold (f : ℕ → ℕ) (n r : ℕ) :
    r ≤ clusterThreshold f n r := by
  induction n generalizing r with
  | zero => exact le_rfl
  | succ n ih => exact (Nat.le_add_right r _).trans (ih (r + f r))

/-- Merge any close pair of representatives by deleting an unprotected
representative. The retained representative covers the deleted one's
neighbourhood at the enlarged radius. -/
theorem cluster_representatives {I : Type} [DecidableEq I] (d : I → I → ℕ)
    (symm : ∀ i j, d i j = d j i) (tri : ∀ i j l, d i l ≤ d i j + d j l)
    (f : ℕ → ℕ) (n r : ℕ) (Z fixed : Finset I) (need : Set I)
    (hZ : Z.card ≤ n) (hfixed : fixed ⊆ Z)
    (hfar : ∀ i ∈ fixed, ∀ j ∈ fixed, i ≠ j → clusterThreshold f n r ≤ d i j)
    (hcover : ∀ i ∈ need, ∃ j ∈ Z, d i j < r) :
    ∃ (t : ℕ) (W : Finset I), t ≤ clusterThreshold f n r ∧ fixed ⊆ W ∧ W ⊆ Z ∧
      (∀ i ∈ need, ∃ j ∈ W, d i j < t) ∧
      ∀ i ∈ W, ∀ j ∈ W, i ≠ j → f t ≤ d i j := by
  induction n generalizing r Z with
  | zero =>
    have hz : Z = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hZ)
    exact ⟨r, Z, le_rfl, hfixed, Finset.Subset.rfl, hcover,
      fun i hi => by simp [hz] at hi⟩
  | succ n ih =>
    by_cases hsep : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → f r ≤ d i j
    · exact ⟨r, Z, le_clusterThreshold f _ _, hfixed, Finset.Subset.rfl, hcover, hsep⟩
    push Not at hsep
    obtain ⟨i, hi, j, hj, hij, hnear⟩ := hsep
    have hstep : f r ≤ clusterThreshold f (n + 1) r :=
      (Nat.le_add_left _ r).trans (le_clusterThreshold f n (r + f r))
    have remove (x y : I) (hx : x ∈ Z) (hy : y ∈ Z) (hne : x ≠ y)
        (hclose : d y x < f r) (hyfree : y ∉ fixed) :
        ∃ (t : ℕ) (W : Finset I), t ≤ clusterThreshold f (n + 1) r ∧
          fixed ⊆ W ∧ W ⊆ Z ∧ (∀ i ∈ need, ∃ j ∈ W, d i j < t) ∧
          ∀ i ∈ W, ∀ j ∈ W, i ≠ j → f t ≤ d i j := by
      have hcard : (Z.erase y).card ≤ n := by
        rw [Finset.card_erase_of_mem hy]
        omega
      have hsub : fixed ⊆ Z.erase y := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun h => hyfree (h ▸ hu), hfixed hu⟩
      have hcov : ∀ u ∈ need, ∃ v ∈ Z.erase y, d u v < r + f r := by
        intro u hu
        obtain ⟨v, hv, hd⟩ := hcover u hu
        by_cases hv' : v = y
        · subst v
          refine ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, ?_⟩
          have h := tri u y x
          omega
        · exact ⟨v, Finset.mem_erase.mpr ⟨hv', hv⟩, hd.trans_le (Nat.le_add_right _ _)⟩
      obtain ⟨t, W, ht, hf, hW, hcov, hs⟩ := ih (r + f r) (Z.erase y) hcard hsub hfar hcov
      exact ⟨t, W, ht, hf, hW.trans (Finset.erase_subset _ _), hcov, hs⟩
    by_cases hfree : j ∉ fixed
    · exact remove i j hi hj hij (symm i j ▸ hnear) hfree
    · have hi' : i ∉ fixed := fun hh =>
        (not_lt_of_ge (hstep.trans (hfar i hh j (not_not.mp hfree) hij))) hnear
      exact remove j i hj hi hij.symm hnear hi'

/-- A maximal collection of separated members of a finite set covers that
set by balls of the separation radius. -/
private theorem separated_cover {I : Type} [DecidableEq I] (d : I → I → ℕ)
    (symm : ∀ i j, d i j = d j i) (self : ∀ i, d i i = 0)
    {r : ℕ} (hr : 0 < r) (Z : Finset I) :
    ∃ W : Finset I, W ⊆ Z ∧
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → r ≤ d i j) ∧
      ∀ i ∈ Z, ∃ j ∈ W, d i j < r := by
  classical
  let good (W : Finset I) : Prop := W ⊆ Z ∧ ∀ i ∈ W, ∀ j ∈ W, i ≠ j → r ≤ d i j
  let sizes (n : ℕ) := ∃ W : Finset I, good W ∧ W.card = n
  have hzero : sizes 0 := ⟨∅, by simp [good], rfl⟩
  let n := Nat.findGreatest sizes Z.card
  obtain ⟨W, ⟨hW, hsep⟩, hcard⟩ := Nat.findGreatest_spec (P := sizes) (Nat.zero_le Z.card) hzero
  refine ⟨W, hW, hsep, ?_⟩
  intro i hi
  by_cases hiW : i ∈ W
  · exact ⟨i, hiW, by simpa only [self i] using hr⟩
  by_contra hnear
  push Not at hnear
  have hnew : good (insert i W) := by
    refine ⟨Finset.insert_subset hi hW, ?_⟩
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with hxi | hx
    · rcases Finset.mem_insert.mp hy with hyi | hy
      · exact (hne (hxi.trans hyi.symm)).elim
      · rw [hxi]
        exact hnear y hy
    · rcases Finset.mem_insert.mp hy with hyi | hy
      · rw [hyi, symm]
        exact hnear x hx
      · exact hsep x hx y hy hne
  have hs : sizes (insert i W).card := ⟨insert i W, hnew, rfl⟩
  have hbig : n < (insert i W).card := by rw [Finset.card_insert_of_notMem hiW, hcard]; omega
  exact Nat.findGreatest_is_greatest (P := sizes) hbig (Finset.card_le_card hnew.1) hs

/-- An apex has the prescribed number of pairwise separated ordinary societies
that contain an apex neighbour. -/
def IsMajorApex {V I : Type} {G : SimpleGraph V} {A : Set V}
    (S : ApexSegregation G A I) (ordinary : Set I) (d : I → I → ℕ)
    (r m : ℕ) (x : V) : Prop :=
  ∃ W : Finset I, W.card = m ∧ (↑W : Set I) ⊆ ordinary ∧
    (∀ i ∈ W, ∃ y ∈ (S.society i).verts, G.Adj y x) ∧
    ∀ i ∈ W, ∀ j ∈ W, i ≠ j → r ≤ d i j

/-- The major-apex bound of Dvořák–Thomas Lemma 30 for a placed
segregation. Its radius is uniform in the host and segregation. -/
def DT2014_30Placed : Prop :=
  ∀ {U : Type} [Finite U] (H : SimpleGraph U) (s : SurfaceKind) [T1Space s.Space],
    ∃ r : ℕ, 0 < r ∧
      ∀ {V I : Type} [Finite V] [Finite I] {G : SimpleGraph V} {A : Set V}
        {S : ApexSegregation G A I} {ordinary : Set I} (P : S.Placed ordinary s)
        (τ : RespectfulTangle P.drawing.drawing) (d : Set s.Space → Set s.Space → ℕ),
        GM14.HasTangleMetric P.drawing.drawing τ.order τ.orientation d →
        r ≤ τ.order → ¬ IsMinor H G →
        {x ∈ A | IsMajorApex S ordinary (fun i j => d (P.repr i) (P.repr j))
          r (2 * edgeCount H) x}.ncard ≤ surfaceApexNumber H s - 1

/-- From the major-apex bound, maximal separated neighbourhood samples
supply the centres to which the representative-deletion argument applies. -/
theorem dt2014_32_of_major_bound
    (closed : ∀ s : SurfaceKind, Surface.IsClosedSurface s.Space)
    (conn : ∀ s : SurfaceKind, ConnectedSpace s.Space)
    (majorBound : DT2014_30Placed) : DT2014_32Statement := by
  intro U _ H s _ a k f _hf _hpos
  obtain ⟨r, hr, hmajor⟩ := majorBound H s
  let m := 2 * edgeCount H
  let n := k + 2 * a * edgeCount H
  refine ⟨clusterThreshold f n r, ?_⟩
  intro V I _ _ G A S ordinary P hA hN τ d hm hθ hsep hno
  classical
  let : T2Space s.Space := (closed s).2.1
  let D (i j : I) := d (P.repr i) (P.repr j)
  obtain ⟨_, hself, _, hsymm, htri, _, _⟩ :=
    GM11.gm15_theorem_9_1 P.drawing.drawing τ.order τ.orientation d (closed s) (conn s) hm
  have dself i : D i i = 0 := hself _ (P.atom i)
  have dsymm i j : D i j = D j i := hsymm _ (P.atom i) _ (P.atom j)
  have dtri i j l : D i l ≤ D i j + D j l := htri _ (P.atom i) _ (P.atom j) _ (P.atom l)
  let major : Set V := {x ∈ A | IsMajorApex S ordinary D r m x}
  let rest := (A \ major).toFinite.toFinset
  let fixed := ordinaryᶜ.toFinite.toFinset
  let adjSociety (x : V) : Set I := {i | ∃ y ∈ (S.society i).verts, G.Adj y x}
  let adjacent (x : V) := (ordinary ∩ adjSociety x).toFinite.toFinset
  have hex (x : V) := separated_cover D dsymm dself hr (adjacent x)
  choose samples hsub hspace hcover using hex
  have hsamples (x : V) (hx : x ∈ rest) : (samples x).card ≤ m := by
    by_contra! hh
    obtain ⟨W, hW, hcard⟩ := Finset.exists_subset_card_eq (show m ≤ (samples x).card from by omega)
    have hrest : x ∈ A \ major := (toFinite _).mem_toFinset.mp hx
    apply hrest.2
    refine ⟨hrest.1, W, hcard, ?_, ?_, ?_⟩
    · exact fun i hi => ((toFinite (ordinary ∩ adjSociety x)).mem_toFinset.mp (hsub x (hW hi))).1
    · exact fun i hi => ((toFinite (ordinary ∩ adjSociety x)).mem_toFinset.mp (hsub x (hW hi))).2
    · exact fun i hi j hj hij => hspace x i (hW hi) j (hW hj) hij
  let Z := fixed ∪ rest.biUnion samples
  let need := ⋃ x ∈ A \ major, adjSociety x
  have hcard : Z.card ≤ n := by
    have hfix : fixed.card ≤ k := by
      change (toFinite ordinaryᶜ).toFinset.card ≤ k
      rwa [← ncard_eq_toFinset_card]
    have hrest : rest.card ≤ a := by
      have hmono := Set.ncard_le_ncard (show A \ major ⊆ A from sdiff_subset)
      change (toFinite (A \ major)).toFinset.card ≤ a
      rw [← ncard_eq_toFinset_card]
      exact hmono.trans hA
    have hs := (Finset.card_biUnion_le_card_mul rest samples m hsamples).trans
      (Nat.mul_le_mul_right m hrest)
    calc
      _ ≤ fixed.card + (rest.biUnion samples).card := Finset.card_union_le _ _
      _ ≤ k + a * m := Nat.add_le_add hfix hs
      _ = n := by dsimp only [n, m]; ac_rfl
  have hseed : ∀ i ∈ need, ∃ j ∈ Z, D i j < r := by
    intro i hi
    by_cases ho : i ∈ ordinary
    · obtain ⟨x, hx, hxi⟩ := mem_iUnion₂.mp hi
      obtain ⟨j, hj, hd⟩ := hcover x i ((toFinite (ordinary ∩ adjSociety x)).mem_toFinset.mpr ⟨ho, hxi⟩)
      exact ⟨j,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,
        (toFinite (A \ major)).mem_toFinset.mpr hx, hj⟩), hd⟩
    · exact ⟨i, Finset.mem_union_left _ ((toFinite ordinaryᶜ).mem_toFinset.mpr ho),
        by simpa only [dself i] using hr⟩
  obtain ⟨t, W, ht, hW, hWZ, hWnear, hWfar⟩ :=
    cluster_representatives D dsymm dtri f n r Z fixed need hcard Finset.subset_union_left
      (fun i hi j hj hij => hsep i ((toFinite ordinaryᶜ).mem_toFinset.mp hi)
        j ((toFinite ordinaryᶜ).mem_toFinset.mp hj) hij)
      hseed
  have hb := hmajor P τ d hm ((le_clusterThreshold f n r).trans hθ) hno
  refine ⟨t, major, ↑W, ht, inter_subset_left, hb,
    fun i hi => hW ((toFinite ordinaryᶜ).mem_toFinset.mpr hi), ?_, ?_, hWfar⟩
  · simpa using (Finset.card_le_card hWZ).trans hcard
  · intro x hx i hi
    exact hWnear i (mem_iUnion₂.mpr ⟨x, hx, hi⟩)

end Paper2.Integration
