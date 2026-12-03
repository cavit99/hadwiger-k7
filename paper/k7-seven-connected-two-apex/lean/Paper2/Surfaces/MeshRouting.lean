module

public import Paper2.HandoffRouting
public import Paper2.Surfaces.MeshApproximation

/-! Trim the routes supplied by mesh approximations while retaining all
vertices of the marked vertex patches in their own branch sets. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- Trimming at contacts with the endpoint bags leaves a path whose interior
avoids both bags and whose support stays in the original path. -/
theorem ConnectingPath.trim_to_contacts {A B : Set V} (P : ConnectingPath G A B) :
    ∃ Q : ConnectingPath G A B,
      (∀ v ∈ Q.walk.support, v ∈ P.walk.support) ∧
      Disjoint Q.interior A ∧ Disjoint Q.interior B := by
  classical
  let ok (n : ℕ) := ∃ Q : ConnectingPath G A B, Q.walk.length = n ∧
    ∀ v ∈ Q.walk.support, v ∈ P.walk.support
  have he : ∃ n, ok n := ⟨_, P, rfl, fun _ h => h⟩
  obtain ⟨Q, hlen, hsup⟩ := Nat.find_spec he
  refine ⟨Q, hsup, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · rintro v ⟨hv, hstart, _⟩ hvA
    let Q' : ConnectingPath G A B :=
      ⟨v, Q.finish, hvA, Q.finish_mem, Q.walk.dropUntil v hv, Q.isPath.dropUntil hv⟩
    have hshort : Q'.walk.length < Q.walk.length := Q.walk.length_dropUntil_lt_length hv hstart
    have hok : ok Q'.walk.length := ⟨Q', rfl, fun w hw =>
      hsup w (Q.walk.support_dropUntil_subset_support hv hw)⟩
    exact (not_lt_of_ge (Nat.find_min' he hok)) (hlen ▸ hshort)
  · rintro v ⟨hv, _, hfinish⟩ hvB
    let Q' : ConnectingPath G A B :=
      ⟨Q.start, v, Q.start_mem, hvB, Q.walk.takeUntil v hv, Q.isPath.takeUntil hv⟩
    have hshort : Q'.walk.length < Q.walk.length := Q.walk.length_takeUntil_lt_length hv hfinish
    have hok : ok Q'.walk.length := ⟨Q', rfl, fun w hw =>
      hsup w (Q.walk.support_takeUntil_subset_support hv hw)⟩
    exact (not_lt_of_ge (Nat.find_min' he hok)) (hlen ▸ hshort)

/-- A connected arc patch meeting two vertex patches contains a path
from one to the other. -/
theorem connectingPath_of_patch {A B C : Set V} (hC : (G.induce C).Connected)
    (ha : (A ∩ C).Nonempty) (hb : (B ∩ C).Nonempty) :
    ∃ P : ConnectingPath G A B, ∀ v ∈ P.walk.support, v ∈ C := by
  obtain ⟨a, ha, haC⟩ := ha
  obtain ⟨b, hb, hbC⟩ := hb
  obtain ⟨p, hp⟩ := hC.exists_isPath ⟨a, haC⟩ ⟨b, hbC⟩
  let f : G.induce C →g G := (Embedding.induce C).toHom
  have hf : Function.Injective f := Subtype.val_injective
  refine ⟨⟨a, b, ha, hb, p.map f, hp.map hf⟩, ?_⟩
  intro v hv
  change v ∈ (p.map f).support at hv
  rw [Walk.support_map] at hv
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  exact w.property

/-- Connected mesh patches can be routed within a prescribed set of host
vertices while retaining every marked vertex patch. -/
theorem minor_from_patches_within {U : Type} [LinearOrder U] {J : SimpleGraph U} {S : Set V}
    (B : U → Set V) (hB : ∀ i, (G.induce (B i)).Connected)
    (hDisjoint : Pairwise (fun i j => Disjoint (B i) (B j)))
    (A : U → U → Set V)
    (hArc : ∀ ⦃i j⦄, i < j → J.Adj i j →
      (G.induce (A i j)).Connected ∧ (B i ∩ A i j).Nonempty ∧ (B j ∩ A i j).Nonempty)
    (hClean : ∀ ⦃i j⦄, i < j → J.Adj i j → ∀ k, k ≠ i → k ≠ j →
      Disjoint (A i j) (B k))
    (hIndependent : ∀ ⦃i j k l⦄, i < j → k < l → J.Adj i j → J.Adj k l → i ≠ k →
      Disjoint (A i j) (A k l))
    (hBwithin : ∀ i, B i ⊆ S)
    (hAwithin : ∀ ⦃i j⦄, i < j → J.Adj i j → A i j ⊆ S) :
    ∃ N : MinorModel J G, ∀ i, B i ⊆ N.bag i ∧ N.bag i ⊆ S := by
  have hPaths : ∀ i j, i < j → J.Adj i j →
      ∃ Q : ConnectingPath G (B i) (B j), Q.interior ⊆ A i j ∧
        Disjoint Q.interior (B i) ∧ Disjoint Q.interior (B j) := by
    intro i j hij h
    obtain ⟨hc, hi, hj⟩ := hArc hij h
    obtain ⟨P, hP⟩ := connectingPath_of_patch hc hi hj
    obtain ⟨Q, hQ, hQi, hQj⟩ := ConnectingPath.trim_to_contacts P
    exact ⟨Q, fun _ hv => hP _ (hQ _ hv.1), hQi, hQj⟩
  choose path hp using hPaths
  let M : RoutedModel J G := {
    region := B
    connected := hB
    disjoint := hDisjoint
    path := fun i j hij h => path i j hij h
    clean := by
      intro i j hij h k
      by_cases hik : k = i
      · subst k
        exact (hp i j hij h).2.1
      by_cases hjk : k = j
      · subst k
        exact (hp i j hij h).2.2
      exact (hClean hij h k hik hjk).mono_left (hp i j hij h).1
    independent := by
      intro i j k l hij hkl h h' hne
      exact (hIndependent hij hkl h h' hne).mono (hp i j hij h).1 (hp k l hkl h').1 }
  refine ⟨M.toMinorModel, fun i => ⟨subset_union_left, ?_⟩⟩
  rintro x (hx | ⟨j, hij, h, hx⟩)
  · exact hBwithin i hx
  · exact hAwithin hij h ((hp i j hij h).1 hx)

/-- Connected mesh vertex and edge patches give a minor model when the
edge patches meet only their endpoint bags and can be routed independently.
The input routes may include reserved paths, with their endpoint contacts
handled by the same trimming argument. -/
theorem minor_from_patches {U : Type} [LinearOrder U] {J : SimpleGraph U}
    (B : U → Set V) (hB : ∀ i, (G.induce (B i)).Connected)
    (hDisjoint : Pairwise (fun i j => Disjoint (B i) (B j)))
    (A : U → U → Set V)
    (hArc : ∀ ⦃i j⦄, i < j → J.Adj i j →
      (G.induce (A i j)).Connected ∧ (B i ∩ A i j).Nonempty ∧ (B j ∩ A i j).Nonempty)
    (hClean : ∀ ⦃i j⦄, i < j → J.Adj i j → ∀ k, k ≠ i → k ≠ j →
      Disjoint (A i j) (B k))
    (hIndependent : ∀ ⦃i j k l⦄, i < j → k < l → J.Adj i j → J.Adj k l → i ≠ k →
      Disjoint (A i j) (A k l)) :
    ∃ N : MinorModel J G, ∀ i, B i ⊆ N.bag i := by
  obtain ⟨N, hN⟩ := minor_from_patches_within B hB hDisjoint A hArc hClean hIndependent
    (fun i => subset_univ (B i)) (fun {i j} _ _ => subset_univ (A i j))
  exact ⟨N, fun i => (hN i).1⟩

namespace ClosedMesh

variable {X I : Type} [PseudoMetricSpace X] (M : ClosedMesh (X := X) (I := I) G)

theorem patch_dist {A : Set X} {ε : ℝ}
    (pt : V → X) (hpt : ∀ i v, v ∈ M.vertices i → pt v ∈ M.carrier i)
    (hd : ∀ i, ∀ x ∈ M.carrier i, ∀ y ∈ M.carrier i, dist x y ≤ ε)
    {v : V} (hv : v ∈ M.patch A) : ∃ x ∈ A, dist x (pt v) ≤ ε := by
  obtain ⟨i, ⟨x, hxA, hxi⟩, hv⟩ := hv
  exact ⟨x, hxA, hd i x hxi _ (hpt i v hv)⟩

theorem patch_mono : Monotone M.patch := by
  intro A B hAB v hv
  obtain ⟨i, ⟨x, hxA, hxi⟩, hvi⟩ := hv
  exact ⟨i, ⟨x, hAB hxA, hxi⟩, hvi⟩

/-- Meeting at a point of the surface yields a shared mesh vertex, as soon
as the point is covered by the mesh. -/
theorem patches_meet {A B : Set X} (hcover : A ⊆ ⋃ i, M.carrier i)
    (hAB : (A ∩ B).Nonempty) : (M.patch A ∩ M.patch B).Nonempty := by
  obtain ⟨x, hxA, hxB⟩ := hAB
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hxA)
  obtain ⟨v⟩ := (M.connected i).nonempty
  exact ⟨v.val, ⟨i, ⟨x, hxA, hxi⟩, v.property⟩, ⟨i, ⟨x, hxB, hxi⟩, v.property⟩⟩

/-- Clearance greater than twice the maximum cell diameter prevents
patches from sharing a mesh vertex. -/
theorem patches_disjoint_of_clearance {A B : Set X} {ε : ℝ}
    (pt : V → X) (hpt : ∀ i v, v ∈ M.vertices i → pt v ∈ M.carrier i)
    (hd : ∀ i, ∀ x ∈ M.carrier i, ∀ y ∈ M.carrier i, dist x y ≤ ε)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ε + ε < dist x y) :
    Disjoint (M.patch A) (M.patch B) := by
  refine Set.disjoint_left.mpr ?_
  intro v hvA hvB
  obtain ⟨x, hx, hdx⟩ := M.patch_dist pt hpt hd hvA
  obtain ⟨y, hy, hdy⟩ := M.patch_dist pt hpt hd hvB
  have ht := dist_triangle x (pt v) y
  rw [dist_comm (pt v) y] at ht
  exact (not_lt_of_ge (ht.trans (add_le_add hdx hdy))) (hAB x hx y hy)

/-- Fixed-template transfer with branch sets contained in the patch of any
common carrier of the template pieces. -/
theorem minor_of_clearance_within [Finite I] {U : Type} [LinearOrder U]
    {J : SimpleGraph U} {ε : ℝ} {K : Set X}
    (pt : V → X) (hpt : ∀ i v, v ∈ M.vertices i → pt v ∈ M.carrier i)
    (hd : ∀ i, ∀ x ∈ M.carrier i, ∀ y ∈ M.carrier i, dist x y ≤ ε)
    (B : U → Set X) (A : U → U → Set X)
    (hB : ∀ i, IsConnected (B i) ∧ B i ⊆ ⋃ k, M.carrier k)
    (hArc : ∀ ⦃i j⦄, i < j → J.Adj i j →
      IsConnected (A i j) ∧ A i j ⊆ (⋃ k, M.carrier k) ∧
        (B i ∩ A i j).Nonempty ∧ (B j ∩ A i j).Nonempty)
    (hDiscs : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ε + ε < dist x y)
    (hClear : ∀ ⦃i j⦄, i < j → J.Adj i j → ∀ k, k ≠ i → k ≠ j →
      ∀ x ∈ A i j, ∀ y ∈ B k, ε + ε < dist x y)
    (hIndependent : ∀ ⦃i j k l⦄, i < j → k < l → J.Adj i j → J.Adj k l → i ≠ k →
      ∀ x ∈ A i j, ∀ y ∈ A k l, ε + ε < dist x y)
    (hBK : ∀ i, B i ⊆ K) (hAK : ∀ ⦃i j⦄, i < j → J.Adj i j → A i j ⊆ K) :
    ∃ N : MinorModel J G, ∀ i, M.patch (B i) ⊆ N.bag i ∧ N.bag i ⊆ M.patch K := by
  apply minor_from_patches_within (fun i => M.patch (B i))
    (fun i => M.patch_connected (hB i).1 (hB i).2)
    (fun _ _ hij => M.patches_disjoint_of_clearance pt hpt hd (hDiscs hij))
    (fun i j => M.patch (A i j))
  · intro i j hij ha
    obtain ⟨hc, hcCov, hi, hj⟩ := hArc hij ha
    exact ⟨M.patch_connected hc hcCov,
      M.patches_meet (hB i).2 hi, M.patches_meet (hB j).2 hj⟩
  · intro i j hij ha k hi hj
    exact M.patches_disjoint_of_clearance pt hpt hd (hClear hij ha k hi hj)
  · intro i j k l hij hkl hi hk hn
    exact M.patches_disjoint_of_clearance pt hpt hd (hIndependent hij hkl hi hk hn)
  · exact fun i => M.patch_mono (hBK i)
  · exact fun {_ _} hij ha => M.patch_mono (hAK hij ha)

/-- The fixed-template mesh transfer used in Lemma 3.1. Connected vertex
discs and edge arcs with clearance greater than twice the mesh diameter
give a model that contains every marked vertex patch. -/
theorem minor_of_clearance [Finite I] {U : Type} [LinearOrder U] {J : SimpleGraph U} {ε : ℝ}
    (pt : V → X) (hpt : ∀ i v, v ∈ M.vertices i → pt v ∈ M.carrier i)
    (hd : ∀ i, ∀ x ∈ M.carrier i, ∀ y ∈ M.carrier i, dist x y ≤ ε)
    (B : U → Set X) (A : U → U → Set X)
    (hB : ∀ i, IsConnected (B i) ∧ B i ⊆ ⋃ k, M.carrier k)
    (hArc : ∀ ⦃i j⦄, i < j → J.Adj i j →
      IsConnected (A i j) ∧ A i j ⊆ (⋃ k, M.carrier k) ∧
        (B i ∩ A i j).Nonempty ∧ (B j ∩ A i j).Nonempty)
    (hDiscs : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ε + ε < dist x y)
    (hClear : ∀ ⦃i j⦄, i < j → J.Adj i j → ∀ k, k ≠ i → k ≠ j →
      ∀ x ∈ A i j, ∀ y ∈ B k, ε + ε < dist x y)
    (hIndependent : ∀ ⦃i j k l⦄, i < j → k < l → J.Adj i j → J.Adj k l → i ≠ k →
      ∀ x ∈ A i j, ∀ y ∈ A k l, ε + ε < dist x y) :
    ∃ N : MinorModel J G, ∀ i, M.patch (B i) ⊆ N.bag i := by
  obtain ⟨N, hN⟩ := M.minor_of_clearance_within pt hpt hd B A hB hArc hDiscs hClear hIndependent
    (fun i => subset_univ (B i)) (fun {i j} _ _ => subset_univ (A i j))
  exact ⟨N, fun i => (hN i).1⟩

end ClosedMesh

/-- Two disjoint compact pieces have uniform clearance in all sufficiently
fine meshes. The bound is uniform over both pieces. -/
theorem eventually_compact_clearance {X J : Type} [MetricSpace X]
    {f : Filter J} {ε : J → ℝ} (hε : Filter.Tendsto ε f (nhds 0))
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) :
    ∀ᶠ j in f, ∀ x ∈ A, ∀ y ∈ B, ε j + ε j < dist x y := by
  have hpos : ∀ p ∈ A ×ˢ B, 0 < dist p.1 p.2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact dist_pos.mpr (fun h => Set.disjoint_left.mp hAB hx (h.symm ▸ hy))
  obtain ⟨δ, hδ, hd⟩ :=
    (hA.prod hB).exists_forall_le' continuous_dist.continuousOn hpos
  have hh := (hε.add hε).eventually_lt_const (show (0 : ℝ) + 0 < δ by simpa using hδ)
  filter_upwards [hh] with j hj x hx y hy
  exact hj.trans_le (hd (x, y) ⟨hx, hy⟩)

/-- Asymptotic transfer with the entire model retained in the patch of the
template carrier. -/
theorem ClosedMesh.eventually_minor_of_compact_within {X J U : Type} {I V : J → Type}
    [MetricSpace X] [∀ j, Finite (I j)] [Finite U] [LinearOrder U]
    {G : ∀ j, SimpleGraph (V j)} {H : SimpleGraph U} {f : Filter J} {ε : J → ℝ} {K : Set X}
    (M : ∀ j, ClosedMesh (X := X) (I := I j) (G j)) (pt : ∀ j, V j → X)
    (hε : Filter.Tendsto ε f (nhds 0))
    (hpt : ∀ j i v, v ∈ (M j).vertices i → pt j v ∈ (M j).carrier i)
    (hd : ∀ j i, ∀ x ∈ (M j).carrier i, ∀ y ∈ (M j).carrier i, dist x y ≤ ε j)
    (hcover : ∀ j, (⋃ i, (M j).carrier i) = univ)
    (B : U → Set X) (A : U → U → Set X)
    (hB : ∀ i, IsConnected (B i) ∧ IsCompact (B i))
    (hA : ∀ ⦃i j⦄, i < j → H.Adj i j →
      IsConnected (A i j) ∧ IsCompact (A i j) ∧
        (B i ∩ A i j).Nonempty ∧ (B j ∩ A i j).Nonempty)
    (hDiscs : Pairwise fun i j => Disjoint (B i) (B j))
    (hClean : ∀ ⦃i j⦄, i < j → H.Adj i j → ∀ k, k ≠ i → k ≠ j →
      Disjoint (A i j) (B k))
    (hIndependent : ∀ ⦃i j k l⦄, i < j → k < l → H.Adj i j → H.Adj k l → i ≠ k →
      Disjoint (A i j) (A k l))
    (hBK : ∀ i, B i ⊆ K) (hAK : ∀ ⦃i j⦄, i < j → H.Adj i j → A i j ⊆ K) :
    ∀ᶠ j in f, ∃ N : MinorModel H (G j),
      ∀ i, (M j).patch (B i) ⊆ N.bag i ∧ N.bag i ⊆ (M j).patch K := by
  have h₁ : ∀ᶠ j in f, ∀ i k, i ≠ k →
      ∀ x ∈ B i, ∀ y ∈ B k, ε j + ε j < dist x y := by
    refine Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (fun k => ?_))
    by_cases h : i = k
    · simp [h]
    exact (eventually_compact_clearance hε (hB i).2 (hB k).2 (hDiscs h)).mono fun _ h _ => h
  have h₂ : ∀ᶠ j in f, ∀ i k l, i < k → H.Adj i k → l ≠ i → l ≠ k →
      ∀ x ∈ A i k, ∀ y ∈ B l, ε j + ε j < dist x y := by
    refine Filter.eventually_all.2 (fun i => Filter.eventually_all.2
      (fun k => Filter.eventually_all.2 (fun l => ?_)))
    by_cases h : i < k ∧ H.Adj i k ∧ l ≠ i ∧ l ≠ k
    · filter_upwards [eventually_compact_clearance hε (hA h.1 h.2.1).2.1 (hB l).2
        (hClean h.1 h.2.1 l h.2.2.1 h.2.2.2)] with j hj _ _ _ _
      exact hj
    · exact Filter.Eventually.of_forall fun _ hik ha hi hk => (h ⟨hik, ha, hi, hk⟩).elim
  have h₃ : ∀ᶠ j in f, ∀ i k l m, i < k → l < m → H.Adj i k → H.Adj l m → i ≠ l →
      ∀ x ∈ A i k, ∀ y ∈ A l m, ε j + ε j < dist x y := by
    refine Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (fun k =>
      Filter.eventually_all.2 (fun l => Filter.eventually_all.2 (fun m => ?_))))
    by_cases h : i < k ∧ l < m ∧ H.Adj i k ∧ H.Adj l m ∧ i ≠ l
    · obtain ⟨hik, hlm, hi, hl, hil⟩ := h
      filter_upwards [eventually_compact_clearance hε (hA hik hi).2.1 (hA hlm hl).2.1
        (hIndependent hik hlm hi hl hil)] with j hj _ _ _ _ _
      exact hj
    · exact Filter.Eventually.of_forall fun _ hik hlm hi hl hil => (h ⟨hik, hlm, hi, hl, hil⟩).elim
  filter_upwards [h₁, h₂, h₃] with j hj₁ hj₂ hj₃
  refine (M j).minor_of_clearance_within (pt j) (hpt j) (hd j) B A
    (fun i => ⟨(hB i).1, (hcover j).symm ▸ subset_univ _⟩) ?_
    (fun {i k} => hj₁ i k) (fun {i k} hik ha l => hj₂ i k l hik ha)
    (fun {i k l m} => hj₃ i k l m) hBK hAK
  intro i k hik ha
  obtain ⟨hc, _, hi, hk⟩ := hA hik ha
  exact ⟨hc, (hcover j).symm ▸ subset_univ _, hi, hk⟩

/-- A fixed finite template is realised simultaneously in every sufficiently
fine mesh in a family. All the marked discs stay in their assigned bags. -/
theorem ClosedMesh.eventually_minor_of_compact {X J U : Type} {I V : J → Type}
    [MetricSpace X] [∀ j, Finite (I j)] [Finite U] [LinearOrder U]
    {G : ∀ j, SimpleGraph (V j)} {H : SimpleGraph U} {f : Filter J} {ε : J → ℝ}
    (M : ∀ j, ClosedMesh (X := X) (I := I j) (G j)) (pt : ∀ j, V j → X)
    (hε : Filter.Tendsto ε f (nhds 0))
    (hpt : ∀ j i v, v ∈ (M j).vertices i → pt j v ∈ (M j).carrier i)
    (hd : ∀ j i, ∀ x ∈ (M j).carrier i, ∀ y ∈ (M j).carrier i, dist x y ≤ ε j)
    (hcover : ∀ j, (⋃ i, (M j).carrier i) = univ)
    (B : U → Set X) (A : U → U → Set X)
    (hB : ∀ i, IsConnected (B i) ∧ IsCompact (B i))
    (hA : ∀ ⦃i j⦄, i < j → H.Adj i j →
      IsConnected (A i j) ∧ IsCompact (A i j) ∧
        (B i ∩ A i j).Nonempty ∧ (B j ∩ A i j).Nonempty)
    (hDiscs : Pairwise fun i j => Disjoint (B i) (B j))
    (hClean : ∀ ⦃i j⦄, i < j → H.Adj i j → ∀ k, k ≠ i → k ≠ j →
      Disjoint (A i j) (B k))
    (hIndependent : ∀ ⦃i j k l⦄, i < j → k < l → H.Adj i j → H.Adj k l → i ≠ k →
      Disjoint (A i j) (A k l)) :
    ∀ᶠ j in f, ∃ N : MinorModel H (G j), ∀ i, (M j).patch (B i) ⊆ N.bag i :=
  (ClosedMesh.eventually_minor_of_compact_within M pt hε hpt hd hcover B A hB hA hDiscs hClean hIndependent
    (fun i => subset_univ (B i)) (fun {i j} _ _ => subset_univ (A i j))).mono
    fun _ ⟨N, hN⟩ => ⟨N, fun i => (hN i).1⟩

end Paper2.Surfaces
