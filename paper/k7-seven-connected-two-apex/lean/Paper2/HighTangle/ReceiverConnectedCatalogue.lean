module

public import Paper2.HighTangle.ReceiverCatalogue
import Paper2.HighTangle.PlaneStar
import GraphMinor.Surface.Lunes

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

private def receiverPoint (a : ℂ) : PlaneEmbedding (⊥ : SimpleGraph (Fin 1)) univ where
  pt := fun _ => a
  line := fun _ _ => ∅
  finite := Set.toFinite _
  injOn := by intro x _ y _ _; exact Subsingleton.elim x y
  line_comm := fun _ _ => rfl
  isLine := fun _ _ _ _ h => False.elim h
  inter := fun _ _ _ _ _ _ _ _ h => False.elim h
  avoid := fun _ _ _ _ h => False.elim h

private noncomputable def receiverRay (a b : ℂ) (hne : b ≠ a) :
    PlaneEmbedding (⊤ : SimpleGraph (Fin 2)) univ := by
  let pt : Fin 2 → ℂ := ![a, b]
  have inj : Function.Injective pt := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h.symm).elim
    · exact (hne h).elim
    · rfl
  have pair (i j : Fin 2) (h : i ≠ j) : s(i, j) = s((0 : Fin 2), 1) := by
    revert h
    fin_cases i <;> fin_cases j <;> decide
  have endpoint (i j k : Fin 2) (h : i ≠ j) : k = i ∨ k = j := by
    revert h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  exact {
    pt := pt
    line := fun i j => segment ℝ (pt i) (pt j)
    finite := Set.toFinite _
    injOn := inj.injOn
    line_comm := fun _ _ => segment_symm ℝ _ _
    isLine := fun _ _ _ _ h => isLineWithEnds_segment (inj.ne h.ne)
    inter := fun i _ j _ k _ l _ h f he _ _ =>
      (he ((pair i j h.ne).trans (pair k l f.ne).symm)).elim
    avoid := fun i _ j _ h k _ _ => endpoint i j k h.ne }

private theorem receiverRay_line_subset {A : Set ℂ} {a b : ℂ} {h : b ≠ a}
    (sub : segment ℝ a b ⊆ A) (i j : Fin 2)
    (e : (⊤ : SimpleGraph (Fin 2)).Adj i j) : (receiverRay a b h).line i j ⊆ A := by
  revert e
  fin_cases i <;> fin_cases j
  · exact fun e => (e.ne rfl).elim
  · exact fun _ => sub
  · intro _
    change segment ℝ b a ⊆ A
    rwa [segment_symm]
  · exact fun e => (e.ne rfl).elim

private def receiverRestrictSubdivision {U V : Type} [LinearOrder U]
    {H : SimpleGraph U} {K : SimpleGraph V} (S : TemplateSubdivision H K)
    (C : K.ConnectedComponent) (atComponent : ∀ u, S.vertex u ∈ C.supp) :
    TemplateSubdivision H (K.induce C.supp) := by
  classical
  let root (u : U) : C.supp := ⟨S.vertex u, atComponent u⟩
  let vertex : U ↪ C.supp := ⟨root, fun _ _ he => S.vertex.injective (congrArg Subtype.val he)⟩
  have within (e : TemplateEdge H) (x : V) (hx : x ∈ (S.path e).support) : x ∈ C.supp :=
    (ConnectedComponent.sound (show K.Reachable (S.vertex e.val.1) x from
      ⟨(S.path e).takeUntil x hx⟩)).symm.trans (atComponent e.val.1)
  let path (e : TemplateEdge H) : (K.induce C.supp).Walk (vertex e.val.1) (vertex e.val.2) :=
    (S.path e).induce _ (within e)
  have support (e : TemplateEdge H) : (path e).support.map Subtype.val = (S.path e).support := by
    change (path e).support.map (SimpleGraph.Embedding.induce (G := K) C.supp).toHom = _
    rw [← Walk.support_map, show (path e).map (SimpleGraph.Embedding.induce (G := K) C.supp).toHom =
      S.path e from Walk.map_induce ..]
    rfl
  have mem (e : TemplateEdge H) {x : C.supp} (hx : x ∈ (path e).support) :
      x.val ∈ (S.path e).support := by
    rw [← support e]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  refine ⟨vertex, path, ?_, ?_, ?_⟩
  · intro e
    rw [Walk.isPath_def]
    apply List.Nodup.of_map Subtype.val
    rw [support e]
    exact (S.simple e).support_nodup
  · rintro e x hx ⟨w, rfl⟩
    rcases S.branches e (S.vertex w) (mem e hx) (mem_range_self w) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · intro e f hne x hx hy
    obtain ⟨w, hw⟩ := S.disjoint e f hne x.val (mem e hx) (mem f hy)
    exact ⟨w, Subtype.ext hw⟩

/-- Add segments to an interior point before overlaying the drawings. The
component containing the interior point then contains every prescribed
slot and every subdivision, even when individual templates are disconnected. -/
theorem receiver_overlay_connected_with_slots {I : Type} [Finite I] (U : I → Type)
    [∀ i, Finite (U i)] [∀ i, LinearOrder (U i)] (H : ∀ i, SimpleGraph (U i))
    (drawing : ∀ i, PlaneEmbedding (H i) univ) (A : Set ℂ) {q : ℕ} (slot : Fin q ↪ ℂ)
    (inside : ∀ i, (drawing i).U ⊆ A) (hslot : ∀ j, slot j ∈ A)
    (poly : ∀ i u v, (H i).Adj u v →
      ∃ pieces : Finset (ℂ × ℂ), (drawing i).line u v = ⋃ p ∈ pieces, segment ℝ p.1 p.2)
    (a : ℂ) (ha : a ∈ A) (ray : ∀ z ∈ A, segment ℝ a z ⊆ A) :
    ∃ (W : Type) (_ : Finite W) (K : SimpleGraph W) (d : PlaneEmbedding K univ) (s : Fin q ↪ W),
      K.Connected ∧ d.U ⊆ A ∧ (∀ j, d.pt (s j) = slot j) ∧
      ∀ i, ∃ S : TemplateSubdivision (H i) K, ∀ u, d.pt (S.vertex u) = (drawing i).pt u := by
  classical
  let B : Set ℂ := (⋃ i, range (drawing i).pt) ∪ range slot
  have finB : B.Finite := (finite_iUnion fun i => finite_range (drawing i).pt).union (finite_range slot)
  have subB : B ⊆ A := by
    rintro z (h | ⟨j, rfl⟩)
    · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 h
      exact inside i ((drawing i).pt_mem_U (mem_univ w))
    · exact hslot j
  let J := {z : ℂ // z ∈ B ∧ z ≠ a}
  let : Finite J := (finB.subset (fun _ hz => hz.1)).to_subtype
  let F := I ⊕ (Unit ⊕ J)
  let V : F → Type
    | .inl i => U i
    | .inr (.inl _) => Fin 1
    | .inr (.inr _) => Fin 2
  let G : ∀ i : F, SimpleGraph (V i)
    | .inl i => H i
    | .inr (.inl _) => ⊥
    | .inr (.inr _) => ⊤
  let D : ∀ i : F, PlaneEmbedding (G i) univ
    | .inl i => drawing i
    | .inr (.inl _) => receiverPoint a
    | .inr (.inr z) => receiverRay a z.val z.2.2
  let : ∀ i : F, Finite (V i)
    | .inl i => inferInstanceAs (Finite (U i))
    | .inr (.inl _) => inferInstanceAs (Finite (Fin 1))
    | .inr (.inr _) => inferInstanceAs (Finite (Fin 2))
  let : ∀ i : F, LinearOrder (V i)
    | .inl i => inferInstanceAs (LinearOrder (U i))
    | .inr (.inl _) => inferInstanceAs (LinearOrder (Fin 1))
    | .inr (.inr _) => inferInstanceAs (LinearOrder (Fin 2))
  have hD (i : F) : (D i).U ⊆ A := by
    rcases i with i | _ | z
    · exact inside i
    · rintro _ (⟨u, _, rfl⟩ | hz)
      · exact ha
      · obtain ⟨_, _, hu⟩ := mem_iUnion₂.1 hz
        obtain ⟨_, _, hv⟩ := mem_iUnion₂.1 hu
        obtain ⟨e, _⟩ := mem_iUnion.1 hv
        exact False.elim e
    · rintro _ (⟨u, _, rfl⟩ | hz)
      · fin_cases u
        · exact ha
        · exact subB z.2.1
      · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hz
        obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
        obtain ⟨e, he⟩ := mem_iUnion.1 hv
        exact receiverRay_line_subset (ray _ (subB z.2.1)) u v e he
  have hpoly (i : F) (u v : V i) (e : (G i).Adj u v) :
      ∃ pieces : Finset (ℂ × ℂ), (D i).line u v = ⋃ p ∈ pieces, segment ℝ p.1 p.2 := by
    rcases i with i | _ | z
    · exact poly i u v e
    · exact False.elim e
    · let p (x : Fin 2) : ℂ := ![a, z.val] x
      refine ⟨{(p u, p v)}, ?_⟩
      change segment ℝ (p u) (p v) = _
      simp
  obtain ⟨W, K, d, hW, hd, sub⟩ := receiver_overlay_polygonal_templates V G D A hD hpoly
  choose S register using sub
  let centre : F := .inr (.inl ())
  let root : W := (S centre).vertex (0 : Fin 1)
  have hroot : d.pt root = a := register centre (0 : Fin 1)
  let C := K.connectedComponentMk root
  have reaches (p : W) (hp : d.pt p ∈ B) : p ∈ C.supp := by
    by_cases eq : d.pt p = a
    · have same : p = root := d.injOn (mem_univ _) (mem_univ _) (eq.trans hroot.symm)
      exact congrArg K.connectedComponentMk same
    · let j : J := ⟨d.pt p, hp, eq⟩
      let index : F := .inr (.inr j)
      let T := S index
      have first : T.vertex (0 : Fin 2) = root :=
        d.injOn (mem_univ _) (mem_univ _) ((register index (0 : Fin 2)).trans hroot.symm)
      have last : T.vertex (1 : Fin 2) = p := d.injOn (mem_univ _) (mem_univ _) (register index (1 : Fin 2))
      have r : K.Reachable root p := by
        rw [← first, ← last]
        have ht : (G index).Adj (0 : Fin 2) 1 := (show (0 : Fin 2) ≠ 1 by decide)
        exact ⟨T.path ⟨(0, 1), by change (0 : Fin 2) < 1; decide, ht⟩⟩
      exact ConnectedComponent.sound r.symm
  have placed (j : Fin q) : ∃ p : W, d.pt p = slot j := by
    by_cases he : slot j = a
    · exact ⟨root, hroot.trans he.symm⟩
    · let z : J := ⟨slot j, Or.inr (mem_range_self j), he⟩
      exact ⟨(S (.inr (.inr z))).vertex (1 : Fin 2), register (.inr (.inr z)) (1 : Fin 2)⟩
  choose p hpos using placed
  let s : Fin q ↪ C.supp := ⟨fun j => ⟨p j, reaches (p j) ((hpos j).symm ▸ Or.inr (mem_range_self j))⟩,
    fun i j he => slot.injective ((hpos i).symm.trans ((congrArg (d.pt ∘ Subtype.val) he).trans (hpos j)))⟩
  let : Finite W := hW.to_subtype
  let dC := induced_plane_drawing d C.supp
  refine ⟨C.supp, inferInstance, K.induce C.supp, dC, s, C.connected_toSimpleGraph, ?_, hpos, ?_⟩
  · rintro _ (⟨u, _, rfl⟩ | hz)
    · exact hd (d.pt_mem_U (mem_univ u.val))
    · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hz
      obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
      obtain ⟨e, he⟩ := mem_iUnion.1 hv
      exact hd (d.line_subset_U (mem_univ u.val) (mem_univ v.val) e he)
  · intro i
    have hx (u : U i) : (S (.inl i)).vertex u ∈ C.supp := by
      apply reaches
      rw [register (.inl i) u]
      exact Or.inl (mem_iUnion.2 ⟨i, mem_range_self u⟩)
    exact ⟨receiverRestrictSubdivision (S (.inl i)) C hx, register (.inl i)⟩

/-- The connected receiver for all feasible slot assignments and graphs
within a common vertex bound. The receiver and its slots are fixed
before any particular obstruction is chosen. -/
theorem connected_receiver_for_bounded_polygonal_templates {q : ℕ} (N : ℕ) (A : Set ℂ)
    (slot : Fin q ↪ ℂ) (hslot : ∀ j, slot j ∈ A)
    (a : ℂ) (ha : a ∈ A) (ray : ∀ z ∈ A, segment ℝ a z ⊆ A) :
    ∃ (W : Type) (_ : Finite W) (K : SimpleGraph W) (d : PlaneEmbedding K univ)
      (s : Fin q ↪ W), K.Connected ∧ d.U ⊆ A ∧ (∀ j, d.pt (s j) = slot j) ∧
      ∀ n ≤ N, ∀ (H : SimpleGraph (Fin n)) (ports : Fin q → Option (Fin n)),
        HasPolygonalRegistration A slot H ports →
        ∃ S : TemplateSubdivision H K, ∀ j v, ports j = some v → S.vertex v = s j := by
  classical
  let Entries := Σ n : Fin (N + 1), SimpleGraph (Fin n.val) × (Fin q → Option (Fin n.val))
  let I := {e : Entries // HasPolygonalRegistration A slot e.2.1 e.2.2}
  let U (i : I) := Fin i.val.1.val
  let H₀ (i : I) : SimpleGraph (U i) := i.val.2.1
  let : ∀ i, Finite (U i) := fun _ => inferInstanceAs (Finite (Fin _))
  let : ∀ i, LinearOrder (U i) := fun _ => inferInstanceAs (LinearOrder (Fin _))
  choose D hD poly mark using fun i : I => i.2
  obtain ⟨W, hW, K, d, s, conn, hd, hs, sub⟩ :=
    receiver_overlay_connected_with_slots U H₀ D A slot hD hslot poly a ha ray
  refine ⟨W, hW, K, d, s, conn, hd, hs, ?_⟩
  intro n hn H ports feasible
  let i : I := ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, H, ports⟩, feasible⟩
  obtain ⟨S, hS⟩ := sub i
  exact ⟨S, fun j v hj => d.injOn (mem_univ _) (mem_univ _)
    ((hS v).trans ((mark i j v hj).trans (hs j).symm))⟩

end Paper2.HighTangle
