module

public import Paper2.HighTangle.ReceiverModelBoundary
public import Paper2.HighTangle.ReceiverModelGluing
public import Paper2.HighTangle.ReceiverPlanting
public import Paper2.HighTangle.ReceiverCatalogue
public import Paper2.HighTangle.ReceiverManyCopies
public import Paper2.HighTangle.Threshold
public import Paper2.HighTangle.VortexHandoff
public import Paper2.HighTangle.CleanDisc
public import Paper2.HighTangle.CleanDiscDrawing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09

/-- Put the surviving cleared core in the apex-deleted host, on its
original vertex labels. -/
def SphericalCut.cleared_core_in_apex_deletion
    {n a₁ u₁ b₁ h b : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
    (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    (C : TrackedClearing cut.coreDrawing.drawing cut.designated b) {a : Fin n} (ha : a ∈ cut.major) :
    cut.coreDrawing.restrictGraph C.drawing →g delete G {a} :=
  ⟨fun x => ⟨x.val.val, fun same => disjoint_left.1 cut.disjoint
    (cut.original_apices (cut.major_original ha))
    (show a ∈ cut.vertices from (mem_singleton_iff.1 same) ▸ cut.core_subset x.val.property)⟩,
    fun e => cut.core_literal e.1⟩

theorem SphericalCut.cleared_core_in_apex_deletion_injective
    {n a₁ u₁ b₁ h b : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
    (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    (C : TrackedClearing cut.coreDrawing.drawing cut.designated b) {a : Fin n} (ha : a ∈ cut.major) :
    Function.Injective (cut.cleared_core_in_apex_deletion C ha) :=
  fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun v : ↥({a}ᶜ : Set (Fin n)) => v.val) h))

/-- Keep the chosen catalogue copy, carrying its marked bags through
the literal homomorphism into the apex-deleted host. -/
theorem receiver_selected_catalogue_in_host {I U X V : Type}
    {L : SimpleGraph U} {H : SimpleGraph X} {G : SimpleGraph V}
    (M : MinorModel (receiverCopiesGraph I L) H) (copy : I) (f : H →g G)
    (injective : Function.Injective f) :
    ∃ N : MinorModel L G, ∀ u, N.bag u = f '' M.bag (copy, u) := by
  let select : L →g receiverCopiesGraph I L := ⟨fun u => (copy, u), fun h => ⟨rfl, h⟩⟩
  let first := MinorModel.ofHom select (fun _ _ eq => congrArg (fun v : I × U => v.2) eq)
  let last := MinorModel.ofHom f injective
  refine ⟨(first.comp M).comp last, fun u => ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, hz⟩
    have eq : i = (copy, u) := hi
    exact ⟨x, eq ▸ hx, hz.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨(copy, u), rfl, hx⟩, rfl⟩

/-- Realise the complete disc template in the marked catalogue. The
literal exterior keeps its vertices, and each port link ends with the
prescribed edge into its own slot bag. -/
theorem receiver_realize_matched_catalogue {V U I : Type} {G : SimpleGraph V} (a : V)
    {q n : ℕ} (L : (delete G {a}).Subgraph) (l : I ↪ L.verts) (R : SimpleGraph (Fin n))
    (r : I ↪ Fin n) {K : SimpleGraph U} (M : MinorModel K (delete G {a}))
    (root : U ↪ ↥({a}ᶜ : Set V)) (marked : ∀ u, root u ∈ M.bag u ∧ G.Adj a (root u).val)
    (outside : ∀ u, Disjoint L.verts (M.bag u))
    (slots : Fin q ↪ U) (gate : I ↪ Fin q) (leaf : Fin q → ↥({a}ᶜ : Set V))
    (contact : ∀ j, ∃ x ∈ M.bag (slots j), (delete G {a}).Adj (leaf j) x)
    (ports : Fin q → Option (Fin n)) (assigned : ∀ i, ports (gate i) = some (r i))
    {B : Set ℂ} {position : Fin q → ℂ}
    (registration : HasPolygonalRegistration B position R ports)
    (catalogue : HasPolygonalRegistration B position R ports →
      ∃ S : TemplateSubdivision R K, ∀ j v, ports j = some v → S.vertex v = slots j)
    (P : ∀ i, (delete G {a}).Walk (l i).val (leaf (gate i)))
    (simple : ∀ i, (P i).IsPath)
    (apart : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (leftOnly : ∀ i, walkVertices (P i) ∩ L.verts = {(l i).val})
    (rightApart : ∀ i u, Disjoint (walkVertices (P i)) (M.bag u)) :
    ∃ N : MinorModel (receiverMatchedSum L.coe R l r) (delete G {a}),
      ∀ v : Fin n, ∃ x ∈ N.bag (.inr v), G.Adj a x.val := by
  let H := delete G {a}
  let W := L.verts ∪ ⋃ i, walkVertices (P i)
  let S := {v : ↥({a}ᶜ : Set V) | G.Adj a v.val}
  have avoid (u : U) : Disjoint W (M.bag u) := by
    refine disjoint_union_left.2 ⟨outside u, ?_⟩
    exact disjoint_iUnion_left.2 fun i => rightApart i u
  obtain ⟨T, places⟩ := catalogue registration
  obtain ⟨RModel, roots, hAvoid, meets⟩ := realize_template_in_marked_receiver T M root S W
    (fun u => ⟨(marked u).2, (marked u).1⟩) avoid leaf slots contact
  choose last inBag edge using fun i => meets (gate i) (r i) (places _ _ (assigned i))
  let Q (i : I) : H.Walk (l i).val (last i) := (P i).concat (edge i)
  have avoidL (i : I) {v : ↥({a}ᶜ : Set V)} (hv : v ∈ W) : v ∉ RModel.bag (r i) :=
    fun h => disjoint_left.1 (hAvoid (r i)) hv h
  have support (i : I) : walkVertices (Q i) = walkVertices (P i) ∪ {last i} := by
    ext x
    change x ∈ ((P i).concat (edge i)).support ↔ _
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rfl
  have paths (i : I) : (Q i).IsPath :=
    (simple i).concat (fun h => avoidL i (Or.inr (mem_iUnion.2 ⟨i, h⟩)) (inBag i)) (edge i)
  have disjoint (i j : I) (ne : i ≠ j) : Disjoint (walkVertices (Q i)) (walkVertices (Q j)) := by
    rw [support, support]
    refine disjoint_left.2 ?_
    rintro z (hp | rfl) (hq | eq)
    · exact disjoint_left.1 (apart ne) hp hq
    · exact avoidL j (Or.inr (mem_iUnion.2 ⟨i, hp⟩)) (eq.symm ▸ inBag j)
    · exact avoidL i (Or.inr (mem_iUnion.2 ⟨j, hq⟩)) (inBag i)
    · exact disjoint_left.1 (RModel.disjoint (r.injective.ne ne)) (inBag i) (eq.symm ▸ inBag j)
  let left := MinorModel.ofHom L.hom Subtype.val_injective
  have leftAvoid (i : I) (v : L.verts) (ne : l i ≠ v) : Disjoint (walkVertices (Q i)) (left.bag v) := by
    rw [support]
    refine disjoint_left.2 ?_
    rintro z (h | rfl) hz
    · have zv : z = v.val := hz
      have equal : z = (l i).val := mem_singleton_iff.1 (leftOnly i ▸ ⟨h, zv.symm ▸ v.property⟩)
      exact ne (Subtype.ext (equal.symm.trans zv))
    · exact avoidL i (Or.inl (show last i ∈ L.verts from (show last i = v.val from hz).symm ▸ v.property)) (inBag i)
  have rightOnly (i : I) (v : Fin n) (x : ↥({a}ᶜ : Set V)) (hx : x ∈ walkVertices (Q i))
      (h : x ∈ RModel.bag v) : x = last i := by
    rcases support i ▸ hx with p | e
    · exact (disjoint_left.1 (hAvoid v) (Or.inr (mem_iUnion.2 ⟨i, p⟩)) h).elim
    · exact e
  obtain ⟨N, _, owned⟩ := receiver_matched_minor_model left RModel l r
    (fun u v => (hAvoid v).mono_left (singleton_subset_iff.2 (Or.inl u.property)))
    (fun i => (l i).val) last Q paths (fun _ => rfl) inBag disjoint leftAvoid rightOnly
  exact ⟨N, fun v => ⟨root (T.vertex v), (owned v).symm ▸ (roots v).2, (roots v).1⟩⟩

end Paper2.HighTangle
