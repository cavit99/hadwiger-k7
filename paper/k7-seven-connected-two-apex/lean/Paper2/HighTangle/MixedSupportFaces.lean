module

public import Paper2.HighTangle.PlaneContraction
import GraphMinor.HP25.Embedding
import GraphMinor.Surface.InvarianceOfDomain
import GraphMinor.Surface.SurfaceGraph
import GraphMinor.HP25.EdgeFaces

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set Topology SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W}

/-- A closed plane quotient that retains the image of every drawn edge
pulls each new face and its boundary back to a single old face. -/
theorem pullback_face_of_exact_plane_quotient (d : PlaneEmbedding G univ)
    (b : PlaneEmbedding B univ) {f : ℂ → ℂ} (hf : Continuous f) (hs : Function.Surjective f)
    (hc : IsClosedMap f) (hExact : f '' d.U = b.U)
    (hsingle : ∀ {z w}, z ∉ d.U → f z = f w → z = w) {q : Set ℂ} (hq : q ∈ b.faces) :
    ∃ p ∈ d.faces, f '' p = q ∧ f '' frontier p = frontier q := by
  obtain ⟨hqO, hqC, hqU⟩ := b.isOpen_of_mem_faces hq
  obtain ⟨w, hw⟩ := hqC.nonempty
  obtain ⟨z, hz⟩ := hs w
  have hzU : z ∉ d.U := fun hu => hqU hw (hExact ▸ ⟨z, hu, hz⟩)
  obtain ⟨hp, hzp⟩ := d.mem_faces_of_notMem hzU
  let p := connectedComponentIn (univ \ d.U) z
  obtain ⟨hpO, hpC, hpU⟩ := d.isOpen_of_mem_faces hp
  have hfU : f '' d.Uᶜ = b.Uᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      obtain ⟨a, ha, he⟩ := hExact.symm ▸ hy
      exact hx ((hsingle hx he.symm).symm ▸ ha)
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, fun hx => hy (hExact ▸ mem_image_of_mem f hx), rfl⟩
  have hsub : f '' p ⊆ b.Uᶜ := hfU ▸ image_mono hpU
  have himage : f '' p ⊆ q := b.subset_face hq (hpC.isPreconnected.image _ hf.continuousOn)
    hsub ⟨z, hzp, hz⟩ hw
  let outside := d.Uᶜ \ p
  have hO : IsOpen outside := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨hr, hxr⟩ := d.mem_faces_of_notMem hx.1
    let r := connectedComponentIn (univ \ d.U) x
    obtain ⟨hrO, _, hrU⟩ := d.isOpen_of_mem_faces hr
    have hrP : Disjoint r p := by
      refine Set.disjoint_left.2 fun y hyr hyp => ?_
      have he : r = p := d.eq_of_mem_faces hr hp hyr hyp
      exact hx.2 (he ▸ (show x ∈ r from hxr))
    exact Filter.mem_of_superset (hrO.mem_nhds hxr)
      (fun y hy => ⟨hrU hy, fun h => Set.disjoint_left.1 hrP hy h⟩)
  have otherDis : Disjoint (f '' p) (f '' outside) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact hy.2 ((hsingle (hpU hx) hyx.symm) ▸ hx)
  have hall : b.Uᶜ = (f '' p) ∪ (f '' outside) := by
    rw [← image_union, ← hfU]
    apply congrArg (fun L : Set ℂ => f '' L)
    refine le_antisymm ?_ (union_subset hpU sdiff_subset)
    intro x hx
    by_cases h : x ∈ p
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have eq : f '' p = q := by
    have hpOpen := isOpen_image_of_injOn hpO hf.continuousOn (fun x hx y _ he => hsingle (hpU hx) he)
    have hOtherOpen := isOpen_image_of_injOn hO hf.continuousOn (fun x hx y _ he => hsingle hx.1 he)
    rcases IsPreconnected.subset_or_subset hpOpen hOtherOpen otherDis
      (hall ▸ hqU) hqC.isPreconnected with h | h
    · exact himage.antisymm h
    · exact (Set.disjoint_left.1 otherDis ⟨z, hzp, hz⟩ (h hw)).elim
  have hCl : f '' closure p = closure q := by
    have h₁ : f '' closure p ⊆ closure q := eq ▸ image_closure_subset_closure_image hf
    exact h₁.antisymm (closure_minimal (eq ▸ image_mono subset_closure) (hc _ isClosed_closure))
  refine ⟨p, hp, eq, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hCl ▸ mem_image_of_mem _ hx.1, ?_⟩
    intro hin
    obtain ⟨y, hy, he⟩ := eq.symm ▸ interior_subset hin
    have hxy := hsingle (hpU hy) he
    exact hx.2 (hpO.interior_eq.symm ▸ (hxy ▸ hy))
  · intro y hy
    obtain ⟨x, hx, he⟩ := hCl.symm ▸ hy.1
    refine ⟨x, ⟨hx, ?_⟩, he⟩
    exact fun h => hy.2 (hqO.interior_eq.symm ▸ (eq ▸ ⟨x, interior_subset h, he⟩))

/-- An edge contraction with unique representatives for the surviving
edges introduces no new incidences between faces and quotient vertices. -/
theorem pullback_face_vertices_of_edge_quotient (d : PlaneEmbedding G univ)
    {s t : V} (e : G.Adj s t) {p : V → W} (hp : Function.Surjective p)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ x ∈ ({s, t} : Set V) ∧ y ∈ ({s, t} : Set V))
    (b : PlaneEmbedding (quotientGraph G p) univ) {f : ℂ → ℂ}
    (hf : Continuous f) (honto : Function.Surjective f) (hclosed : IsClosedMap f)
    (hpt : ∀ v, b.pt (p v) = f (d.pt v))
    (hfibre : ∀ x y, f x = f y ↔ x = y ∨ x ∈ d.line s t ∧ y ∈ d.line s t)
    (hline : ∀ u v, (quotientGraph G p).Adj u v →
      ∃ a b', p a = u ∧ p b' = v ∧ G.Adj a b' ∧ b.line u v = f '' d.line a b')
    (hunique : ∀ a b' c d', G.Adj a b' → G.Adj c d' → p a ≠ p b' →
      p a = p c → p b' = p d' → a = c ∧ b' = d')
    {q : Set ℂ} (hq : q ∈ b.faces) :
    ∃ r ∈ d.faces, ∀ w, b.pt w ∈ frontier q ↔ ∃ v, p v = w ∧ d.pt v ∈ frontier r := by
  have hst : p s = p t := (hpair s t).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  have hEnds : IsLineWithEnds (d.line s t) (d.pt s) (d.pt t) := d.isLine s (mem_univ _) t (mem_univ _) e
  have hsL := hEnds.left_mem
  have allLines (a b' : V) (he : G.Adj a b') (hne : p a ≠ p b') :
      b.line (p a) (p b') = f '' d.line a b' := by
    obtain ⟨c, d', hc, hd, hed, hl⟩ := hline _ _ ⟨hne, a, b', rfl, rfl, he⟩
    obtain ⟨rfl, rfl⟩ := hunique a b' c d' he hed hne hc.symm hd.symm
    exact hl
  have allDrawn : f '' d.U = b.U := by
    ext z
    constructor
    · rintro ⟨w, (⟨v, _, rfl⟩ | hw), rfl⟩
      · exact hpt v ▸ b.pt_mem_U (u := p v) (mem_univ _)
      · obtain ⟨a, _, hA⟩ := mem_iUnion₂.1 hw
        obtain ⟨b', _, hB⟩ := mem_iUnion₂.1 hA
        obtain ⟨he, hL⟩ := mem_iUnion.1 hB
        by_cases hne : p a = p b'
        · rcases (hpair a b').1 hne with rfl | ⟨hs, ht⟩
          · exact (he.ne rfl).elim
          · have hz : w ∈ d.line s t := by
              rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
              · exact (he.ne rfl).elim
              · exact hL
              · exact d.line_comm _ _ ▸ hL
              · exact (he.ne rfl).elim
            exact ((hfibre (d.pt s) w).2 (Or.inr ⟨hsL, hz⟩)) ▸
              (hpt s ▸ b.pt_mem_U (u := p s) (mem_univ _))
        · exact b.line_subset_U (mem_univ _) (mem_univ _) ⟨hne, a, b', rfl, rfl, he⟩
            ((allLines a b' he hne).symm ▸ mem_image_of_mem _ hL)
    · rintro (⟨w, _, rfl⟩ | hz)
      · obtain ⟨v, rfl⟩ := hp w
        exact ⟨d.pt v, d.pt_mem_U (mem_univ _), (hpt v).symm⟩
      · obtain ⟨a, _, hA⟩ := mem_iUnion₂.1 hz
        obtain ⟨b', _, hB⟩ := mem_iUnion₂.1 hA
        obtain ⟨he, hL⟩ := mem_iUnion.1 hB
        obtain ⟨u, v, _, _, huv, hh⟩ := hline a b' he
        exact image_mono (d.line_subset_U (mem_univ _) (mem_univ _) huv) (hh ▸ hL)
  have hsingle {z w : ℂ} (hz : z ∉ d.U) (he : f z = f w) : z = w :=
    ((hfibre z w).1 he).resolve_right (fun h => hz (d.line_subset_U (mem_univ _) (mem_univ _) e h.1))
  obtain ⟨r, hr, _, hfront⟩ := pullback_face_of_exact_plane_quotient d b hf honto hclosed allDrawn
    (fun hz he => hsingle hz he) hq
  refine ⟨r, hr, fun w => ⟨?_, ?_⟩⟩
  · intro hw
    obtain ⟨u, rfl⟩ := hp w
    have hImg : b.pt (p u) ∈ f '' frontier r := hfront.symm ▸ hw
    obtain ⟨z, hz, hzu⟩ := hImg
    rcases (hfibre z (d.pt u)).1 (hzu.trans (hpt u)) with h | ⟨hL, huL⟩
    · exact ⟨u, rfl, h ▸ hz⟩
    · have hpu : p u = p s := by
        rcases d.avoid s (mem_univ _) t (mem_univ _) e u (mem_univ _) huL with rfl | rfl
        · rfl
        · exact hst.symm
      by_cases hs : z = d.pt s
      · exact ⟨s, hpu.symm, hs ▸ hz⟩
      by_cases ht : z = d.pt t
      · exact ⟨t, hst.symm.trans hpu.symm, ht ▸ hz⟩
      obtain ⟨r₁, _, r₂, _, h₁, h₂, hall, _⟩ := d.edge_faces (mem_univ _) (mem_univ _) e
      rcases hall r hr z hL hs ht hz.1 with he | he
      · exact ⟨s, hpu.symm, he.symm ▸ h₁ hsL⟩
      · exact ⟨s, hpu.symm, he.symm ▸ h₂ hsL⟩
  · rintro ⟨v, rfl, hv⟩
    exact hfront ▸ ⟨d.pt v, hv, (hpt v).symm⟩

/-- A plane edge quotient with no parallel edges has an exact lifting of
facial incidences to the two specified preimages of its contracted root. -/
theorem exists_edge_quotient_with_exact_face_incidences [Finite V] (d : PlaneEmbedding G univ)
    {s t : V} (e : G.Adj s t) {p : V → W} (hp : Function.Surjective p)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ x ∈ ({s, t} : Set V) ∧ y ∈ ({s, t} : Set V))
    (hunique : ∀ a b' c d', G.Adj a b' → G.Adj c d' → p a ≠ p b' →
      p a = p c → p b' = p d' → a = c ∧ b' = d') :
    ∃ b : PlaneEmbedding (quotientGraph G p) univ, ∀ q ∈ b.faces,
      ∃ r ∈ d.faces, ∀ w, b.pt w ∈ frontier q ↔ ∃ v, p v = w ∧ d.pt v ∈ frontier r := by
  obtain ⟨b, f, hf, honto, hc, hpt, hpts, hline⟩ := planar_edge_quotient_transport_closed d e p hp hpair
  exact ⟨b, fun _ hq => pullback_face_vertices_of_edge_quotient d e hp hpair b hf honto hc hpt hpts hline hunique hq⟩

end Paper2.HighTangle
