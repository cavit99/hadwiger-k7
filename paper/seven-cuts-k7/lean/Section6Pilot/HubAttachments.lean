import Section6Pilot.HubSupports

namespace Section6Pilot.Hub
open C21 C21.Graph Finset Section6Pilot.Family
open scoped Classical

variable {G : Graph} {T A B : Finset (Fin G.n)}

/-- The hub edge already supplies a component of order at least two. If
the whole producing side has order two, that component is forbidden. -/
theorem routed_size (t : Fin 7 ≃ ↥T) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (nonempty : B.Nonempty) (r : Routed G t A) : 3 ≤ A.card := by
  obtain ⟨u,hu,v,hv,uv⟩ := r.edge
  have ua := r.left hu
  have va := r.right hv
  have ut : u ∉ T := fun h => ((cut u).mp h).1 ua
  have vt : v ∉ T := fun h => ((cut v).mp h).1 va
  obtain ⟨b,hb⟩ := nonempty
  have hc : PaperFour.Cut G T := by
    refine ⟨A, ⟨u,ua⟩, disjoint_left.mpr (fun x hx ht => ((cut x).mp ht).1 hx),
      ?_, b, fun h => disjoint_left.mp sep.1 h hb, fun h => ((cut b).mp h).2 hb⟩
    intro x hx
    obtain ⟨hxa, y, hy, e⟩ := PaperFour.Bundle.boundary_mem_iff.mp hx
    exact (cut x).mpr ⟨hxa, fun h => sep.2 y hy x h e⟩
  have hc7 : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  by_contra small
  have pair : ({u,v} : Finset _) = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ua
      · exact va
    simpa [uv.ne] using (show A.card ≤ 2 by omega)
  apply PaperFour.ExcludeTwoVertexCutComponent.exclude_two_vertex_cut_component G T u v crit
    (PaperFour.SmallCutOrder.cut_connected G T crit hc) hc7 hc uv.ne ut vt
  intro x
  constructor
  · intro h
    have hx : x ∈ A := by
      induction h with
      | refl => exact ua
      | @step y z _ e hz ih =>
        by_contra n
        exact hz ((cut z).mpr ⟨n, fun m => sep.2 y ih z m e⟩)
    simpa [← pair] using hx
  · rintro (rfl | rfl)
    · exact Within.refl ut
    · exact Within.step (Within.refl ut) uv vt

def Requests (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (B : Finset (Fin G.n)) (a b : Labels) : Prop :=
  ∀ P Q : Labels, P ⊆ a → Q ⊆ b → Disjoint P Q → Stable G t P → Stable G t Q →
    ∃ p ∈ family G t B, Supports a b P Q p

/-- Every request uses one partition, not two independently chosen members. -/
theorem supports (t : Fin 7 ≃ ↥T) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (nonempty : B.Nonempty) (r : Routed G t A) (a b : Labels)
    (ha : ∀ i ∈ a, Touch G (r.M i) r.H) (hb : ∀ i ∈ b, Touch G (r.M i) r.L) :
    Requests G t B a b := by
  intro P Q hp hq dis sp sq
  obtain ⟨f,h,l,valid,ne,ph,ql⟩ :=
    request t crit sep cut (routed_size t crit sep cut nonempty r) r a b ha hb P Q hp hq dis sp sq
  exact ⟨_, ⟨f,valid,rfl⟩, supports_of_colours _ a b P Q h l ne ph ql⟩

def Routed.flip {t : Fin 7 ≃ ↥T} (r : Routed G t A) : Routed G t A :=
  ⟨r.M,r.L,r.H,r.root,r.apart,r.conn,r.right,r.left,r.disj.symm,
   fun i => (r.avoid i).symm,r.connL,r.connH,by
     obtain ⟨x,hx,y,hy,e⟩ := r.edge
     exact ⟨y,hy,x,hx,e.symm⟩⟩

/-- Selector shared by all requests, with the flip convention of attachments.
No cardinality or bipartiteness premise is needed once the model is supplied. -/
theorem attachments (t : Fin 7 ≃ ↥T) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (nonempty : B.Nonempty) (r : Routed G t A) (W : Labels) (hw : W.Nonempty)
    (both : ∀ i ∉ W, Touch G (r.M i) r.H ∧ Touch G (r.M i) r.L)
    (either : ∀ i ∈ W, Touch G (r.M i) r.H ∨ Touch G (r.M i) r.L) :
    ∃ I ⊆ W, W.min' hw ∈ I ∧ Requests G t B ((univ \ W) ∪ I) (univ \ I) := by
  obtain ⟨s,hs,he,hm⟩ : ∃ s : Routed G t A,
      (∀ i ∉ W, Touch G (s.M i) s.H ∧ Touch G (s.M i) s.L) ∧
      (∀ i ∈ W, Touch G (s.M i) s.H ∨ Touch G (s.M i) s.L) ∧
      Touch G (s.M (W.min' hw)) s.H := by
    rcases either _ (min'_mem W hw) with h | h
    · exact ⟨r,both,either,h⟩
    · exact ⟨r.flip, fun i hi => (both i hi).symm, fun i hi => (either i hi).symm,h⟩
  let I := W.filter fun i => Touch G (s.M i) s.H
  refine ⟨I,filter_subset _ _,mem_filter.mpr ⟨min'_mem W hw,hm⟩,
    supports t crit sep cut nonempty s _ _ ?_ ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · exact (hs i (mem_sdiff.mp h).2).1
    · exact (mem_filter.mp h).2
  · intro i hi
    by_cases h : i ∈ W
    · exact (he i h).resolve_left fun m => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨h,m⟩)
    · exact (hs i h).2

#print Requests
#check supports
#print axioms supports
#print axioms attachments
end Section6Pilot.Hub
