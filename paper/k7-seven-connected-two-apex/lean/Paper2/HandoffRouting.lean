module

public import Paper2.Basic

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A path between two vertex sets, with named endpoints and open interior. -/
structure ConnectingPath (G : SimpleGraph V) (A B : Set V) where
  start : V
  finish : V
  start_mem : start ∈ A
  finish_mem : finish ∈ B
  walk : G.Walk start finish
  isPath : walk.IsPath

def ConnectingPath.interior {A B : Set V} (p : ConnectingPath G A B) : Set V :=
  {x | x ∈ p.walk.support ∧ x ≠ p.start ∧ x ≠ p.finish}

private theorem ConnectingPath.not_nil {A B : Set V} (p : ConnectingPath G A B)
    (hd : Disjoint A B) : ¬ p.walk.Nil :=
  fun h => Set.disjoint_left.mp hd p.start_mem (h.eq.symm ▸ p.finish_mem)

private theorem ConnectingPath.mem_prefix {A B : Set V} (p : ConnectingPath G A B)
    (hd : Disjoint A B) (x : V) :
    x ∈ p.walk.dropLast.support ↔ x = p.start ∨ x ∈ p.interior := by
  have hsplit := p.walk.support_dropLast_concat (p.not_nil hd)
  have hnodup := p.isPath.support_nodup
  rw [← hsplit] at hnodup
  have hfinish : p.finish ∉ p.walk.dropLast.support := fun h =>
    (List.disjoint_of_nodup_append hnodup) h (by simp)
  constructor
  · intro hx
    by_cases h : x = p.start
    · exact Or.inl h
    · refine Or.inr ⟨?_, h, fun he => hfinish (he ▸ hx)⟩
      rw [← hsplit]
      exact List.mem_append_left _ hx
  · rintro (rfl | ⟨hx, _, hne⟩)
    · exact p.walk.dropLast.start_mem_support
    · rw [← hsplit, List.mem_append, List.mem_singleton] at hx
      exact hx.resolve_right hne

/-- Route the edges of an ordered graph between disjoint connected regions.
Orienting each edge by the order assigns its open interior to its earlier
endpoint. Edges leaving the same region may share interior vertices. -/
structure RoutedModel (H : SimpleGraph W) (G : SimpleGraph V) [LinearOrder W] where
  region : W → Set V
  connected : ∀ i, (G.induce (region i)).Connected
  disjoint : Pairwise (fun i j => Disjoint (region i) (region j))
  path : ∀ ⦃i j⦄, i < j → H.Adj i j → ConnectingPath G (region i) (region j)
  clean : ∀ ⦃i j⦄ (hij : i < j) (h : H.Adj i j) (k : W),
    Disjoint (path hij h).interior (region k)
  independent : ∀ ⦃i j k l⦄ (hij : i < j) (hkl : k < l)
    (h : H.Adj i j) (h' : H.Adj k l), i ≠ k →
      Disjoint (path hij h).interior (path hkl h').interior

variable [LinearOrder W]

/-- The branch-set vertices owned by a region after routing. -/
def RoutedModel.bag (R : RoutedModel H G) (i : W) : Set V :=
  R.region i ∪ {x | ∃ (j : W) (hij : i < j) (h : H.Adj i j), x ∈ (R.path hij h).interior}

private theorem RoutedModel.prefix_subset (R : RoutedModel H G)
    {i j : W} (hij : i < j) (h : H.Adj i j) :
    ∀ x ∈ (R.path hij h).walk.dropLast.support, x ∈ R.bag i := by
  let p := R.path hij h
  intro x hx
  rcases (p.mem_prefix (R.disjoint hij.ne) x).mp hx with heq | hx
  · exact Or.inl (heq.symm ▸ p.start_mem)
  · exact Or.inr ⟨j, hij, h, hx⟩

/-- Realise the routed graph as a minor by assigning each path prefix to
its initial region and retaining its last edge as the contact. -/
def RoutedModel.toMinorModel (R : RoutedModel H G) : MinorModel H G where
  bag := R.bag
  connected i := by
    classical
    let inc := G.induceHomOfLE (show R.region i ⊆ R.bag i from Set.subset_union_left)
    obtain ⟨base⟩ := (R.connected i).nonempty
    apply (connected_iff_exists_forall_reachable (G := G.induce (R.bag i))).mpr
    refine ⟨inc base, ?_⟩
    rintro ⟨v, hv | ⟨j, hij, h, hv⟩⟩
    · exact ((R.connected i).preconnected base ⟨v, hv⟩).map inc.toHom
    · let p := R.path hij h
      have hm := (p.mem_prefix (R.disjoint hij.ne) v).mpr (Or.inr hv)
      let segment := p.walk.dropLast.takeUntil v hm
      have hs : ∀ w ∈ segment.support, w ∈ R.bag i := fun w hw =>
        R.prefix_subset hij h w (p.walk.dropLast.support_takeUntil_subset_support hm hw)
      exact (((R.connected i).preconnected base ⟨p.start, p.start_mem⟩).map inc.toHom).trans
        ⟨segment.induce (R.bag i) hs⟩
  disjoint i j hne := by
    change Disjoint (R.bag i) (R.bag j)
    rw [Set.disjoint_left]
    rintro v (hi | ⟨k, hik, h, hi⟩) (hj | ⟨l, hjl, h', hj⟩)
    · exact Set.disjoint_left.mp (R.disjoint hne) hi hj
    · exact Set.disjoint_left.mp (R.clean hjl h' i) hj hi
    · exact Set.disjoint_left.mp (R.clean hik h j) hi hj
    · exact Set.disjoint_left.mp (R.independent hik hjl h h' hne) hi hj
  contact := by
    intro i j h
    have contactForward : ∀ ⦃a b : W⦄ (hab : a < b), H.Adj a b →
        ∃ x ∈ R.bag a, ∃ y ∈ R.bag b, G.Adj x y := by
      intro a b hab hed
      let p := R.path hab hed
      refine ⟨p.walk.penultimate, ?_, p.finish, Or.inl p.finish_mem,
        p.walk.adj_penultimate (p.not_nil (R.disjoint hab.ne))⟩
      exact R.prefix_subset hab hed _ p.walk.dropLast.end_mem_support
    rcases lt_or_gt_of_ne h.ne with hlt | hgt
    · exact contactForward hlt h
    · obtain ⟨y, hy, x, hx, hadj⟩ := contactForward hgt h.symm
      exact ⟨x, hx, y, hy, hadj.symm⟩

end Paper2
