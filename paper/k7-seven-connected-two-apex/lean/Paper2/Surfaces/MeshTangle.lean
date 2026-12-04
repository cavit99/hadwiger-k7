module

public import Paper2.Surfaces.External

/-! Orient a tangle towards the persistent component of a projective mesh. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Hypergraph

/-- A connected region that survives each deletion of at most `b` vertices,
with the surviving regions nested as the deletion grows. The projective mesh
uses its unique non-planar component. -/
structure PersistentRegions {U : Type} (F : SimpleGraph U) (b : ℕ) where
  region : Set U → Set U
  connected : ∀ Z, Z.ncard ≤ b → (F.induce (region Z)).Connected
  avoids : ∀ Z, Disjoint (region Z) Z
  nested : ∀ {Z Z' : Set U}, Z ⊆ Z' → Z'.ncard ≤ b → region Z' ⊆ region Z

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

namespace PersistentRegions

variable (M : MinorModel F G)

/-- The labels of the branch sets meeting a host separator. -/
def hit (S : Set V) : Set U :=
  {i | (M.bag i ∩ S).Nonempty}

theorem hit_card_le [Finite V] (S : Set V) : (hit M S).ncard ≤ S.ncard := by
  classical
  have hchoose (i : hit M S) : ∃ x : V, x ∈ M.bag i.val ∧ x ∈ S := i.property
  choose f hf hs using hchoose
  let g : hit M S → S := fun i => ⟨f i, hs i⟩
  have hg : Function.Injective g := by
    intro i j he
    by_contra hn
    have hv : f i = f j := congrArg Subtype.val he
    exact Set.disjoint_left.mp (M.disjoint (fun h => hn (Subtype.ext h))) (hf i) (hv ▸ hf j)
  simpa using Nat.card_le_card_of_injective g hg

theorem hit_mono : Monotone (hit M) := by
  intro S T hST i hi
  obtain ⟨v, hv, hS⟩ := hi
  exact ⟨v, hv, hST hS⟩

private theorem connected_lift {R : Set U} (hR : (F.induce R).Connected) :
    (G.induce (M.liftSet R)).Connected := by
  let N : MinorModel (⊥ : SimpleGraph Unit) F :=
    { bag := fun _ => R
      connected := fun _ => hR
      disjoint := fun i j h => (h (Subsingleton.elim i j)).elim
      contact := by intro _ _ h; exact (h : False).elim }
  exact (N.comp M).connected ()

variable {b : ℕ} (R : PersistentRegions F b)

/-- The union of the model bags lying in the persistent mesh region. -/
def inHost (S : Set V) : Set V := M.liftSet (R.region (hit M S))

theorem inHost_connected [Finite V] {S : Set V} (hS : S.ncard ≤ b) :
    (G.induce (R.inHost M S)).Connected :=
  connected_lift M (R.connected _ ((hit_card_le M S).trans hS))

theorem inHost_avoids (S : Set V) : Disjoint (R.inHost M S) S := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨i, hi, hx⟩ hS
  exact Set.disjoint_left.mp (R.avoids _) hi ⟨x, hx, hS⟩

theorem inHost_nested [Finite V] {S S' : Set V} (hSS' : S ⊆ S') (hS' : S'.ncard ≤ b) :
    R.inHost M S' ⊆ R.inHost M S := by
  rintro x ⟨i, hi, hx⟩
  exact ⟨i, R.nested (hit_mono M hSS') ((hit_card_le M S').trans hS') hi, hx⟩

private theorem strict_shore [Finite V] {A B : Hypergraph V (Sym2 V)}
    (hsep : (asHypergraph G).IsSeparation A B) {X : Set V}
    (hc : (G.induce X).Connected) (havoid : Disjoint X (A.vertexSet ∩ B.vertexSet)) :
    X ⊆ A.vertexSet \ B.vertexSet ∨ X ⊆ B.vertexSet \ A.vertexSet := by
  have hcover : ∀ x ∈ X, x ∈ A.vertexSet \ B.vertexSet ∨ x ∈ B.vertexSet \ A.vertexSet := by
    intro x hx
    have he := congrArg Hypergraph.vertexSet hsep.union_eq
    change A.vertexSet ∪ B.vertexSet = univ at he
    have hx' : x ∈ A.vertexSet ∪ B.vertexSet := by rw [he]; trivial
    rcases hx' with hA | hB
    · exact Or.inl ⟨hA, fun hb => Set.disjoint_left.mp havoid hx ⟨hA, hb⟩⟩
    · exact Or.inr ⟨hB, fun ha => Set.disjoint_left.mp havoid hx ⟨ha, hB⟩⟩
  have hno : ∀ a ∈ A.vertexSet \ B.vertexSet, ∀ d ∈ B.vertexSet \ A.vertexSet,
      ¬ G.Adj a d := by
    intro a ha d hd had
    have hlink : (Graph.ofSimpleGraph G).IsLink s(a, d) a d := by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨rfl, had⟩
    have hia : (asHypergraph G).Inc s(a, d) a := hlink.inc_left
    have hid : (asHypergraph G).Inc s(a, d) d := hlink.inc_right
    rw [← hsep.union_eq] at hia
    have hright : ¬ B.Inc s(a, d) a := fun h => ha.2 (B.vertex_mem_of_inc h)
    have hleft : A.Inc s(a, d) a := (show A.Inc _ _ ∨ B.Inc _ _ from hia).resolve_right hright
    have he := hsep.left_le.ends_eq _ (A.edge_mem_of_inc hleft)
    exact hd.2 (A.vertex_mem_of_inc (show d ∈ A.ends s(a, d) from he ▸ hid))
  have traverse {L K : Set V} (hL : ∀ x ∈ X, x ∈ L ∨ x ∈ K)
      (hno : ∀ a ∈ L, ∀ d ∈ K, ¬ G.Adj a d) {x y : X}
      (p : (G.induce X).Walk x y) (hx : x.val ∈ L) : y.val ∈ L := by
    induction p with
    | nil => exact hx
    | @cons a d c had _ ih =>
      rcases hL d.val d.property with hl | hk
      · exact ih hl
      · exact (hno a.val hx d.val hk had).elim
  obtain ⟨x⟩ := hc.nonempty
  rcases hcover x.val x.property with ha | hd
  · left
    intro y hy
    obtain ⟨p⟩ := hc.preconnected x ⟨y, hy⟩
    exact traverse hcover hno p ha
  · right
    intro y hy
    obtain ⟨p⟩ := hc.preconnected x ⟨y, hy⟩
    exact traverse (fun v hv => (hcover v hv).symm)
      (fun a ha d hd had => hno d hd a ha had.symm) p hd

/-- The orientation puts the image of the surviving mesh region entirely
on the strict large shore. -/
def orientation [Finite V] (θ : ℕ) :
    Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V)) :=
  {p | (asHypergraph G).IsSeparation p.1 p.2 ∧ separationOrder p.1 p.2 < θ ∧
    R.inHost M (p.1.vertexSet ∩ p.2.vertexSet) ⊆ p.2.vertexSet \ p.1.vertexSet}

variable {θ : ℕ}

/-- Three separators of order below `θ` leave a common surviving region.
This verifies the tangle used in the projective mesh argument. -/
theorem isTangle [Finite V] (hθ : 1 ≤ θ) (hbudget : 3 * (θ - 1) ≤ b) :
    GM10.IsTangle (asHypergraph G) θ (R.orientation M θ) where
  one_le := hθ
  isSeparation := by intro _ _ h; exact h.1
  order_lt := by intro _ _ h; exact h.2.1
  axiom1 := by
    intro A B hsep hord
    have hb : (A.vertexSet ∩ B.vertexSet).ncard ≤ b := by
      change (A.vertexSet ∩ B.vertexSet).ncard < θ at hord
      omega
    rcases strict_shore hsep (R.inHost_connected M hb) (R.inHost_avoids M _) with hA | hB
    · right
      have hs : (asHypergraph G).IsSeparation B A :=
        ⟨hsep.right_le, hsep.left_le, by
          ext v e <;> simp [← hsep.union_eq] <;> tauto,
          by change B.edgeSet ∩ A.edgeSet = ∅
             rw [inter_comm]
             exact hsep.edgeSet_inter_eq⟩
      refine ⟨hs, ?_, ?_⟩
      · change (B.vertexSet ∩ A.vertexSet).ncard < θ
        rwa [inter_comm]
      · simpa only [inter_comm B.vertexSet A.vertexSet] using hA
    · exact Or.inl ⟨hsep, hord, hB⟩
  axiom2 := by
    intro A₁ B₁ A₂ B₂ A₃ B₃ h₁ h₂ h₃ he
    let S₁ := A₁.vertexSet ∩ B₁.vertexSet
    let S₂ := A₂.vertexSet ∩ B₂.vertexSet
    let S₃ := A₃.vertexSet ∩ B₃.vertexSet
    let S := S₁ ∪ S₂ ∪ S₃
    have h₁ord : S₁.ncard < θ := h₁.2.1
    have h₂ord : S₂.ncard < θ := h₂.2.1
    have h₃ord : S₃.ncard < θ := h₃.2.1
    have hB : S.ncard ≤ b := by
      have hsum := (Set.ncard_union_le (S₁ ∪ S₂) S₃).trans
        (Nat.add_le_add_right (Set.ncard_union_le S₁ S₂) _)
      change S.ncard ≤ _ at hsum
      omega
    obtain ⟨x⟩ := (R.inHost_connected M hB).nonempty
    have hx₁ := h₁.2.2 (R.inHost_nested M
      (show S₁ ⊆ S from subset_union_left.trans subset_union_left) hB x.property)
    have hx₂ := h₂.2.2 (R.inHost_nested M
      (show S₂ ⊆ S from subset_union_right.trans subset_union_left) hB x.property)
    have hx₃ := h₃.2.2 (R.inHost_nested M
      (show S₃ ⊆ S from subset_union_right) hB x.property)
    have hu := congrArg Hypergraph.vertexSet he
    change A₁.vertexSet ∪ A₂.vertexSet ∪ A₃.vertexSet = univ at hu
    have hx : x.val ∈ A₁.vertexSet ∪ A₂.vertexSet ∪ A₃.vertexSet := hu.symm ▸ mem_univ x.val
    exact hx.elim (fun h => h.elim hx₁.2 hx₂.2) hx₃.2
  axiom3 := by
    intro A B h he
    have hord : (A.vertexSet ∩ B.vertexSet).ncard < θ := h.2.1
    have hb : (A.vertexSet ∩ B.vertexSet).ncard ≤ b := by omega
    obtain ⟨⟨x, hx⟩⟩ := (R.inHost_connected M hb).nonempty
    have hmem : x ∈ A.vertexSet := by rw [he]; trivial
    exact (h.2.2 hx).2 hmem

/-- The graph-level tangle interface used by the arrangement theorem. -/
def hostTangle [Finite V] (hθ : 1 ≤ θ) (hbudget : 3 * (θ - 1) ≤ b) : HostTangle G where
  order := θ
  orientation := R.orientation M θ
  tangle := R.isTangle M hθ hbudget

/-- If the large shore lies inside an induced subgraph, the entire model
of the surviving mesh region lifts to that subgraph. -/
def model_in_induced {S W : Set V} (hW : R.inHost M S ⊆ W) :
    MinorModel (F.induce (R.region (hit M S))) (G.induce W) where
  bag i := Subtype.val ⁻¹' M.bag i.val
  connected i := by
    let p : G.induce (M.bag i.val) →g
        (G.induce W).induce (Subtype.val ⁻¹' M.bag i.val) :=
      ⟨fun v => ⟨⟨v.val, hW ⟨i.val, i.property, v.property⟩⟩, v.property⟩, fun h => h⟩
    apply (M.connected i.val).map p
    rintro ⟨⟨v, hV⟩, hv⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  disjoint i j h := (M.disjoint (fun he => h (Subtype.ext he))).preimage _
  contact := by
    intro i j h
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact (show F.Adj i.val j.val from h)
    exact ⟨⟨x, hW ⟨i.val, i.property, hx⟩⟩, hx,
      ⟨y, hW ⟨j.val, j.property, hy⟩⟩, hy, hxy⟩

/-- A planar large shore of small order is impossible for the tangle
oriented by a mesh whose persistent regions are non-planar. -/
theorem no_planar_large_shore [Finite V] (hbudget : 3 * (θ - 1) ≤ b)
    (hNonplanar : ∀ Z, Z.ncard ≤ b → ¬ IsPlanar (F.induce (R.region Z)))
    {A B : Hypergraph V (Sym2 V)} (hab : (A, B) ∈ R.orientation M θ)
    {W : Set V} (hW : B.vertexSet \ A.vertexSet ⊆ W) (hplanar : IsPlanar (G.induce W))
    (hMinorClosed : ∀ {S : Set U}, IsMinor (F.induce S) (G.induce W) →
      IsPlanar (G.induce W) → IsPlanar (F.induce S)) : False := by
  let S := A.vertexSet ∩ B.vertexSet
  have hord : S.ncard < θ := hab.2.1
  have hsmall : (hit M S).ncard ≤ b := (hit_card_le M S).trans (by omega)
  exact hNonplanar (hit M S) hsmall
    (hMinorClosed ⟨R.model_in_induced M (hab.2.2.trans hW)⟩ hplanar)

end PersistentRegions

end Paper2.Surfaces
