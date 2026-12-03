module

public import Paper2.HighTangle.Society
import GraphMinor.GM09.Basic

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

/-- The paths between successive marked vertices of a graph path, with
the complete original vertices, edges and endpoint incidences retained. -/
structure ReceiverPathPieces (P : Graph V E) (a b : V) (X : Set V) where
  index : Type
  finiteIndex : Finite index
  piece : index → Graph V E
  first : index → V
  last : index → V
  path : ∀ i, IsGraphPathWithEnds P (piece i) (first i) (last i)
  nontrivial : ∀ i, first i ≠ last i
  inside : ∀ i, (piece i).vertexSet ∩ (X ∪ {a, b}) ⊆ {first i, last i}
  meetings : ∀ i j, i ≠ j →
    (piece i).vertexSet ∩ (piece j).vertexSet ⊆ {first i, last i} ∩ {first j, last j}
  vertices : (⋃ i, (piece i).vertexSet) = P.vertexSet
  edges : (⋃ i, (piece i).edgeSet) = P.edgeSet
  count : Nat.card index ≤ X.ncard + 1
  edgeApart : Pairwise fun i j => Disjoint (piece i).edgeSet (piece j).edgeSet
  end_labels : ∀ i, first i ∈ X ∪ {a, b} ∧ last i ∈ X ∪ {a, b}
  replay : ∀ {W F : Type} (H : Graph W F) (f : V → W), InjOn f (X ∪ {a, b}) →
    ∀ Q : index → Graph W F,
    (∀ i, IsGraphPathWithEnds H (Q i) (f (first i)) (f (last i))) →
    (∀ i j, i ≠ j → (Q i).vertexSet ∩ (Q j).vertexSet ⊆
      {f (first i), f (last i)} ∩ {f (first j), f (last j)}) →
    ∃ R, IsGraphPathWithEnds H R (f a) (f b) ∧
      R.vertexSet = ⋃ i, (Q i).vertexSet ∧ R.edgeSet = ⋃ i, (Q i).edgeSet

/-- Splitting at a finite set of marked vertices, including possible
branch vertices of other paths, creates at most one extra path piece
per mark. Vertices that were original ends remain piece ends. -/
theorem receiver_split_path_at_marks [Finite V] {G P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds G P a b) (hab : a ≠ b) (X : Set V) :
    Nonempty (ReceiverPathPieces P a b X) := by
  classical
  suffices ∀ n : ℕ, ∀ (X : Set V), X.ncard = n →
      ∀ {G P : Graph V E} {a b : V}, IsGraphPathWithEnds G P a b → a ≠ b →
        Nonempty (ReceiverPathPieces P a b X) from this _ X rfl hP hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hX G P a b hP hab
    by_cases none : P.vertexSet ∩ X ⊆ ({a, b} : Set V)
    · exact ⟨⟨Unit, inferInstance, fun _ => P, fun _ => a, fun _ => b,
        fun _ => hP.of_le le_rfl, fun _ => hab,
        fun _ z hz => hz.2.elim (fun hx => none ⟨hz.1, hx⟩) id,
        fun i j ne => (ne (Subsingleton.elim i j)).elim,
        iUnion_const _, iUnion_const _, by simp,
        fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,
        fun _ => ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩,
        fun _ _ _ Q paths _ => ⟨Q (), paths (),
          (iUnion_const _).symm.trans
            (iUnion_congr fun i => congrArg (fun j => (Q j).vertexSet) (Subsingleton.elim () i)),
          (iUnion_const _).symm.trans
            (iUnion_congr fun i => congrArg (fun j => (Q j).edgeSet) (Subsingleton.elim () i))⟩⟩⟩
    · obtain ⟨x, ⟨hxP, hxX⟩, hx⟩ := not_subset.1 none
      have hxa : x ≠ a := fun e => hx (Or.inl e)
      have hxb : x ≠ b := fun e => hx (Or.inr e)
      obtain ⟨P₁, P₂, hP₁P, hP₂P, h₁, h₂, union, inter, apart⟩ := hP.exists_split_at hxP
      let X₁ := (P₁.vertexSet ∩ X) \ {x}
      let X₂ := (P₂.vertexSet ∩ X) \ {x}
      have hx₁ : X₁ ⊆ X \ {x} := fun _ h => ⟨h.1.2, h.2⟩
      have hx₂ : X₂ ⊆ X \ {x} := fun _ h => ⟨h.1.2, h.2⟩
      have hd : Disjoint X₁ X₂ := by
        refine disjoint_left.2 fun z hz hz' => ?_
        have both : z ∈ P₁.vertexSet ∩ P₂.vertexSet := ⟨hz.1.1, hz'.1.1⟩
        exact hz.2 (inter ▸ both)
      have hn : (X \ {x}).ncard + 1 = n := (ncard_sdiff_singleton_add_one hxX).trans hX
      have hn₁ := ncard_le_ncard hx₁
      have hn₂ := ncard_le_ncard hx₂
      have hcounts : X₁.ncard + X₂.ncard ≤ (X \ {x}).ncard := by
        rw [← ncard_union_eq hd]
        exact ncard_le_ncard (union_subset hx₁ hx₂)
      obtain ⟨A⟩ := ih X₁.ncard (by omega) X₁ rfl h₁ hxa.symm
      obtain ⟨B⟩ := ih X₂.ncard (by omega) X₂ rfl h₂ hxb
      let : Finite A.index := A.finiteIndex
      let : Finite B.index := B.finiteIndex
      have inherited₁ : P₁.vertexSet ∩ (X ∪ {a, b}) ⊆ X₁ ∪ {a, x} := by
        rintro z ⟨hz, hmark | hend⟩
        · by_cases eq : z = x
          · exact Or.inr (Or.inr eq)
          · exact Or.inl ⟨⟨hz, hmark⟩, eq⟩
        · rcases hend with eq | eq
          · exact Or.inr (Or.inl eq)
          · have both : z ∈ P₁.vertexSet ∩ P₂.vertexSet := ⟨hz, eq.symm ▸ h₂.right_mem⟩
            exact Or.inr (Or.inr (mem_singleton_iff.1 (inter ▸ both)))
      have inherited₂ : P₂.vertexSet ∩ (X ∪ {a, b}) ⊆ X₂ ∪ {x, b} := by
        rintro z ⟨hz, hmark | hend⟩
        · by_cases eq : z = x
          · exact Or.inr (Or.inl eq)
          · exact Or.inl ⟨⟨hz, hmark⟩, eq⟩
        · rcases hend with eq | eq
          · have both : z ∈ P₁.vertexSet ∩ P₂.vertexSet := ⟨eq.symm ▸ h₁.left_mem, hz⟩
            exact Or.inr (Or.inl (mem_singleton_iff.1 (inter ▸ both)))
          · exact Or.inr (Or.inr eq)
      have cross (i : A.index) (j : B.index) :
          (A.piece i).vertexSet ∩ (B.piece j).vertexSet ⊆
            {A.first i, A.last i} ∩ {B.first j, B.last j} := by
        rintro z ⟨hi, hj⟩
        have both : z ∈ P₁.vertexSet ∩ P₂.vertexSet :=
          ⟨(A.path i).le.vertexSet_mono hi, (B.path j).le.vertexSet_mono hj⟩
        have hz : z = x := mem_singleton_iff.1 (inter ▸ both)
        exact ⟨A.inside i ⟨hi, Or.inr (Or.inr hz)⟩, B.inside j ⟨hj, Or.inr (Or.inl hz)⟩⟩
      refine ⟨⟨A.index ⊕ B.index, inferInstance, Sum.elim A.piece B.piece,
        Sum.elim A.first B.first, Sum.elim A.last B.last, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i
        exact i.rec (fun j => (A.path j).mono hP₁P) (fun j => (B.path j).mono hP₂P)
      · intro i
        exact i.rec A.nontrivial B.nontrivial
      · rintro (i | i) z ⟨hz, hmark⟩
        · exact A.inside i ⟨hz, inherited₁ ⟨(A.path i).le.vertexSet_mono hz, hmark⟩⟩
        · exact B.inside i ⟨hz, inherited₂ ⟨(B.path i).le.vertexSet_mono hz, hmark⟩⟩
      · rintro (i | i) (j | j) ne
        · exact A.meetings i j (fun e => ne (congrArg Sum.inl e))
        · exact cross i j
        · rintro z ⟨hi, hj⟩
          exact ⟨(cross j i ⟨hj, hi⟩).2, (cross j i ⟨hj, hi⟩).1⟩
        · exact B.meetings i j (fun e => ne (congrArg Sum.inr e))
      · rw [iUnion_sum]
        change (⋃ i, (A.piece i).vertexSet) ∪ (⋃ i, (B.piece i).vertexSet) = P.vertexSet
        rw [A.vertices, B.vertices, ← vertexSet_subgraphUnion P P₁ P₂, union]
      · rw [iUnion_sum]
        change (⋃ i, (A.piece i).edgeSet) ∪ (⋃ i, (B.piece i).edgeSet) = P.edgeSet
        rw [A.edges, B.edges, ← edgeSet_subgraphUnion hP₁P hP₂P, union]
      · rw [Nat.card_sum, hX]
        have hA := A.count
        have hB := B.count
        omega
      · rintro (i | i) (j | j) ne
        · exact A.edgeApart (fun e => ne (congrArg Sum.inl e))
        · exact apart.mono (A.path i).le.edgeSet_mono (B.path j).le.edgeSet_mono
        · exact apart.symm.mono (B.path i).le.edgeSet_mono (A.path j).le.edgeSet_mono
        · exact B.edgeApart (fun e => ne (congrArg Sum.inr e))
      · have one : X₁ ∪ {a, x} ⊆ X ∪ {a, b} := by
          rintro z (hz | hz | hz)
          · exact Or.inl hz.1.2
          · exact Or.inr (Or.inl hz)
          · exact Or.inl (hz.symm ▸ hxX)
        have two : X₂ ∪ {x, b} ⊆ X ∪ {a, b} := by
          rintro z (hz | hz | hz)
          · exact Or.inl hz.1.2
          · exact Or.inl (hz.symm ▸ hxX)
          · exact Or.inr (Or.inr hz)
        rintro (i | i)
        · exact (A.end_labels i).imp (fun h => one h) (fun h => one h)
        · exact (B.end_labels i).imp (fun h => two h) (fun h => two h)
      · intro W F H f inj Q paths meets
        have one : X₁ ∪ {a, x} ⊆ X ∪ {a, b} := by
          rintro z (hz | hz | hz)
          · exact Or.inl hz.1.2
          · exact Or.inr (Or.inl hz)
          · exact Or.inl (hz.symm ▸ hxX)
        have two : X₂ ∪ {x, b} ⊆ X ∪ {a, b} := by
          rintro z (hz | hz | hz)
          · exact Or.inl hz.1.2
          · exact Or.inl (hz.symm ▸ hxX)
          · exact Or.inr (Or.inr hz)
        obtain ⟨R₁, r₁, v₁, e₁⟩ := A.replay H f (inj.mono one) (Q ∘ Sum.inl) (fun i => paths (.inl i))
          (fun i j ne => meets (.inl i) (.inl j) (fun e => ne (Sum.inl.inj e)))
        obtain ⟨R₂, r₂, v₂, e₂⟩ := B.replay H f (inj.mono two) (Q ∘ Sum.inr) (fun i => paths (.inr i))
          (fun i j ne => meets (.inr i) (.inr j) (fun e => ne (Sum.inr.inj e)))
        have common : R₁.vertexSet ∩ R₂.vertexSet = {f x} := by
          refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨r₁.right_mem, r₂.left_mem⟩)
          intro z hz
          obtain ⟨i, hi⟩ := mem_iUnion.1 (v₁ ▸ hz.1)
          obtain ⟨j, hj⟩ := mem_iUnion.1 (v₂ ▸ hz.2)
          have p₁ : A.first i ∈ P₁.vertexSet := (A.path i).le.vertexSet_mono (A.path i).left_mem
          have q₁ : A.last i ∈ P₁.vertexSet := (A.path i).le.vertexSet_mono (A.path i).right_mem
          have p₂ : B.first j ∈ P₂.vertexSet := (B.path j).le.vertexSet_mono (B.path j).left_mem
          have q₂ : B.last j ∈ P₂.vertexSet := (B.path j).le.vertexSet_mono (B.path j).right_mem
          have hcross := meets (.inl i) (.inr j) Sum.inl_ne_inr ⟨hi, hj⟩
          obtain ⟨u, up, ux, hu⟩ : ∃ u ∈ P₁.vertexSet, u ∈ X ∪ {a, b} ∧ f u = z := hcross.1.elim
            (fun h => ⟨A.first i, p₁, one (A.end_labels i).1, h.symm⟩)
            (fun h => ⟨A.last i, q₁, one (A.end_labels i).2, h.symm⟩)
          obtain ⟨v, vp, vx, hv⟩ : ∃ v ∈ P₂.vertexSet, v ∈ X ∪ {a, b} ∧ f v = z := hcross.2.elim
            (fun h => ⟨B.first j, p₂, two (B.end_labels j).1, h.symm⟩)
            (fun h => ⟨B.last j, q₂, two (B.end_labels j).2, h.symm⟩)
          have eq : u = v := inj ux vx (hu.trans hv.symm)
          have hx' : u = x := mem_singleton_iff.1 (inter ▸ ⟨up, eq.symm ▸ vp⟩)
          exact mem_singleton_iff.2 (hu.symm.trans (congrArg f hx'))
        refine ⟨subgraphUnion H R₁ R₂, r₁.subgraphUnion r₂ common, ?_, ?_⟩
        · rw [vertexSet_subgraphUnion, v₁, v₂, iUnion_sum]
          rfl
        · rw [edgeSet_subgraphUnion r₁.le r₂.le, e₁, e₂, iUnion_sum]
          rfl

end Paper2.HighTangle
