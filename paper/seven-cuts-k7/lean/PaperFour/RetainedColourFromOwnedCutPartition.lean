import PaperFour.SideContract
import PaperFour.Quotient
import PaperFour.RootSupport

namespace PaperFour.RetainedColourFromOwnedCutPartition
open C21 C21.Graph Finset
open scoped Classical
private def ownedCutBag (G : Graph) (B : Finset (Fin G.n))
    (M : Fin G.n → Finset (Fin G.n)) (i : Fin G.n) : Finset (Fin G.n) :=
  if i ∈ B then {i} else M i

private def ownedCutQuotient (G : Graph) (B R : Finset (Fin G.n))
    (M : Fin G.n → Finset (Fin G.n)) : SimpleGraph {i : Fin G.n // i ∈ B ∪ R} where
  Adj i j := i ≠ j ∧
    ∃ u ∈ ownedCutBag G B M i.val, ∃ v ∈ ownedCutBag G B M j.val, G.graph.Adj u v
  symm := by
    constructor
    rintro i j ⟨hne, u, hu, v, hv, e⟩
    exact ⟨Ne.symm hne, v, hv, u, hu, e.symm⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl
private theorem retained_colour_of_owned_cut_quotient
    (G : Graph) (B T R : Finset (Fin G.n)) (r : Fin G.n → Fin G.n)
    (M : Fin G.n → Finset (Fin G.n))
    (hBT : Disjoint B T) (hRT : R ⊆ T) (hr : ∀ x ∈ T, r x ∈ R)
    (hmem : ∀ i ∈ R, ∀ x ∈ T, x ∈ M i ↔ r x = i)
    (hind : ∀ i ∈ R, G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)))
    (hc : (ownedCutQuotient G B R M).Colorable 6) :
    ∃ f : Fin G.n → Fin 6,
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, r x = r y → f x = f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, r x ≠ r y →
        (∃ u ∈ M (r x), ∃ v ∈ M (r y), G.graph.Adj u v) → f x ≠ f y) := by
  classical
  obtain ⟨c⟩ := hc
  have notB (x : Fin G.n) (hx : x ∈ T) : x ∉ B :=
    fun hb => Finset.disjoint_left.mp hBT hb hx
  let label (x : Fin G.n) (hx : x ∈ B ∪ T) : {i : Fin G.n // i ∈ B ∪ R} :=
    if hb : x ∈ B then ⟨x, Finset.mem_union.mpr (Or.inl hb)⟩
    else ⟨r x, Finset.mem_union.mpr (Or.inr (hr x ((Finset.mem_union.mp hx).resolve_left hb)))⟩
  have labelB (x : Fin G.n) (hx : x ∈ B ∪ T) (hb : x ∈ B) : (label x hx).val = x := by
    simp [label, hb]
  have labelT (x : Fin G.n) (hx : x ∈ B ∪ T) (ht : x ∈ T) : (label x hx).val = r x := by
    simp [label, notB x ht]
  have bagT (x : Fin G.n) (hx : x ∈ B ∪ T) (ht : x ∈ T) :
      ownedCutBag G B M (label x hx).val = M (r x) := by
    rw [labelT x hx ht]
    simp [ownedCutBag, notB (r x) (hRT (hr x ht))]
  have inBag (x : Fin G.n) (hx : x ∈ B ∪ T) :
      x ∈ ownedCutBag G B M (label x hx).val := by
    rcases Finset.mem_union.mp hx with hb | ht
    · rw [labelB x hx hb]
      simp [ownedCutBag, hb]
    · rw [bagT x hx ht]
      exact (hmem (r x) (hr x ht) x ht).mpr rfl
  have proper {i j : {i : Fin G.n // i ∈ B ∪ R}}
      (e : (ownedCutQuotient G B R M).Adj i j) : c i ≠ c j := by
    first
    | exact c.valid e
    | exact c.map_rel e
  let f (x : Fin G.n) : Fin 6 := if hx : x ∈ B ∪ T then c (label x hx) else 0
  have hf (x : Fin G.n) (hx : x ∈ B ∪ T) : f x = c (label x hx) := by
    simp only [f, dif_pos hx]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy e
    have hxm := inBag x hx
    have hym := inBag y hy
    have hne : label x hx ≠ label y hy := by
      intro he
      rw [← he] at hym
      by_cases hb : (label x hx).val ∈ B
      · have ex : x = (label x hx).val := by
          simpa [ownedCutBag, hb] using hxm
        have ey : y = (label x hx).val := by
          simpa [ownedCutBag, hb] using hym
        exact e.ne (ex.trans ey.symm)
      · have hxt : x ∈ T := by
          apply (Finset.mem_union.mp hx).resolve_left
          intro hxB
          apply hb
          rwa [labelB x hx hxB]
        have hyt : y ∈ T := by
          apply (Finset.mem_union.mp hy).resolve_left
          intro hyB
          apply hb
          rwa [he, labelB y hy hyB]
        have hiR : (label x hx).val ∈ R :=
          (Finset.mem_union.mp (label x hx).property).resolve_left hb
        simp only [ownedCutBag, if_neg hb] at hxm hym
        have hxi : x ∈ (↑(M (label x hx).val ∩ T) : Set (Fin G.n)) :=
          Finset.mem_inter.mpr ⟨hxm, hxt⟩
        have hyi : y ∈ (↑(M (label x hx).val ∩ T) : Set (Fin G.n)) :=
          Finset.mem_inter.mpr ⟨hym, hyt⟩
        exact (hind _ hiR) hxi hyi e.ne e
    rw [hf x hx, hf y hy]
    exact proper ⟨hne, x, hxm, y, hym, e⟩
  · intro x hx y hy he
    have hx' : x ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hx)
    have hy' : y ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hy)
    rw [hf x hx', hf y hy']
    exact congrArg (fun i => c i) (Subtype.ext
      ((labelT x hx' hx).trans (he.trans (labelT y hy' hy).symm)))
  · intro x hx y hy hne hcontact
    have hx' : x ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hx)
    have hy' : y ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hy)
    have he : (ownedCutQuotient G B R M).Adj (label x hx') (label y hy') := by
      refine ⟨?_, ?_⟩
      · intro h
        exact hne ((labelT x hx' hx).symm.trans
          ((congrArg Subtype.val h).trans (labelT y hy' hy)))
      · rwa [bagT x hx' hx, bagT y hy' hy]
    rw [hf x hx', hf y hy']
    exact proper he
private theorem ownedCutWithinReachable (G : Graph) (D : Finset (Fin G.n))
    {x y : Fin G.n} (p : Within G.graph (fun z => z ∈ D) x y) :
    (G.graph.induce (↑D : Set (Fin G.n))).Reachable ⟨x, p.start⟩ ⟨y, p.finish⟩ := by
  induction p with
  | refl hx => exact ⟨.nil⟩
  | step q e hz ih =>
      apply ih.trans
      refine ⟨.cons ?_ .nil⟩
      exact e
private theorem ownedCutQuotient_bags
    (G : Graph) (A B T R : Finset (Fin G.n)) (r : Fin G.n → Fin G.n)
    (M : Fin G.n → Finset (Fin G.n))
    (hA : Disjoint A (B ∪ T)) (hBT : Disjoint B T) (hRT : R ⊆ T)
    (hfix : ∀ i ∈ R, r i = i)
    (hsub : ∀ i ∈ R, M i ⊆ A ∪ T)
    (hmem : ∀ i ∈ R, ∀ x ∈ T, x ∈ M i ↔ r x = i)
    (hwithin : ∀ i ∈ R, ∀ x ∈ M i, ∀ y ∈ M i,
      Within G.graph (fun z => z ∈ M i) x y)
    (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j)) :
    (∀ i : {i : Fin G.n // i ∈ B ∪ R}, i.val ∈ ownedCutBag G B M i.val ∧
      (G.graph.induce (↑(ownedCutBag G B M i.val) : Set (Fin G.n))).Connected) ∧
    (∀ i j : {i : Fin G.n // i ∈ B ∪ R}, i ≠ j →
      Disjoint (ownedCutBag G B M i.val) (ownedCutBag G B M j.val)) := by
  classical
  let L := {i : Fin G.n // i ∈ B ∪ R}
  have bagB (i : L) (hi : i.val ∈ B) : ownedCutBag G B M i.val = {i.val} := by
    simp [ownedCutBag, hi]
  have bagR (i : L) (hi : i.val ∈ R) : ownedCutBag G B M i.val = M i.val := by
    have hn : i.val ∉ B := fun hb => Finset.disjoint_left.mp hBT hb (hRT hi)
    simp [ownedCutBag, hn]
  have mixed (i j : L) (hi : i.val ∈ B) (hj : j.val ∈ R) :
      Disjoint (ownedCutBag G B M i.val) (ownedCutBag G B M j.val) := by
    rw [bagB i hi, bagR j hj]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have he := Finset.mem_singleton.mp hx
    rw [he] at hy
    rcases Finset.mem_union.mp (hsub j.val hj hy) with ha | ht
    · exact Finset.disjoint_left.mp hA ha (Finset.mem_union.mpr (Or.inl hi))
    · exact Finset.disjoint_left.mp hBT hi ht
  refine ⟨?_, ?_⟩
  · intro i
    have hself : i.val ∈ ownedCutBag G B M i.val := by
      rcases Finset.mem_union.mp i.property with hi | hi
      · rw [bagB i hi]
        exact Finset.mem_singleton_self _
      · rw [bagR i hi]
        exact (hmem i.val hi i.val (hRT hi)).mpr (hfix i.val hi)
    refine ⟨hself, ?_⟩
    have hp : (G.graph.induce (↑(ownedCutBag G B M i.val) : Set (Fin G.n))).Preconnected := by
      intro x y
      have hx : x.val ∈ ownedCutBag G B M i.val := x.property
      have hy : y.val ∈ ownedCutBag G B M i.val := y.property
      have hw : Within G.graph (fun z => z ∈ ownedCutBag G B M i.val) x.val y.val := by
        rcases Finset.mem_union.mp i.property with hi | hi
        · have ex : x.val = i.val := by simpa [bagB i hi] using hx
          have ey : y.val = i.val := by simpa [bagB i hi] using hy
          rw [← ex.trans ey.symm]
          exact .refl hx
        · have he := bagR i hi
          have hx' := Eq.mp (congrArg (fun D : Finset (Fin G.n) => x.val ∈ D) he) hx
          have hy' := Eq.mp (congrArg (fun D : Finset (Fin G.n) => y.val ∈ D) he) hy
          exact Eq.mpr (congrArg (fun D : Finset (Fin G.n) =>
            Within G.graph (fun z => z ∈ D) x.val y.val) he)
            (hwithin i.val hi x.val hx' y.val hy')
      exact ownedCutWithinReachable G _ hw
    have hn : Nonempty (↑(ownedCutBag G B M i.val) : Set (Fin G.n)) :=
      ⟨⟨i.val, hself⟩⟩
    letI := hn
    constructor <;> assumption
  · intro i j hij
    rcases Finset.mem_union.mp i.property with hi | hi <;>
      rcases Finset.mem_union.mp j.property with hj | hj
    · rw [bagB i hi, bagB j hj]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hij (Subtype.ext ((Finset.mem_singleton.mp hx).symm.trans
        (Finset.mem_singleton.mp hy)))
    · exact mixed i j hi hj
    · exact (mixed j i hj hi).symm
    · rw [bagR i hi, bagR j hj]
      exact hdisj i.val hi j.val hj (fun h => hij (Subtype.ext h))
private theorem ownedCutQuotient_card_lt (G : Graph) (A B T R : Finset (Fin G.n))
    (hA : Disjoint A (B ∪ T)) (hne : A.Nonempty) (hRT : R ⊆ T) :
    (B ∪ R).card < G.n := by
  obtain ⟨a, ha⟩ := hne
  have hao : a ∉ B ∪ R := by
    intro h
    apply Finset.disjoint_left.mp hA ha
    rcases Finset.mem_union.mp h with hb | hr
    · exact Finset.mem_union.mpr (Or.inl hb)
    · exact Finset.mem_union.mpr (Or.inr (hRT hr))
  have hne' : B ∪ R ≠ (Finset.univ : Finset (Fin G.n)) := by
    intro h
    exact hao (h.symm ▸ Finset.mem_univ a)
  have hsub : B ∪ R ⊂ (Finset.univ : Finset (Fin G.n)) := by
    first
    | exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne'⟩
    | exact lt_of_le_of_ne (Finset.subset_univ _) hne'
    | exact ⟨Finset.subset_univ _, fun h => hao (h (Finset.mem_univ a))⟩
  simpa using Finset.card_lt_card hsub
theorem retained_colour_from_owned_cut_partition : ∀ (G : Graph) (A B T R : Finset (Fin G.n)) (r : Fin G.n → Fin G.n) (M : Fin G.n → Finset (Fin G.n)), SevenColour.CriticalAt 6 G → Disjoint A (B ∪ T) → Disjoint B T → A.Nonempty → R ⊆ T → (∀ x ∈ T, r x ∈ R) → (∀ i ∈ R, r i = i) → (∀ i ∈ R, M i ⊆ A ∪ T ∧ (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧ (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y) ∧ G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n))) → (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j)) → ∃ f : Fin G.n → Fin 6, (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, r x = r y → f x = f y) ∧ (∀ x ∈ T, ∀ y ∈ T, r x ≠ r y → (∃ u ∈ M (r x), ∃ v ∈ M (r y), G.graph.Adj u v) → f x ≠ f y) := by
  classical
  intro G A B T R r M hcrit hA hBT hAne hRT hr hfix hM hdisj
  have hmem (i) (hi : i ∈ R) := (hM i hi).2.1
  refine retained_colour_of_owned_cut_quotient G B T R r M hBT hRT hr hmem
    (fun i hi => (hM i hi).2.2.2) ?_
  obtain ⟨hbags, hsep⟩ := ownedCutQuotient_bags G A B T R r M hA hBT hRT hfix
    (fun i hi => (hM i hi).1) hmem (fun i hi => (hM i hi).2.2.1) hdisj
  let L := {i : Fin G.n // i ∈ B ∪ R}
  let Q := ownedCutQuotient G B R M
  let e : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  let H : SimpleGraph (Fin (Fintype.card L)) :=
    { Adj := fun i j => Q.Adj (e.symm i) (e.symm j)
      symm := by
        constructor
        intro i j h
        exact h.symm
      loopless := by
        constructor
        intro i h
        exact h.1 rfl }
  let D (i : Fin (Fintype.card L)) := ownedCutBag G B M (e.symm i).val
  let S (i : Fin (Fintype.card L)) : Set (Fin G.n) := ↑(D i)
  have hconn (i : Fin (Fintype.card L)) : (G.graph.induce (S i)).Connected :=
    (hbags (e.symm i)).2
  have hnonempty (i : Fin (Fintype.card L)) : (S i).Nonempty :=
    ⟨(e.symm i).val, (hbags (e.symm i)).1⟩
  have hpair : Pairwise (fun i j : Fin (Fintype.card L) => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp
      (hsep (e.symm i) (e.symm j) (fun he => hij (e.symm.injective he))) hx hy
  have hadj {i j : Fin (Fintype.card L)} (h : H.Adj i j) :
      ∃ u ∈ S i, ∃ v ∈ S j, G.graph.Adj u v := h.2
  have hsize : Fintype.card L = (B ∪ R).card := by
    first
    | exact Fintype.card_coe (B ∪ R)
    | exact Finset.card_coe (B ∪ R)
    | simp only [L, Fintype.card_coe]
  have hcard : Fintype.card L < G.n :=
    hsize.symm ▸ ownedCutQuotient_card_lt G A B T R hA hAne hRT
  have hnoiso : IsEmpty (H ≃g G.graph) := by
    refine ⟨fun iso => (Nat.ne_of_lt hcard) ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_congr iso.toEquiv
  have hminor : Paper2.IsMinor H G.graph := by
    unfold Paper2.IsMinor
    repeat' first
      | assumption
      | exact S
      | exact D
      | exact hconn
      | exact hnonempty
      | exact hpair
      | exact hadj
      | exact fun i j hij => hpair hij
      | exact fun i j h => hadj h
      | exact fun i => Set.nonempty_iff_ne_empty.mp (hnonempty i)
      | exact fun i => ⟨(e.symm i).val, (hbags (e.symm i)).1⟩
      | (intro i j h
         obtain ⟨u, hu, v, hv, he⟩ := hadj h
         exact ⟨u, v, hu, hv, he⟩)
      | constructor
      | intro
  have hminimal : Paper2.MinorMinimalNonSixColourable G.graph := by
    first
    | exact hcrit
    | exact (G.critical_iff_paper2).mp hcrit
    | exact?
  obtain ⟨_, hsmall⟩ := hminimal
  obtain ⟨c⟩ := hsmall H hminor hnoiso
  change Q.Colorable 6
  refine ⟨⟨fun i => c (e i), ?_⟩⟩
  intro i j hij
  apply c.map_rel
  show Q.Adj (e.symm (e i)) (e.symm (e j))
  simpa only [e.symm_apply_apply] using hij

end PaperFour.RetainedColourFromOwnedCutPartition

#print axioms PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
