import C21.ProfileEncoding

namespace C21.Graph

private theorem markLabels {V : Type} [Fintype V] (S D : Finset V) (sz : S.card = 7)
    (sub : D ⊆ S) (six : 6 ≤ D.card) :
    ∃ lab : Fin 7 ≃ {w // w ∈ S}, ∀ i : Fin 7, i ≠ 0 → (lab i).val ∈ D := by
  classical
  let e : Fin 7 ≃ {w // w ∈ S} := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  have few : (S \ D).card ≤ 1 := by rw [Finset.card_sdiff sub,sz]; omega
  by_cases has : (S \ D).Nonempty
  · obtain ⟨q,hq⟩ := has
    let t : {w // w ∈ S} := ⟨q,(Finset.mem_sdiff.mp hq).1⟩
    let lab := (Equiv.swap (0 : Fin 7) (e.symm t)).trans e
    have zero : lab 0 = t := by simp [lab]
    refine ⟨lab,?_⟩
    intro i ne
    by_contra miss
    have h := Finset.card_le_one.mp few _ (Finset.mem_sdiff.mpr ⟨(lab i).property,miss⟩) _ hq
    exact ne (lab.injective ((Subtype.ext h).trans zero.symm))
  · exact ⟨e,fun i _ => by by_contra miss; exact has ⟨(e i).val,Finset.mem_sdiff.mpr ⟨(e i).property,miss⟩⟩⟩

/-- The full finite coverage statement for the arbitrary host's nine-vertex quotient. -/
theorem coverage_of_checks (checked : CoverageCheck.TablesValid)
    (mapsOK : ProfileEncoding.MappingsValid) : NineProfileCoverage := by
  classical
  intro G v D degree triangles sub six
  obtain ⟨lab,mark⟩ := markLabels (G.neighbours v) D ((G.card_neighbours v).trans degree) sub six
  let R := G.graph.comap (fun i : Fin 7 => (lab i).val)
  apply ProfileEncoding.profileOnLabels checked mapsOK G v D lab mark R _ (fun h => h)
  intro i
  let q := (lab i).val
  let common := Finset.univ.filter (fun x => G.graph.Adj v x ∧ G.graph.Adj q x)
  let N := Finset.univ.filter (R.Adj i)
  have lower : 4 ≤ common.card := triangles q ((G.mem_neighbours v q).mp (lab i).property)
  let root (x : {x // x ∈ common}) : {w // w ∈ G.neighbours v} :=
    ⟨x.val,(G.mem_neighbours v x.val).mpr (Finset.mem_filter.mp x.property).2.1⟩
  let f (x : {x // x ∈ common}) : {j // j ∈ N} :=
    ⟨lab.symm (root x), Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change G.graph.Adj q (lab (lab.symm (root x))).val
      rw [lab.apply_symm_apply]
      exact (Finset.mem_filter.mp x.property).2.2⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    have h : lab.symm (root x) = lab.symm (root y) := congrArg Subtype.val eq
    exact Subtype.ext (congrArg (fun u : {w // w ∈ G.neighbours v} => u.val) (lab.symm.injective h))
  have le := Fintype.card_le_of_injective f inj
  simpa [N] using lower.trans (by simpa using le : common.card ≤ N.card)

end C21.Graph
