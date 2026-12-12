import SevenColour.SectionSix
import SevenColour.SectionEight

/-! Paper 3. The only hypotheses are the seven external results listed in the audit. -/
namespace SevenColour
open C21 C21.Graph

theorem seven_of_inputs (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedSeparation.RootedTargets)
    (kt : ThreeCliques) (five : Kempe.FiveTargets) (leaf : Kempe.AddLeaf) :
    SevenConclusion := by
  apply seven_of_no_critical
  intro G free crit
  have facts := section_four mc me rst dv kt five leaf G free crit
  have squares := square_bounds mc me rst dv G free crit (section_six mc me rst dv G free crit facts)
  have small := packing_bound G _ (slack G) facts.two squares facts.budget
    (assign crit (goodNine_degree G) facts.choices)
  have large := facts.large
  omega

/-- The manuscript statement for any finite vertex type. -/
theorem seven_colourable (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedSeparation.RootedTargets)
    (kt : ThreeCliques) (five : Kempe.FiveTargets) (leaf : Kempe.AddLeaf)
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (free : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) : G.Colorable 7 := by
  letI := Fintype.ofFinite V
  let f := Fintype.equivFin V
  let H : Graph := ⟨Fintype.card V,G.comap f.symm⟩
  have sub : IsMinor H.graph G := ⟨Model.ofInjectiveHom f.symm f.symm.injective (fun e => e)⟩
  obtain ⟨c⟩ := seven_of_inputs mc me rst dv kt five leaf H (fun k => free (k.trans sub))
  refine ⟨SimpleGraph.Coloring.mk (fun v => c (f v)) ?_⟩
  intro x y xy
  apply c.valid
  change G.Adj (f.symm (f x)) (f.symm (f y))
  simpa using xy

#print axioms strict_example
#print axioms eight_contacts
#print axioms fill_missing
#print axioms fold_colour
#print axioms two_stars
#print axioms independent_senders
#print axioms incidence
#print axioms no_barrier
#print axioms finite_lemma
#print axioms assign
#print axioms seven_of_inputs
#check seven_of_inputs

end SevenColour
