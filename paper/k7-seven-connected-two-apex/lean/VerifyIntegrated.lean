import Paper2
import Paper2.ExtHT2018
import Paper2.ExtKNTW18Nest
import Paper2.ExtKNTW18Nest.StartingCutAnnulus
import Paper2.ExtTW2022
import Paper2.HighTangle
import Paper2.Integration.FullPaperAssembly
import Paper2.Integration.Verify
import Paper2.Surfaces
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option warningAsError true

open Paper2 SimpleGraph

#check (Integration.theorem_1_1 :
  ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
    IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G)

#check (Integration.corollary_1_2 :
  ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
    IsSevenConnected G → ¬ HasK7Minor G → MinDegree G 8 → n < N₇)

#check (Integration.corollary_1_2_strong :
  ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
    IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
    ¬ IsKApex 1 G ∧ ∃ a b : Fin n, a ≠ b ∧ IsPlanar (delete G {a, b}) ∧
      12 ≤ ({v | v ≠ a ∧ v ≠ b ∧ Paper2.degree G v = 7 ∧ G.Adj v a ∧ G.Adj v b} : Set (Fin n)).ncard)

#check (not_one_apex_of_sevenConnected :
  PlanarEulerBound → ∀ {n} {G : SimpleGraph (Fin n)}, IsSevenConnected G → ¬ IsKApex 1 G)

#check (Integration.corollary_1_3 :
  ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
    ¬ HasK7Minor G → MinorMinimalNonSixColourable G → n < N₇)

#check (fourColor_of_isPlanar : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
  IsPlanar G → G.Colorable 4)

#check (FourColor.RealPlane.four_color : ∀ m : FourColor.RealPlane.Map,
  FourColor.RealPlane.SimpleMap m → FourColor.RealPlane.ColorableWith 4 m)

#check (Integration.corollary_1_4 :
  ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
    IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
    edgeCount G ≤ 5 * n - 15 ∧
      (edgeCount G = 5 * n - 15 ↔
        ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
          IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)))

#check (sanity_join_icosahedron :
  IsSevenConnected (joinTwo icosahedron) ∧ ¬ HasK7Minor (joinTwo icosahedron) ∧
    IsTwoApex (joinTwo icosahedron) ∧ edgeCount (joinTwo icosahedron) = 5 * 14 - 15)

#check (sanity_K8 : IsSevenConnected (clique 8) ∧ HasK7Minor (clique 8))
#check (sanity_K7 : ¬ IsSevenConnected (clique 7) ∧ HasK7Minor (clique 7))

#check (sanity_infinite_family : ∀ k : ℕ,
  let V := Fin 2 ⊕ (ExtMader.cappedRings k).Vertex
  let G := joinTwo (ExtMader.cappedRings k).graph
  IsSevenConnected G ∧ ¬ HasK7Minor G ∧ IsTwoApex G ∧
    order V = 5 * k + 14 ∧ edgeCount G = 5 * order V - 15)

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  if env.header.moduleNames.contains `Challenge then
    throwError "Unexpected import of the upstream Challenge module"
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let inPaper2Mod := match env.getModuleIdxFor? name with
      | some idx => (`Paper2).isPrefixOf (env.header.moduleNames[idx.toNat]!)
      | none => false
    let userName := privateToUserName name
    if (`Paper2).isPrefixOf userName || inPaper2Mod then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration {name}"
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on unexpected axiom {axiomName}"
      count := count + 1
  for name in [``Paper2.Integration.theorem_1_1, ``Paper2.Integration.corollary_1_2,
      ``Paper2.Integration.corollary_1_2_strong,
      ``Paper2.Integration.corollary_1_3, ``Paper2.Integration.corollary_1_4,
      ``Paper2.fourColor_of_isPlanar, ``FourColor.RealPlane.four_color] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    for axiomName in allowed do
      unless axioms.contains axiomName do
        throwError "{name} is missing expected axiom {axiomName}"
  logInfo m!"Audited {count} Paper 2 declarations"

#print axioms Paper2.Surfaces.theorem_3_8
#print axioms Paper2.Integration.surfaceExternalInputs_of_HT2018
#print axioms Paper2.Integration.dt2014RootedMinor
#print axioms Paper2.Integration.projectiveEuler
#print axioms Paper2.Integration.Koman.kleinMissing_drawing
#print axioms Paper2.Integration.Koman.koman1969
#print axioms Paper2.Integration.dt2014_28Placed
#print axioms Paper2.Integration.dt2014_32Statement
#print axioms Paper2.Integration.placedDT2014_28_projection

#print axioms Paper2.Surfaces.KleinSquareMesh.fixed_mesh_HT2018
#print axioms Paper2.HighTangle.annulus
#print axioms Paper2.HighTangle.theorem_4_9
#print axioms Paper2.Integration.surfaceExternalInputs
#print axioms Paper2.Integration.annulusRerouting
#print axioms Paper2.Integration.klein_triangulation_exclusion_unconditional
#print axioms Paper2.Integration.theorem_3_2_unconditional
#print axioms Paper2.Integration.corollary_3_3_unconditional
#print axioms Paper2.Integration.theorem_3_8_unconditional
#print axioms Paper2.Integration.sphereOnlyTangle_unconditional
#print axioms Paper2.Integration.vortexSurgery_unconditional
#print axioms Paper2.Integration.theorem_4_9_of_kntw18
#print axioms Paper2.Integration.theorem_5_7_unconditional
#print axioms Paper2.Integration.theorem_1_1_of_kntw18
#print axioms Paper2.Integration.corollary_1_2_of_kntw18
#print axioms Paper2.Integration.corollary_1_3_of_kntw18
#print axioms Paper2.Integration.corollary_1_4_of_kntw18

#print axioms Paper2.Integration.theorem_1_1
#print axioms Paper2.Integration.corollary_1_2
#print axioms Paper2.Integration.corollary_1_2_strong
#print axioms Paper2.not_one_apex_of_sevenConnected
#print axioms Paper2.Integration.corollary_1_3
#print axioms Paper2.Integration.corollary_1_4
#print axioms Paper2.fourColor_of_isPlanar
#print axioms FourColor.RealPlane.four_color

#print axioms Paper2.sanity_join_icosahedron
#print axioms Paper2.sanity_K8
#print axioms Paper2.sanity_K7
#print axioms Paper2.sanity_infinite_family
