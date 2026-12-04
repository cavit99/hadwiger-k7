import Paper2.ExtMader
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_ext_mader" theoremName:ident : command => do
  let name := theoremName.getId
  unless ((← getEnv).find? name).isSome do
    throwError "unknown declaration {name}"
  let axioms ← collectAxioms name
  for axiomName in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
      throwError "{name} depends on unexpected axiom {axiomName}"
  elabCommand (← `(command| #print axioms $(mkIdent name)))

#audit_ext_mader Paper2.sanity_K8
#audit_ext_mader Paper2.sanity_K7
#audit_ext_mader Paper2.joinTwo_isTwoApex
#audit_ext_mader Paper2.icosahedron_planar
#audit_ext_mader Paper2.icosahedron_triangulation
#audit_ext_mader Paper2.icosahedron_fiveConnected
#audit_ext_mader Paper2.icosahedron_edgeCount
#audit_ext_mader Paper2.planar_excludes_clique_five
#audit_ext_mader Paper2.sanity_join_icosahedron
#audit_ext_mader Paper2.sanity_infinite_family
#audit_ext_mader Paper2.ExtMader.critical_order_gt_seven
#audit_ext_mader Paper2.ExtMader.sixColourable_after_contraction
#audit_ext_mader Paper2.ExtMader.colour_of_matching_partitions
#audit_ext_mader Paper2.ExtMader.reachable_of_max_colors
#audit_ext_mader Paper2.ExtMader.critical_no_clique_separator
#audit_ext_mader Paper2.ExtMader.critical_min_degree_seven
#audit_ext_mader Paper2.ExtMader.critical_no_independent_minimum_boundary
#audit_ext_mader Paper2.ExtMader.critical_threeConnected
#audit_ext_mader Paper2.ExtMader.critical_fourConnected
#audit_ext_mader Paper2.ExtMader.critical_fiveConnected
#audit_ext_mader Paper2.ExtMader.critical_no_minimum_boundary_with_small_complement
#audit_ext_mader Paper2.ExtMader.cappedRings_join_sevenConnected
#audit_ext_mader Paper2.ExtMader.cappedRings_join_order
#audit_ext_mader Paper2.ExtMader.sixColourable_after_label_contractions
#audit_ext_mader Paper2.ExtMader.rooted_triangle_of_three_paths
#audit_ext_mader Paper2.ExtMader.critical_no_minimum_boundary_with_three_outside
#audit_ext_mader Paper2.ExtMader.recolour_to_matching_partition
#audit_ext_mader Paper2.ExtMader.three_singleton_bags
#audit_ext_mader Paper2.ExtMader.critical_sixConnected
#audit_ext_mader Paper2.ExtMader.suppress_two_edges
#audit_ext_mader Paper2.ExtMader.FourMatchingPaths.rooted_minor
#audit_ext_mader Paper2.ExtMader.four_singleton_bags
#audit_ext_mader Paper2.Mader1968b
