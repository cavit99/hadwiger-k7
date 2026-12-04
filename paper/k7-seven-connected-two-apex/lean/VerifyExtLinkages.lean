import Paper2.ExtLinkages
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#audit_ext_linkages" : command => do
  let env ← getEnv
  let theorems := env.constants.toList.filterMap fun (name, constant) =>
    match constant with
    | .thmInfo _ =>
      if name.toString.startsWith "Paper2.ExtLinkages." && !isPrivateName name &&
          !name.isInternal then some name else none
    | _ => none
  if theorems.isEmpty then
    throwError "No public external input proofs found"
  let required := [
    `Paper2.ExtLinkages.kntwlarge_11_1_11_2_oriented,
    `Paper2.ExtLinkages.oriented_obstruction_minor_transfer,
    `Paper2.ExtLinkages.turtle_minor_transfer,
    `Paper2.ExtLinkages.crossed_paths_or_gridlet_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_disjoint_connector_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_joined_toes_leave_annulus,
    `Paper2.ExtLinkages.turtle_one_leg_one_boundary_minor_of_deep_nest,
    `Paper2.ExtLinkages.turtle_boundary_ends_minor_of_deep_nest,
    `Paper2.ExtLinkages.turtle_neck_path_or_disjoint_split,
    `Paper2.ExtLinkages.turtle_disjoint_bodies_neck_path_minor_of_deep_nest,
    `Paper2.ExtLinkages.turtle_disjoint_bodies_minor_of_nested_society,
    `Paper2.ExtLinkages.turtle_minor_of_nested_society,
    `Paper2.ExtLinkages.turtle_clockwise_target_cases,
    `Paper2.ExtLinkages.opposite_leg_fork_minor_of_nested_labelled_society,
    `Paper2.ExtLinkages.opposite_leg_fork_template_outer_dichotomy,
    `Paper2.ExtLinkages.opposite_leg_fork_cylinder_certificate,
    `Paper2.ExtLinkages.target_special_return_of_no_exterior_leaf_path,
    `Paper2.ExtLinkages.target_minor_of_deep_nest_without_exterior_leaf_paths,
    `Paper2.ExtLinkages.turtle_fork_with_path_neck_of_intersection,
    `Paper2.ExtLinkages.turtle_middle_attachment_minor_of_deep_nest,
    `Paper2.ExtLinkages.turtle_fork_chord_minor_of_nested_society,
    `Paper2.ExtLinkages.turtle_opposite_leg_fork_chord_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_inner_gap_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_joined_bumps_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_mixed_outer_gap_minor_of_nested_society,
    `Paper2.ExtLinkages.separated_doublecross_minor_of_nested_society,
    `Paper2.ExtLinkages.buffered_fork_doublecross_cases,
    `Paper2.ExtLinkages.buffered_fork_doublecross_cases_reversed,
    `Paper2.ExtLinkages.separated_doublecross_mixed_bump_has_special_return,
    `Paper2.ExtLinkages.separated_doublecross_joined_bumps_have_special_return,
    `Paper2.ExtLinkages.bounded_width_nested_subdivision,
    `Paper2.ExtLinkages.bounded_width_nested_subdivision_allowing_singletons,
    `Paper2.ExtLinkages.sweep_target_junctions_into_core,
    `Paper2.ExtLinkages.target_with_clear_rings_in_strict_core,
    `Paper2.ExtLinkages.exists_minimal_inner_return,
    `Paper2.ExtLinkages.smaller_ear_of_third_arm_inside,
    `Paper2.ExtLinkages.minimal_special_return_avoids_second_centre,
    `Paper2.ExtLinkages.minimum_trivalent_subtree_blocks_shortcut]
  for name in required do
    unless theorems.contains name do
      throwError "Missing exported theorem {name}"
  let trusted := [`propext, `Classical.choice, `Quot.sound]
  for name in theorems.toArray.qsort (fun a b => a.toString < b.toString) do
    for axiomName in ← collectAxioms name do
      unless trusted.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Audited {theorems.length} public external input proofs"

#audit_ext_linkages
