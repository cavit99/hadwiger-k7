module

import Paper2.HighTangle
import Lean

#print axioms Paper2.HighTangle.indexed_path_segment
#print axioms Paper2.HighTangle.singular_linkage_no_return
#print axioms Paper2.HighTangle.path_start_mem
#print axioms Paper2.HighTangle.trim_annulus_initial_boundary
#print axioms Paper2.HighTangle.trim_both_annulus_boundaries
#print axioms Paper2.HighTangle.uncross_annulus_at_prescribed_gates
#print axioms Paper2.HighTangle.path_meets_at_start
#print axioms Paper2.HighTangle.append_drawn_paths
#print axioms Paper2.HighTangle.restore_annulus_prefixes
#print axioms Paper2.HighTangle.reroute_annulus_from_clean_prefixes
#print axioms Paper2.HighTangle.lift_quotient_linkage
#print axioms Paper2.HighTangle.singular_of_minimum_quotient_linkage
#print axioms Paper2.HighTangle.project_quotient_walk
#print axioms Paper2.HighTangle.quotient_image_connected
#print axioms Paper2.HighTangle.quotient_linkage_no_return
#print axioms Paper2.HighTangle.linkage_subgraph_component_interval
#print axioms Paper2.HighTangle.minimum_annular_linkage_no_return
#print axioms Paper2.HighTangle.exists_annular_linkage_without_return
#print axioms Paper2.HighTangle.nested_annulus_rerouting
#print axioms Paper2.HighTangle.annulus
#print axioms Paper2.HighTangle.extract_annular_rungs
#print axioms Paper2.HighTangle.annular_rungs_preserve_alternation
#print axioms Paper2.HighTangle.registered_annular_rungs
#print axioms Paper2.HighTangle.rotate_cycle_at_index
#print axioms Paper2.HighTangle.cycle_list_get
#print axioms Paper2.HighTangle.cycle_list_of_walk
#print axioms Paper2.HighTangle.crossing_at_first_vertex_between
#print axioms Paper2.HighTangle.order_of_registered_rim_feet
#print axioms Paper2.HighTangle.orient_registered_rim
#print axioms Paper2.HighTangle.orient_cycle_from_annular_registration
#print axioms Paper2.HighTangle.ladder_of_overlapping_fan_intervals
#print axioms Paper2.HighTangle.ladder_of_separated_fan_intervals
#print axioms Paper2.HighTangle.ladder_of_registered_fan_routings
#print axioms Paper2.HighTangle.planar_of_registered_fan_routings
#print axioms Paper2.HighTangle.marked_model_of_ladder_subdivision
#print axioms Paper2.HighTangle.MarkedLadderModel.pull_back_quotient
#print axioms Paper2.HighTangle.planar_of_ladder_in_quotient
#print axioms Paper2.HighTangle.retain_disjoint_fan_routings
#print axioms Paper2.HighTangle.linkable_insert
#print axioms Paper2.HighTangle.linkable_extend
#print axioms Paper2.HighTangle.linkable_iff_sourceLinkage
#print axioms Paper2.HighTangle.Linkable.mono
#print axioms Paper2.HighTangle.linkable_add_block
#print axioms Paper2.HighTangle.pack_fans
#print axioms Paper2.HighTangle.pack_fans_same_label
#print axioms Paper2.HighTangle.annular_grid_bag_lower_bound
#print axioms Paper2.HighTangle.SourceLinkage.ncard_edges_add
#print axioms Paper2.HighTangle.singular_of_spanning_minimum_edge_union
#print axioms Paper2.HighTangle.no_extra_traversals_of_singular_linkage
#print axioms Paper2.HighTangle.torso_euler_curvature
#print axioms Paper2.HighTangle.grid_credit_lower_bound
#print axioms Paper2.HighTangle.exists_unpaid_degree_five
#print axioms Paper2.HighTangle.choose_dispersed_roots
#print axioms Paper2.HighTangle.plant_from_dispersed_supplies
#print axioms Paper2.HighTangle.IsNestedSociety.mono
#print axioms Paper2.HighTangle.cover_of_no_dispersed_set
#print axioms Paper2.HighTangle.intervals_disjoint_or_overlap
#print axioms Paper2.HighTangle.nesting_of_nonalternating
#print axioms Paper2.HighTangle.planar_of_ladder_centres
#print axioms Paper2.HighTangle.MarkedLadderModel.lift
#print axioms Paper2.HighTangle.planar_of_marked_ladder_model
#print axioms Paper2.HighTangle.append_isPath
#print axioms Paper2.HighTangle.cons_isPath
#print axioms Paper2.HighTangle.paths_from_three_attachments
#print axioms Paper2.HighTangle.subcubic_subdivision_with_leaf_roots
#print axioms Paper2.HighTangle.plant_subcubic_from_dispersed_supplies
#print axioms Paper2.HighTangle.clique_minor_of_common_contacts
#print axioms Paper2.HighTangle.k7_minor_of_five_common_contacts
#print axioms Paper2.HighTangle.boundary_exceptional_card
#print axioms Paper2.HighTangle.count_low_contacts
#print axioms Paper2.HighTangle.le_thresholdMajorant
#print axioms Paper2.HighTangle.thresholdMajorant_mono
#print axioms Paper2.HighTangle.thresholdMajorant_pos
#print axioms Paper2.HighTangle.highTangle_of_spherical_arrangements
#print axioms Paper2.HighTangle.spherical_cut_of_high_tangle
#print axioms Paper2.HighTangle.k7_minor_of_marked_cycle
#print axioms Paper2.HighTangle.cycle_vertex_inj
#print axioms Paper2.HighTangle.cycle_arcs
#print axioms Paper2.HighTangle.ladder_of_ordered_rims
#print axioms Paper2.HighTangle.indexed_cycle_arc
#print axioms Paper2.HighTangle.order_disjoint_intervals
#print axioms Paper2.HighTangle.order_nested_intervals
#print axioms Paper2.HighTangle.ladder_of_nested_intervals
#print axioms Paper2.HighTangle.close_rim_across_annulus
#print axioms Paper2.HighTangle.cycles_from_detour
#print axioms Paper2.HighTangle.detour_across_marked_cut
#print axioms Paper2.HighTangle.exists_marked_cycle_omitting_three
#print axioms Paper2.HighTangle.proper_length_of_three
#print axioms Paper2.HighTangle.join_isCycle
#print axioms Paper2.HighTangle.cycle_support
#print axioms Paper2.HighTangle.exists_cycle_of_three_inseparable
#print axioms Paper2.HighTangle.k7_minor_of_inseparable_marks
#print axioms Paper2.HighTangle.threeInseparable_delete_four
#print axioms Paper2.HighTangle.four_common_neighbours_le
#print axioms Paper2.HighTangle.small_contact_blocks_do_not_separate_relative
#print axioms Paper2.HighTangle.componentVertices_connected
#print axioms Paper2.HighTangle.componentVertices_disjoint
#print axioms Paper2.HighTangle.componentVertices_boundary_subset
#print axioms Paper2.HighTangle.low_contact_components
#print axioms Paper2.HighTangle.large_attachment_class_le
#print axioms Paper2.HighTangle.low_contact_of_four_attachment_bound
#print axioms Paper2.HighTangle.four_fan_of_internal_connectivity
#print axioms Paper2.HighTangle.lift_fan_at_anchor
#print axioms Paper2.HighTangle.facial_cover_of_reserved_triple
#print axioms Paper2.HighTangle.reserve_singleton_triples
#print axioms Paper2.HighTangle.reachable_within_intact_guard
#print axioms Paper2.HighTangle.guarded_marks_avoid_three_vertices
#print axioms Paper2.HighTangle.rooted_triangle_of_fan_and_return
#print axioms Paper2.HighTangle.rooted_triangle_of_three_cut_shore
#print axioms Paper2.HighTangle.anchored_minor_of_clique_completion
#print axioms Paper2.HighTangle.anchored_three_cut_completion
#print axioms Paper2.HighTangle.marks_inseparable_in_clique_completion
#print axioms Paper2.HighTangle.boundary_large_of_disjoint
#print axioms Paper2.HighTangle.anchored_small_cut_completion
#print axioms Paper2.HighTangle.anchored_two_cut_completion
#print axioms Paper2.HighTangle.small_boundary_of_successive_completions
#print axioms Paper2.HighTangle.marks_inseparable_of_guarded_region
#print axioms Paper2.HighTangle.exists_anchored_torso_of_inseparable_marks
#print axioms Paper2.HighTangle.AnchoredTorso.singleton_of_retained_neighbours
#print axioms Paper2.HighTangle.AnchoredTorso.neighbourhood_of_retained_neighbours
#print axioms Paper2.HighTangle.boundary_meets_connected_set
#print axioms Paper2.HighTangle.pocket_misses_some_ring
#print axioms Paper2.HighTangle.pocket_meets_inner_rim
#print axioms Paper2.HighTangle.pocketCompletion_reachable
#print axioms Paper2.HighTangle.pocketCompletion_connected
#print axioms Paper2.HighTangle.pocketCompletion_adj_protected
#print axioms Paper2.HighTangle.connected_pockets_of_no_cross
#print axioms Paper2.HighTangle.pocket_confined_inside_fourth_ring
#print axioms Paper2.HighTangle.annular_completion_of_no_cross
#print axioms Paper2.HighTangle.shared_boundary_alternation
#print axioms Paper2.HighTangle.plane_arc_collapse
#print axioms Paper2.HighTangle.planar_edge_quotient
#print axioms Paper2.HighTangle.planar_connected_quotient
#print axioms Paper2.HighTangle.planar_of_minor_model
#print axioms Paper2.HighTangle.disc_match_ordered
#print axioms Paper2.HighTangle.planar_of_ordered_disc_placement
#print axioms Paper2.HighTangle.connected_bridge_after_disc_deletion
#print axioms Paper2.HighTangle.bridge_hub_minor_of_completion
#print axioms Paper2.HighTangle.annular_no_cross_bridge_hub
#print axioms Paper2.HighTangle.planar_of_aligned_drawings
#print axioms Paper2.HighTangle.plane_drawing_image
#print axioms Paper2.HighTangle.pocketCompletion_boundary_of_enclosing_set
#print axioms Paper2.HighTangle.clear_bounded_diameter_groups
#print axioms Paper2.HighTangle.clear_nondispersed_vertices
#print axioms Paper2.HighTangle.carry_designated_faces
#print axioms Paper2.HighTangle.carry_designated_faces_cover
#print axioms Paper2.HighTangle.clear_nondispersed_and_track
#print axioms Paper2.HighTangle.SphericalCut.disc_portion_after_clearing
#print axioms Paper2.HighTangle.SphericalCut.some_unlabelled_copy
#print axioms Paper2.HighTangle.SphericalCut.clear_major_apices
#print axioms Paper2.HighTangle.enclosing_disc_of_alternating_paths
#print axioms Paper2.HighTangle.disjoint_discs_of_distinct_exteriors
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.restrictDrawing
#print axioms Paper2.HighTangle.plant_subcubic_in_subdrawing
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.path_subdrawing
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.circuit_subdrawing
#print axioms Paper2.HighTangle.exists_plane_chart_omitting
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.plane_embedding_in_chart
#print axioms Paper2.HighTangle.some_disc_avoids_designated_faces
#print axioms Paper2.HighTangle.exists_disjoint_member_of_small_set
#print axioms Paper2.HighTangle.independent_of_outdegree_bound
#print axioms Paper2.HighTangle.retain_nonconflicting_fans
#print axioms Paper2.HighTangle.jordan_ring_contact
#print axioms Paper2.HighTangle.paths_in_disc_nonalternating
#print axioms Paper2.HighTangle.exterior_disc_crossing
#print axioms Paper2.HighTangle.trim_between_vertex_sets
#print axioms Paper2.HighTangle.rim_arc_avoiding_exterior_connection
#print axioms Paper2.HighTangle.splice_star_bypass
#print axioms Paper2.HighTangle.local_bypass_from_exterior_return
#print axioms Paper2.HighTangle.split_path_contact
#print axioms Paper2.HighTangle.marked_ladder_of_rim_blocks
#print axioms Paper2.HighTangle.spliced_rim_blocks
#print axioms Paper2.HighTangle.ladder_of_disjoint_bypasses
#print axioms Paper2.HighTangle.ShortClosedStar.card_le
#print axioms Paper2.HighTangle.many_fans
#print axioms Paper2.HighTangle.small_contact_blocks_do_not_separate
#print axioms Paper2.HighTangle.minDegree_of_connected
#print axioms Paper2.HighTangle.nonplanar_after_removing_three_edges
#print axioms Paper2.HighTangle.receiver_cosmopolitan_count
#print axioms Paper2.HighTangle.k7_minor_of_labelled_k6
#print axioms Paper2.HighTangle.k7_minor_of_wheel_and_cross
#print axioms Paper2.HighTangle.circle_match_ordered
#print axioms Paper2.HighTangle.extend_disc_boundary_homeo
#print axioms Paper2.HighTangle.chart_of_registered_boundary
#print axioms Paper2.HighTangle.disc_match_registered_boundaries
#print axioms Paper2.HighTangle.plane_taper_preserves_alternation
#print axioms Paper2.HighTangle.chain_of_between
#print axioms Paper2.HighTangle.cycle_crossing_is_invariant
#print axioms Paper2.HighTangle.orient_finite_rim_from_registration
#print axioms Paper2.HighTangle.tapered_disc_along_tails
#print axioms Paper2.HighTangle.tapered_disc_around_star
#print axioms Paper2.HighTangle.tapered_disc_in_star_side
#print axioms Paper2.HighTangle.plane_tapered_disc_at_hub
#print axioms Paper2.HighTangle.planar_of_registered_bridge
#print axioms Paper2.HighTangle.planar_of_replaced_bridge
#print axioms Paper2.HighTangle.annular_cross_of_disc_bridge
#print axioms Paper2.HighTangle.jordan_circle_chart
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.edge_label
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.labelled_walk
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.path_of_subdrawing
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.cycle_of_subdrawing
#print axioms Paper2.HighTangle.reroute_labelled_annulus
#print axioms Paper2.HighTangle.disc_drawing_of_planar_hub
#print axioms Paper2.HighTangle.receiver_disc_bound_of_planar_hub
#print axioms Paper2.HighTangle.receiver_protected_region_bound
#print axioms Paper2.HighTangle.minimal_annular_cut_sees_exterior
#print axioms Paper2.HighTangle.exists_small_minimal_annular_cut
#print axioms Paper2.HighTangle.disjoint_paths_of_protected_receiver
#print axioms Paper2.HighTangle.vertex_tangle_distance
#print axioms Paper2.HighTangle.sphereSpace_isSphere
#print axioms Paper2.HighTangle.sphereSpace_isClosedSurface
#print axioms Paper2.HighTangle.SphericalCut.exists_tangle_metric
#print axioms Paper2.HighTangle.templateEdgeIndex_pair
#print axioms Paper2.HighTangle.TemplateSubdivision.replacement_isPath
#print axioms Paper2.HighTangle.TemplateSubdivision.branch_mem_liftWalk
#print axioms Paper2.HighTangle.TemplateSubdivision.liftWalk_isPath
#print axioms Paper2.HighTangle.TemplateSubdivision.liftWalk_isCycle
#print axioms Paper2.HighTangle.wall_row_path
#print axioms Paper2.HighTangle.wall_row_detour
#print axioms Paper2.HighTangle.wall_strip_path
#print axioms Paper2.HighTangle.wall_rectangle_cycle
#print axioms Paper2.HighTangle.wall_nested_rectangle_cycles
#print axioms Paper2.HighTangle.wall_alternating_top_detours
#print axioms Paper2.HighTangle.wall_translate_embedding
#print axioms Paper2.HighTangle.plane_surjective_arc_collapse
#print axioms Paper2.HighTangle.planar_edge_quotient_transport
#print axioms Paper2.HighTangle.planar_connected_quotient_transport
#print axioms Paper2.HighTangle.planar_minor_transport
#print axioms Paper2.HighTangle.face_carried_by_plane_quotient
#print axioms Paper2.HighTangle.sides_preserved_by_plane_quotient
#print axioms Paper2.HighTangle.PlaneMinor.drawn_subset_image
#print axioms Paper2.HighTangle.PlaneMinor.carries_face
#print axioms Paper2.HighTangle.face_at_deleted_vertex
#print axioms Paper2.HighTangle.PlaneMinor.cover_faces_at_deleted_vertices
#print axioms Paper2.HighTangle.face_of_cycle_side_without_incident_edge
#print axioms Paper2.HighTangle.PlaneMinor.lifts_literal_facial_cycle
#print axioms Paper2.HighTangle.four_attachment_class_le
#print axioms Paper2.HighTangle.discarded_component_contact_bound
#print axioms Paper2.HighTangle.AnchoredTorso.exists_two_labelled_fan
#print axioms Paper2.HighTangle.torso_euler_curvature_lower
#print axioms Paper2.HighTangle.exists_unpaid_degree_five_of_euler_bounds
#print axioms Paper2.HighTangle.plane_edge_leaves_cycle_at_vertex
#print axioms Paper2.HighTangle.plane_cycle_boundary_guard
#print axioms Paper2.HighTangle.annular_region_in_bridge
#print axioms Paper2.HighTangle.componentVertices_subset_of_guard
#print axioms Paper2.HighTangle.annular_bridge_component
#print axioms Paper2.HighTangle.annular_cross_of_separating_rings
#print axioms Paper2.HighTangle.annular_cross_of_drawn_rings
#print axioms Paper2.HighTangle.WallRectangle.alternating_feet
#print axioms Paper2.HighTangle.exists_wall_enclosure_layout
#print axioms Paper2.HighTangle.TemplateSubdivision.liftWalk_append
#print axioms Paper2.HighTangle.TemplateSubdivision.getVert_liftWalk
#print axioms Paper2.HighTangle.TemplateSubdivision.liftWalk_prefix_strict
#print axioms Paper2.HighTangle.TemplateSubdivision.liftWalk_prefix_lt_length
#print axioms Paper2.HighTangle.plant_wall_in_subdrawing
#print axioms Paper2.HighTangle.face_edge_incidence_upper
#print axioms Paper2.HighTangle.pairs_cross_on_arc_union
#print axioms Paper2.HighTangle.circuit_eq_union_edgeClosures
#print axioms Paper2.HighTangle.SphericalCut.some_unlabelled_circuit_copy
#print axioms Paper2.HighTangle.SphericalCut.some_unlabelled_enclosure
#print axioms Paper2.HighTangle.TemplateSubdivision.edgeDisjoint_liftWalks
#print axioms Paper2.HighTangle.TemplateSubdivision.inter_liftWalks
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.walk_trace_inter
#print axioms Paper2.HighTangle.TemplateSubdivision.drawn_liftWalks_inter
#print axioms Paper2.HighTangle.receiver_not_planar_after_triangle_deletion
#print axioms Paper2.HighTangle.acyclic_no_triangle_model
#print axioms Paper2.HighTangle.at_most_two_forest_bags
#print axioms Paper2.HighTangle.receiver_at_least_eight_ports
#print axioms Paper2.HighTangle.k7_minor_of_labelled_receiver
#print axioms Paper2.HighTangle.wall_row_path_ordered
#print axioms Paper2.HighTangle.wall_rectangle_cycle_ordered
#print axioms Paper2.HighTangle.wall_box_connected
#print axioms Paper2.HighTangle.WallRectangle.interior_connected
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.walk_append
#print axioms Paper2.HighTangle.TemplateSubdivision.connected_trace_avoiding
#print axioms Paper2.HighTangle.WallRectangle.above_connected
#print axioms Paper2.HighTangle.WallRectangle.to_top_row
#print axioms Paper2.HighTangle.disjoint_from_disc_of_exterior_connection
#print axioms Paper2.HighTangle.sphere_drawing_of_plane_embedding
#print axioms Paper2.HighTangle.spherical_face_system_of_plane_embedding
#print axioms Paper2.HighTangle.star_closure_of_deleted_face
#print axioms Paper2.HighTangle.star_disc_of_deleted_facial_cycle
#print axioms Paper2.HighTangle.TemplateSubdivision.vertex_mem_routedBag
#print axioms Paper2.HighTangle.TemplateSubdivision.routedBag_subset_support
#print axioms Paper2.HighTangle.wheelForkLeaf_injective
#print axioms Paper2.HighTangle.wheelForkFoot_injective
#print axioms Paper2.HighTangle.wheelForkTemplate_degrees
#print axioms Paper2.HighTangle.TemplateSubdivision.wheelFork_bags
#print axioms Paper2.HighTangle.plane_face_cycles_of_three_connected
#print axioms Paper2.HighTangle.k7_minor_of_clean_wheelFork
#print axioms Paper2.HighTangle.plane_face_cycles_of_spherical_face_system
#print axioms Paper2.HighTangle.TemplateSubdivision.drawnWalk_mem_of_mem_support
#print axioms Paper2.HighTangle.TemplateSubdivision.drawn_cycle_alternates
#print axioms Paper2.HighTangle.move_receiver_port
#print axioms Paper2.HighTangle.planar_of_drawn_wheelFork
#print axioms Paper2.HighTangle.TemplateSubdivision.drawnWalk_connected
#print axioms Paper2.HighTangle.WallRectangle.drawn_enclosure
#print axioms Paper2.HighTangle.WallRectangle.Enclosure.nested
#print axioms Paper2.HighTangle.WallRectangle.Enclosure.disjoint
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.subwall_inside
#print axioms Paper2.HighTangle.SphericalCut.plant_clean_wall_system
#print axioms Paper2.HighTangle.SphericalCut.clean_wall_system_or_two_apex
#print axioms Paper2.HighTangle.ShortClosedStar.connected
#print axioms Paper2.HighTangle.ShortClosedStar.avoids_buffers
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.exists_faces_of_two_connected
#print axioms Paper2.HighTangle.SphericalCut.connected_core_component
#print axioms Paper2.HighTangle.cycle_edges_of_walk
#print axioms Paper2.HighTangle.plane_face_cycles_of_two_connected
#print axioms Paper2.HighTangle.star_disc_of_three_connected
#print axioms Paper2.HighTangle.line_subset_cycleImage_iff_edge_mem_walk
#print axioms Paper2.HighTangle.pt_mem_cycleImage_iff
#print axioms Paper2.HighTangle.exists_cycle_through_edge
#print axioms Paper2.HighTangle.short_closed_star_of_three_connected
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.guard_grid_minor
#print axioms Paper2.HighTangle.SphericalCut.core_isSubdrawing
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.no_adj_across_frontier
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.guard_avoiding
#print axioms Paper2.HighTangle.exists_union_subdrawing
#print axioms Paper2.HighTangle.Fan.trim_at_boundary
#print axioms Paper2.HighTangle.annulus_on_paths_and_rings
#print axioms Paper2.HighTangle.exists_quotient_by_disjoint_blocks
#print axioms Paper2.HighTangle.project_quotient_cycle
#print axioms Paper2.HighTangle.project_path_with_singleton_interiors
#print axioms Paper2.HighTangle.fan_feet_are_nonalternating
#print axioms Paper2.HighTangle.ladder_of_nonalternating_fan_intervals
#print axioms Paper2.HighTangle.ladder_of_fan_routings
#print axioms Paper2.HighTangle.planar_of_fan_routings_in_quotient
#print axioms Paper2.HighTangle.cycle_image_rotate_walk
#print axioms Paper2.HighTangle.cycle_walk_of_list
#print axioms Paper2.HighTangle.path_exterior_of_star_cavity
#print axioms Paper2.HighTangle.neighbor_on_star_cavity_rim
#print axioms Paper2.HighTangle.Fan.bypass_of_star_cavity
#print axioms Paper2.HighTangle.star_disc_with_cavity_of_deleted_facial_cycle
#print axioms Paper2.HighTangle.star_disc_with_cavity_of_three_connected
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.path_of_subdrawing_with_edges
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.edgePoint_injOn
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.common_path_of_drawn_intersection
#print axioms Paper2.HighTangle.receiver_hits_every_bag
#print axioms Paper2.HighTangle.k7_minor_of_assembled_receiver
#print axioms Paper2.HighTangle.protected_disc_has_annular_paths
#print axioms Paper2.HighTangle.link_through_receiver_guards
#print axioms Paper2.HighTangle.receiverExteriorSociety_isKConnected
#print axioms Paper2.HighTangle.connected_liftSet
#print axioms Paper2.HighTangle.PlaneMinor.cover_faces_with_deleted_points
#print axioms Paper2.HighTangle.PlaneMinor.protects_literal_cycle
#print axioms Paper2.HighTangle.PlaneMinor.lifts_literal_facial_cycle_bounded
#print axioms Paper2.HighTangle.pack_fans_uniform
#print axioms Paper2.HighTangle.pack_fans_same_label_uniform
#print axioms Paper2.HighTangle.many_fans_uniform
#print axioms Paper2.HighTangle.rooted_plane_face_cycles_and_degree
#print axioms Paper2.HighTangle.short_closed_star_with_cavity_of_three_connected
#print axioms Paper2.HighTangle.exists_anchored_torso_of_shore_selection
#print axioms Paper2.HighTangle.HasBrambleOn.le_ncard
#print axioms Paper2.HighTangle.HasBrambleOn.map_induced
#print axioms Paper2.HighTangle.HasBrambleOn.component_after_deletion
#print axioms Paper2.HighTangle.connected_restrict_to_completed_shore
#print axioms Paper2.HighTangle.HasBrambleOn.completed_shore
#print axioms Paper2.HighTangle.exists_anchored_torso_of_bramble
#print axioms Paper2.HighTangle.bramble_on_square_grid_minor
#print axioms Paper2.HighTangle.at_least_four_apex_neighbours_bound
#print axioms Paper2.HighTangle.facial_cover_of_reserved_singleton_triples
#print axioms Paper2.HighTangle.AnchoredTorso.exists_bounded_exceptional_anchors
#print axioms Paper2.HighTangle.bounded_face_of_induced_component
#print axioms Paper2.HighTangle.lifts_short_closed_star_with_cavity
#print axioms Paper2.HighTangle.sphere_exterior_disc
#print axioms Paper2.HighTangle.exterior_nest_for_working_circles
#print axioms Paper2.HighTangle.between_vertices_of_subpath
#print axioms Paper2.HighTangle.contact_fibres_are_intervals
#print axioms Paper2.HighTangle.rebase_cycle_at_distinct_fibres
#print axioms Paper2.HighTangle.project_cycle_of_contact_paths
#print axioms Paper2.HighTangle.project_cycle_by_contact_paths
#print axioms Paper2.HighTangle.labelled_annular_arms
#print axioms Paper2.HighTangle.orient_finite_rim_with_edges
#print axioms Paper2.HighTangle.align_cycle_cut
#print axioms Paper2.HighTangle.registered_feet_of_contact_quotient
#print axioms Paper2.HighTangle.fan_ladder_routing_of_arms
#print axioms Paper2.HighTangle.receiver_junction_free_band
#print axioms Paper2.HighTangle.receiver_collar_subdivision
#print axioms Paper2.HighTangle.receiver_comb_stripped_chains
#print axioms Paper2.HighTangle.receiver_cut_decomposition
#print axioms Paper2.HighTangle.receiver_cut_isKConnected
#print axioms Paper2.HighTangle.receiver_truncation_degree_bounds
#print axioms Paper2.HighTangle.receiver_doublecross_cut_contacts
#print axioms Paper2.HighTangle.first_drawn_disc_contact
#print axioms Paper2.HighTangle.reroute_tails_into_working_annulus
#print axioms Paper2.HighTangle.pairsCrossOn_image_iff
#print axioms Paper2.HighTangle.fan_feet_are_nonalternating_on_exterior
#print axioms Paper2.HighTangle.AnnularArm.project_rail
#print axioms Paper2.HighTangle.AnchoredTorso.exists_short_star_and_two_labelled_fan
#print axioms Paper2.HighTangle.short_star_from_clean_guard_bramble
#print axioms Paper2.HighTangle.ShortClosedStar.vertices_eq
#print axioms Paper2.HighTangle.pack_short_stars_from_guarded_grids
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.star_avoids_working_disc
#print axioms Paper2.HighTangle.SphericalCut.pack_clean_wall_fans
#print axioms Paper2.HighTangle.shared_gridlet_yields_crossed_paths
#print axioms Paper2.HighTangle.receiver_prune_intersecting_turtle_body
#print axioms Paper2.HighTangle.receiver_match_society_boundaries
#print axioms Paper2.HighTangle.drawing_of_plane_embedding_in_chart
#print axioms Paper2.HighTangle.literal_subdrawing_in_chart
#print axioms Paper2.HighTangle.receiver_overlay_polygonal_templates
#print axioms Paper2.HighTangle.receiver_for_bounded_polygonal_templates
#print axioms Paper2.HighTangle.receiver_glue_registered_presentation
#print axioms Paper2.HighTangle.receiver_glue_rural_neighborhood
#print axioms Paper2.HighTangle.receiver_excludes_rural_triangle_deletion
#print axioms Paper2.HighTangle.wheelGadget_includes_wheel
#print axioms Paper2.HighTangle.wheelGadget_degree
#print axioms Paper2.HighTangle.wheelGadget_leaf_degree
#print axioms Paper2.HighTangle.wheelGadget_ring_adj
#print axioms Paper2.HighTangle.wheelGadget_spoke_adj
#print axioms Paper2.HighTangle.wheelGadgetRing_isCycle
#print axioms Paper2.HighTangle.wheelGadgetRing_vertices
#print axioms Paper2.HighTangle.wheelPoint_injective
#print axioms Paper2.HighTangle.wheelGadgetPlane
#print axioms Paper2.HighTangle.wheelCopies_subcubic
#print axioms Paper2.HighTangle.wheelCopy_leaf_degree
#print axioms Paper2.HighTangle.wheelCopies_sphere
#print axioms Paper2.HighTangle.plant_wheel_copies
#print axioms Paper2.HighTangle.literal_plane_disc
#print axioms Paper2.HighTangle.LiteralPlaneDisc.liftWalk_isCycle
#print axioms Paper2.HighTangle.LiteralPlaneDisc.liftWalk_cycle_image
#print axioms Paper2.HighTangle.LiteralPlaneDisc.liftWalk_cycle_domains
#print axioms Paper2.HighTangle.wheelCopyRing_isCycle
#print axioms Paper2.HighTangle.drawn_wheel_enclosure
#print axioms Paper2.HighTangle.WheelEnclosure.nested
#print axioms Paper2.HighTangle.some_clean_wheel_copy
#print axioms Paper2.HighTangle.wheelRail_isPath
#print axioms Paper2.HighTangle.wheelRails_disjoint
#print axioms Paper2.HighTangle.wheelRailTail_ring_inter
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.walk_same_side_before_last
#print axioms Paper2.HighTangle.TemplateSubdivision.replacement_in_liftWalk
#print axioms Paper2.HighTangle.WheelEnclosure.planeRing_disjoint
#print axioms Paper2.HighTangle.WheelEnclosure.planeRing_domains
#print axioms Paper2.HighTangle.wheel_lifted_rails
#print axioms Paper2.HighTangle.wheel_centre_support
#print axioms Paper2.HighTangle.SphericalCut.planar_of_planted_wheel_copies
#print axioms Paper2.HighTangle.two_dispersed_apices
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.walkDrawing_map_eq
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.draw_working_rings
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.reroute_working_tails
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.register_working_rims
#print axioms Paper2.HighTangle.AnnularArm.first_prefix
#print axioms Paper2.HighTangle.quotient_of_registered_annular_arms
#print axioms Paper2.HighTangle.clean_wall_system_of_one_dispersed
#print axioms Paper2.HighTangle.receiver_planar_of_spherical_drawing
#print axioms Paper2.HighTangle.receiver_apex_of_nearly_rural_exterior
#print axioms Paper2.HighTangle.receiver_split_path_at_marks
#print axioms Paper2.HighTangle.receiver_normalize_split_turtle_neck
#print axioms Paper2.HighTangle.receiver_split_doublecross_bumps
#print axioms Paper2.HighTangle.receiver_reduce_to_nested_obstruction
#print axioms Paper2.HighTangle.plane_surjective_arc_collapse_closed
#print axioms Paper2.HighTangle.planar_edge_quotient_transport_closed
#print axioms Paper2.HighTangle.replace_registered_feet_by_representatives
#print axioms Paper2.HighTangle.ShortClosedStar.rim_subset_vertices
#print axioms Paper2.HighTangle.high_tangle_of_receiver_and_packed_fans
#print axioms Paper2.HighTangle.Fan.bypass_on_ordered_rim
#print axioms Paper2.HighTangle.walkVertices_map_eq_image
#print axioms Paper2.HighTangle.walkInterior_map_eq_image
#print axioms Paper2.HighTangle.quotient_preimage_of_whole_contact_blocks
#print axioms Paper2.HighTangle.Fan.cavity_carrier_injOn
#print axioms Paper2.HighTangle.fan_ladder_routing_of_cavity
#print axioms Paper2.HighTangle.extend_induced_contact_quotient
#print axioms Paper2.HighTangle.planar_of_registered_cavity_routings
#print axioms Paper2.HighTangle.FanLadderRouting.map_routing
#print axioms Paper2.HighTangle.sorted_fan_feet_nonalternating
#print axioms Paper2.HighTangle.planar_of_component_fan_routings
#print axioms Paper2.HighTangle.path_trace_in_chart
#print axioms Paper2.HighTangle.cycle_trace_in_chart
#print axioms Paper2.HighTangle.working_disc_in_chart
#print axioms Paper2.HighTangle.plant_marked_receiver_and_literal_collar
#print axioms Paper2.HighTangle.realize_template_in_marked_receiver
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.vertex_mem_of_subdrawing_trace
#print axioms Paper2.HighTangle.disjoint_packed_fan_tails
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.reroute_packed_fans
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.cons_trace_subset_disc
#print axioms Paper2.HighTangle.SurfaceGraphDrawing.cons_pathImage_exterior
#print axioms Paper2.HighTangle.planar_of_guarded_prefix_fans
#print axioms Paper2.HighTangle.SphericalCut.CleanWallSystem.two_apex_of_packed_fans
#print axioms Paper2.HighTangle.high_tangle_of_one_dispersed
#print axioms Paper2.HighTangle.receiver_bags_inside_guard
#print axioms Paper2.HighTangle.receiver_overlay_connected_with_slots
#print axioms Paper2.HighTangle.pullback_face_of_exact_plane_quotient
#print axioms Paper2.HighTangle.pullback_face_vertices_of_edge_quotient
#print axioms Paper2.HighTangle.exists_edge_quotient_with_exact_face_incidences
#print axioms Paper2.HighTangle.delete_edge_face_vertex_incidences
#print axioms Paper2.HighTangle.delete_facial_edge_preserves_support_incidences
#print axioms Paper2.HighTangle.delete_facial_edge_family_preserves_supports
#print axioms Paper2.HighTangle.three_connected_quotient_of_disjoint_edges
#print axioms Paper2.HighTangle.reach_neighbours_away_from_noncofacial_vertices
#print axioms Paper2.HighTangle.connected_after_deleting_noncofacial_pairs
#print axioms Paper2.HighTangle.triangle_facial_of_no_degree_three_neighbour
#print axioms Paper2.HighTangle.delete_parallel_support_representatives
#print axioms Paper2.HighTangle.rooted_four_minor_of_mixed_support_quotient
#print axioms Paper2.HighTangle.k7_minor_of_contracted_mixed_triple_supports
#print axioms Paper2.HighTangle.k7_minor_of_four_noncofacial_mixed_triple_supports
#print axioms Paper2.HighTangle.facial_cover_of_reserved_mixed_triple
#print axioms Paper2.HighTangle.union_facial_covers_for_triples
#print axioms Paper2.HighTangle.rooted_triangle_of_three_paths_and_return
#print axioms Paper2.HighTangle.rooted_triangle_of_two_connected
#print axioms Paper2.HighTangle.reserve_disjoint_mixed_supports
#print axioms Paper2.HighTangle.exists_support_label_map
#print axioms Paper2.HighTangle.two_connected_quotient_of_small_fibres
#print axioms Paper2.HighTangle.k7_minor_of_three_disjoint_four_apex_supports
#print axioms Paper2.HighTangle.transversal_of_reserved_mixed_quadruple
#print axioms Paper2.HighTangle.HasBrambleOn.mono_graph
#print axioms Paper2.HighTangle.HasBrambleOn.delete_with_order
#print axioms Paper2.HighTangle.exists_anchored_torso_retaining_treewidth_marks
#print axioms Paper2.HighTangle.AnchoredTorso.exists_bounded_exceptional_anchors_with_reservation
#print axioms Paper2.HighTangle.exists_marks_avoiding_degree_three_neighbours
#print axioms Paper2.HighTangle.connected_receiver_for_bounded_polygonal_templates
#print axioms Paper2.HighTangle.RailedAnnulus.combed_edge_on_rail
#print axioms Paper2.HighTangle.RailedAnnulus.combed_vertex_on_unique_rail
#print axioms Paper2.HighTangle.unique_inward_foot_of_rail
#print axioms Paper2.HighTangle.RailedAnnulus.combed_inward_port_bound
#print axioms Paper2.HighTangle.polygonalize_receiver_fixed_vertices
#print axioms Paper2.HighTangle.receiver_polygonal_registration_of_topological_drawing
#print axioms Paper2.HighTangle.receiver_polygonal_registration_of_ordered_disc
#print axioms Paper2.HighTangle.exists_plane_torso_with_mixed_facial_cover
#print axioms Paper2.HighTangle.k7_minor_of_nested_receiver
#print axioms Paper2.HighTangle.SphericalCut.literal_receiver_disc
#print axioms Paper2.HighTangle.draw_receiver_disc_portion
#print axioms Paper2.HighTangle.receiver_cyclic_order_in_plane
#print axioms Paper2.HighTangle.SphericalCut.receiver_cut_after_clearing
#print axioms Paper2.HighTangle.WallRectangle.receiverGateway_degree
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_cycle
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_strips
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_line_avoids_hole
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_drawing
#print axioms Paper2.HighTangle.receiver_matched_sum_drawing
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_place
#print axioms Paper2.HighTangle.receiver_truncation_union_degrees
#print axioms Paper2.HighTangle.receiver_cosmopolitan_of_capped_truncations
#print axioms Paper2.HighTangle.receiver_planar_cap
#print axioms Paper2.HighTangle.receiver_glue_registered_presentation_with_image
#print axioms Paper2.HighTangle.receiver_glue_rural_neighborhood_with_image
#print axioms Paper2.HighTangle.receiver_cap_of_planar_truncation
#print axioms Paper2.HighTangle.receiver_cosmopolitan_of_glued_disc
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_no_isolated
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_degree
#print axioms Paper2.HighTangle.WallRectangle.receiverCollar_degrees
#print axioms Paper2.HighTangle.WallRectangle.plant_receiver_shell
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_gateways
#print axioms Paper2.HighTangle.WallRectangle.receiverUpperBox_connected
#print axioms Paper2.HighTangle.WallRectangle.receiverUpperBox_avoids_ring
#print axioms Paper2.HighTangle.WallRectangle.receiverGateway_mem_upperBox
#print axioms Paper2.HighTangle.WallRectangle.receiverCatalogue_in_hole
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_detours
#print axioms Paper2.HighTangle.WallRectangle.drawn_receiverShell_enclosure
#print axioms Paper2.HighTangle.WallRectangle.receiverShell_protected_path
#print axioms Paper2.HighTangle.receiver_reduce_protected_nested_society
#print axioms Paper2.HighTangle.compress_receiver_path_family
#print axioms Paper2.HighTangle.ReceiverCompressedPieces.draw
#print axioms Paper2.HighTangle.receiver_arm_two_successive_marks
#print axioms Paper2.HighTangle.walkEdgeGraph_cons
#print axioms Paper2.HighTangle.acyclic_sup_walk_at_first
#print axioms Paper2.HighTangle.disjoint_paths_form_acyclic_graph
#print axioms Paper2.HighTangle.acyclic_sup_walk_between_separated_sides
#print axioms Paper2.HighTangle.receiver_simple_path_of_graph_path
#print axioms Paper2.HighTangle.receiver_simple_paths_of_disjoint_bumps
#print axioms Paper2.HighTangle.receiver_normalize_gridlet
#print axioms Paper2.HighTangle.receiver_reverse_doublecross_connector
#print axioms Paper2.HighTangle.receiver_clockwise_doublecross_contacts
#print axioms Paper2.HighTangle.leaves_of_disjoint_path_component
#print axioms Paper2.HighTangle.receiver_disjoint_bumps_form_forest
#print axioms Paper2.HighTangle.receiver_clockwise_doublecross_is_forest
#print axioms Paper2.HighTangle.receiver_turtle_body_disjoint_or_fork
#print axioms Paper2.HighTangle.boundary_count_le_reachable_leaves
#print axioms Paper2.HighTangle.retained_wall_region_connected
#print axioms Paper2.HighTangle.WallRectangle.retainedUpperBox_connected
#print axioms Paper2.HighTangle.WallRectangle.retained_wall_detours
#print axioms Paper2.HighTangle.WallRectangle.drawn_retained_wall_enclosure
#print axioms Paper2.HighTangle.trace_inside_guard
#print axioms Paper2.HighTangle.receiver_vertical_matching_drawing
#print axioms Paper2.HighTangle.TemplateSubdivision.restrict_replacement_of_strictMono
#print axioms Paper2.HighTangle.TemplateSubdivision.restrict_liftWalk_of_strictMono
#print axioms Paper2.HighTangle.TemplateSubdivision.restrict_support_subset
#print axioms Paper2.HighTangle.TemplateSubdivision.liftWalk_support_subset
#print axioms Paper2.HighTangle.receiverMultiShell_drawing
#print axioms Paper2.HighTangle.receiverMulti_column_injective
#print axioms Paper2.HighTangle.retained_wall_enclosure
#print axioms Paper2.HighTangle.RetainedWallEnclosure.disjoint
#print axioms Paper2.HighTangle.RetainedWallEnclosure.nested
#print axioms Paper2.HighTangle.some_clean_retained_wall_copy
#print axioms Paper2.HighTangle.exists_receiver_multihole_layout
#print axioms Paper2.HighTangle.receiver_many_clean_working_discs
#print axioms Paper2.HighTangle.receiverCopies_drawing
#print axioms Paper2.HighTangle.receiver_catalogue_at_translated_holes
#print axioms Paper2.HighTangle.receiverMultiShell_nonisolated
#print axioms Paper2.HighTangle.receiverMultiShell_degree
#print axioms Paper2.HighTangle.receiverMultiGateway_degree
#print axioms Paper2.HighTangle.receiver_matched_leaves_degrees
#print axioms Paper2.HighTangle.plant_receiver_many_shells
#print axioms Paper2.HighTangle.receiver_many_shell_placement
#print axioms Paper2.HighTangle.RetainedWallEnclosure.lift_protected_row
#print axioms Paper2.HighTangle.retained_wall_confines_planted_receiver
#print axioms Paper2.HighTangle.receiver_grid_row
#print axioms Paper2.HighTangle.receiver_grid_column
#print axioms Paper2.HighTangle.receiver_grid_rectangle
#print axioms Paper2.HighTangle.receiver_cylinder_grid_paths
#print axioms Paper2.HighTangle.receiver_cylinder_toe_on_rim
#print axioms Paper2.HighTangle.receiver_cylinder_plane_drawing
#print axioms Paper2.HighTangle.receiver_cylinder_toe_alternation
#print axioms Paper2.HighTangle.receiver_cylinder_place_in_disc
#print axioms Paper2.HighTangle.receiver_cylinder_ring_is_disc
#print axioms Paper2.HighTangle.receiver_cylinder_ring_disc_nested
#print axioms Paper2.HighTangle.receiver_grid_ring_disc_boundary

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [
      ``Paper2.HighTangle.indexed_path_segment,
      ``Paper2.HighTangle.singular_linkage_no_return,
      ``Paper2.HighTangle.path_start_mem,
      ``Paper2.HighTangle.trim_annulus_initial_boundary,
      ``Paper2.HighTangle.trim_both_annulus_boundaries,
      ``Paper2.HighTangle.uncross_annulus_at_prescribed_gates,
      ``Paper2.HighTangle.path_meets_at_start,
      ``Paper2.HighTangle.append_drawn_paths,
      ``Paper2.HighTangle.restore_annulus_prefixes,
      ``Paper2.HighTangle.reroute_annulus_from_clean_prefixes,
      ``Paper2.HighTangle.lift_quotient_linkage,
      ``Paper2.HighTangle.singular_of_minimum_quotient_linkage,
      ``Paper2.HighTangle.project_quotient_walk,
      ``Paper2.HighTangle.quotient_image_connected,
      ``Paper2.HighTangle.quotient_linkage_no_return,
      ``Paper2.HighTangle.linkage_subgraph_component_interval,
      ``Paper2.HighTangle.minimum_annular_linkage_no_return,
      ``Paper2.HighTangle.exists_annular_linkage_without_return,
      ``Paper2.HighTangle.nested_annulus_rerouting,
      ``Paper2.HighTangle.annulus,
      ``Paper2.HighTangle.extract_annular_rungs,
      ``Paper2.HighTangle.annular_rungs_preserve_alternation,
      ``Paper2.HighTangle.registered_annular_rungs,
      ``Paper2.HighTangle.rotate_cycle_at_index,
      ``Paper2.HighTangle.cycle_list_get,
      ``Paper2.HighTangle.cycle_list_of_walk,
      ``Paper2.HighTangle.crossing_at_first_vertex_between,
      ``Paper2.HighTangle.order_of_registered_rim_feet,
      ``Paper2.HighTangle.orient_registered_rim,
      ``Paper2.HighTangle.orient_cycle_from_annular_registration,
      ``Paper2.HighTangle.ladder_of_overlapping_fan_intervals,
      ``Paper2.HighTangle.ladder_of_separated_fan_intervals,
      ``Paper2.HighTangle.ladder_of_registered_fan_routings,
      ``Paper2.HighTangle.planar_of_registered_fan_routings,
      ``Paper2.HighTangle.marked_model_of_ladder_subdivision,
      ``Paper2.HighTangle.MarkedLadderModel.pull_back_quotient,
      ``Paper2.HighTangle.planar_of_ladder_in_quotient,
      ``Paper2.HighTangle.retain_disjoint_fan_routings,
      ``Paper2.HighTangle.linkable_insert,
      ``Paper2.HighTangle.linkable_extend,
      ``Paper2.HighTangle.linkable_iff_sourceLinkage,
      ``Paper2.HighTangle.Linkable.mono,
      ``Paper2.HighTangle.linkable_add_block,
      ``Paper2.HighTangle.pack_fans,
      ``Paper2.HighTangle.pack_fans_same_label,
      ``Paper2.HighTangle.annular_grid_bag_lower_bound,
      ``Paper2.HighTangle.SourceLinkage.ncard_edges_add,
      ``Paper2.HighTangle.singular_of_spanning_minimum_edge_union,
      ``Paper2.HighTangle.no_extra_traversals_of_singular_linkage,
      ``Paper2.HighTangle.torso_euler_curvature,
      ``Paper2.HighTangle.grid_credit_lower_bound,
      ``Paper2.HighTangle.exists_unpaid_degree_five,
      ``Paper2.HighTangle.choose_dispersed_roots,
      ``Paper2.HighTangle.plant_from_dispersed_supplies,
      ``Paper2.HighTangle.IsNestedSociety.mono,
      ``Paper2.HighTangle.cover_of_no_dispersed_set,
      ``Paper2.HighTangle.intervals_disjoint_or_overlap,
      ``Paper2.HighTangle.nesting_of_nonalternating,
      ``Paper2.HighTangle.planar_of_ladder_centres,
      ``Paper2.HighTangle.MarkedLadderModel.lift,
      ``Paper2.HighTangle.planar_of_marked_ladder_model,
      ``Paper2.HighTangle.append_isPath,
      ``Paper2.HighTangle.cons_isPath,
      ``Paper2.HighTangle.paths_from_three_attachments,
      ``Paper2.HighTangle.subcubic_subdivision_with_leaf_roots,
      ``Paper2.HighTangle.plant_subcubic_from_dispersed_supplies,
      ``Paper2.HighTangle.clique_minor_of_common_contacts,
      ``Paper2.HighTangle.k7_minor_of_five_common_contacts,
      ``Paper2.HighTangle.boundary_exceptional_card,
      ``Paper2.HighTangle.count_low_contacts,
      ``Paper2.HighTangle.le_thresholdMajorant,
      ``Paper2.HighTangle.thresholdMajorant_mono,
      ``Paper2.HighTangle.thresholdMajorant_pos,
      ``Paper2.HighTangle.highTangle_of_spherical_arrangements,
      ``Paper2.HighTangle.spherical_cut_of_high_tangle,
      ``Paper2.HighTangle.k7_minor_of_marked_cycle,
      ``Paper2.HighTangle.cycle_vertex_inj,
      ``Paper2.HighTangle.cycle_arcs,
      ``Paper2.HighTangle.ladder_of_ordered_rims,
      ``Paper2.HighTangle.indexed_cycle_arc,
      ``Paper2.HighTangle.order_disjoint_intervals,
      ``Paper2.HighTangle.order_nested_intervals,
      ``Paper2.HighTangle.ladder_of_nested_intervals,
      ``Paper2.HighTangle.close_rim_across_annulus,
      ``Paper2.HighTangle.cycles_from_detour,
      ``Paper2.HighTangle.detour_across_marked_cut,
      ``Paper2.HighTangle.exists_marked_cycle_omitting_three,
      ``Paper2.HighTangle.proper_length_of_three,
      ``Paper2.HighTangle.join_isCycle,
      ``Paper2.HighTangle.cycle_support,
      ``Paper2.HighTangle.exists_cycle_of_three_inseparable,
      ``Paper2.HighTangle.k7_minor_of_inseparable_marks,
      ``Paper2.HighTangle.threeInseparable_delete_four,
      ``Paper2.HighTangle.four_common_neighbours_le,
      ``Paper2.HighTangle.small_contact_blocks_do_not_separate_relative,
      ``Paper2.HighTangle.componentVertices_connected,
      ``Paper2.HighTangle.componentVertices_disjoint,
      ``Paper2.HighTangle.componentVertices_boundary_subset,
      ``Paper2.HighTangle.low_contact_components,
      ``Paper2.HighTangle.large_attachment_class_le,
      ``Paper2.HighTangle.low_contact_of_four_attachment_bound,
      ``Paper2.HighTangle.four_fan_of_internal_connectivity,
      ``Paper2.HighTangle.lift_fan_at_anchor,
      ``Paper2.HighTangle.facial_cover_of_reserved_triple,
      ``Paper2.HighTangle.reserve_singleton_triples,
      ``Paper2.HighTangle.reachable_within_intact_guard,
      ``Paper2.HighTangle.guarded_marks_avoid_three_vertices,
      ``Paper2.HighTangle.rooted_triangle_of_fan_and_return,
      ``Paper2.HighTangle.rooted_triangle_of_three_cut_shore,
      ``Paper2.HighTangle.anchored_minor_of_clique_completion,
      ``Paper2.HighTangle.anchored_three_cut_completion,
      ``Paper2.HighTangle.marks_inseparable_in_clique_completion,
      ``Paper2.HighTangle.boundary_large_of_disjoint,
      ``Paper2.HighTangle.anchored_small_cut_completion,
      ``Paper2.HighTangle.anchored_two_cut_completion,
      ``Paper2.HighTangle.small_boundary_of_successive_completions,
      ``Paper2.HighTangle.marks_inseparable_of_guarded_region,
      ``Paper2.HighTangle.exists_anchored_torso_of_inseparable_marks,
      ``Paper2.HighTangle.AnchoredTorso.singleton_of_retained_neighbours,
      ``Paper2.HighTangle.AnchoredTorso.neighbourhood_of_retained_neighbours,
      ``Paper2.HighTangle.boundary_meets_connected_set,
      ``Paper2.HighTangle.pocket_misses_some_ring,
      ``Paper2.HighTangle.pocket_meets_inner_rim,
      ``Paper2.HighTangle.pocketCompletion_reachable,
      ``Paper2.HighTangle.pocketCompletion_connected,
      ``Paper2.HighTangle.pocketCompletion_adj_protected,
      ``Paper2.HighTangle.connected_pockets_of_no_cross,
      ``Paper2.HighTangle.pocket_confined_inside_fourth_ring,
      ``Paper2.HighTangle.annular_completion_of_no_cross,
      ``Paper2.HighTangle.shared_boundary_alternation,
      ``Paper2.HighTangle.plane_arc_collapse,
      ``Paper2.HighTangle.planar_edge_quotient,
      ``Paper2.HighTangle.planar_connected_quotient,
      ``Paper2.HighTangle.planar_of_minor_model,
      ``Paper2.HighTangle.disc_match_ordered,
      ``Paper2.HighTangle.planar_of_ordered_disc_placement,
      ``Paper2.HighTangle.connected_bridge_after_disc_deletion,
      ``Paper2.HighTangle.bridge_hub_minor_of_completion,
      ``Paper2.HighTangle.annular_no_cross_bridge_hub,
      ``Paper2.HighTangle.planar_of_aligned_drawings,
      ``Paper2.HighTangle.plane_drawing_image,
      ``Paper2.HighTangle.pocketCompletion_boundary_of_enclosing_set,
      ``Paper2.HighTangle.clear_bounded_diameter_groups,
      ``Paper2.HighTangle.clear_nondispersed_vertices,
      ``Paper2.HighTangle.carry_designated_faces,
      ``Paper2.HighTangle.carry_designated_faces_cover,
      ``Paper2.HighTangle.clear_nondispersed_and_track,
      ``Paper2.HighTangle.SphericalCut.disc_portion_after_clearing,
      ``Paper2.HighTangle.SphericalCut.some_unlabelled_copy,
      ``Paper2.HighTangle.SphericalCut.clear_major_apices,
      ``Paper2.HighTangle.enclosing_disc_of_alternating_paths,
      ``Paper2.HighTangle.disjoint_discs_of_distinct_exteriors,
      ``Paper2.HighTangle.SurfaceGraphDrawing.restrictDrawing,
      ``Paper2.HighTangle.plant_subcubic_in_subdrawing,
      ``Paper2.HighTangle.SurfaceGraphDrawing.path_subdrawing,
      ``Paper2.HighTangle.SurfaceGraphDrawing.circuit_subdrawing,
      ``Paper2.HighTangle.exists_plane_chart_omitting,
      ``Paper2.HighTangle.SurfaceGraphDrawing.plane_embedding_in_chart,
      ``Paper2.HighTangle.some_disc_avoids_designated_faces,
      ``Paper2.HighTangle.exists_disjoint_member_of_small_set,
      ``Paper2.HighTangle.independent_of_outdegree_bound,
      ``Paper2.HighTangle.retain_nonconflicting_fans,
      ``Paper2.HighTangle.jordan_ring_contact,
      ``Paper2.HighTangle.paths_in_disc_nonalternating,
      ``Paper2.HighTangle.exterior_disc_crossing,
      ``Paper2.HighTangle.trim_between_vertex_sets,
      ``Paper2.HighTangle.rim_arc_avoiding_exterior_connection,
      ``Paper2.HighTangle.splice_star_bypass,
      ``Paper2.HighTangle.local_bypass_from_exterior_return,
      ``Paper2.HighTangle.split_path_contact,
      ``Paper2.HighTangle.marked_ladder_of_rim_blocks,
      ``Paper2.HighTangle.spliced_rim_blocks,
      ``Paper2.HighTangle.ladder_of_disjoint_bypasses,
      ``Paper2.HighTangle.ShortClosedStar.card_le,
      ``Paper2.HighTangle.many_fans,
      ``Paper2.HighTangle.small_contact_blocks_do_not_separate,
      ``Paper2.HighTangle.minDegree_of_connected,
      ``Paper2.HighTangle.nonplanar_after_removing_three_edges,
      ``Paper2.HighTangle.receiver_cosmopolitan_count,
      ``Paper2.HighTangle.k7_minor_of_labelled_k6,
      ``Paper2.HighTangle.k7_minor_of_wheel_and_cross,
      ``Paper2.HighTangle.circle_match_ordered,
      ``Paper2.HighTangle.extend_disc_boundary_homeo,
      ``Paper2.HighTangle.chart_of_registered_boundary,
      ``Paper2.HighTangle.disc_match_registered_boundaries,
      ``Paper2.HighTangle.plane_taper_preserves_alternation,
      ``Paper2.HighTangle.chain_of_between,
      ``Paper2.HighTangle.cycle_crossing_is_invariant,
      ``Paper2.HighTangle.orient_finite_rim_from_registration,
      ``Paper2.HighTangle.tapered_disc_along_tails,
      ``Paper2.HighTangle.tapered_disc_around_star,
      ``Paper2.HighTangle.tapered_disc_in_star_side,
      ``Paper2.HighTangle.plane_tapered_disc_at_hub,
      ``Paper2.HighTangle.planar_of_registered_bridge,
      ``Paper2.HighTangle.planar_of_replaced_bridge,
      ``Paper2.HighTangle.annular_cross_of_disc_bridge,
      ``Paper2.HighTangle.jordan_circle_chart,
      ``Paper2.HighTangle.SurfaceGraphDrawing.edge_label,
      ``Paper2.HighTangle.SurfaceGraphDrawing.labelled_walk,
      ``Paper2.HighTangle.SurfaceGraphDrawing.path_of_subdrawing,
      ``Paper2.HighTangle.SurfaceGraphDrawing.cycle_of_subdrawing,
      ``Paper2.HighTangle.reroute_labelled_annulus,
      ``Paper2.HighTangle.disc_drawing_of_planar_hub,
      ``Paper2.HighTangle.receiver_disc_bound_of_planar_hub,
      ``Paper2.HighTangle.receiver_protected_region_bound,
      ``Paper2.HighTangle.minimal_annular_cut_sees_exterior,
      ``Paper2.HighTangle.exists_small_minimal_annular_cut,
      ``Paper2.HighTangle.disjoint_paths_of_protected_receiver,
      ``Paper2.HighTangle.vertex_tangle_distance,
      ``Paper2.HighTangle.sphereSpace_isSphere,
      ``Paper2.HighTangle.sphereSpace_isClosedSurface,
      ``Paper2.HighTangle.SphericalCut.exists_tangle_metric,
      ``Paper2.HighTangle.templateEdgeIndex_pair,
      ``Paper2.HighTangle.TemplateSubdivision.replacement_isPath,
      ``Paper2.HighTangle.TemplateSubdivision.branch_mem_liftWalk,
      ``Paper2.HighTangle.TemplateSubdivision.liftWalk_isPath,
      ``Paper2.HighTangle.TemplateSubdivision.liftWalk_isCycle,
      ``Paper2.HighTangle.wall_row_path,
      ``Paper2.HighTangle.wall_row_detour,
      ``Paper2.HighTangle.wall_strip_path,
      ``Paper2.HighTangle.wall_rectangle_cycle,
      ``Paper2.HighTangle.wall_nested_rectangle_cycles,
      ``Paper2.HighTangle.wall_alternating_top_detours,
      ``Paper2.HighTangle.wall_translate_embedding,
      ``Paper2.HighTangle.plane_surjective_arc_collapse,
      ``Paper2.HighTangle.planar_edge_quotient_transport,
      ``Paper2.HighTangle.planar_connected_quotient_transport,
      ``Paper2.HighTangle.planar_minor_transport,
      ``Paper2.HighTangle.face_carried_by_plane_quotient,
      ``Paper2.HighTangle.sides_preserved_by_plane_quotient,
      ``Paper2.HighTangle.PlaneMinor.drawn_subset_image,
      ``Paper2.HighTangle.PlaneMinor.carries_face,
      ``Paper2.HighTangle.face_at_deleted_vertex,
      ``Paper2.HighTangle.PlaneMinor.cover_faces_at_deleted_vertices,
      ``Paper2.HighTangle.face_of_cycle_side_without_incident_edge,
      ``Paper2.HighTangle.PlaneMinor.lifts_literal_facial_cycle,
      ``Paper2.HighTangle.four_attachment_class_le,
      ``Paper2.HighTangle.discarded_component_contact_bound,
      ``Paper2.HighTangle.AnchoredTorso.exists_two_labelled_fan,
      ``Paper2.HighTangle.torso_euler_curvature_lower,
      ``Paper2.HighTangle.exists_unpaid_degree_five_of_euler_bounds,
      ``Paper2.HighTangle.plane_edge_leaves_cycle_at_vertex,
      ``Paper2.HighTangle.plane_cycle_boundary_guard,
      ``Paper2.HighTangle.annular_region_in_bridge,
      ``Paper2.HighTangle.componentVertices_subset_of_guard,
      ``Paper2.HighTangle.annular_bridge_component,
      ``Paper2.HighTangle.annular_cross_of_separating_rings,
      ``Paper2.HighTangle.annular_cross_of_drawn_rings,
      ``Paper2.HighTangle.WallRectangle.alternating_feet,
      ``Paper2.HighTangle.exists_wall_enclosure_layout,
      ``Paper2.HighTangle.TemplateSubdivision.liftWalk_append,
      ``Paper2.HighTangle.TemplateSubdivision.getVert_liftWalk,
      ``Paper2.HighTangle.TemplateSubdivision.liftWalk_prefix_strict,
      ``Paper2.HighTangle.TemplateSubdivision.liftWalk_prefix_lt_length,
      ``Paper2.HighTangle.plant_wall_in_subdrawing,
      ``Paper2.HighTangle.face_edge_incidence_upper,
      ``Paper2.HighTangle.pairs_cross_on_arc_union,
      ``Paper2.HighTangle.circuit_eq_union_edgeClosures,
      ``Paper2.HighTangle.SphericalCut.some_unlabelled_circuit_copy,
      ``Paper2.HighTangle.SphericalCut.some_unlabelled_enclosure,
      ``Paper2.HighTangle.TemplateSubdivision.edgeDisjoint_liftWalks,
      ``Paper2.HighTangle.TemplateSubdivision.inter_liftWalks,
      ``Paper2.HighTangle.SurfaceGraphDrawing.walk_trace_inter,
      ``Paper2.HighTangle.TemplateSubdivision.drawn_liftWalks_inter,
      ``Paper2.HighTangle.receiver_not_planar_after_triangle_deletion,
      ``Paper2.HighTangle.acyclic_no_triangle_model,
      ``Paper2.HighTangle.at_most_two_forest_bags,
      ``Paper2.HighTangle.receiver_at_least_eight_ports,
      ``Paper2.HighTangle.k7_minor_of_labelled_receiver,
      ``Paper2.HighTangle.wall_row_path_ordered,
      ``Paper2.HighTangle.wall_rectangle_cycle_ordered,
      ``Paper2.HighTangle.wall_box_connected,
      ``Paper2.HighTangle.WallRectangle.interior_connected,
      ``Paper2.HighTangle.SurfaceGraphDrawing.walk_append,
      ``Paper2.HighTangle.TemplateSubdivision.connected_trace_avoiding,
      ``Paper2.HighTangle.WallRectangle.above_connected,
      ``Paper2.HighTangle.WallRectangle.to_top_row,
      ``Paper2.HighTangle.disjoint_from_disc_of_exterior_connection,
      ``Paper2.HighTangle.sphere_drawing_of_plane_embedding,
      ``Paper2.HighTangle.spherical_face_system_of_plane_embedding,
      ``Paper2.HighTangle.star_closure_of_deleted_face,
      ``Paper2.HighTangle.star_disc_of_deleted_facial_cycle,
      ``Paper2.HighTangle.TemplateSubdivision.vertex_mem_routedBag,
      ``Paper2.HighTangle.TemplateSubdivision.routedBag_subset_support,
      ``Paper2.HighTangle.wheelForkLeaf_injective,
      ``Paper2.HighTangle.wheelForkFoot_injective,
      ``Paper2.HighTangle.wheelForkTemplate_degrees,
      ``Paper2.HighTangle.TemplateSubdivision.wheelFork_bags,
      ``Paper2.HighTangle.plane_face_cycles_of_three_connected,
      ``Paper2.HighTangle.k7_minor_of_clean_wheelFork,
      ``Paper2.HighTangle.plane_face_cycles_of_spherical_face_system,
      ``Paper2.HighTangle.TemplateSubdivision.drawnWalk_mem_of_mem_support,
      ``Paper2.HighTangle.TemplateSubdivision.drawn_cycle_alternates,
      ``Paper2.HighTangle.move_receiver_port,
      ``Paper2.HighTangle.planar_of_drawn_wheelFork,
      ``Paper2.HighTangle.TemplateSubdivision.drawnWalk_connected,
      ``Paper2.HighTangle.WallRectangle.drawn_enclosure,
      ``Paper2.HighTangle.WallRectangle.Enclosure.nested,
      ``Paper2.HighTangle.WallRectangle.Enclosure.disjoint,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.subwall_inside,
      ``Paper2.HighTangle.SphericalCut.plant_clean_wall_system,
      ``Paper2.HighTangle.SphericalCut.clean_wall_system_or_two_apex,
      ``Paper2.HighTangle.ShortClosedStar.connected,
      ``Paper2.HighTangle.ShortClosedStar.avoids_buffers,
      ``Paper2.HighTangle.SurfaceGraphDrawing.exists_faces_of_two_connected,
      ``Paper2.HighTangle.SphericalCut.connected_core_component,
      ``Paper2.HighTangle.cycle_edges_of_walk,
      ``Paper2.HighTangle.plane_face_cycles_of_two_connected,
      ``Paper2.HighTangle.star_disc_of_three_connected,
      ``Paper2.HighTangle.line_subset_cycleImage_iff_edge_mem_walk,
      ``Paper2.HighTangle.pt_mem_cycleImage_iff,
      ``Paper2.HighTangle.exists_cycle_through_edge,
      ``Paper2.HighTangle.short_closed_star_of_three_connected,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.guard_grid_minor,
      ``Paper2.HighTangle.SphericalCut.core_isSubdrawing,
      ``Paper2.HighTangle.SurfaceGraphDrawing.no_adj_across_frontier,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.guard_avoiding,
      ``Paper2.HighTangle.exists_union_subdrawing,
      ``Paper2.HighTangle.Fan.trim_at_boundary,
      ``Paper2.HighTangle.annulus_on_paths_and_rings,
      ``Paper2.HighTangle.exists_quotient_by_disjoint_blocks,
      ``Paper2.HighTangle.project_quotient_cycle,
      ``Paper2.HighTangle.project_path_with_singleton_interiors,
      ``Paper2.HighTangle.fan_feet_are_nonalternating,
      ``Paper2.HighTangle.ladder_of_nonalternating_fan_intervals,
      ``Paper2.HighTangle.ladder_of_fan_routings,
      ``Paper2.HighTangle.planar_of_fan_routings_in_quotient,
      ``Paper2.HighTangle.cycle_image_rotate_walk,
      ``Paper2.HighTangle.cycle_walk_of_list,
      ``Paper2.HighTangle.path_exterior_of_star_cavity,
      ``Paper2.HighTangle.neighbor_on_star_cavity_rim,
      ``Paper2.HighTangle.Fan.bypass_of_star_cavity,
      ``Paper2.HighTangle.star_disc_with_cavity_of_deleted_facial_cycle,
      ``Paper2.HighTangle.star_disc_with_cavity_of_three_connected,
      ``Paper2.HighTangle.SurfaceGraphDrawing.path_of_subdrawing_with_edges,
      ``Paper2.HighTangle.SurfaceGraphDrawing.edgePoint_injOn,
      ``Paper2.HighTangle.SurfaceGraphDrawing.common_path_of_drawn_intersection,
      ``Paper2.HighTangle.receiver_hits_every_bag,
      ``Paper2.HighTangle.k7_minor_of_assembled_receiver,
      ``Paper2.HighTangle.protected_disc_has_annular_paths,
      ``Paper2.HighTangle.link_through_receiver_guards,
      ``Paper2.HighTangle.receiverExteriorSociety_isKConnected,
      ``Paper2.HighTangle.connected_liftSet,
      ``Paper2.HighTangle.PlaneMinor.cover_faces_with_deleted_points,
      ``Paper2.HighTangle.PlaneMinor.protects_literal_cycle,
      ``Paper2.HighTangle.PlaneMinor.lifts_literal_facial_cycle_bounded,
      ``Paper2.HighTangle.pack_fans_uniform,
      ``Paper2.HighTangle.pack_fans_same_label_uniform,
      ``Paper2.HighTangle.many_fans_uniform,
      ``Paper2.HighTangle.rooted_plane_face_cycles_and_degree,
      ``Paper2.HighTangle.short_closed_star_with_cavity_of_three_connected,
      ``Paper2.HighTangle.exists_anchored_torso_of_shore_selection,
      ``Paper2.HighTangle.HasBrambleOn.le_ncard,
      ``Paper2.HighTangle.HasBrambleOn.map_induced,
      ``Paper2.HighTangle.HasBrambleOn.component_after_deletion,
      ``Paper2.HighTangle.connected_restrict_to_completed_shore,
      ``Paper2.HighTangle.HasBrambleOn.completed_shore,
      ``Paper2.HighTangle.exists_anchored_torso_of_bramble,
      ``Paper2.HighTangle.bramble_on_square_grid_minor,
      ``Paper2.HighTangle.at_least_four_apex_neighbours_bound,
      ``Paper2.HighTangle.facial_cover_of_reserved_singleton_triples,
      ``Paper2.HighTangle.AnchoredTorso.exists_bounded_exceptional_anchors,
      ``Paper2.HighTangle.bounded_face_of_induced_component,
      ``Paper2.HighTangle.lifts_short_closed_star_with_cavity,
      ``Paper2.HighTangle.sphere_exterior_disc,
      ``Paper2.HighTangle.exterior_nest_for_working_circles,
      ``Paper2.HighTangle.between_vertices_of_subpath,
      ``Paper2.HighTangle.contact_fibres_are_intervals,
      ``Paper2.HighTangle.rebase_cycle_at_distinct_fibres,
      ``Paper2.HighTangle.project_cycle_of_contact_paths,
      ``Paper2.HighTangle.project_cycle_by_contact_paths,
      ``Paper2.HighTangle.labelled_annular_arms,
      ``Paper2.HighTangle.orient_finite_rim_with_edges,
      ``Paper2.HighTangle.align_cycle_cut,
      ``Paper2.HighTangle.registered_feet_of_contact_quotient,
      ``Paper2.HighTangle.fan_ladder_routing_of_arms,
      ``Paper2.HighTangle.receiver_junction_free_band,
      ``Paper2.HighTangle.receiver_collar_subdivision,
      ``Paper2.HighTangle.receiver_comb_stripped_chains,
      ``Paper2.HighTangle.receiver_cut_decomposition,
      ``Paper2.HighTangle.receiver_cut_isKConnected,
      ``Paper2.HighTangle.receiver_truncation_degree_bounds,
      ``Paper2.HighTangle.receiver_doublecross_cut_contacts,
      ``Paper2.HighTangle.first_drawn_disc_contact,
      ``Paper2.HighTangle.reroute_tails_into_working_annulus,
      ``Paper2.HighTangle.pairsCrossOn_image_iff,
      ``Paper2.HighTangle.fan_feet_are_nonalternating_on_exterior,
      ``Paper2.HighTangle.AnnularArm.project_rail,
      ``Paper2.HighTangle.AnchoredTorso.exists_short_star_and_two_labelled_fan,
      ``Paper2.HighTangle.short_star_from_clean_guard_bramble,
      ``Paper2.HighTangle.ShortClosedStar.vertices_eq,
      ``Paper2.HighTangle.pack_short_stars_from_guarded_grids,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.star_avoids_working_disc,
      ``Paper2.HighTangle.SphericalCut.pack_clean_wall_fans,
      ``Paper2.HighTangle.shared_gridlet_yields_crossed_paths,
      ``Paper2.HighTangle.receiver_prune_intersecting_turtle_body,
      ``Paper2.HighTangle.receiver_match_society_boundaries,
      ``Paper2.HighTangle.drawing_of_plane_embedding_in_chart,
      ``Paper2.HighTangle.literal_subdrawing_in_chart,
      ``Paper2.HighTangle.receiver_overlay_polygonal_templates,
      ``Paper2.HighTangle.receiver_for_bounded_polygonal_templates,
      ``Paper2.HighTangle.receiver_glue_registered_presentation,
      ``Paper2.HighTangle.receiver_glue_rural_neighborhood,
      ``Paper2.HighTangle.receiver_excludes_rural_triangle_deletion,
      ``Paper2.HighTangle.wheelGadget_includes_wheel,
      ``Paper2.HighTangle.wheelGadget_degree,
      ``Paper2.HighTangle.wheelGadget_leaf_degree,
      ``Paper2.HighTangle.wheelGadget_ring_adj,
      ``Paper2.HighTangle.wheelGadget_spoke_adj,
      ``Paper2.HighTangle.wheelGadgetRing_isCycle,
      ``Paper2.HighTangle.wheelGadgetRing_vertices,
      ``Paper2.HighTangle.wheelPoint_injective,
      ``Paper2.HighTangle.wheelGadgetPlane,
      ``Paper2.HighTangle.wheelCopies_subcubic,
      ``Paper2.HighTangle.wheelCopy_leaf_degree,
      ``Paper2.HighTangle.wheelCopies_sphere,
      ``Paper2.HighTangle.plant_wheel_copies,
      ``Paper2.HighTangle.literal_plane_disc,
      ``Paper2.HighTangle.LiteralPlaneDisc.liftWalk_isCycle,
      ``Paper2.HighTangle.LiteralPlaneDisc.liftWalk_cycle_image,
      ``Paper2.HighTangle.LiteralPlaneDisc.liftWalk_cycle_domains,
      ``Paper2.HighTangle.wheelCopyRing_isCycle,
      ``Paper2.HighTangle.drawn_wheel_enclosure,
      ``Paper2.HighTangle.WheelEnclosure.nested,
      ``Paper2.HighTangle.some_clean_wheel_copy,
      ``Paper2.HighTangle.wheelRail_isPath,
      ``Paper2.HighTangle.wheelRails_disjoint,
      ``Paper2.HighTangle.wheelRailTail_ring_inter,
      ``Paper2.HighTangle.SurfaceGraphDrawing.walk_same_side_before_last,
      ``Paper2.HighTangle.TemplateSubdivision.replacement_in_liftWalk,
      ``Paper2.HighTangle.WheelEnclosure.planeRing_disjoint,
      ``Paper2.HighTangle.WheelEnclosure.planeRing_domains,
      ``Paper2.HighTangle.wheel_lifted_rails,
      ``Paper2.HighTangle.wheel_centre_support,
      ``Paper2.HighTangle.SphericalCut.planar_of_planted_wheel_copies,
      ``Paper2.HighTangle.two_dispersed_apices,
      ``Paper2.HighTangle.SurfaceGraphDrawing.walkDrawing_map_eq,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.draw_working_rings,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.reroute_working_tails,
      ``Paper2.HighTangle.SurfaceGraphDrawing.register_working_rims,
      ``Paper2.HighTangle.AnnularArm.first_prefix,
      ``Paper2.HighTangle.quotient_of_registered_annular_arms,
      ``Paper2.HighTangle.clean_wall_system_of_one_dispersed,
      ``Paper2.HighTangle.receiver_planar_of_spherical_drawing,
      ``Paper2.HighTangle.receiver_apex_of_nearly_rural_exterior,
      ``Paper2.HighTangle.receiver_split_path_at_marks,
      ``Paper2.HighTangle.receiver_normalize_split_turtle_neck,
      ``Paper2.HighTangle.receiver_split_doublecross_bumps,
      ``Paper2.HighTangle.receiver_reduce_to_nested_obstruction,
      ``Paper2.HighTangle.plane_surjective_arc_collapse_closed,
      ``Paper2.HighTangle.planar_edge_quotient_transport_closed,
      ``Paper2.HighTangle.replace_registered_feet_by_representatives,
      ``Paper2.HighTangle.ShortClosedStar.rim_subset_vertices,
      ``Paper2.HighTangle.high_tangle_of_receiver_and_packed_fans,
      ``Paper2.HighTangle.Fan.bypass_on_ordered_rim,
      ``Paper2.HighTangle.walkVertices_map_eq_image,
      ``Paper2.HighTangle.walkInterior_map_eq_image,
      ``Paper2.HighTangle.quotient_preimage_of_whole_contact_blocks,
      ``Paper2.HighTangle.Fan.cavity_carrier_injOn,
      ``Paper2.HighTangle.fan_ladder_routing_of_cavity,
      ``Paper2.HighTangle.extend_induced_contact_quotient,
      ``Paper2.HighTangle.planar_of_registered_cavity_routings,
      ``Paper2.HighTangle.FanLadderRouting.map_routing,
      ``Paper2.HighTangle.sorted_fan_feet_nonalternating,
      ``Paper2.HighTangle.planar_of_component_fan_routings,
      ``Paper2.HighTangle.path_trace_in_chart,
      ``Paper2.HighTangle.cycle_trace_in_chart,
      ``Paper2.HighTangle.working_disc_in_chart,
      ``Paper2.HighTangle.plant_marked_receiver_and_literal_collar,
      ``Paper2.HighTangle.realize_template_in_marked_receiver,
      ``Paper2.HighTangle.SurfaceGraphDrawing.vertex_mem_of_subdrawing_trace,
      ``Paper2.HighTangle.disjoint_packed_fan_tails,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.reroute_packed_fans,
      ``Paper2.HighTangle.SurfaceGraphDrawing.cons_trace_subset_disc,
      ``Paper2.HighTangle.SurfaceGraphDrawing.cons_pathImage_exterior,
      ``Paper2.HighTangle.planar_of_guarded_prefix_fans,
      ``Paper2.HighTangle.SphericalCut.CleanWallSystem.two_apex_of_packed_fans,
      ``Paper2.HighTangle.high_tangle_of_one_dispersed,
      ``Paper2.HighTangle.receiver_bags_inside_guard,
      ``Paper2.HighTangle.receiver_overlay_connected_with_slots,
      ``Paper2.HighTangle.pullback_face_of_exact_plane_quotient,
      ``Paper2.HighTangle.pullback_face_vertices_of_edge_quotient,
      ``Paper2.HighTangle.exists_edge_quotient_with_exact_face_incidences,
      ``Paper2.HighTangle.delete_edge_face_vertex_incidences,
      ``Paper2.HighTangle.delete_facial_edge_preserves_support_incidences,
      ``Paper2.HighTangle.delete_facial_edge_family_preserves_supports,
      ``Paper2.HighTangle.three_connected_quotient_of_disjoint_edges,
      ``Paper2.HighTangle.reach_neighbours_away_from_noncofacial_vertices,
      ``Paper2.HighTangle.connected_after_deleting_noncofacial_pairs,
      ``Paper2.HighTangle.triangle_facial_of_no_degree_three_neighbour,
      ``Paper2.HighTangle.delete_parallel_support_representatives,
      ``Paper2.HighTangle.rooted_four_minor_of_mixed_support_quotient,
      ``Paper2.HighTangle.k7_minor_of_contracted_mixed_triple_supports,
      ``Paper2.HighTangle.k7_minor_of_four_noncofacial_mixed_triple_supports,
      ``Paper2.HighTangle.facial_cover_of_reserved_mixed_triple,
      ``Paper2.HighTangle.union_facial_covers_for_triples,
      ``Paper2.HighTangle.rooted_triangle_of_three_paths_and_return,
      ``Paper2.HighTangle.rooted_triangle_of_two_connected,
      ``Paper2.HighTangle.reserve_disjoint_mixed_supports,
      ``Paper2.HighTangle.exists_support_label_map,
      ``Paper2.HighTangle.two_connected_quotient_of_small_fibres,
      ``Paper2.HighTangle.k7_minor_of_three_disjoint_four_apex_supports,
      ``Paper2.HighTangle.transversal_of_reserved_mixed_quadruple,
      ``Paper2.HighTangle.HasBrambleOn.mono_graph,
      ``Paper2.HighTangle.HasBrambleOn.delete_with_order,
      ``Paper2.HighTangle.exists_anchored_torso_retaining_treewidth_marks,
      ``Paper2.HighTangle.AnchoredTorso.exists_bounded_exceptional_anchors_with_reservation,
      ``Paper2.HighTangle.exists_marks_avoiding_degree_three_neighbours,
      ``Paper2.HighTangle.connected_receiver_for_bounded_polygonal_templates,
      ``Paper2.HighTangle.RailedAnnulus.combed_edge_on_rail,
      ``Paper2.HighTangle.RailedAnnulus.combed_vertex_on_unique_rail,
      ``Paper2.HighTangle.unique_inward_foot_of_rail,
      ``Paper2.HighTangle.RailedAnnulus.combed_inward_port_bound,
      ``Paper2.HighTangle.polygonalize_receiver_fixed_vertices,
      ``Paper2.HighTangle.receiver_polygonal_registration_of_topological_drawing,
      ``Paper2.HighTangle.receiver_polygonal_registration_of_ordered_disc,
      ``Paper2.HighTangle.exists_plane_torso_with_mixed_facial_cover,
      ``Paper2.HighTangle.k7_minor_of_nested_receiver,
      ``Paper2.HighTangle.SphericalCut.literal_receiver_disc,
      ``Paper2.HighTangle.draw_receiver_disc_portion,
      ``Paper2.HighTangle.receiver_cyclic_order_in_plane,
      ``Paper2.HighTangle.SphericalCut.receiver_cut_after_clearing,
      ``Paper2.HighTangle.WallRectangle.receiverGateway_degree,
      ``Paper2.HighTangle.WallRectangle.receiverShell_cycle,
      ``Paper2.HighTangle.WallRectangle.receiverShell_strips,
      ``Paper2.HighTangle.WallRectangle.receiverShell_line_avoids_hole,
      ``Paper2.HighTangle.WallRectangle.receiverShell_drawing,
      ``Paper2.HighTangle.receiver_matched_sum_drawing,
      ``Paper2.HighTangle.WallRectangle.receiverShell_place,
      ``Paper2.HighTangle.receiver_truncation_union_degrees,
      ``Paper2.HighTangle.receiver_cosmopolitan_of_capped_truncations,
      ``Paper2.HighTangle.receiver_planar_cap,
      ``Paper2.HighTangle.receiver_glue_registered_presentation_with_image,
      ``Paper2.HighTangle.receiver_glue_rural_neighborhood_with_image,
      ``Paper2.HighTangle.receiver_cap_of_planar_truncation,
      ``Paper2.HighTangle.receiver_cosmopolitan_of_glued_disc,
      ``Paper2.HighTangle.WallRectangle.receiverShell_no_isolated,
      ``Paper2.HighTangle.WallRectangle.receiverShell_degree,
      ``Paper2.HighTangle.WallRectangle.receiverCollar_degrees,
      ``Paper2.HighTangle.WallRectangle.plant_receiver_shell,
      ``Paper2.HighTangle.WallRectangle.receiverShell_gateways,
      ``Paper2.HighTangle.WallRectangle.receiverUpperBox_connected,
      ``Paper2.HighTangle.WallRectangle.receiverUpperBox_avoids_ring,
      ``Paper2.HighTangle.WallRectangle.receiverGateway_mem_upperBox,
      ``Paper2.HighTangle.WallRectangle.receiverCatalogue_in_hole,
      ``Paper2.HighTangle.WallRectangle.receiverShell_detours,
      ``Paper2.HighTangle.WallRectangle.drawn_receiverShell_enclosure,
      ``Paper2.HighTangle.WallRectangle.receiverShell_protected_path,
      ``Paper2.HighTangle.receiver_reduce_protected_nested_society,
      ``Paper2.HighTangle.compress_receiver_path_family,
      ``Paper2.HighTangle.ReceiverCompressedPieces.draw,
      ``Paper2.HighTangle.receiver_arm_two_successive_marks,
      ``Paper2.HighTangle.walkEdgeGraph_cons,
      ``Paper2.HighTangle.acyclic_sup_walk_at_first,
      ``Paper2.HighTangle.disjoint_paths_form_acyclic_graph,
      ``Paper2.HighTangle.acyclic_sup_walk_between_separated_sides,
      ``Paper2.HighTangle.receiver_simple_path_of_graph_path,
      ``Paper2.HighTangle.receiver_simple_paths_of_disjoint_bumps,
      ``Paper2.HighTangle.receiver_normalize_gridlet,
      ``Paper2.HighTangle.receiver_reverse_doublecross_connector,
      ``Paper2.HighTangle.receiver_clockwise_doublecross_contacts,
      ``Paper2.HighTangle.leaves_of_disjoint_path_component,
      ``Paper2.HighTangle.receiver_disjoint_bumps_form_forest,
      ``Paper2.HighTangle.receiver_clockwise_doublecross_is_forest,
      ``Paper2.HighTangle.receiver_turtle_body_disjoint_or_fork,
      ``Paper2.HighTangle.boundary_count_le_reachable_leaves,
      ``Paper2.HighTangle.retained_wall_region_connected,
      ``Paper2.HighTangle.WallRectangle.retainedUpperBox_connected,
      ``Paper2.HighTangle.WallRectangle.retained_wall_detours,
      ``Paper2.HighTangle.WallRectangle.drawn_retained_wall_enclosure,
      ``Paper2.HighTangle.trace_inside_guard,
      ``Paper2.HighTangle.receiver_vertical_matching_drawing,
      ``Paper2.HighTangle.TemplateSubdivision.restrict_replacement_of_strictMono,
      ``Paper2.HighTangle.TemplateSubdivision.restrict_liftWalk_of_strictMono,
      ``Paper2.HighTangle.TemplateSubdivision.restrict_support_subset,
      ``Paper2.HighTangle.TemplateSubdivision.liftWalk_support_subset,
      ``Paper2.HighTangle.receiverMultiShell_drawing,
      ``Paper2.HighTangle.receiverMulti_column_injective,
      ``Paper2.HighTangle.retained_wall_enclosure,
      ``Paper2.HighTangle.RetainedWallEnclosure.disjoint,
      ``Paper2.HighTangle.RetainedWallEnclosure.nested,
      ``Paper2.HighTangle.some_clean_retained_wall_copy,
      ``Paper2.HighTangle.exists_receiver_multihole_layout,
      ``Paper2.HighTangle.receiver_many_clean_working_discs,
      ``Paper2.HighTangle.receiverCopies_drawing,
      ``Paper2.HighTangle.receiver_catalogue_at_translated_holes,
      ``Paper2.HighTangle.receiverMultiShell_nonisolated,
      ``Paper2.HighTangle.receiverMultiShell_degree,
      ``Paper2.HighTangle.receiverMultiGateway_degree,
      ``Paper2.HighTangle.receiver_matched_leaves_degrees,
      ``Paper2.HighTangle.plant_receiver_many_shells,
      ``Paper2.HighTangle.receiver_many_shell_placement,
      ``Paper2.HighTangle.RetainedWallEnclosure.lift_protected_row,
      ``Paper2.HighTangle.retained_wall_confines_planted_receiver,
      ``Paper2.HighTangle.receiver_grid_row,
      ``Paper2.HighTangle.receiver_grid_column,
      ``Paper2.HighTangle.receiver_grid_rectangle,
      ``Paper2.HighTangle.receiver_cylinder_grid_paths,
      ``Paper2.HighTangle.receiver_cylinder_toe_on_rim,
      ``Paper2.HighTangle.receiver_cylinder_plane_drawing,
      ``Paper2.HighTangle.receiver_cylinder_toe_alternation,
      ``Paper2.HighTangle.receiver_cylinder_place_in_disc,
      ``Paper2.HighTangle.receiver_cylinder_ring_is_disc,
      ``Paper2.HighTangle.receiver_cylinder_ring_disc_nested,
      ``Paper2.HighTangle.receiver_grid_ring_disc_boundary] do
    for axiomName in ← liftCoreM (collectAxioms theoremName) do
      unless allowed.contains axiomName do
        throwError m!"{theoremName} depends on disallowed axiom {axiomName}"
