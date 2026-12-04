module

import Paper2.Integration
import Paper2.Integration.FullPaperAssembly
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := [
    ``Paper2.boundedTwExternalInputs,
    ``Paper2.externalInputs_of_4CT,
    ``Paper2.boundedTreewidth_unconditional,
    ``Paper2.theorem_1_1_of_highTangle_unconditional,
    ``Paper2.corollary_1_2_of_highTangle_unconditional,
    ``Paper2.corollary_1_3_of_highTangle,
    ``Paper2.corollary_1_4_of_highTangle_unconditional,
    ``Paper2.ExtBridges.not_kntwbdtw_2_4_linear,
    ``Paper2.ExtBridges.k33_cyclic_twist,
    ``Paper2.sanity_K8,
    ``Paper2.sanity_K7,
    ``Paper2.sanity_join_icosahedron,
    ``Paper2.sanity_infinite_family,
    ``Paper2.ExtBridges.wagner1937,
    ``Paper2.ExtBridges.euler,
    ``Paper2.ExtBridges.kleinEuler,
    ``Paper2.ExtBridges.yu2003_2_4,
    ``Paper2.ExtBridges.kntwbdtw_3_4,
    ``Paper2.ExtBridges.kntwbdtw_2_1,
    ``Paper2.ExtBridges.kntwbdtw_2_3,
    ``Paper2.ExtBridges.kntwbdtw_2_4_cyclic,
    ``Paper2.ExtBridges.kntwbdtw_2_5,
    ``Paper2.ExtBridges.kntwbdtw_7_3,
    ``Paper2.ExtBridges.tw2022_k7,
    ``Paper2.ExtBridges.mader1968a,
    ``Paper2.ExtBridges.ds2003_disc,
    ``Paper2.ExtBridges.ds2003_unitDisc,
    ``Paper2.ExtBridges.FMW2013_9,
    ``Paper2.ExtDT2014.DT2014_23,
    ``Paper2.ExtDT2014.DT2014_26,
    ``Paper2.ExtDT2014.DT2014_27,
    ``Paper2.ExtDT2014.DT2014_28,
    ``Paper2.ExtDT2014.DT2014_33,
    ``Paper2.ExtDT2014.DT2014_34,
    ``Paper2.ExtGST.gst2022_middleFive,
    ``Paper2.ExtNT2016.nt2016_10_2,
    ``Paper2.Mader1968b,
    ``Paper2.ExtLinkages.eulerBipartite,
    ``Paper2.ExtLinkages.kntwbdtw_4_1,
    ``Paper2.ExtLinkages.kntwbdtw_8_1,
    ``Paper2.ExtLinkages.Koman.koman1969,
    ``Paper2.ExtLinkages.dkw2012_5_1,
    ``Paper2.ExtLinkages.lt2019_3_5,
    ``Paper2.ExtLinkages.kw2010_unique_linkage,
    ``Paper2.Integration.dt2014_23_of_labelled_drawings,
    ``Paper2.Integration.exists_cappedArrangement,
    ``Paper2.Integration.CappedArrangement.edgeEnds,
    ``Paper2.Integration.CappedArrangement.minorAfterDeletingApices,
    ``Paper2.Integration.kntwlarge_11_1_11_2,
    ``Paper2.Integration.cappedHighTangleExternalInputs]
  for name in declarations do
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Audited {declarations.length} integrated declarations"
