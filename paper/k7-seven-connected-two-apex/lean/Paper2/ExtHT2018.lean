module

public import Paper2.ExtHT2018.Connectivity
public import Paper2.ExtHT2018.KleinPatches
public import Paper2.ExtHT2018.MinorContacts
public import Paper2.ExtHT2018.BranchTrees
public import Paper2.ExtHT2018.MinorArms
public import Paper2.ExtHT2018.Expansion
public import Paper2.ExtHT2018.SplitDescent
public import Paper2.ExtHT2018.NestedSplit
public import Paper2.ExtHT2018.SplitFlip
public import Paper2.ExtHT2018.SplitMate
public import Paper2.ExtHT2018.DiskLinks
public import Paper2.ExtHT2018.NonconformingExpansion
public import Paper2.ExtHT2018.FaceEscape
public import Paper2.ExtHT2018.CrossEscape
public import Paper2.ExtHT2018.Reroute
public import Paper2.ExtHT2018.ShortCross
public import Paper2.ExtHT2018.RimModel
public import Paper2.ExtHT2018.RimOrder
public import Paper2.ExtHT2018.RimIntervals
public import Paper2.ExtHT2018.FreeRim
public import Paper2.ExtHT2018.TriangleRim
public import Paper2.ExtHT2018.FreeCrossOrder
public import Paper2.ExtHT2018.FreeCrossPatch
public import Paper2.ExtHT2018.SplitRoutes
public import Paper2.ExtHT2018.SaturatedTriangles
public import Paper2.ExtHT2018.ExpansionProjection
public import Paper2.ExtHT2018.ProjectedBridge
public import Paper2.ExtHT2018.OneSplitJump
public import Paper2.ExtHT2018.ProjectionTrees
public import Paper2.ExtHT2018.DiskProjection
public import Paper2.ExtHT2018.DiskIntersections
public import Paper2.ExtHT2018.FibreCut
public import Paper2.ExtHT2018.TreeCut
public import Paper2.ExtHT2018.CutContacts
public import Paper2.ExtHT2018.ExpansionJump
public import Paper2.ExtHT2018.ExpandedCircuits
public import Paper2.ExtHT2018.ExpandedDoubleCover
public import Paper2.ExtHT2018.TreePairedCuts
public import Paper2.ExtHT2018.SameFibreJump
public import Paper2.ExtHT2018.OppositeJump
public import Paper2.ExtHT2018.ExpansionBridge
public import Paper2.ExtHT2018.SubdividedCircuits
public import Paper2.ExtHT2018.ExpandedPatches
public import Paper2.ExtHT2018.ExpandedCliques
public import Paper2.ExtHT2018.TEdgeMinor
public import Paper2.ExtHT2018.Tripod
public import Paper2.ExtHT2018.SplitTriad
public import Paper2.ExtHT2018.BridgeTriads
public import Paper2.ExtHT2018.TriadDescent
public import Paper2.ExtHT2018.TEdgeDescent
public import Paper2.ExtHT2018.TwinGeometry
public import Paper2.ExtHT2018.FixedMeshReduction
public import Paper2.ExtHT2018.ConformingCuts
public import Paper2.ExtHT2018.TwinRepair
public import Paper2.ExtHT2018.TwinEscape
public import Paper2.ExtHT2018.TwinLinkedSplit
public import Paper2.ExtHT2018.TwinSplit
public import Paper2.ExtHT2018.CrossDescent
public import Paper2.ExtHT2018.TwinStrictDescent
public import Paper2.ExtHT2018.CubicCross
public import Paper2.ExtHT2018.RigidBridges
public import Paper2.ExtHT2018.TwinSwap
public import Paper2.ExtHT2018.FixedMeshTwins
public import Paper2.ExtHT2018.ProjectedCycle
public import Paper2.ExtHT2018.CrossArms
public import Paper2.ExtHT2018.CrossCorners
public import Paper2.ExtHT2018.PatchCrossPaths
public import Paper2.ExtHT2018.NoExpansionJumps
public import Paper2.ExtHT2018.TriangleAttachment
public import Paper2.ExtHT2018.CrossReroute

public import Paper2.ExtHT2018.KleinCrossPromotion

public import Paper2.ExtHT2018.SegmentProjection

public import Paper2.ExtHT2018.RimArcs


/-!
Verified subdivision and face-patch arguments for Hegde–Thomas, Theorem 2.1.
Nonconforming splits descend through arbitrary conforming expansions.
A fixed Klein mesh minor in a host with no complete minor of order seven
therefore has a conforming expansion with a subdivision and no split minor.

For subdivisions of the fixed Klein mesh, jumps, crosses on four-vertex facial
rims and free crosses on facial rims of arbitrary length give complete minors
of order seven. The free-cross argument uses a fourth rooted region obtained
from an escape past the three branch vertices of the face.

If the fixed mesh admits no split minor in a weakly four-connected host,
the split obstruction and three-connectivity reduce the subdivision to a
literal subgraph. For a one-step conforming expansion, every nonconfluent
added edge yields a complete minor of order seven.

In an arbitrary conforming expansion, each original vertex has an induced
tree fibre, and each lifted disk meets the fibre in a connected trace.
The lifted disks form a circuit double cover. Cuts of the vertex trees
descend every branch jump to a complete minor of order seven. As a result,
distinct carrier vertices of bridge attachments must share a lifted disk
in a host with no such minor.

For jumps with feet internal to segments, the remaining obstruction is
a weak T-edge minor. In a split-saturated subdivision the third vertex
is nonadjacent to both ends of the subdivided edge.

Subdivision preserves the lifted facial circuits. Given a face assignment
for all bridge attachments, the weakly four-connected host has a locally
planar extension or a crossed facial patch.
A weakly free cross based at a branch vertex of degree at least four
forces a further split minor.
-/
