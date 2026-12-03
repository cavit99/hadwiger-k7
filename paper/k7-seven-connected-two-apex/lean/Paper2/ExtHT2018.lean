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
-/
