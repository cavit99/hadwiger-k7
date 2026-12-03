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

/-!
Verified subdivision and face-patch arguments for Hegde–Thomas, Theorem 2.1.
Finite minor models lead to subdivision or split obstructions. Nonconforming
splits descend through splits at other vertices. At the retained vertex of a
conforming split of the fixed Klein mesh, a nonconforming second split gives a
complete minor of order seven.

For subdivisions of the fixed Klein mesh, jumps, crosses on four-vertex facial
rims and free crosses on facial rims of arbitrary length give complete minors
of order seven. The free-cross argument uses a fourth rooted region obtained
from an escape past the three branch vertices of the face.
-/
