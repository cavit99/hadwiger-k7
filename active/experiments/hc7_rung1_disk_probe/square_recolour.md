# A finite recolouring reduction in the square-grid witness

**Status.** Computer-assisted finite recolouring result for a specified
local graph, with a direct certificate checker.

Lift [the 16-vertex witness](flat_witness.json) to the square lattice,
using its period-four labels and diagonals in both directions.
Take the six vertices, in the order used for colour words,
`(-1,-1), (-1,0), (0,-1), (0,0), (0,1), (1,0)`. These are exactly
the centre `v=(0,0)` and its five planar neighbours. The retained
boundary is the set of 13 other vertices adjacent to any of these six.
The local graph uses all lattice edges and chosen diagonals incident
with a vertex of the six, and the apex incidences prescribed by the
vertex types. Hypothesise that these six vertices have no other incident
host edges. The edges among the 13 may be arbitrary.

Suppose this graph occurs locally in a seven-contraction-critical graph
with adjacent apices `a,b`. Contract the star with centre `v` and
leaves `a,t`, where `t=(-1,0)` is of type `A1` and misses `a`.
In a six-colouring of the quotient, restore `a,t` with the same colour
and leave `v` uncoloured. Relabel the distinct colours of `a,b` as
five and six. Each of the four other planar neighbours of `v` must
then have a different colour in `{1,2,3,4}`, since any missing
colour would extend through `v`. An arbitrary permutation of those
four colours fixes both apex colours and preserves all four list
types. Thus it suffices to check the word `152034`, with zero for
the uncoloured centre.

The [direct checker](square_recolour.py) gives ten whole-patch
colourings. It reads the labelled lattice graph, checks each colouring
on every edge of the six-vertex patch and checks the total coverage
of the 13 boundary positions. At each position the admissible colours
are its list minus the initial colours on its neighbours in the
patch. A patch colouring remains available exactly when it uses none
of the selected boundary colours at adjacent vertices. The checker
counts the possible remaining sets of patch colourings, one boundary
position at a time. It accounts for all 3,732,480 normalised
assignments and verifies that each leaves a patch colouring available.
Any actual colouring of the retained boundary is among those
assignments, independently of its edges elsewhere.

Choose the available patch colouring and keep the rest of the graph
fixed. This restores `v` and gives a six-colouring of the host.
Consequently this precise pair of neighbourhood layers from the flat
witness cannot occur intact in a minimum host. The verification
concerns this one local graph and the repeated pair `a,t`.
