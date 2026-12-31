# Verifying an exact drawing by its oriented edges

A tiny residual region is easy to miss in a picture. The test below
can distinguish an exact dissection from a packing with any positive
gap, even when neighbouring patches share whole edges. It uses exact
arithmetic. It needs no separation margin.

The [checker](boundary.py) accepts a single prototype. It constructs
its other five images itself. In ordinary mode it demands a dissection.
In packing mode it requires the **entire complement** as an additional
list of polygons and verifies that list too.

## Endpoint test

Orient every convex patch counterclockwise. Add the oriented loops of
all six copies and any reported gaps, then the **clockwise** target.
At every endpoint, separately for every unoriented line through it,
check that exactly as many segments end there as begin there. A segment
that passes through the point without ending there contributes nothing
to this test.

To see why it works, fix a supporting line and choose a positive
direction. On each open interval between its endpoints count the
segments in the positive direction minus the segments in the opposite
direction. This function starts at zero, has bounded support and
changes at each endpoint by the number of starts minus the number of
ends, regardless of the orientations. It is zero throughout if and
only if the test succeeds. In particular a long edge can cancel two
or more shorter edges.

Across a generic point of the line, the jump of the sum of the
polygon indicators, subtracting the target, is this same count up
to sign. Thus the sum is constant across the arrangement cells.
For example connect any two generic points by a polygonal path
crossing the finite lines transversally and avoiding all vertices
and line intersections. The constant is zero by bounded support.
The sum therefore counts exactly one on the target and zero outside
it off the lines. Nonnegativity and closure of full-dimensional
convex polygons imply containment, disjoint interiors and exact
coverage. In packing mode this proves precisely which area is missing.
The converse follows by taking the jumps of an exact partition.

## Coordinates and reproduction

In the [sample](exact/stripes-7-4.json) the seven vertices are
$1,D,\ldots,D^6$ for $D=\exp(2\pi i/7)$. There are 49 convex cells per
copy and 658 more describing the gaps. The test balances 3,793 directed
edges. The six copies cover 73.5748813% of the target, rounded down.

Use the format label **ngon-boundary-v1**. The sides and order
fields give $n,q$. The scale is a positive integer $s$. A point is
a list of integer pairs $[j,c_j]$ denoting
$\sum c_j D^j/s$. The centre gives the centre $a$ of the positive
rotation $w\mapsto a+D(w-a)$.
The prototype and gaps are lists of strictly convex cells with their
vertices ordered counterclockwise. Omit the repeated final vertex.

Run the [example checks](stripe-examples.md#run-the-checks) or try
removing a gap from the sample. The change will cause a nonzero
endpoint count. If the whole list of gaps is present, omitting the
option `--allow-gaps` rejects the file as a claimed exact dissection.
