# A heptagon in 42 congruent parts

[![All 42 parts](bars.png)](bars.svg) | [![One part highlighted](bars-focus.png)](bars-focus.svg)
:---: | :---:
[Full dissection · SVG](bars.svg) | [One part · SVG](bars-focus.svg)

Each color is one part. A single part has 90 polygonal outlines with 388
corners in total. The same motion acts on all its patches. The
[coordinates](bars.json) give only one part and the 42 motions.

## Placing the copies

Write $r=\exp(2\pi i/7)$ and $S(z)=-\overline z$. The vertices of the heptagon
are $18r^i(r-r^5)$ for $0\le i<7$. With $F$ the set of patches in the file, use

$$
r^i(F+j),\qquad r^i(S(F)+j),
\qquad j\in\{-1,0,1\},\quad 0\le i<7.
$$

This gives a row of three translates, its mirror image, and seven rotations
of those six parts. The middle copy of the first row is highlighted.

## How the prototype was found

Set $A=-r^5$, $B=r$ and $M=9(A+S(A))$. Start with a rhombus spanned by
$18A,18B$ and an isosceles triangle with legs $18A,18S(A)$. Fill the
trapezoid beyond the triangle with a second triangle at $M$ with legs
$18B,18S(B)$, plus a parallelogram on either side of it. These regions
and their rotations tile the heptagon. Mirror symmetry reduces each
triangle and rhombus to half its area.

Each half triangle splits into half a 9-by-9 rhombus and a complete
triangle of leg length 9. In the rhombi, length-three bars run along a
side. The small triangles also use bars parallel to the base. Their steps
in oblique coordinates are $(d,-d)$, with $d=1+r+r^{-1}$ for the first
triangle and $d=-1-r^3-r^4$ for the second. In both cases the physical
step has length one.

Rotate the middle patch of every bar so that its step becomes horizontal,
allowing reversal of the three positions. The union of those middle patches
is $F$. Reflecting any middle patch across the vertical axis preserves its
full orbit, which lets us join adjacent patches before tracing the outlines.

[Cinna Davis’s animation](https://x.com/1337isnot1337/status/2138311656354529551)
inspired this example. These coordinates were generated independently.
The [construction and code](https://github.com/nwsteg/ngon-dissections)
include the bar placements and an exact verifier. The general existence
result is in [Qian Tang’s project](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularPolygon/Positive.lean#L21-L23).
