# Six congruent parts per side

[Watch the animations](../videos/) · [Compare 5 to 8 sides](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/six-per-side.mp4)

Follow one color through each drawing. In the right column the highlighted
patches form one copy of the prototype. Open a full-color SVG on its own
and hover over a patch to see the rest of that part in a supporting browser.

| Sides | Parts | Outlines per part | Full dissection | One part |
| ---: | ---: | ---: | :---: | :---: |
| 3 | [18](3-18/bars.json) | 1 | [<img src="3-18/bars.svg" alt="All 18 parts" width="200">](3-18/bars.svg) | [<img src="3-18/bars-focus.svg" alt="One of 18" width="200">](3-18/bars-focus.svg) |
| 4 | [24](4-24/bars.json) | 1 | [<img src="4-24/bars.svg" alt="All 24 parts" width="200">](4-24/bars.svg) | [<img src="4-24/bars-focus.svg" alt="One of 24" width="200">](4-24/bars-focus.svg) |
| 5 | [30](5-30/bars.json) | 90 | [<img src="5-30/bars.svg" alt="All 30 parts" width="200">](5-30/bars.svg) | [<img src="5-30/bars-focus.svg" alt="One of 30" width="200">](5-30/bars-focus.svg) |
| 6 | [36](6-36/bars.json) | 1 | [<img src="6-36/bars.svg" alt="All 36 parts" width="200">](6-36/bars.svg) | [<img src="6-36/bars-focus.svg" alt="One of 36" width="200">](6-36/bars-focus.svg) |
| 7 | [42](7-42/bars.json) | 90 | [<img src="7-42/bars.svg" alt="All 42 parts" width="200">](7-42/bars.svg) | [<img src="7-42/bars-focus.svg" alt="One of 42" width="200">](7-42/bars-focus.svg) |
| 8 | [48](8-48/bars.json) | 1 | [<img src="8-48/bars.svg" alt="All 48 parts" width="200">](8-48/bars.svg) | [<img src="8-48/bars-focus.svg" alt="One of 48" width="200">](8-48/bars-focus.svg) |
| 9 | [54](9-54/bars.json) | 221 | [<img src="9-54/bars.svg" alt="All 54 parts" width="200">](9-54/bars.svg) | [<img src="9-54/bars-focus.svg" alt="One of 54" width="200">](9-54/bars-focus.svg) |
| 10 | [60](10-60/bars.json) | 1 | [<img src="10-60/bars.svg" alt="All 60 parts" width="200">](10-60/bars.svg) | [<img src="10-60/bars-focus.svg" alt="One of 60" width="200">](10-60/bars-focus.svg) |
| 11 | [66](11-66/bars.json) | 297 | [<img src="11-66/bars.svg" alt="All 66 parts" width="200">](11-66/bars.svg) | [<img src="11-66/bars-focus.svg" alt="One of 66" width="200">](11-66/bars-focus.svg) |
| 12 | [72](12-72/bars.json) | 1 | [<img src="12-72/bars.svg" alt="All 72 parts" width="200">](12-72/bars.svg) | [<img src="12-72/bars-focus.svg" alt="One of 72" width="200">](12-72/bars-focus.svg) |
| 13 | [78](13-78/bars.json) | 356 | [<img src="13-78/bars.svg" alt="All 78 parts" width="200">](13-78/bars.svg) | [<img src="13-78/bars-focus.svg" alt="One of 78" width="200">](13-78/bars-focus.svg) |

The number of outlines counts simple loops in the certificate. Two loops
can meet at a vertex. Each linked part count opens the exact data.

[Heptagon construction](7-42/) · [How verification works](../proof/coordinates.md)

## Hold the count at 42

[Watch all four polygons in sync](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/forty-two.mp4)

Here the side count changes and the part count stays fixed. In the 12-gon,
the two highlighted strips are a single part. The heptagon is the same one
as in the six-per-side gallery above.

| Sides | Outlines per part | Full dissection | One part |
| ---: | ---: | :---: | :---: |
| [6](6-42/bars.json) | 1 | [<img src="6-42/bars.svg" width="200" alt="Hexagon">](6-42/bars.svg) | [<img src="6-42/bars-focus.svg" width="200" alt="One part in the hexagon">](6-42/bars-focus.svg) |
| [7](7-42/bars.json) | 90 | [<img src="7-42/bars.svg" width="200" alt="Heptagon">](7-42/bars.svg) | [<img src="7-42/bars-focus.svg" width="200" alt="One part in the heptagon">](7-42/bars-focus.svg) |
| [12](12-42/bars.json) | 2 | [<img src="12-42/bars.svg" width="200" alt="Dodecagon">](12-42/bars.svg) | [<img src="12-42/bars-focus.svg" width="200" alt="One paired part in the dodecagon">](12-42/bars-focus.svg) |
| [14](14-42/bars.json) | 1 | [<img src="14-42/bars.svg" width="200" alt="14-gon">](14-42/bars.svg) | [<img src="14-42/bars-focus.svg" width="200" alt="One part in the 14-gon">](14-42/bars-focus.svg) |

Use seven translates per rotation in the hexagon and three in the 14-gon.
In the 12-gon, seven translates times twelve rotations give 84 strips.
If the first strip is $F$, pair $F+j$ with $-F-(6-j)$. The pair is just
the translate $(F\cup(-F-6))+j$. The second strip belongs to the
opposite rotation, at position $6-j$. The first six rotations and seven
positions now give $6\cdot7=42$ congruent pairs, each strip used once.
