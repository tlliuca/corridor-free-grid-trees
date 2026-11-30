# Two-row grids

Let $L_n$ be the number of corridor-free spanning trees of the grid with two rows and $n$ columns. We count edge sets on the fixed grid, so reflections can give distinct trees. Then $L_1=1$, $L_2=4$, and for $n\ge 3$,

$$
L_n=9\cdot 2^{n-3}.
$$

Call the vertical edge in a column its *rung*. Every interior rung belongs to a corridor-free spanning tree. If it were absent, either vertex in that column could have at most one incident tree edge, since its two horizontal edges would form a corridor. A path from the first column to the last must use an interior vertex of the path in that column, which requires two incident edges.

Between consecutive interior columns, at least one horizontal edge is needed for connectivity. Both horizontal edges would form a square with the two mandatory rungs, so exactly one is present. This gives two choices at each of the $n-3$ gaps.

At either end, an endpoint rung allows either horizontal link to the neighboring column, with exactly one link required. Without the endpoint rung, both links are required to connect the two end vertices. These are three choices at each end. Conversely, choosing one link at every interior gap joins the interior rungs into a tree. Each end choice attaches its two vertices without a cycle. An interior vertex of degree two has a rung and a horizontal edge, and an end vertex of degree two is a corner, so the resulting tree has no corridor. Multiplying the independent choices gives the formula. For $n=1$ the single edge is forced. For $n=2$ deleting any edge of the square gives a valid tree.

An independent exhaustive check enumerated every subset of $2n-1$ edges, rejected cycles by union–find, then rejected trees with two collinear incident edges at a vertex of degree two.

| Columns | Edge subsets checked | Spanning trees | Corridor-free trees |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 4 | 4 | 4 |
| 3 | 21 | 15 | 9 |
| 4 | 120 | 56 | 18 |
| 5 | 715 | 209 | 36 |
| 6 | 4,368 | 780 | 72 |
| 7 | 27,132 | 2,911 | 144 |
| 8 | 170,544 | 10,864 | 288 |

The ladder formula is a separate, hand-proved corollary. The Lean proof in the package covers the general grid counting and sampling method.
