# Corridor-free spanning trees of a grid

How many spanning trees of a rectangular grid have no straight degree-two vertex, and how can one draw such a tree uniformly? Frédéric Chapoton asked this question in 2014. This package gives an exact reduction to ordinary spanning-tree counts, a Lean proof and a Python implementation. The public contribution is by **@tlliuca**, with OpenAI Codex. [Original MathOverflow question](https://mathoverflow.net/questions/186126/on-some-special-spanning-trees-of-grid-graphs) · [Left to Solve problem](https://lefttosolve.com/p/mo-186126)

## Counts on small boards

Dimensions count vertices. Trees use labeled grid positions, so rotations and reflections can give distinct trees. A corner is allowed. A vertex with just a left and a right neighbor, or just an upper and a lower neighbor, is a corridor.

| Grid | All spanning trees | Corridor-free |
| --- | ---: | ---: |
| 2 × 2 | 4 | 4 |
| 2 × 3 | 15 | 9 |
| 2 × 4 | 56 | 18 |
| 3 × 3 | 192 | 48 |
| 3 × 4 | 2,415 | 276 |
| 4 × 4 | 100,352 | 4,004 |

## Counting by excluding local patterns

At each vertex, list each available opposite pair. Making that pair the only two incident tree edges forces two edges into the tree and forbids every other incident edge. These are exactly the patterns that must be excluded.

Write $C(B,P,D)$ for the number of spanning trees avoiding the patterns in $B$, containing all edges in $P$, and containing none in $D$. For a pattern $b$ with required and forbidden sets $P_b,D_b$, partition the trees according to whether they realize $b$. This gives

$$
C(B\cup\{b\},P,D)=C(B,P,D)-C(B,P\cup P_b,D\cup D_b)
\qquad (b\notin B).
$$

When no patterns remain, reduce each forced edge to two ordinary deletion cases. For $e\notin P$, the base count satisfies $C(\varnothing,P\cup\{e\},D)=C(\varnothing,P,D)-C(\varnothing,P,D\cup\{e\})$. Once $P$ is empty, the answer is the ordinary spanning-tree count of the grid after deleting $D$. Both recursions terminate. They also handle mutually incompatible constraints.

The Python implementation uses a faster equivalent base case. A cycle among the forced edges gives zero. Otherwise contract the forced forest after deleting the forbidden edges. Every spanning tree containing that forest corresponds to exactly one spanning tree of the contracted multigraph. Parallel edges keep their multiplicities. Kirchhoff's matrix-tree theorem then gives the count as a Laplacian cofactor, evaluated using integer arithmetic. The worst-case calculation is exponential in the number of local patterns.

## Drawing one tree uniformly

Let $N=C(B,\varnothing,\varnothing)$. For $N>0$, draw one uniform integer from $0$ through $N-1$. In a fixed edge order, compute the number $a$ of valid completions that omit the next edge. Ranks below $a$ omit it. Every other rank includes it and continues with rank reduced by $a$. The two branches partition the completions. The proved bijection assigns exactly one rank to every valid tree, so each tree has probability $1/N$. A one-row grid with at least three vertices has $N=0$ and has no tree to sample.

## Run it

Use Python 3.10 or later. There are no third-party Python dependencies.

```sh
python corridor_trees.py 3 3
python corridor_trees.py 3 4 --sample --seed 42
python -m unittest -v
```

The first command gives `48`. The second prints `276` and a tree as pairs of zero-based row-major vertex IDs. Omit `--seed` to use the system random source. The tests compare the full set of decoded trees with an independent exhaustive enumeration on ten small rectangles.

With Lean's `elan` installed, run the following from the repository root. The package pins Lean 4.33.1 and the Mathlib revision used for verification.

```sh
lake exe cache get
lake build
```

The default build checks `OMA.S_mo_186126.main` in [CorridorTrees.lean](CorridorTrees.lean). The theorem proves the counting identity and the finite-rank sampling bijection. Its axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. The Python determinant implementation is tested separately.

Left to Solve merged the grid-tree statement on December 2, 2026. A local run of the registry checker from upstream commit `62d55c6` then accepted the standalone proof against that merged statement. [Merged statement PR #134723](https://github.com/lefttosolve2/open-math-agents/pull/134723) · [Statement used by the checker](https://github.com/lefttosolve2/open-math-agents/blob/62d55c6da21527c3228a6f330422e64975258ebe/statements/mo-186126.lean) · [Local proof verdict](submission/verdict-proof.json) · [Two-row ladder corollary](Ladders.md) · [Apache License 2.0](LICENSE)
