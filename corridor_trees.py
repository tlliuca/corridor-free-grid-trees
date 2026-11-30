"""Count and uniformly sample corridor-free spanning trees of rectangular grids.

Frédéric Chapoton posed the counting and sampling question on MathOverflow:
https://mathoverflow.net/questions/186126 . A corridor is a degree-two vertex
whose two incident tree edges point in opposite directions.

Rows and columns count vertices. Vertex (r, c) has ID r * columns + c.
The algorithm is exact and exponential in the number of possible corridors.
"""

import argparse
from random import Random, SystemRandom


def _determinant(matrix):
    """Bareiss elimination with exact integer division; det(empty) is one."""
    if not matrix:
        return 1
    a = [row.copy() for row in matrix]
    sign = previous = 1
    size = len(a)
    for k in range(size - 1):
        if not a[k][k]:
            pivot_row = next((i for i in range(k + 1, size) if a[i][k]), None)
            if pivot_row is None:
                return 0
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                a[i][j] = (pivot * a[i][j] - a[i][k] * a[k][j]) // previous
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


class CorridorTrees:
    """Exact operations for one rectangle. The output lists labeled edges."""

    def __init__(self, rows: int, columns: int):
        if type(rows) is not int or type(columns) is not int or min(rows, columns) < 1:
            raise ValueError("rows and columns must be positive integers")
        self.rows = rows
        self.columns = columns
        self._vertices = rows * columns
        edges = []
        for v in range(self._vertices):
            row, col = divmod(v, columns)
            if col + 1 < columns:
                edges.append((v, v + 1))
            if row + 1 < rows:
                edges.append((v, v + columns))
        self.edges = tuple(edges)
        edge_mask = {edge: 1 << i for i, edge in enumerate(edges)}
        self._patterns = []
        for v in range(self._vertices):
            row, col = divmod(v, columns)
            left = edge_mask.get((v - 1, v), 0) if col else 0
            right = edge_mask.get((v, v + 1), 0) if col + 1 < columns else 0
            up = edge_mask.get((v - columns, v), 0) if row else 0
            down = edge_mask.get((v, v + columns), 0) if row + 1 < rows else 0
            if left and right:
                self._patterns.append((left | right, up | down))
            if up and down:
                self._patterns.append((up | down, left | right))
        self._all_edges = (1 << len(edges)) - 1
        self._counts = {}

    def _tree_count(self, required, deleted):
        """Matrix–Tree on the multigraph formed by deletion and contraction."""
        parent = list(range(self._vertices))

        def root(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        bits = required
        while bits:
            bit = bits & -bits
            bits ^= bit
            u, v = self.edges[bit.bit_length() - 1]
            ru, rv = root(u), root(v)
            if ru == rv:
                return 0
            parent[rv] = ru

        roots = [root(v) for v in range(self._vertices)]
        labels = {v: i for i, v in enumerate(dict.fromkeys(roots))}
        omitted = len(labels) - 1
        cofactor = [[0] * omitted for _ in range(omitted)]
        for i, (u, v) in enumerate(self.edges):
            if deleted & (1 << i):
                continue
            a, b = labels[roots[u]], labels[roots[v]]
            if a == b:
                continue
            if a != omitted:
                cofactor[a][a] += 1
            if b != omitted:
                cofactor[b][b] += 1
            if a != omitted and b != omitted:
                cofactor[a][b] -= 1
                cofactor[b][a] -= 1
        return _determinant(cofactor)

    def _count(self, required, deleted):
        """Count valid completions of the given partial edge assignment."""
        key = (required, deleted)
        if key in self._counts:
            return self._counts[key]
        target = self._vertices - 1

        def avoid(i, take, drop):
            available = self._all_edges ^ drop
            if take.bit_count() > target or available.bit_count() < target:
                return 0
            if take.bit_count() == target:
                drop = self._all_edges ^ take
            elif available.bit_count() == target:
                take = available
            while i < len(self._patterns):
                needed, forbidden = self._patterns[i]
                i += 1
                if needed & drop or forbidden & take:
                    continue
                if needed & take == needed and forbidden & drop == forbidden:
                    return 0
                # Subtract the trees realizing this corridor at this vertex.
                return avoid(i, take, drop) - avoid(i, take | needed, drop | forbidden)
            return self._tree_count(take, drop)

        self._counts[key] = avoid(0, required, deleted)
        return self._counts[key]

    def count(self) -> int:
        """Return the total number of corridor-free spanning trees."""
        return self._count(0, 0)

    def unrank(self, rank: int) -> tuple[tuple[int, int], ...]:
        """Return the tree at this zero-based rank, visiting omitted edges first."""
        total = self.count()
        if type(rank) is not int or not 0 <= rank < total:
            raise ValueError(f"rank must be an integer between 0 and {total - 1}")
        take = drop = 0
        for i in range(len(self.edges)):
            if take.bit_count() == self._vertices - 1:
                break
            bit = 1 << i
            absent = self._count(take, drop | bit)
            if rank < absent:
                drop |= bit
            else:
                rank -= absent
                take |= bit
        return tuple(edge for i, edge in enumerate(self.edges) if take & (1 << i))

    def sample(self, rng=None) -> tuple[tuple[int, int], ...]:
        """Sample exactly uniformly using an unbiased integer draw."""
        total = self.count()
        if total == 0:
            raise ValueError("this grid has no corridor-free spanning tree")
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(total))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=int)
    parser.add_argument("columns", type=int)
    parser.add_argument("--sample", action="store_true", help="also print one uniform tree")
    parser.add_argument("--seed", type=int, help="use reproducible sampling")
    args = parser.parse_args()
    try:
        grid = CorridorTrees(args.rows, args.columns)
        print(grid.count())
        if args.sample:
            print(grid.sample(Random(args.seed) if args.seed is not None else None))
    except ValueError as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()
