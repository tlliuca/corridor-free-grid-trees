"""Compare the counter and sampler to direct enumeration of edge subsets."""

from itertools import combinations
from random import Random
import unittest

from corridor_trees import CorridorTrees


def brute_force(rows, columns):
    vertices = range(rows * columns)
    position = {i: divmod(i, columns) for i in vertices}
    edges = []
    for u, v in combinations(vertices, 2):
        r, c = position[u]
        s, d = position[v]
        if abs(r - s) + abs(c - d) == 1:
            edges.append((u, v))
    valid = set()
    for tree in combinations(edges, len(vertices) - 1):
        neighbors = [[] for _ in vertices]
        for u, v in tree:
            neighbors[u].append(v)
            neighbors[v].append(u)
        for adjacent in neighbors:
            if len(adjacent) == 2:
                (r, c), (s, d) = map(position.get, adjacent)
                if r == s or c == d:
                    break
        else:
            reached = {0}
            work = [0]
            while work:
                for v in neighbors[work.pop()]:
                    if v not in reached:
                        reached.add(v)
                        work.append(v)
            if len(reached) == len(vertices):
                valid.add(frozenset(tree))
    return valid


class CorridorTreeTests(unittest.TestCase):
    def test_counts_and_all_ranks(self):
        for rows, cols in [(1, 1), (1, 2), (1, 5), (5, 1), (2, 2), (2, 3),
                           (3, 2), (2, 4), (3, 3), (3, 4)]:
            with self.subTest(rows=rows, cols=cols):
                expected = brute_force(rows, cols)
                grid = CorridorTrees(rows, cols)
                self.assertEqual(grid.count(), len(expected))
                actual = {frozenset(grid.unrank(i)) for i in range(grid.count())}
                self.assertEqual(actual, expected)

    def test_sampling_selects_each_rank_once(self):
        grid = CorridorTrees(3, 3)
        total = grid.count()

        class RankSource:
            def __init__(self, value):
                self.value = value

            def randrange(self, stop):
                if stop != total:
                    raise AssertionError("sample must draw among all tree ranks")
                return self.value

        results = {frozenset(grid.sample(RankSource(i))) for i in range(total)}
        self.assertEqual(results, brute_force(3, 3))
        self.assertEqual(grid.sample(Random(42)), grid.sample(Random(42)))

    def test_invalid_dimensions_and_empty_class(self):
        for rows, cols in [(0, 1), (1, -1), (1, 2.5)]:
            with self.assertRaises(ValueError):
                CorridorTrees(rows, cols)
        with self.assertRaises(ValueError):
            CorridorTrees(1, 3).sample()
        for rank in [-1, 1]:
            with self.assertRaises(ValueError):
                CorridorTrees(1, 1).unrank(rank)


if __name__ == "__main__":
    unittest.main()
