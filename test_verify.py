import random
import unittest
from verify import (
    build_B_q,
    exact_min_q_kernel_general,
    explicit_q_kernel,
    is_bipartite,
    is_oriented,
    is_strongly_connected,
    is_valid_q_kernel,
    min_q_kernel_milp,
    verify_instance,
)


def brute_force_min_q_kernel(n, adj, q):
    best = n + 1
    for mask in range(1, 1 << n):
        if mask.bit_count() >= best:
            continue
        Q = {v for v in range(n) if (mask >> v) & 1}
        if is_valid_q_kernel(n, adj, q, Q):
            best = len(Q)
    return None if best > n else best


class TestBipartiteEvenQKernels(unittest.TestCase):
    def test_general_solver_vs_brute_force_random(self):
        rng = random.Random(2026)
        checked = 0
        for _ in range(100):
            n = rng.randint(4, 10)
            # Random bipartite digraph (U = even, V = odd)
            adj = [set() for _ in range(n)]
            for u in range(n):
                for v in range(n):
                    if (u % 2) != (v % 2) and rng.random() < 0.35:
                        adj[u].add(v)
            q = rng.choice([2, 3, 4])
            bf = brute_force_min_q_kernel(n, adj, q)
            gen = exact_min_q_kernel_general(n, adj, q)
            self.assertEqual(gen, bf)
            checked += 1
        self.assertEqual(checked, 100)

    def test_small_B_q_general_exact(self):
        for q, s in [(2, 1), (2, 2), (2, 3), (4, 1)]:
            n, adj = build_B_q(q, s)
            self.assertEqual(n, q * (q + 2) * s + 2)
            self.assertTrue(is_oriented(n, adj))
            self.assertTrue(is_bipartite(n, adj))
            self.assertTrue(is_strongly_connected(n, adj))
            self.assertTrue(is_valid_q_kernel(n, adj, q, explicit_q_kernel(q, s)))
            self.assertEqual(exact_min_q_kernel_general(n, adj, q), (q + 1) * s)

    def test_linear_excess_instances(self):
        for q, s in [(2, 6), (2, 10), (4, 8), (4, 12), (6, 10)]:
            n, adj = build_B_q(q, s)
            expected = (q + 1) * s
            self.assertGreater(expected, n / (q + 1) + 1)
            out = verify_instance(q, s, run_general=False)
            self.assertTrue(
                "[MILP cross-check: PASSED]" in out
                or "[MILP cross-check: SKIPPED (scipy not installed)]" in out
            )
            milp_val = min_q_kernel_milp(n, adj, q)
            if milp_val is not None:
                self.assertEqual(milp_val, expected)


if __name__ == "__main__":
    unittest.main()
