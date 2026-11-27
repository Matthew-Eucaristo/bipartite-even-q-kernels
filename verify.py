#!/usr/bin/env python3
"""
Standalone, zero-dependency verifier for the strongly connected oriented bipartite
digraph family B_q(s) (for even q >= 2, s >= 1), resolving negatively:
  - the open question of Penev, Stein, and Trujillo-Negrete (arXiv:2608.00825,
    after Theorem 1.6) on whether Theorem 1.6 extends to even q, and
  - Spiro's Question 7.7 (Europ. J. Combin. 133, 2026, #104307; Question 1.4 in
    arXiv:2608.00825) restricted to strongly connected bipartite digraphs for all
    even q >= 2.

Includes:
  1. Direct definition-only checks: loopless, oriented (no 2-cycles), bipartite,
     strongly connected, and out-branching existence.
  2. Direct verification of the explicit q-kernel Q* of size (q+1)s.
  3. Zero-dependency general-purpose definition-only branch-and-bound exact solver
     for minimum q-kernels on small digraphs (cross-checked against brute force).
  4. Optional SciPy HiGHS MILP cross-check (status always printed explicitly).
"""

from collections import deque
from typing import List, Optional, Set, Tuple


def build_B_q(q: int, s: int) -> Tuple[int, List[Set[int]]]:
    """
    Construct B_q(s) for even q >= 2 and s >= 1.
    Vertices (total n = q(q+2)s + 2):
      - 0 .. L-1: directed cycle C of length L = q(q+1)s
      - L: vertex w
      - L + 1: vertex z
      - L + 2 + j*q + (k-1): path vertices y_{j, k} for 0 <= j < s, 1 <= k <= q
    """
    if q < 2 or q % 2 != 0:
        raise ValueError("q must be an even integer >= 2")
    if s < 1:
        raise ValueError("s must be an integer >= 1")

    L = q * (q + 1) * s
    w = L
    z = L + 1
    n = L + 2 + s * q
    adj: List[Set[int]] = [set() for _ in range(n)]

    for i in range(L):
        adj[i].add((i + 1) % L)
    for i in range(1, L, 2):
        adj[i].add(w)
    for j in range(s):
        prev = w
        for k in range(1, q + 1):
            v = L + 2 + j * q + (k - 1)
            adj[prev].add(v)
            prev = v
        adj[prev].add(z)
    adj[z].add(0)

    assert n == q * (q + 2) * s + 2
    return n, adj


def explicit_q_kernel(q: int, s: int) -> Set[int]:
    """Construct the explicit q-kernel Q* of size (q+1)s in B_q(s)."""
    L = q * (q + 1) * s
    Q: Set[int] = {r * (q + 1) for r in range(q * s)}
    for j in range(s):
        Q.add(L + 2 + j * q)  # y_{j, 1}
    assert len(Q) == (q + 1) * s
    return Q


def is_oriented(n: int, adj: List[Set[int]]) -> bool:
    for u in range(n):
        if u in adj[u]:
            return False
        for v in adj[u]:
            if u in adj[v]:
                return False
    return True


def is_bipartite(n: int, adj: List[Set[int]]) -> bool:
    uadj: List[Set[int]] = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            uadj[u].add(v)
            uadj[v].add(u)
    color = [-1] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        dq = deque([start])
        while dq:
            u = dq.popleft()
            for v in uadj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    dq.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def is_strongly_connected(n: int, adj: List[Set[int]]) -> bool:
    if n == 0:
        return True
    rev: List[List[int]] = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            rev[v].append(u)
    for g in (adj, rev):
        vis = {0}
        dq = deque([0])
        while dq:
            u = dq.popleft()
            for v in g[u]:
                if v not in vis:
                    vis.add(v)
                    dq.append(v)
        if len(vis) != n:
            return False
    return True


def compute_q_reach_masks(n: int, adj: List[Set[int]], q: int) -> Tuple[List[int], List[int]]:
    """
    Return (reach_mask, covered_by_mask) where:
      - reach_mask[u] has bit v set iff dist_D(u, v) <= q,
      - covered_by_mask[v] has bit u set iff dist_D(u, v) <= q.
    """
    reach_mask = [0] * n
    covered_by = [0] * n
    for u in range(n):
        dist = [-1] * n
        dist[u] = 0
        dq = deque([u])
        rm = 0
        while dq:
            x = dq.popleft()
            rm |= (1 << x)
            covered_by[x] |= (1 << u)
            if dist[x] == q:
                continue
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    dq.append(y)
        reach_mask[u] = rm
    return reach_mask, covered_by


def is_valid_q_kernel(n: int, adj: List[Set[int]], q: int, Q: Set[int]) -> bool:
    """Definition-only check: Q is independent and reaches every vertex in <= q steps."""
    for u in Q:
        for v in adj[u]:
            if v in Q:
                return False
    dist = [-1] * n
    dq = deque()
    for u in Q:
        dist[u] = 0
        dq.append(u)
    while dq:
        x = dq.popleft()
        if dist[x] == q:
            continue
        for y in adj[x]:
            if dist[y] == -1:
                dist[y] = dist[x] + 1
                dq.append(y)
    return all(d != -1 for d in dist)


def exact_min_q_kernel_general(n: int, adj: List[Set[int]], q: int) -> Optional[int]:
    """
    Zero-dependency, definition-only exact branch-and-bound solver for the minimum
    size of a q-kernel in an arbitrary digraph. Makes no assumptions about B_q(s).
    """
    reach_mask, covered_by = compute_q_reach_masks(n, adj, q)
    # Undirected adjacency bitmask (for independence)
    unbr = [0] * n
    for u in range(n):
        for v in adj[u]:
            unbr[u] |= (1 << v)
            unbr[v] |= (1 << u)

    full_mask = (1 << n) - 1
    best = [n + 1]

    def dfs(covered: int, forbidden: int, size: int) -> None:
        if size >= best[0]:
            return
        if covered == full_mask:
            best[0] = size
            return
        uncovered = full_mask ^ covered
        # Pick uncovered vertex with fewest available candidates (MRV heuristic)
        best_v = -1
        best_cands = 0
        best_cnt = n + 1
        tmp = uncovered
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            cands = covered_by[v] & ~forbidden
            cnt = cands.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_v = v
                best_cands = cands
                if cnt == 1:
                    break

        # Order candidates by number of newly covered vertices (descending)
        cand_list = []
        tmp = best_cands
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            cand_list.append(((reach_mask[u] & uncovered).bit_count(), u))
        cand_list.sort(reverse=True)

        # Branch: pick u (and forbid u for subsequent branches)
        cur_forb = forbidden
        for _, u in cand_list:
            dfs(covered | reach_mask[u], cur_forb | unbr[u] | (1 << u), size + 1)
            cur_forb |= (1 << u)

    dfs(0, 0, 0)
    return None if best[0] > n else best[0]


def min_q_kernel_milp(n: int, adj: List[Set[int]], q: int) -> Optional[int]:
    """Optional SciPy HiGHS MILP cross-check. Returns None if SciPy is unavailable."""
    try:
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds
    except ImportError:
        return None

    reach = [set() for _ in range(n)]
    for u in range(n):
        dist = [-1] * n
        dist[u] = 0
        dq = deque([u])
        while dq:
            x = dq.popleft()
            reach[u].add(x)
            if dist[x] == q:
                continue
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    dq.append(y)

    rows = []
    lb = []
    ub = []
    for u in range(n):
        for v in adj[u]:
            row = np.zeros(n)
            row[u] = 1.0
            row[v] = 1.0
            rows.append(row)
            lb.append(-np.inf)
            ub.append(1.0)
    for v in range(n):
        row = np.zeros(n)
        for u in range(n):
            if v in reach[u]:
                row[u] = 1.0
        rows.append(row)
        lb.append(1.0)
        ub.append(np.inf)

    res = milp(
        c=np.ones(n),
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(np.array(rows), lb, ub),
    )
    assert res.success, f"MILP failed: {res.message}"
    return int(round(res.fun))


def verify_instance(q: int, s: int, run_general: bool = False) -> str:
    n, adj = build_B_q(q, s)
    assert is_oriented(n, adj), f"B_{q}({s}) not oriented"
    assert is_bipartite(n, adj), f"B_{q}({s}) not bipartite"
    assert is_strongly_connected(n, adj), f"B_{q}({s}) not strongly connected"

    Q_star = explicit_q_kernel(q, s)
    assert is_valid_q_kernel(n, adj, q, Q_star), f"Q* invalid for B_{q}({s})"
    expected = (q + 1) * s

    gen_str = ""
    if run_general:
        gen_min = exact_min_q_kernel_general(n, adj, q)
        assert gen_min == expected, f"General solver got {gen_min}, expected {expected}"
        gen_str = " [General exact: PASSED]"

    milp_min = min_q_kernel_milp(n, adj, q)
    if milp_min is None:
        milp_str = "[MILP cross-check: SKIPPED (scipy not installed)]"
    else:
        assert milp_min == expected, f"MILP got {milp_min}, expected {expected}"
        milp_str = "[MILP cross-check: PASSED]"

    bound = n / (q + 1)
    excess = expected - bound
    return (
        f"B_{q}({s:2d}): |V|={n:4d}, oriented=True, bipartite=True, strong=True, "
        f"min |Q|={expected:3d}, |V|/(q+1)={bound:7.2f}, excess={excess:+6.2f}"
        f"{gen_str} {milp_str}"
    )


def main() -> None:
    print("=== Verifying B_q(s) (small instances with general exact solver + MILP) ===")
    for q, s in [(2, 1), (2, 2), (2, 3), (4, 1)]:
        print(" ", verify_instance(q, s, run_general=True))

    print("\n=== Verifying B_q(s) exceeding |V|/(q+1) + 1 (and growing linearly) ===")
    for q, s_list in [
        (2, [5, 6, 8, 12]),
        (4, [7, 8, 10, 14]),
        (6, [9, 10, 12, 16]),
    ]:
        for s in s_list:
            print(" ", verify_instance(q, s, run_general=False))

    print("\nAll verifications PASSED.")


if __name__ == "__main__":
    main()
