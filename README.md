# Linear-Excess Counterexamples for Even $q$-Kernels in Strongly Connected Bipartite Digraphs

> **Summary.**
> In *Small $q$-kernels in digraphs* ([arXiv:2608.00825](https://arxiv.org/abs/2608.00825), August 2026), Irena Penev, Maya Stein, and Ana Trujillo-Negrete proved (Theorem 1.6) that for every **odd** integer $q \ge 3$, every source-free bipartite digraph $D$ containing an out-branching admits a $q$-kernel $Q$ of size $|Q| \le \frac{|V(D)|}{q+1} + 1$, resolving Spiro's Question 7.7 (*Europ. J. Combin.* 133, 2026, #104307; Question 1.4 in arXiv:2608.00825) affirmatively for strongly connected bipartite digraphs and odd $q$. They left open whether the result extends to **even** $q$.
>
> This short note answers that question **negatively** in a strong asymptotic form: for every **even** integer $q \ge 2$ and every integer $s \ge 1$, we construct an explicit simple, oriented, **strongly connected**, bipartite digraph $`B_q(s)`$ on $q(q+2)s + 2$ vertices whose exact minimum $q$-kernel size is
>
> $$(q+1)s \;=\; \frac{q+1}{q(q+2)}\bigl(|V(B_q(s))| - 2\bigr) \;=\; \frac{|V(B_q(s))|}{q+1} + \frac{s-2}{q+1}.$$
>
> Thus not only does the additive $+1$ bound fail for every even $q \ge 2$, **no** additive constant $`O_q(1)`$ suffices: the excess over $|V|/(q+1)$ grows linearly as $`\frac{1}{q(q+1)(q+2)}|V| - O(1)`$. Together with Theorem 1.6 of Penev–Stein–Trujillo-Negrete, this completely establishes the parity dichotomy for Spiro's Question 7.7 on strongly connected bipartite digraphs: **affirmative if and only if $q$ is odd**.
>
> *(Note: An earlier Lean-formalized note by the Omega Institute refuted the exact $+1$ constant of Theorem 1.6 for $q = 4$ via a single $29$-vertex digraph with an out-branching. The family $`B_q(s)`$ constructed here is strongly connected and oriented, covers every even $q \ge 2$, determines the exact minimum $q$-kernel size, and proves a linear $\Omega_q(|V|)$ excess ruling out any $`O_q(1)`$ additive bound.)*

---

## Definitions

- A **digraph** $D = (V, A)$ is finite and loopless; it is **oriented** if it has no directed $2$-cycles, and **bipartite** if its underlying undirected graph is bipartite.
- For an integer $q \ge 2$, a **$q$-kernel** of $D$ is an independent set $Q \subseteq V(D)$ such that every vertex $v \in V(D)$ is reachable from $Q$ by a directed path of length at most $q$.

---

## Construction of $`B_q(s)`$

Fix an even integer $q \ge 2$ and an integer $s \ge 1$, and set $L = q(q+1)s$ (even, $L \ge 6 > q$). The digraph $`B_q(s)`$ has $n = L + sq + 2 = q(q+2)s + 2$ vertices:

1. A directed cycle $`C = c_0 \to c_1 \to \dots \to c_{L-1} \to c_0`$ of length $L$.
2. Two vertices $w$ and $z$.
3. $s$ internally disjoint directed paths $`w \to y_{j,1} \to y_{j,2} \to \dots \to y_{j,q} \to z`$ ($1 \le j \le s$), each of length $q + 1$.
4. Arcs $`c_{2i+1} \to w`$ from every odd-indexed vertex of $C$ to $w$ ($0 \le i < L/2$).
5. The single return arc $`z \to c_0`$.

Since $q$ and $L$ are even, placing $`c_{\mathrm{even}}, w, y_{j,\mathrm{even}}`$ in $U$ and $`c_{\mathrm{odd}}, z, y_{j,\mathrm{odd}}`$ in $V$ gives a valid bipartition. Every vertex lies on a directed cycle through $w$ and $z$, so $`B_q(s)`$ is **strongly connected**, **oriented**, and **bipartite**.

---

## Theorem and Proof Overview (see `proof.tex` for full proof)

**Theorem.** For every even $q \ge 2$ and every $s \ge 1$, the minimum $q$-kernel size of $`B_q(s)`$ is **exactly** $(q+1)s$.

- **No shortcuts into $`W := \{c_q, c_{q+1}, \dots, c_{L-1}\}`$:** Any path from outside $C$ enters $C$ at $`c_0`$ via $`z \to c_0`$, so it has length $\ge q + 1$ to every vertex of $W$. Any path leaving $C$ and returning via $w$ and $z$ has length $q + 3 > q$. Thus $W$ must be covered purely along $C$ by $Q \cap V(C)$.
- **Case 1 ($w \notin Q$):** Each endpoint $`y_{j,q}`$ ($1 \le j \le s$) can only be reached within distance $q$ from $`\{w, y_{j,1}, \dots, y_{j,q}\}`$, forcing $\ge s$ vertices of $Q$ outside $C$. Covering $|W| = q(q+1)s - q$ vertices along $C$ forces at least $\lceil |W|/(q+1) \rceil = qs$ vertices in $Q \cap V(C)$, giving $|Q| \ge (q+1)s$.
- **Case 2 ($w \in Q$):** Independence forbids all odd-indexed vertices of $C$ from $Q$. Because $q$ is even, each even-indexed vertex of $C$ covers **exactly $q/2$** odd-indexed vertices of $C$, whereas $W$ contains **exactly $(L-q)/2 = (q(q+1)s - q)/2$** odd-indexed vertices. Hence $|Q \cap V(C)| \ge (q+1)s - 1$, and adding $w \in Q$ again yields $|Q| \ge (q+1)s$.
- **Matching upper bound:** $`Q^* = \{c_{r(q+1)} : 0 \le r < qs\} \cup \{y_{j,1} : 1 \le j \le s\}`$ is an independent $q$-kernel of size $(q+1)s$ (with $`c_{q+1} \to w`$ covering $w$, and $`y_{1,1}`$ reaching $z$ in $q$ steps).

---

## Verification

Run the standalone, zero-dependency Python verifier (pure-Python definition-only branch-and-bound solver + optional SciPy MILP cross-check with explicit status) and unit test suite:

```bash
python3 -W error verify.py
python3 -W error -m unittest test_verify.py -v
```

| Instance | Vertices | Oriented & Bipartite & Strong | Exact $`\min \lvert Q \rvert`$ | $`\lvert V \rvert/(q+1)`$ | Excess over $`\lvert V \rvert/(q+1)`$ | Asymptotic ratio |
|---|---:|---|---:|---:|---:|---|
| $`B_2(6)`$ | 50 | Yes | 18 | 16.67 | +1.33 | $3/8 = 0.3750 > 1/3$ |
| $`B_2(12)`$ | 98 | Yes | 36 | 32.67 | +3.33 | $3/8 = 0.3750 > 1/3$ |
| $`B_4(8)`$ | 194 | Yes | 40 | 38.80 | +1.20 | $5/24 \approx 0.2083 > 1/5$ |
| $`B_4(14)`$ | 338 | Yes | 70 | 67.60 | +2.40 | $5/24 \approx 0.2083 > 1/5$ |
| $`B_6(10)`$ | 482 | Yes | 70 | 68.86 | +1.14 | $7/48 \approx 0.1458 > 1/7$ |
| $`B_6(16)`$ | 770 | Yes | 112 | 110.00 | +2.00 | $7/48 \approx 0.1458 > 1/7$ |

---

## Files

- `README.md` — Problem statement, construction, proof overview, and verification summary.
- `proof.tex` — Complete, self-contained LaTeX proof of Theorem 1 and its corollary.
- `verify.py` — Standalone zero-dependency Python verifier with definition-only exact solver and explicit SciPy MILP cross-check.
- `test_verify.py` — Automated unit tests (including brute-force equivalence on 100 random small bipartite digraphs).
