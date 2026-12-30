#!/usr/bin/env python3
"""
verify_sparse_is.py: Zero-dependency deterministic verifier for finite-N exact
identities, combinatorial lower bounds, tree alternating sums, and fixed-d
variance brackets in:

  "Variance, Edge Projections, and Gaussian Fluctuations of the Independence
   Number of Sparse Random Graphs" (James Kurz, 2026).

Runs strictly with Python 3 standard library under `python3 -B -W error`.
No theorem in the manuscript rests on numerical verification; every check here
is an independent exact or deterministic cross-check.
"""

from __future__ import annotations

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
import itertools
import math
import random
import sys


def popcount(x: int) -> int:
    """Population count with Python 3.9 fallback."""
    return x.bit_count() if hasattr(x, "bit_count") else bin(x).count("1")


def alpha_info(n: int, adj: list[int]) -> tuple[int, int, list[int]]:
    """Return (alpha(G), compulsory_mask, all_max_is_masks) for an n-vertex graph."""
    best = 0
    inter = (1 << n) - 1
    sets: list[int] = []
    for s_mask in range(1 << n):
        ok = True
        rem = s_mask
        while rem:
            lb = rem & -rem
            v = lb.bit_length() - 1
            if adj[v] & s_mask:
                ok = False
                break
            rem ^= lb
        if ok:
            c = popcount(s_mask)
            if c > best:
                best = c
                inter = s_mask
                sets = [s_mask]
            elif c == best:
                inter &= s_mask
                sets.append(s_mask)
    return best, inter, sets


def build_adj(n: int, pairs: list[tuple[int, int]], mask: int) -> list[int]:
    adj = [0] * n
    for idx, (u, v) in enumerate(pairs):
        if (mask >> idx) & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def alpha_dp(n: int, adj: list[int]) -> list[int]:
    """Compute alpha(G[U]) for every subset U of [n] via exact bitmask DP."""
    dp = [0] * (1 << n)
    for mask in range(1, 1 << n):
        lb = mask & -mask
        v = lb.bit_length() - 1
        r_out = dp[mask ^ lb]
        r_in = 1 + dp[(mask ^ lb) & ~adj[v]]
        dp[mask] = r_in if r_in > r_out else r_out
    return dp


def check_1_cov_identity() -> None:
    """Exact verification of Cov(A_N, E_N) = -p B_N(p) on G(5, p) over Q."""
    n = 5
    pairs = list(itertools.combinations(range(n), 2))
    p = Fraction(2, 7)
    q = 1 - p
    ea = eb = eae = ee = Fraction(0)
    for mask in range(1 << len(pairs)):
        a, inter, _ = alpha_info(n, build_adj(n, pairs, mask))
        e_cnt = popcount(mask)
        w = (p ** e_cnt) * (q ** (len(pairs) - e_cnt))
        k_comp = popcount(inter)
        ea += w * a
        eb += w * Fraction(k_comp * (k_comp - 1), 2)
        eae += w * a * e_cnt
        ee += w * e_cnt
    residual = (eae - ea * ee) + p * eb
    assert residual == 0, f"Cov(A,E) + p B_N(p) = {residual} != 0"
    print(f"[PASS] Check 1: Cov(A_5, E_5) + p B_5(p) = {residual} (exact over Q, 2^10 graphs)")


def check_2_backbone_superadditivity() -> None:
    """Exact path derivative and superadditivity (eq. (25)) at s=6 (n=m=3)."""
    n = 6
    pairs = list(itertools.combinations(range(n), 2))
    info = [alpha_info(n, build_adj(n, pairs, m))[:2] for m in range(1 << 15)]
    edge_type = [0 if v < 3 else (1 if u >= 3 else 2) for u, v in pairs]
    type_masks = [
        sum(1 << idx for idx in range(15) if edge_type[idx] == t) for t in range(3)
    ]
    type_counts = [3, 3, 9]

    def expected_val(ps: list[Fraction], fn) -> Fraction:
        total = Fraction(0)
        for m in range(1 << 15):
            w = Fraction(1)
            for t in range(3):
                e_cnt = popcount(m & type_masks[t])
                w *= (ps[t] ** e_cnt) * ((1 - ps[t]) ** (type_counts[t] - e_cnt))
            total += w * fn(info[m])
        return total

    d = Fraction(1)
    nn, mm, s = 3, 3, 6

    def path_p(th: Fraction) -> list[Fraction]:
        return [d / nn + th * (d / s - d / nn), d / mm + th * (d / s - d / mm), th * d / s]

    th = Fraction(1, 2)
    ps = path_p(th)
    h = Fraction(1, 4000)
    num_deriv = (
        expected_val(path_p(th + h), lambda x: x[0])
        - expected_val(path_p(th - h), lambda x: x[0])
    ) / (2 * h)

    def exact_integrand(x: tuple[int, int]) -> Fraction:
        k1 = popcount(x[1] & 7)
        k2 = popcount(x[1] >> 3)
        return (d * nn * mm / (2 * s)) * (
            Fraction(k1 * (k1 - 1), nn * nn) / (1 - ps[0])
            + Fraction(k2 * (k2 - 1), mm * mm) / (1 - ps[1])
            - Fraction(2 * k1 * k2, nn * mm) / (1 - ps[2])
        )

    formula_deriv = expected_val(ps, exact_integrand)
    diff = abs(float(num_deriv - formula_deriv))
    assert diff < 1e-8, f"Path derivative mismatch: {diff}"

    h6 = expected_val(path_p(Fraction(1)), lambda x: x[0])
    two_h3 = expected_val(path_p(Fraction(0)), lambda x: x[0])
    gap = h6 - two_h3
    assert gap >= -d, f"Superadditivity violated: H_6 - 2 H_3 = {float(gap)} < -{float(d)}"
    print(
        f"[PASS] Check 2: Backbone path derivative agrees to {diff:.2e}; "
        f"H_6 - 2 H_3 = {float(gap):.6f} >= -d = -1 (2^15 graphs)"
    )


def check_3_fixed_size_telescoping() -> None:
    """Exact verification of Var(V) = sum_k (U_k(1) - U_k(0)) at N=4, T=1 over Q."""
    p = Fraction(1, 3)
    q = 1 - p

    def graph_alphas(n: int) -> tuple[list[tuple[int, int]], list[int]]:
        prs = list(itertools.combinations(range(n), 2))
        vals = [alpha_info(n, build_adj(n, prs, m))[0] for m in range(1 << len(prs))]
        return prs, vals

    prs4, a4 = graph_alphas(4)
    prs3, _ = graph_alphas(3)

    def pw(e_cnt: int, tot: int) -> Fraction:
        return (p ** e_cnt) * (q ** (tot - e_cnt))

    def c_cov(prs: list[tuple[int, int]], alphas: list[int], k: int) -> Fraction:
        ins = [idx for idx, (_, b) in enumerate(prs) if b < k]
        sh = sum(1 << idx for idx in ins)
        cond: dict[int, Fraction] = defaultdict(Fraction)
        for m in range(1 << len(prs)):
            out = m & ~sh
            cond[m & sh] += pw(popcount(out), len(prs) - len(ins)) * alphas[m]
        return sum(
            (pw(popcount(c), len(ins)) * v * v for c, v in cond.items()),
            Fraction(0),
        )

    cs = [c_cov(prs4, a4, k) for k in range(5)]
    ea = sum((pw(popcount(m), 6) * a4[m] for m in range(64)), Fraction(0))
    ea2 = sum((pw(popcount(m), 6) * a4[m] * a4[m] for m in range(64)), Fraction(0))
    var4 = ea2 - ea * ea
    assert var4 == cs[4] - cs[0], "Var != C_4 - C_0"

    inf3 = [alpha_info(3, build_adj(3, prs3, m)) for m in range(8)]

    def u_val(k: int, v: Fraction) -> Fraction:
        ins = [idx for idx, (_, b) in enumerate(prs3) if b < k]
        sh = sum(1 << idx for idx in ins)
        tot = Fraction(0)
        for m1 in range(8):
            for m2 in range(8):
                if (m1 & sh) != (m2 & sh):
                    continue
                w = pw(popcount(m1), 3) * pw(popcount(m2 & ~sh), 3 - len(ins))
                for s1 in range(8):
                    if not any((s_set & s1) == 0 for s_set in inf3[m1][2]):
                        continue
                    for s2 in range(8):
                        if not any((s_set & s2) == 0 for s_set in inf3[m2][2]):
                            continue
                        ww = w
                        for i in range(3):
                            b1 = (s1 >> i) & 1
                            b2 = (s2 >> i) & 1
                            pa = p if b1 else q
                            pb = p if b2 else q
                            if i < k:
                                ww *= pa * (v * (1 if b1 == b2 else 0) + (1 - v) * pb)
                            else:
                                ww *= pa * pb
                        tot += ww
        return tot

    residuals = [cs[k + 1] - cs[k] - (u_val(k, Fraction(1)) - u_val(k, Fraction(0))) for k in range(4)]
    assert all(r == 0 for r in residuals), f"Nonzero telescoping residuals: {residuals}"
    print(f"[PASS] Check 3: Fixed-size telescoping Var(V) = sum_k (U_k(1)-U_k(0)) exact (N=4, residuals={residuals})")


def check_4_shared_star_derivative() -> None:
    """Verify (D) and (D') on 40 deterministic pairs of 5-vertex graphs sharing k=3."""
    rng = random.Random(2026)
    prs5 = list(itertools.combinations(range(5), 2))
    pp, qq = 0.3, 0.7
    v0, h = 0.45, 1e-5
    max_deriv_err = 0.0
    max_ratio = 0.0

    for _ in range(40):
        m1 = sum((rng.random() < 0.4) << i for i in range(10))
        m2 = sum((rng.random() < 0.4) << i for i in range(10))
        for i, (_, b) in enumerate(prs5):
            if b < 3:
                m2 = (m2 & ~(1 << i)) | (m1 & (1 << i))
        s1_sets = sorted(alpha_info(5, build_adj(5, prs5, m1))[2])
        s2_sets = sorted(alpha_info(5, build_adj(5, prs5, m2))[2], reverse=True)
        ok1 = [next((s for s in s1_sets if (s & st) == 0), None) for st in range(32)]
        ok2 = [next((s for s in s2_sets if (s & st) == 0), None) for st in range(32)]

        def wt(st1: int, st2: int, v: float) -> float:
            w = 1.0
            for i in range(5):
                b1 = (st1 >> i) & 1
                b2 = (st2 >> i) & 1
                pa = pp if b1 else qq
                pb = pp if b2 else qq
                if i < 3:
                    w *= pa * (v * (1.0 if b1 == b2 else 0.0) + (1.0 - v) * pb)
                else:
                    w *= pa * pb
            return w

        def u_fn(v: float) -> float:
            return sum(
                wt(a, b, v)
                for a in range(32)
                if ok1[a] is not None
                for b in range(32)
                if ok2[b] is not None
            )

        num = (u_fn(v0 + h) - u_fn(v0 - h)) / (2.0 * h)

        def is_piv(ok: list[int | None], st: int, i: int) -> bool:
            return (ok[st & ~(1 << i)] is not None) and (ok[st | (1 << i)] is None)

        d_exact = pp * qq * sum(
            wt(a, b, v0) * sum(is_piv(ok1, a, i) and is_piv(ok2, b, i) for i in range(3))
            for a in range(32)
            for b in range(32)
        )
        d_bound = (pp / qq) * sum(
            wt(a, b, v0) * popcount(ok1[a] & ok2[b] & 7)
            for a in range(32)
            if ok1[a] is not None
            for b in range(32)
            if ok2[b] is not None
        )
        max_deriv_err = max(max_deriv_err, abs(num - d_exact))
        assert d_exact <= d_bound + 1e-12
        if d_bound > 0:
            max_ratio = max(max_ratio, d_exact / d_bound)

    assert max_deriv_err < 1e-8
    print(
        f"[PASS] Check 4: Shared-star (D) matches numeric derivative to {max_deriv_err:.2e}; "
        f"max (D)/(D') = {max_ratio:.4f} <= 1 (40 pairs)"
    )


def check_5_weighted_second_moment() -> None:
    """Exact verification of eq. (19) weighted second moment at N=5, j=2."""
    n, j = 5, 2
    pairs = list(itertools.combinations(range(n), 2))
    p = Fraction(3, 10)
    q = 1 - p
    r = Fraction(37, 100)
    d2 = 1 + (r - p) * (r - p) / (p * q)
    r2 = r * r / (p * d2)
    l1 = r / p
    l0 = (1 - r) / q
    perms = list(itertools.permutations(range(n)))
    sets = [sum(1 << i for i in c) for c in itertools.combinations(range(n), j)]

    def is_admissible(adj: list[int], s_mask: int, tag: tuple[int, ...]) -> bool:
        for i in range(n):
            if ((s_mask >> i) & 1) and (adj[i] & s_mask):
                return False
        for v in range(n):
            if (s_mask >> v) & 1:
                continue
            nbrs = adj[v] & s_mask
            cnt = popcount(nbrs)
            if cnt == 0:
                return False
            if cnt == 1 and tag[nbrs.bit_length() - 1] > tag[v]:
                return False
        return True

    ez2 = Fraction(0)
    p_pair: dict[tuple[int, int], Fraction] = defaultdict(Fraction)
    inv_perms = Fraction(1, len(perms))

    for mask in range(1 << 10):
        adj = build_adj(n, pairs, mask)
        e_cnt = popcount(mask)
        w_graph = (p ** e_cnt) * (q ** (10 - e_cnt)) * inv_perms
        for tag in perms:
            good = [s for s in sets if is_admissible(adj, s, tag)]
            if not good:
                continue
            lw = (l1 ** e_cnt) * (l0 ** (9 - e_cnt))
            z_val = lw * len(good)
            ez2 += w_graph * z_val * z_val
            for s1 in good:
                for s2 in good:
                    ab = 1 if s1 == s2 else 2
                    p_pair[(s1, s2)] += (r2 ** e_cnt) * ((1 - r2) ** (10 - ab - e_cnt)) * inv_perms

    rhs = Fraction(0)
    for (s1, s2), prob in p_pair.items():
        if s1 == s2:
            rhs += q * (d2 ** 9) * prob
        else:
            rhs += ((1 - r) ** 2) * (d2 ** 8) * prob

    assert ez2 == rhs, f"Weighted second moment mismatch: {ez2} != {rhs}"
    print(
        f"[PASS] Check 5: Weighted second moment E[Z^2] = formula = {float(ez2):.10f} "
        f"(exact over Q, N=5, j=2, 1024 graphs x 120 tag orders)"
    )


def check_6_bipartite_min_edges() -> None:
    """Exhaustive check of minimum edges >= ceil(4s/3) in difference bipartite graph."""
    expected = {1: None, 2: 3, 3: 4}
    for s in (1, 2, 3):
        min_e = None
        for mask in range(1 << (s * s)):
            e_cnt = popcount(mask)
            if min_e is not None and e_cnt >= min_e:
                continue
            mat = [[(mask >> (a * s + b)) & 1 for b in range(s)] for a in range(s)]
            if any(sum(row) == 0 for row in mat):
                continue
            if any(sum(mat[a][b] for a in range(s)) == 0 for b in range(s)):
                continue
            for tag in itertools.permutations(range(2 * s)):
                ok = True
                for a in range(s):
                    nbrs = [b for b in range(s) if mat[a][b]]
                    if len(nbrs) == 1 and tag[s + nbrs[0]] > tag[a]:
                        ok = False
                        break
                if ok:
                    for b in range(s):
                        nbrs = [a for a in range(s) if mat[a][b]]
                        if len(nbrs) == 1 and tag[nbrs[0]] > tag[s + b]:
                            ok = False
                            break
                if ok:
                    min_e = e_cnt
                    break
        bound = (4 * s + 2) // 3
        assert min_e == expected[s], f"s={s}: got {min_e}, expected {expected[s]}"
        assert min_e is None or min_e >= bound
    print("[PASS] Check 6: Difference bipartite graph min edges: s=1 impossible, s=2 -> 3, s=3 -> 4 (matches ceil(4s/3))")


def check_7_adjacent_d2_and_tree_identity() -> None:
    """Verify Lemma 6.1 (1000 graphs) and Universal Tree Identity F(T)=(-1)^{k-1} (875 trees)."""
    rng = random.Random(2026)

    # 1,000 random graphs for D^2_{X,Y} = -Delta_X Delta_Y
    for rep in range(1000):
        n = 8
        p = 0.1 + 0.6 * (rep % 10) / 9.0
        adj = [0] * (n + 2)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        for i in range(n):
            if rng.random() < p:
                adj[i] |= 1 << n
                adj[n] |= 1 << i
            if rng.random() < p:
                adj[i] |= 1 << (n + 1)
                adj[n + 1] |= 1 << i
        adj[n] |= 1 << (n + 1)
        adj[n + 1] |= 1 << n
        dp = alpha_dp(n + 2, adj)
        mg = (1 << n) - 1
        a0 = dp[mg]
        ax = dp[mg | (1 << n)]
        ay = dp[mg | (1 << (n + 1))]
        axy = dp[mg | (1 << n) | (1 << (n + 1))]
        assert (axy - ax - ay + a0) == -((ax - a0) * (ay - a0))

    # 875 random Prufer trees for k = 2..12
    tree_count = 0
    for k in range(2, 13):
        reps = 100 if k <= 9 else 25
        for _ in range(reps):
            prufer = [rng.randrange(k) for _ in range(k - 2)]
            deg = [1] * k
            for x in prufer:
                deg[x] += 1
            adj = [0] * k
            for x in prufer:
                for y in range(k):
                    if deg[y] == 1:
                        adj[x] |= 1 << y
                        adj[y] |= 1 << x
                        deg[x] -= 1
                        deg[y] -= 1
                        break
            rem = [y for y in range(k) if deg[y] == 1]
            adj[rem[0]] |= 1 << rem[1]
            adj[rem[1]] |= 1 << rem[0]
            dp = alpha_dp(k, adj)
            f_val = 0
            for mask in range(1 << k):
                sign = -1 if ((k - popcount(mask)) & 1) else 1
                f_val += sign * dp[mask]
            assert f_val == (-1 if ((k - 1) & 1) else 1)
            tree_count += 1

    print(f"[PASS] Check 7: Adjacent D^2 = -Delta_X Delta_Y (1000/1000 graphs) and Universal Tree Identity ({tree_count}/{tree_count} trees)")


def lambert_w0(x: float) -> float:
    """Principal branch W_0(x) for x > 0 via Halley's method (stdlib only)."""
    w = math.log(1.0 + x) if x < 3.0 else math.log(x) - math.log(math.log(x))
    for _ in range(40):
        ew = math.exp(w)
        f = w * ew - x
        denom = ew * (w + 1.0) - (w + 2.0) * f / (2.0 * w + 2.0)
        step = f / denom
        w -= step
        if abs(step) < 1e-15:
            break
    return w


def bisect_root(fn, lo: float, hi: float) -> float:
    flo = fn(lo)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if abs(fmid) < 1e-15 or (hi - lo) < 1e-15:
            return mid
        if (flo > 0.0) == (fmid > 0.0):
            lo, flo = mid, fmid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def alpha_bls(d: float) -> float:
    w = lambert_w0(d) / d
    if d <= math.e:
        return w + 0.5 * d * w * w
    u = bisect_root(lambda t: math.exp(-d * math.exp(-d * t)) - t, 0.0, w - 1e-12)
    v = math.exp(-d * u)
    return 0.5 * (u + v + d * u * v)


def c_max_is(d: float) -> float:
    def phi(c: float) -> float:
        return -c * math.log(c) - (1.0 - c) * math.log(1.0 - c) - 0.5 * d * c * c + (1.0 - c) * math.log(1.0 - math.exp(-c * d))

    # Locate peak on fine grid, then bisect rightmost root
    best_c, best_v = 1e-4, -1e9
    for i in range(1, 2000):
        c = i / 2000.0
        val = phi(c)
        if val > best_v:
            best_v, best_c = val, c
    return bisect_root(phi, best_c, 0.999999)


def check_8_crossover_and_bracket_table() -> None:
    """Verify ODE crossover d_* and fixed-d bracket values (Table 2 of paper)."""
    def gap(d: float) -> float:
        w = lambert_w0(d) / d
        return (w + 0.5 * d * w * w) - c_max_is(d)

    d_star = bisect_root(gap, 15.0, 25.0)
    assert abs(d_star - 19.367227) < 1e-5, f"Unexpected crossover d_* = {d_star}"
    w_1937 = lambert_w0(19.37) / 19.37
    i_er_1937 = w_1937 + 0.5 * 19.37 * w_1937 * w_1937
    c_max_1937 = c_max_is(19.37)
    assert abs(i_er_1937 - 0.235715) < 1e-6, f"Unexpected I_ER(19.37) = {i_er_1937}"
    assert 0.235710 < c_max_1937 < 0.235711, f"Unexpected c_max(19.37) = {c_max_1937}"
    assert i_er_1937 > 0.235715 - 1e-6 > 0.235711 > c_max_1937
    assert gap(19.37) > 0.0

    # Verify Table 2 rows match to 5 decimal places
    expected_table = [
        (3.0, 0.53616, 0.35117, 0.08541, 0.23725),
        (4.0, 0.51108, 0.31395, 0.05396, 0.20626),
        (5.0, 0.50371, 0.29141, 0.03669, 0.18816),
        (6.0, 0.46838, 0.26218, 0.02630, 0.16546),
        (8.0, 0.40313, 0.21618, 0.01509, 0.13146),
        (10.0, 0.35557, 0.18481, 0.00958, 0.10948),
        (15.0, 0.27806, 0.13710, 0.00402, 0.07795),
        (20.0, 0.23077, 0.10993, 0.00211, 0.06101),
        (25.0, 0.19855, 0.09223, 0.00126, 0.05037),
        (100.0, 0.07176, 0.02918, 0.00004, 0.01502),
    ]
    for d, exp_ais, exp_am, exp_vmin, exp_vmax in expected_table:
        a_is = min(alpha_bls(d), c_max_is(d))
        a_m = (math.sqrt(1.0 + 2.0 * d * a_is) - 1.0) / d
        i_greedy = math.log(1.0 + d) / d
        v_min = 2.0 * i_greedy * i_greedy / (d + 2.0)
        v_max = 0.5 * (a_m + a_m * a_m)
        assert abs(round(a_is, 5) - exp_ais) <= 1e-5, f"d={d}: a_IS mismatch {a_is} vs {exp_ais}"
        assert abs(round(a_m, 5) - exp_am) <= 1e-5, f"d={d}: a_m mismatch {a_m} vs {exp_am}"
        assert abs(round(v_min, 5) - exp_vmin) <= 1e-5, f"d={d}: V_min mismatch {v_min} vs {exp_vmin}"
        assert abs(round(v_max, 5) - exp_vmax) <= 1e-5, f"d={d}: V_max mismatch {v_max} vs {exp_vmax}"

    # Verify Table 1 admissible-set root xi(d)
    for ex, exp_y, exp_shift in [(3, 11.01669, -9.90), (4, 15.00404, -14.43), (5, 19.12397, -19.70), (6, 23.33142, -25.60)]:
        d = float(10 ** ex)
        g = math.log(d)
        y = bisect_root(lambda t: 0.5 * t + math.log(t) - 1.0 - g, 1.0, 3.0 * g)

        def b_func(z: float) -> float:
            x = z / d
            h2 = -x * math.log(x) - (1.0 - x) * math.log(1.0 - x)
            return d * h2 - 0.5 * z * z - (d - z) * math.exp(-z) * (1.0 + 0.5 * z)

        xi = bisect_root(b_func, y - 1.0, y)
        w = math.sqrt(g) / d
        shift = (xi - y) / w
        assert abs(y - exp_y) < 1e-4, f"d=1e{ex}: y mismatch {y} vs {exp_y}"
        assert abs(shift - exp_shift) < 0.02, f"d=1e{ex}: shift mismatch {shift} vs {exp_shift}"

    # Verify O(g^4/d^2) residual ratio in eq. (7) converges toward -16/e^4 at large d
    with localcontext() as ctx:
        ctx.prec = 260
        e_val = Decimal(1).exp()
        e2 = e_val * e_val
        target_ratio = -Decimal(16) / (e2 * e2)
        ratios: list[float] = []
        for ex in (20, 40, 80):
            d_dec = Decimal(10) ** ex
            g_dec = d_dec.ln()
            y_dec = Decimal(2) * g_dec - Decimal(2) * (Decimal(2) * g_dec).ln() + Decimal(2)
            for _ in range(30):
                fy = y_dec / 2 + y_dec.ln() - 1 - g_dec
                dfy = Decimal("0.5") + Decimal(1) / y_dec
                y_dec -= fy / dfy
            corr = (y_dec * y_dec / 2 + y_dec * y_dec / e2 + y_dec * y_dec * y_dec / (2 * e2)) / (
                d_dec * (1 + y_dec / 2)
            )
            xi_dec = y_dec - corr
            for _ in range(25):
                x = xi_dec / d_dec
                h2 = -x * x.ln() - (1 - x) * (1 - x).ln()
                ez = (-xi_dec).exp()
                bz = d_dec * h2 - xi_dec * xi_dec / 2 - (d_dec - xi_dec) * ez * (1 + xi_dec / 2)
                dbz = (
                    ((1 - x) / x).ln()
                    - xi_dec
                    + ez * (1 + xi_dec / 2)
                    + (d_dec - xi_dec) * ez * (Decimal("0.5") + xi_dec / 2)
                )
                xi_dec -= bz / dbz
            resid = xi_dec - (y_dec - corr)
            ratio = float(resid * d_dec * d_dec / (g_dec ** 4))
            ratios.append(ratio)
        assert -0.30 < ratios[2] < ratios[1] < ratios[0] < -0.20, f"Unexpected O(g^4/d^2) ratios: {ratios}"
        assert abs(ratios[2] - float(target_ratio)) < 0.04, f"Ratio {ratios[2]} far from -16/e^4={float(target_ratio)}"

    print(
        f"[PASS] Check 8: Self-averaging ODE crossover d_* = {d_star:.6f} < 19.37 "
        f"(I_ER(19.37)={i_er_1937:.6f} > 0.235711 > c_max(19.37)={c_max_1937:.6f}); "
        f"all 10 Table 2 rows, Table 1 roots, and O(g^4/d^2) residual ratio "
        f"({ratios[0]:.3f}, {ratios[1]:.3f}, {ratios[2]:.3f} -> -16/e^4={float(target_ratio):.3f}) match"
    )


def main() -> int:
    check_1_cov_identity()
    check_2_backbone_superadditivity()
    check_3_fixed_size_telescoping()
    check_4_shared_star_derivative()
    check_5_weighted_second_moment()
    check_6_bipartite_min_edges()
    check_7_adjacent_d2_and_tree_identity()
    check_8_crossover_and_bracket_table()
    print("\nALL 8 DETERMINISTIC VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
