#!/usr/bin/env python3
"""Exact verifier: spectral gap of random 3-wire reversible circuits, and the parity wall.

Model (as in anthropics/crypto-notes, note "Random reversible circuits have spectral
gap Theta(1/n)", notes/000115-reversible-circuits-spectral-gap, commit a9d52cd):

  * n wires, each carrying one bit. A state of one string is an n-bit integer.
  * One random gate: choose 3 distinct wires uniformly, then apply a uniformly random
    permutation sigma of the 8 values those 3 wires can take. There are C(n,3) * 8!
    gates, all equally likely.
  * For t >= 1 the walk acts on t-tuples of distinct strings. T[y, x] is the
    probability that one random gate maps the tuple x to the tuple y.
  * A bias is a function on tuples that sums to zero. The spectral gap is
    1 - (largest |eigenvalue| of T on biases).

What this file checks, all with int / fractions.Fraction arithmetic (no floats):

  A. t = 1. T is a convolution on {0,1}^n, so the Walsh-Hadamard characters are its
     exact eigenvectors. The exact spectrum is lambda_S = C(n-|S|,3) / C(n,3).
     All eigenvalues are >= 0, the largest one on biases is (n-3)/n, so the gap at
     t = 1 is exactly 3/n, for n = 3..8. The closed-form transition row is checked
     against full gate enumeration at n = 3 and n = 4.
  B. t >= 1. The "first bit" function s(x) = (-1)^(bit 0 of the first string) is a
     bias and an exact eigenvector with eigenvalue 1 - 3/n at every tested (n, t).
     So the gap is at most 3/n at each of these instances.
  C. Parity wall. Each gate permutes {0,1}^n as 2^(n-3) disjoint copies of sigma, so
     its sign is sign(sigma)^(2^(n-3)). For n >= 4 that is +1: every gate is an even
     permutation. Checked exhaustively for all 161,280 gates at n = 4, exhaustively
     at n = 3 (where odd gates exist), and on fixed-seed samples at n = 5..8. The
     consequence: at t = 2^n - 1 and t = 2^n the function "sign of the permutation
     that produced the tuple" is a nonzero bias fixed by every gate, so its
     eigenvalue is exactly 1 and the gap is exactly 0.
  D. Reference comparison. At matched degree d = sum_{k<=3} C(n,k) (the number of
     strings one gate can reach from a given string), the gap a d-regular
     Ramanujan graph would have, 1 - 2*sqrt(d-1)/d, is compared with 3/n using
     exact integer inequalities and exact rational brackets for the ratio.

Stdlib only. Zero bare asserts. Deterministic output. Exit 0 iff every check passes.
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction
from itertools import combinations, permutations

EXPECTED_CHECKS = 157

_PASSED = [0]
_LINES: list[str] = []


class CheckFailed(Exception):
    """Raised by require() when a claimed equality or inequality does not hold."""


def require(cond: bool, msg: str) -> None:
    """Record a passing check or raise CheckFailed. Never compiled away by -O."""
    if cond is not True:
        raise CheckFailed(msg)
    _PASSED[0] += 1
    _LINES.append("PASS  " + msg)


def info(msg: str) -> None:
    _LINES.append("INFO  " + msg)


# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------

def comb(n: int, k: int) -> int:
    if n < 0 or k < 0 or k > n:
        return 0
    return math.comb(n, k)


def popcount(x: int) -> int:
    return bin(x).count("1")


def falling(a: int, m: int) -> int:
    r = 1
    for i in range(m):
        r *= a - i
    return r


def perm_sign(p: list[int] | tuple[int, ...]) -> int:
    """Exact sign of a permutation given as an image list (p[i] = image of i)."""
    seen = [False] * len(p)
    sign = 1
    for i in range(len(p)):
        if not seen[i]:
            j = i
            length = 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                length += 1
            if length % 2 == 0:
                sign = -sign
    return sign


def cycle_type(p: list[int] | tuple[int, ...]) -> tuple[int, ...]:
    """Sorted cycle lengths of a permutation given as an image list."""
    seen = [False] * len(p)
    lengths = []
    for i in range(len(p)):
        if not seen[i]:
            j = i
            length = 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                length += 1
            lengths.append(length)
    return tuple(sorted(lengths))


def fwht(a: list[int]) -> list[int]:
    """Exact Walsh-Hadamard transform: out[S] = sum_d a[d] * (-1)^popcount(d & S)."""
    a = list(a)
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2 * h):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j], a[j + h] = x + y, x - y
        h *= 2
    return a


class Wires:
    """Precomputed bit extraction / deposit tables for one triple of wires."""

    def __init__(self, n: int, w: tuple[int, int, int]) -> None:
        i, j, k = w
        self.mask = (1 << i) | (1 << j) | (1 << k)
        self.keep = ((1 << n) - 1) & ~self.mask
        self.dep = [((v & 1) << i) | (((v >> 1) & 1) << j) | (((v >> 2) & 1) << k)
                    for v in range(8)]
        self.ext = [((s >> i) & 1) | (((s >> j) & 1) << 1) | (((s >> k) & 1) << 2)
                    for s in range(1 << n)]

    def gate_perm(self, n: int, sigma: tuple[int, ...]) -> list[int]:
        """The permutation of {0,1}^n induced by applying sigma on these wires."""
        keep, dep, ext = self.keep, self.dep, self.ext
        return [(s & keep) | dep[sigma[ext[s]]] for s in range(1 << n)]


def all_wires(n: int) -> list[Wires]:
    return [Wires(n, w) for w in combinations(range(n), 3)]


SIGMAS = list(permutations(range(8)))
SIGMA_TYPES = [cycle_type(sg) for sg in SIGMAS]


def step_weights(n: int, t: int, wires: list[Wires], y: tuple[int, ...]):
    """Yield (x, k) such that P(one gate maps y to x) = k / (C(n,3) * falling(8, t)).

    For a fixed triple, a uniform sigma sends the m distinct 3-bit patterns that
    occur in y to an injective m-tuple of patterns, each with probability
    1 / falling(8, m). Bits off the triple are unchanged.
    """
    top = falling(8, t)
    for wr in wires:
        pats = [wr.ext[yc] for yc in y]
        distinct: list[int] = []
        for p in pats:
            if p not in distinct:
                distinct.append(p)
        idx = [distinct.index(p) for p in pats]
        m = len(distinct)
        k = top // falling(8, m)
        rest = [yc & wr.keep for yc in y]
        dep = wr.dep
        for phi in permutations(range(8), m):
            yield tuple(rest[c] | dep[phi[idx[c]]] for c in range(t)), k


def brute_row(n: int, t: int, wires: list[Wires], y: tuple[int, ...]) -> dict:
    """Exact distribution of g(y) by enumerating all C(n,3) * 8! gates."""
    counts: dict = {}
    for wr in wires:
        keep, dep, ext = wr.keep, wr.dep, wr.ext
        for sigma in SIGMAS:
            x = tuple((yc & keep) | dep[sigma[ext[yc]]] for yc in y)
            counts[x] = counts.get(x, 0) + 1
    total = len(wires) * len(SIGMAS)
    return {x: Fraction(c, total) for x, c in counts.items()}


def exact_row(n: int, t: int, wires: list[Wires], y: tuple[int, ...]) -> dict:
    denom = len(wires) * falling(8, t)
    acc: dict = {}
    for x, k in step_weights(n, t, wires, y):
        acc[x] = acc.get(x, 0) + k
    return {x: Fraction(k, denom) for x, k in acc.items()}


def fmt_fraction(q: Fraction, digits: int) -> str:
    """Exact decimal rendering of a nonnegative Fraction, rounded half up."""
    scale = 10 ** digits
    v = (q.numerator * scale * 2 + q.denominator) // (2 * q.denominator)
    whole, frac = divmod(v, scale)
    return f"{whole}.{frac:0{digits}d}" if digits else str(whole)


# ---------------------------------------------------------------------------
# A. t = 1: exact Walsh-Hadamard spectrum
# ---------------------------------------------------------------------------

def t1_row(n: int) -> list[Fraction]:
    """Closed form r[d] = T1[x ^ d, x]: probability a gate changes x by XOR-mask d.

    A gate on triple w can only produce d with support inside w, and given such w
    the uniform sigma hits the required 3-bit pattern with probability 1/8. So
    r[d] = #{triples containing supp(d)} / (8 * C(n,3)).
    """
    c3 = comb(n, 3)
    return [Fraction(comb(n - popcount(d), 3 - popcount(d)), 8 * c3) for d in range(1 << n)]


def part_a() -> None:
    info("--- A. t = 1: exact Walsh-Hadamard spectrum ---")
    for n in (3, 4):
        wires = all_wires(n)
        total = len(wires) * len(SIGMAS)
        require(total == comb(n, 3) * math.factorial(8),
                f"n={n}: gate count C(n,3)*8! = {total}")
        row = t1_row(n)
        bad = 0
        for y in range(1 << n):
            br = brute_row(n, 1, wires, (y,))
            for x in range(1 << n):
                if br.get((x,), Fraction(0)) != row[x ^ y]:
                    bad += 1
        require(bad == 0, f"n={n}: closed-form t=1 row equals full gate enumeration on all "
                f"{(1 << n) ** 2} entries")

    info("  n | top eigenvalue on biases | multiplicity | gap(t=1)")
    for n in range(3, 9):
        row = t1_row(n)
        require(sum(row) == 1, f"n={n}: t=1 transition row sums to exactly 1")
        D = 8 * comb(n, 3)
        num = [r * D for r in row]
        require(all(v.denominator == 1 for v in num),
                f"n={n}: row scales to integers with D = 8*C(n,3) = {D}")
        spec = fwht([int(v) for v in num])
        lam = [Fraction(spec[S], D) for S in range(1 << n)]
        require(all(lam[S] == Fraction(comb(n - popcount(S), 3), comb(n, 3))
                    for S in range(1 << n)),
                f"n={n}: exact spectrum lambda_S = C(n-|S|,3)/C(n,3) on all {1 << n} characters")
        if n <= 5:
            require(all(lam[S] == sum(row[d] * (-1) ** popcount(d & S) for d in range(1 << n))
                        for S in range(1 << n)),
                    f"n={n}: fast transform agrees with direct character sums")
        require(lam[0] == 1, f"n={n}: eigenvalue on the uniform vector is exactly 1")
        require(min(lam) >= 0, f"n={n}: every eigenvalue is >= 0 (T1 is positive semidefinite)")
        top = max(lam[1:])
        mult = sum(1 for S in range(1, 1 << n) if lam[S] == top)
        require(top == Fraction(n - 3, n),
                f"n={n}: largest eigenvalue on biases = {top} = (n-3)/n")
        if n >= 4:
            require(mult == n and all(lam[1 << u] == top for u in range(n)),
                    f"n={n}: it is attained exactly by the {n} single-bit characters")
        else:
            require(mult == (1 << n) - 1,
                    f"n={n}: all {mult} nontrivial eigenvalues equal 0 (one gate mixes fully)")
        gap = 1 - top
        require(gap == Fraction(3, n), f"n={n}: gap(t=1) = {gap} = 3/n exactly")
        info(f"  {n} | {top} | {mult} | {gap}")

    info("Exact reference walks on the same cube:")
    for n in range(3, 9):
        specf = fwht([1 if popcount(d) == 1 else 0 for d in range(1 << n)])
        lamf = [Fraction(specf[S], n) for S in range(1 << n)]
        require(all(lamf[S] == Fraction(n - 2 * popcount(S), n) for S in range(1 << n))
                and 1 - max(lamf[1:]) == Fraction(2, n),
                f"n={n}: single-bit-flip walk has lambda_S = (n-2|S|)/n and gap 2/n")
        specx = fwht([1] * (1 << n))
        require(specx[0] == 1 << n and all(v == 0 for v in specx[1:]),
                f"n={n}: uniform-XOR walk has gap exactly 1")


# ---------------------------------------------------------------------------
# B. t >= 1: the first-bit bias is an exact eigenvector
# ---------------------------------------------------------------------------

def injective_tuples(n: int, t: int) -> list[tuple[int, ...]]:
    return list(permutations(range(1 << n), t))


def part_b() -> None:
    info("--- B. t >= 1: exact first-bit eigenvector ---")
    rng = random.Random(115)

    # B1. Exact rows from the closed-form generator equal full gate enumeration.
    for (n, t, nrows) in ((3, 1, None), (3, 2, None), (3, 3, 12), (4, 1, None),
                          (4, 2, 6), (4, 3, 3), (5, 2, 2)):
        wires = all_wires(n)
        states = injective_tuples(n, t)
        picks = states if nrows is None else [states[i] for i in
                                              sorted(rng.sample(range(len(states)), nrows))]
        bad = sum(1 for y in picks if exact_row(n, t, wires, y) != brute_row(n, t, wires, y))
        require(bad == 0, f"n={n},t={t}: exact row generator equals enumeration of all "
                f"{len(wires) * len(SIGMAS)} gates on {len(picks)} of {len(states)} states")

    # B2. Full exact matrices at small sizes: stochastic and symmetric.
    for (n, t) in ((3, 1), (3, 2), (3, 3), (4, 1), (4, 2)):
        wires = all_wires(n)
        states = injective_tuples(n, t)
        rows = {y: exact_row(n, t, wires, y) for y in states}
        require(all(set(r) <= set(rows) for r in rows.values()),
                f"n={n},t={t}: gates map injective tuples to injective tuples")
        require(all(sum(r.values()) == 1 for r in rows.values()),
                f"n={n},t={t}: every row of the exact {len(states)}x{len(states)} matrix sums to 1")
        require(all(rows[x].get(y, 0) == p for y, r in rows.items() for x, p in r.items()),
                f"n={n},t={t}: exact matrix is symmetric (gate set is closed under inverse)")

    # B3. First-bit bias: T s = (1 - 3/n) s exactly, on every state.
    info("  (n,t) | states | eigenvalue of first-bit bias")
    for (n, t) in ((3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2),
                   (6, 1), (6, 2), (7, 1), (8, 1)):
        wires = all_wires(n)
        states = injective_tuples(n, t)
        denom = len(wires) * falling(8, t)
        s_sum = sum(1 - 2 * (y[0] & 1) for y in states)
        require(s_sum == 0, f"n={n},t={t}: first-bit function sums to 0 over {len(states)} "
                "tuples (it is a bias)")
        lam = Fraction(n - 3, n)
        bad = 0
        for y in states:
            acc = 0
            for x, k in step_weights(n, t, wires, y):
                acc += k if (x[0] & 1) == 0 else -k
            if Fraction(acc, denom) != lam * (1 - 2 * (y[0] & 1)):
                bad += 1
        require(bad == 0, f"n={n},t={t}: T s = (1-3/n) s = {lam} s exactly on all "
                f"{len(states)} states, so gap <= 3/n here")
        info(f"  ({n},{t}) | {len(states)} | {lam}")


# ---------------------------------------------------------------------------
# C. Parity wall: every gate is even for n >= 4
# ---------------------------------------------------------------------------

def part_c() -> None:
    info("--- C. Parity wall ---")
    sig_sign = [perm_sign(sg) for sg in SIGMAS]
    odd_sigma = sum(1 for v in sig_sign if v == -1)
    require(odd_sigma == 20160 and len(SIGMAS) == 40320,
            "S_8 has exactly 20160 odd and 20160 even permutations")

    # n = 3: the gate is sigma itself, so odd gates exist.
    (wr3,) = all_wires(3)
    mismatch = 0
    odd3 = 0
    for sg, sgn in zip(SIGMAS, sig_sign):
        sg_gate = perm_sign(wr3.gate_perm(3, sg))
        mismatch += sg_gate != sgn
        odd3 += sg_gate == -1
    require(mismatch == 0, "n=3: sign(gate) = sign(sigma) for all 40320 gates")
    require(odd3 == 20160, "n=3: exactly 20160 of 40320 gates are odd, so the wall needs n >= 4")

    # n = 4 and n = 5: exhaustive over every gate, with the fiber law on cycle types.
    wires4 = all_wires(4)
    for n in (4, 5):
        copies = 1 << (n - 3)
        total = 0
        odd = 0
        fiber_bad = 0
        for wr in (wires4 if n == 4 else all_wires(n)):
            for sg, ct in zip(SIGMAS, SIGMA_TYPES):
                g = wr.gate_perm(n, sg)
                total += 1
                odd += perm_sign(g) == -1
                if cycle_type(g) != tuple(sorted(ct * copies)):
                    fiber_bad += 1
        require(total == comb(n, 3) * 40320, f"n={n}: enumerated all {total} gates = C({n},3)*8!")
        require(fiber_bad == 0, f"n={n}: every gate's cycle type is sigma's cycle type repeated "
                f"{copies} = 2^(n-3) times")
        require(odd == 0, f"n={n}: all {total} gates are even permutations of the {1 << n} strings")

    # n = 6..8: fixed-seed samples, fiber law and parity.
    rng = random.Random(210)
    for n in (6, 7, 8):
        bad_fiber = 0
        odd = 0
        for _ in range(400):
            w = tuple(sorted(rng.sample(range(n), 3)))
            sg = list(range(8))
            rng.shuffle(sg)
            g = Wires(n, w).gate_perm(n, tuple(sg))
            if cycle_type(g) != tuple(sorted(cycle_type(sg) * (1 << (n - 3)))):
                bad_fiber += 1
            odd += perm_sign(g) == -1
        require(bad_fiber == 0, f"n={n}: 400 sampled gates obey the fiber law "
                f"(2^(n-3) = {1 << (n - 3)} copies of sigma)")
        require(odd == 0, f"n={n}: 400 sampled gates are all even")

    # Consequence at t = 2^n - 1 and t = 2^n (n = 4, 16 strings).
    N = 16
    # A 15-tuple of distinct strings leaves one string out, which fixes the 16th image.
    bad = 0
    for _ in range(200):
        p = list(range(N))
        rng.shuffle(p)
        missing = (set(range(N)) - set(p[:15])).pop()
        if missing != p[15]:
            bad += 1
    require(bad == 0, "n=4,t=15: in 200 samples the 15-tuple determines the full permutation")
    # f(tuple produced by pi) = sign(pi) is fixed by every gate, since gates are even.
    bad = 0
    gates = [(wr, sg) for wr in wires4 for sg in SIGMAS]
    for _ in range(300):
        p0 = list(range(N))
        rng.shuffle(p0)
        wr, sg = gates[rng.randrange(len(gates))]
        g = wr.gate_perm(4, sg)
        if perm_sign([g[p0[a]] for a in range(N)]) != perm_sign(p0):
            bad += 1
    require(bad == 0, "n=4,t=16: sign(g o pi) = sign(pi) on 300 sampled (gate, tuple) pairs")
    # The sign function is a nonzero bias: composing with a fixed transposition is a
    # bijection between even and odd permutations, so the signs sum to 0.
    tau = [1, 0] + list(range(2, N))
    bad = 0
    for _ in range(200):
        p = list(range(N))
        rng.shuffle(p)
        if perm_sign([tau[p[a]] for a in range(N)]) != -perm_sign(p):
            bad += 1
    require(bad == 0, "transposition flips the sign on 200 sampled permutations of 16 points, "
            "so the sign function sums to 0 and is a bias")
    # Contrast at n = 3, t = 8: the same function has eigenvalue E[sign(g)] = 0.
    mean3 = Fraction(sum(perm_sign(wr3.gate_perm(3, sg)) for sg in SIGMAS), len(SIGMAS))
    require(mean3 == 0, "n=3,t=8: average gate sign is exactly 0, so the sign bias has "
            "eigenvalue 0, not 1")
    info("  => for n >= 4 every gate lies in the alternating group A_(2^n). At t = 2^n - 1 and")
    info("     t = 2^n the sign bias has eigenvalue exactly 1, so the spectral gap is exactly 0.")


# ---------------------------------------------------------------------------
# D. Comparison with the Ramanujan bound at matched degree
# ---------------------------------------------------------------------------

def part_d() -> None:
    info("--- D. Ramanujan reference at matched degree d = sum_{k<=3} C(n,k) ---")
    info("  n | d | Ramanujan gap 1-2sqrt(d-1)/d | 3/n | ratio")
    prec = 10 ** 15
    prev = None
    for n in (8, 14, 16, 32, 64, 128):
        d = sum(comb(n, k) for k in range(4))
        if n == 8:
            support = sum(1 for r in t1_row(n) if r != 0)
            require(support == d, f"n={n}: d = {d} equals the support size of the exact t=1 row")
        # 1 - 2 sqrt(d-1)/d > 3/n  <=>  (n-3) d > 2 n sqrt(d-1)  <=>  squared form.
        require(((n - 3) * d) ** 2 > 4 * n * n * (d - 1),
                f"n={n}: Ramanujan reference gap exceeds 3/n (exact integer inequality)")
        r_lo = Fraction(math.isqrt((d - 1) * prec * prec), prec)
        r_hi = r_lo + Fraction(1, prec)
        require(r_lo * r_lo <= d - 1 < r_hi * r_hi, f"n={n}: sqrt(d-1) bracketed to 1e-15")
        gap_lo = 1 - 2 * r_hi / d
        gap_hi = 1 - 2 * r_lo / d
        rho_lo = gap_lo / Fraction(3, n)
        rho_hi = gap_hi / Fraction(3, n)
        require(fmt_fraction(rho_lo, 1) == fmt_fraction(rho_hi, 1)
                and fmt_fraction(gap_lo, 6) == fmt_fraction(gap_hi, 6),
                f"n={n}: ratio = {fmt_fraction(rho_lo, 1)}x is fixed to one decimal by the bracket")
        if prev is not None:
            require(rho_lo > prev, f"n={n}: ratio increases with n")
        prev = rho_hi
        info(f"  {n} | {d} | {fmt_fraction(gap_lo, 6)} | {fmt_fraction(Fraction(3, n), 6)} | "
             f"{fmt_fraction(rho_lo, 1)}x")


# ---------------------------------------------------------------------------

def main() -> int:
    try:
        part_a()
        part_b()
        part_c()
        part_d()
        require(_PASSED[0] == EXPECTED_CHECKS - 1,
                f"check count matches the recorded total ({EXPECTED_CHECKS})")
    except CheckFailed as exc:
        print("\n".join(_LINES))
        print(f"FAIL  {exc}")
        print(f"RESULT: FAILED after {_PASSED[0]} passing checks")
        return 1
    print("\n".join(_LINES))
    print(f"RESULT: ALL {_PASSED[0]} CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
