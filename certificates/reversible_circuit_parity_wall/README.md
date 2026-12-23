# Reversible circuits: exact spectral gap 3/n and the parity wall

This folder holds one standalone Python script and its notes. The script checks, with exact fractions and no floating point, how fast random reversible circuits scramble their inputs at small sizes, and why the scrambling stops completely at the very largest input counts. It needs only the Python standard library.

## Plain-English summary

**What a reversible circuit is.** Picture `n` wires, each carrying one bit (0 or 1). A gate picks 3 of the wires and rewrites their 3 bits by a fixed shuffle of the 8 possible patterns (000, 001, ..., 111). Because each gate is a shuffle, no information is lost: every gate can be undone. A random circuit is a long chain of such gates, each one chosen at random.

The question, first asked by Gowers in 1996, is how many gates it takes before `t` different inputs come out looking like `t` random different strings.

**What the spectral gap measures.** Follow the distribution of the `t` outputs. Its distance from the perfectly random distribution is called the bias. Each gate shrinks the bias, but some biases shrink slowly. The spectral gap is the fraction of the slowest bias that one gate removes. A gap of 3/n means each gate removes about 3/n of the most stubborn bias, so roughly `n` gates are needed to cut it by a constant factor.

**What was checked.**

1. With one input string (`t = 1`), the gap is exactly 3/n for every `n` from 3 to 8. This is an exact fraction, computed with integer arithmetic.
2. The slowest bias has a simple form: the first bit of the first string. Its rate of decay is exactly 1 - 3/n at every size tested, including several cases with 2 and 3 input strings. So the gap is never larger than 3/n in those cases.
3. **The parity wall.** A shuffle of a set is called even or odd depending on whether it can be built from an even or odd number of swaps of two items. For `n >= 4` wires, every single gate turns out to be an even shuffle of all `2^n` strings. This was checked for all 161,280 gates at `n = 4` and all 403,200 gates at `n = 5`. A chain of even shuffles is even, so a random circuit can never produce an odd shuffle. When the circuit is fed all `2^n` strings (or all but one), its output reveals the whole shuffle, and the evenness never washes out. The gap at those sizes is exactly 0.
4. As a yardstick, the script compares 3/n with the gap a best-possible sparse network (a Ramanujan graph) would have with the same number of moves per step. The gate walk is 2.1 times slower at `n = 8` and 42.5 times slower at `n = 128`.

**Why the parity wall happens.** A gate touches 3 wires and leaves the other `n - 3` alone. So it repeats the same 3-bit shuffle once for every setting of the untouched wires. That is `2^(n-3)` identical copies. For `n >= 4` that number is even, and an even number of copies of any shuffle is an even shuffle.

**What is claimed and what is not.** Every equality listed above is checked exactly by the script, at the sizes stated.

The script does not check the theorem's lower bound `1/(4n+128)` (stated for `n >= 14`), it does not compute full spectra for `t >= 2`, and it does not compute the `t = 2^n` spectrum directly (that matrix has 16! rows at `n = 4`).

The zero gap there follows from the exhaustive parity check plus a short algebra step, which the script spot-checks on fixed-seed samples. The Ramanujan comparison is a reference number, not a statement that this kind of circuit could reach it.

## Source

The model and theorems come from the public note "Random reversible circuits have spectral gap Θ(1/n)" in [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes), path `notes/000115-reversible-circuits-spectral-gap`, commit `a9d52cd`. The note proves `1/(4n+128) <= gap <= 3/n` for `n >= 14` and `t <= 2^n - 2`, and that the gap is 0 for `t` in `{2^n - 1, 2^n}` when `n >= 4`.

This folder independently checks the finite cases listed below. It is not affiliated with the note's authors.

## Technical section

### Model

- A string is an `n`-bit integer. A gate is a pair `(w, sigma)`: `w` is a set of 3 distinct wires, `sigma` a permutation of `{0..7}` applied to the bits on `w`. All `C(n,3) * 8!` gates are equally likely.
- For `t >= 1` the state space is the set of `t`-tuples of distinct strings. `T[y, x]` is the probability that one random gate maps `x` to `y`.
- A bias is a function on states with sum 0. The spectral gap is `1 - ||T||` on biases.

### Exact statements checked

| # | Statement | Range checked | Method |
|---|---|---|---|
| A1 | Closed-form `t = 1` row `r[d] = C(n-|d|, 3-|d|) / (8 C(n,3))` equals full gate enumeration | `n = 3, 4`, all entries | integer counts over all gates |
| A2 | `t = 1` eigenvalues are `lambda_S = C(n-|S|,3) / C(n,3)` for every Walsh character `S` | `n = 3..8` | exact integer Walsh-Hadamard transform, direct sums at `n <= 5` |
| A3 | All `lambda_S >= 0`; largest on biases is `(n-3)/n`, attained by the `n` single-bit characters (`n >= 4`) | `n = 3..8` | exact |
| A4 | `gap(t = 1) = 3/n` | `n = 3..8` | exact |
| B1 | Exact row generator equals enumeration of all gates | 7 `(n,t)` configs, full or fixed-seed rows | `Fraction` equality |
| B2 | Exact matrix is stochastic and symmetric, maps distinct tuples to distinct tuples | `(3,1) (3,2) (3,3) (4,1) (4,2)` | full exact matrix |
| B3 | `s(x) = (-1)^(bit 0 of x_1)` sums to 0 and `T s = (1 - 3/n) s` on every state | `(3,1..3) (4,1..3) (5,1..2) (6,1..2) (7,1) (8,1)` | exact integer matvec |
| C1 | Each gate is `2^(n-3)` disjoint copies of `sigma` (cycle type check) | all gates at `n = 4, 5`; 400 fixed-seed gates at `n = 6, 7, 8` | exact |
| C2 | Every gate is an even permutation of `{0,1}^n` | all 161,280 gates at `n = 4`, all 403,200 at `n = 5`; 400 sampled at `n = 6, 7, 8` | exact |
| C3 | At `n = 3` exactly 20,160 of 40,320 gates are odd, so the average gate sign is 0 | `n = 3`, all gates | exact |
| C4 | At `n = 4`, `sign(g o pi) = sign(pi)`, a 15-tuple fixes the permutation, and a transposition flips the sign | fixed-seed samples (300, 200, 200) | exact |
| D1 | `1 - 2 sqrt(d-1)/d > 3/n` with `d = sum_{k<=3} C(n,k)` | `n = 8, 14, 16, 32, 64, 128` | integer inequality `((n-3)d)^2 > 4n^2(d-1)` |
| D2 | Ratio of the two gaps, fixed to one decimal | same | rational bracket on `sqrt(d-1)` to `1e-15` |

From C2 and C4: for `n >= 4` and `t` in `{2^n - 1, 2^n}`, each state is determined by a permutation `pi` of `{0,1}^n`, and `f(state) = sign(pi)` is a nonzero bias with `T f = f`. So the gap is exactly 0 there. C2 is proved for all `n >= 4` by the fiber argument (`sign(gate) = sign(sigma)^(2^(n-3))`); the script checks it exhaustively at `n = 4, 5` and by sampling at `n = 6..8`.

### Results

`t = 1` spectrum:

| n | top eigenvalue on biases | multiplicity | gap |
|---|---|---|---|
| 3 | 0 | 7 | 1 |
| 4 | 1/4 | 4 | 3/4 |
| 5 | 2/5 | 5 | 3/5 |
| 6 | 1/2 | 6 | 1/2 |
| 7 | 4/7 | 7 | 3/7 |
| 8 | 5/8 | 8 | 3/8 |

Ramanujan reference (values rounded from exact brackets):

| n | d | `1 - 2 sqrt(d-1)/d` | 3/n | ratio |
|---|---|---|---|---|
| 8 | 93 | 0.793728 | 0.375000 | 2.1x |
| 14 | 470 | 0.907845 | 0.214286 | 4.2x |
| 16 | 697 | 0.924299 | 0.187500 | 4.9x |
| 32 | 5,489 | 0.973007 | 0.093750 | 10.4x |
| 64 | 43,745 | 0.990438 | 0.046875 | 21.1x |
| 128 | 349,633 | 0.996618 | 0.023438 | 42.5x |

`d` is the number of strings one gate can reach from a fixed string (the support of the `t = 1` row, checked at `n = 8`). The reference value is the gap of a `d`-regular Ramanujan graph, the same criterion `|lambda| <= 2 sqrt(d-1)` that `ramanujan.btz_graphs` certifies in this repository.

### How to run

```bash
python3 -I -B certificates/reversible_circuit_parity_wall/verify_reversible_circuit_parity_wall.py
python3 -I -B tests/test_reversible_circuit_parity_wall.py
```

The verifier exits 0 only if all checks pass. It prints one line per check and ends with `RESULT: ALL 157 CHECKS PASSED`. A failing check prints `FAIL` and exits 1. The script also fails if the number of passing checks differs from the recorded total, so a silently skipped check is caught.

### Receipt

Checked in three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) on CPython 3.12.16. All three exit 0 with byte-identical output. The same hash was reproduced on CPython 3.14.8.

| Field | Value |
|---|---|
| checks | 157 / 157 |
| stdout sha256 | `26a2c77c02c33589f2b42702703d490470f6b5a189e418f64c296e8f1c02425f` |
| runtime | about 12 s per mode |
| floats in checks | 0 (all checks use `int` or `fractions.Fraction`) |
| bare `assert` | 0 |
| randomness | fixed seeds (115, 210) |

### Limits

- The note's lower bound `1/(4n+128)` is stated for `n >= 14`. Its content is at large `t`, which is out of reach for exact computation here. It is not checked.
- Only the first-bit eigenvalue is checked for `t >= 2`. The full spectrum, and therefore the exact gap, is not computed for `t >= 2`.
- The gap-0 statement at `t` in `{2^n - 1, 2^n}` rests on the exhaustive parity check plus sign multiplicativity. No spectrum is computed at those sizes.
- Parity at `n = 6, 7, 8` is sampled, not exhaustive. The fiber argument covers every `n >= 4`.
- The script shows every gate is even. It does not check that the gates generate the whole alternating group.
- No Lean build of the note was run here.

See [WHY_PEEL.md](WHY_PEEL.md) for the reasoning chain and [AGENT_CONTEXT.md](AGENT_CONTEXT.md) for a compact machine-oriented summary.
