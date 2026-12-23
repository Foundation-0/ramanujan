# Agent context: reversible circuit parity wall

Compact reference for automated readers. Human summary: [README.md](README.md).

## Files

| Path (repo-relative) | Role |
|---|---|
| `certificates/reversible_circuit_parity_wall/verify_reversible_circuit_parity_wall.py` | Standalone exact verifier. Stdlib only. Entry point `main() -> int`. |
| `certificates/reversible_circuit_parity_wall/README.md` | Plain summary, exact statements, tables, receipt. |
| `certificates/reversible_circuit_parity_wall/WHY_PEEL.md` | Layered explanation and falsifiers. |
| `tests/test_reversible_circuit_parity_wall.py` | 9 unittest cases: helpers, refusals, one full verifier run. |

The verifier is not wired into `ramanujan.cli` or `tests/run_all.py`.

## Model

- `n` wires, string = `n`-bit int. Gate = `(w, sigma)`, `w` a 3-subset of wires, `sigma` in `S_8`, uniform over `C(n,3) * 8!` gates.
- State for `t >= 1` = `t`-tuple of distinct strings. `T[y, x] = P(gate maps x to y)`.
- Bias = function on states with sum 0. Gap = `1 - ||T||` on biases.
- Source: `anthropics/crypto-notes`, `notes/000115-reversible-circuits-spectral-gap`, commit `a9d52cd`.

## Exact claims (all `int` / `Fraction`)

| Id | Claim | Scope |
|---|---|---|
| A | `t = 1` eigenvalues `lambda_S = C(n-|S|,3)/C(n,3)`, all `>= 0`, max on biases `(n-3)/n`, `gap(t=1) = 3/n` | `n = 3..8`; closed-form row matches full enumeration at `n = 3, 4` |
| B | `s(x) = (-1)^(x_1 & 1)` is a bias and `T s = (1 - 3/n) s` on every state | `(n,t)` in `(3,1) (3,2) (3,3) (4,1) (4,2) (4,3) (5,1) (5,2) (6,1) (6,2) (7,1) (8,1)` |
| C | Every gate is an even permutation of `{0,1}^n` and is `2^(n-3)` copies of `sigma` | exhaustive `n = 4` (161,280 gates) and `n = 5` (403,200); 400 fixed-seed samples each at `n = 6, 7, 8`; at `n = 3`, 20,160 of 40,320 gates are odd |
| C-consequence | For `n >= 4`, `t` in `{2^n - 1, 2^n}`: sign bias has `T f = f`, gap = 0 | follows from C plus sign multiplicativity; sign facts sample-checked at `n = 4` |
| D | `1 - 2 sqrt(d-1)/d > 3/n`, `d = sum_{k<=3} C(n,k)`; ratio 2.1, 4.2, 4.9, 10.4, 21.1, 42.5 | `n = 8, 14, 16, 32, 64, 128`; integer inequality and rational bracket |

## Commands and expected output

```bash
python3 -I -B   certificates/reversible_circuit_parity_wall/verify_reversible_circuit_parity_wall.py
python3 -I -O -B certificates/reversible_circuit_parity_wall/verify_reversible_circuit_parity_wall.py
python3 -I -B -W error certificates/reversible_circuit_parity_wall/verify_reversible_circuit_parity_wall.py
python3 -I -B tests/test_reversible_circuit_parity_wall.py
```

- Exit code 0. Last stdout line `RESULT: ALL 157 CHECKS PASSED`.
- stdout sha256 in all three modes: `26a2c77c02c33589f2b42702703d490470f6b5a189e418f64c296e8f1c02425f` (CPython 3.12.16 and 3.14.8).
- Runtime about 12 s per mode. Unit tests about 12 s.
- On failure: prints `FAIL  <message>`, `RESULT: FAILED after <k> passing checks`, exit 1.
- `EXPECTED_CHECKS = 157` is enforced inside the script. Adding or removing a check requires updating it and the hash above.

## Not claimed

- Lower bound `1/(4n+128)` (`n >= 14`): not checked.
- Full spectrum or exact gap for `t >= 2`: not computed.
- Direct spectrum at `t = 2^n - 1, 2^n`: not computed.
- Exhaustive parity for `n >= 6`: sampled only (the fiber argument covers all `n >= 4`).
- Generation of the full alternating group by the gates: not checked.
- Ramanujan comparison is a reference value, not an achievable bound for this gate set.
