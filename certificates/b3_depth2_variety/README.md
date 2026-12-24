# Depth-2 Three-Input Boolean Gate Circuits (`B3Variety`)

This Lean 4.37.1 library classifies which four-variable and five-variable Boolean functions can be computed by two arbitrary three-input logic gates (the `B_3` basis of all 256 three-bit functions). It is intended for mathematicians, formal verification researchers, and hardware designers working with three-input lookup tables (such as GPU `LOP3` instructions or 3-LUT synthesis).

The package builds without Mathlib and uses only the three standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). It contains no `sorry`, no custom axioms, and no `native_decide`.

## Plain language overview

Every four-input Boolean function has 16 input combinations and can be written as a 16-bit truth table. A single three-input gate (`L_1(4)`) reads at most three wires, so it computes only functions that ignore at least one input variable.

Two three-input gates (`L_2(4)`) cover all four inputs by feeding the first gate into the second gate while sharing one wire: `h(g(x_a, x_b, x_c), x_c, x_d)`. Three gates (`L_3(4)`) compute every four-variable function by splitting on one variable and selecting the two halves with a multiplexer.

This library proves four main structural results for `L_2(4)` among all 65,536 four-variable Boolean functions, alongside multi-output and five-variable extensions:

1. **Membership test and exact counts.** A function lies in `L_2(4)` if and only if some ordered pair of distinct variables `(c, d)` splits the truth table into halves (`x_c = 0` and `x_c = 1`) whose output pairs `(f|_{x_d = 0}, f|_{x_d = 1})` take at most two values in `{0, 1}^2` per half. Using `S_4` symmetry, the Lean kernel proves `|L_2(4)| = 35,192` and `|L_3(4) \ L_2(4)| = 30,344`.

2. **Hamming covering radius (`rho_2(4) = 2`).** For every function `f`, the minimum number of bit flips needed to reach `L_2(4)` equals the minimum cut excess `minCutExcess4 f` over all 12 ordered cuts. A 256-case pigeonhole argument over three cuts `(0, 1)`, `(0, 2)`, and `(0, 3)` bounds this distance by 2, and the kernel computes the full distance histogram `(35192, 28800, 1544)`.

3. **Symmetric and quadratic bent functions.** Of the 32 four-variable symmetric functions, 10 lie in `L_2(4)` (`PARITY_4`, `AND_4`, `OR_4`, and seven others) and 22 do not (`TH_2^4`, `TH_3^4`, `EXACT_1^4`, `EXACT_2^4`, `popcountBit1`, and 17 others).

4. **Bent graph dichotomy.** Among all 896 four-variable bent functions (28 quadratic graphs times 32 affine shifts), 864 lie in `L_2(4)` because every bent graph other than `K_4` has a degree-1 vertex. The remaining 32 are the affine shifts of `K_4`, and the unshifted `K_4` quadratic function equals `popcountBit1` (`0x7ee8`), which sits at maximal distance 2 from `L_2(4)`.

5. **Spectral non-invariance and multi-output arithmetic.** An explicit invertible linear map in `GL(4, F_2)` sends `x0*x1 XOR x2*x3` (in `L_2(4)`) to `q_{K_4} XOR x2` (outside `L_2(4)`). With wire sharing, 4-bit popcount `(AND_4, popcountBit1, PARITY_4)` requires a minimum of 5 three-input gates, while `(popcountBit1, PARITY_4)`, `(TH_2^4, PARITY_4)`, and `(TH_3^4, PARITY_4)` each require 4.

## Key numerical results proved in Lean 4

| Quantity | Value | Proving theorem(s) |
| --- | --- | --- |
| `\|L_1(4)\|` (1-gate functions) | `942` | `card_L1_4_inclusion_exclusion`, `card_L1_4_by_support_strata` |
| `\|L_2(4)\|` (2-gate functions) | `35,192` | `card_L2_4_eq_35192`, `distance_histogram_4var` |
| `\|L_3(4) \ L_2(4)\|` (strictly 3-gate functions) | `30,344` | `card_L3_minus_L2_eq_30344`, `every_4var_in_L3_4` |
| Distance histogram `(d = 0, d = 1, d = 2)` | `(35192, 28800, 1544)` | `distance_histogram_4var` |
| Hamming covering radius `rho_2(4)` | `2` | `covering_radius_eq_two` |
| Symmetric 4-variable functions `(in, out)` | `(10, 22)` of `32` | `sym4_in_L2_4_iff`, `countSym4InL2_eq_10`, `countSym4NotInL2_eq_22` |
| Quadratic bent graphs `(in, out)` | `(27, 1)` of `28` (`864` vs `32`) | `countBentGraphs_eq_28`, `bent_quad_in_L2_4_iff`, `bent_counts_arithmetic` |
| Weight wall `w <= 3` or `w >= 13` | `in L_2(4)` (sharp at `w = 4`) | `weight_le_three_in_L2_4`, `weight_ge_thirteen_in_L2_4`, `exact1_4_weight_and_not_in_L2_4` |
| Five-variable disjoint slice `\|D_A\|` | `30,496` | `mem_L2_5_canonical_iff`, `card_D_A_five_var` |
| Five-variable parity vs majority | `PARITY_5 in L_2(5)`, `MAJ_5 not in L_2(5)` | `parity5_in_L2_5`, `maj5_not_in_L2_5` |
| Full adder `(carry, sum)` minimum gates | `2` | `fullAdder3_two_gates`, `fullAdder3_no_one_gate` |
| `(popcountBit1, PARITY_4)` minimum gates | `4` | `countMod4_four_gates`, `countMod4_no_three_gate_circuit` |
| `(TH_2^4, PARITY_4)` and `(TH_3^4, PARITY_4)` | `4` each | `th2_parity4_four_gates`, `th2_parity4_no_three_gate_circuit`, `th3_parity4_four_gates`, `th3_parity4_no_three_gate_circuit` |
| 4-bit popcount `(b_2, b_1, b_0)` minimum gates | `5` | `popcount4_five_gates`, `popcount4_no_four_gate_circuit` |

## Module structure

| File | Written theorems (pub / priv) | Contents |
| --- | --- | --- |
| `B3Variety/Basic.lean` | `13 / 0` | Three-input gate encoding, `Fn4`, `Fn5`, Hamming distance metric laws, ordered cuts `(c, d)`, fiber excess, named symmetric functions. |
| `B3Variety/AshenhurstCurtis.lean` | `17 / 0` | Non-disjoint iff characterization `mem_L2_4_iff_exists_cut_fiber_card_le_two`, Shannon 3-gate completeness `every_4var_in_L3_4`, `L_1(4)` support theorem, 5-variable canonical disjoint iff `mem_L2_5_canonical_iff`, `PARITY_5` vs `MAJ_5`. |
| `B3Variety/SpectralObstruction.lean` | `17 / 3` | Integer Walsh-Hadamard transform, 4-stage butterfly Parseval proof `walsh4_parseval`, affine membership, sharp weight walls (`w <= 3`, `w >= 13`, `EXACT_1^4`), `GL(4, F_2)` counterexample `L2_4_not_GL4_invariant`, nonlinearity-1 split `nl1_mixed_membership`. |
| `B3Variety/SymmetricAndBent.lean` | `25 / 0` | Classification of all 32 symmetric 4-variable functions, identity `popcountBit1_eq_quadK4`, graph-theoretic classification of all 28 bent graphs (864 inside via degree-1 vertices vs 32 `K_4` shifts outside). |
| `B3Variety/CoveringRadius.lean` | `32 / 10` | Distance identity `minCutExcess4 = d_H(f, L_2(4))`, 256-case 3-cut pigeonhole upper bound `minCutExcess4_le_two`, witnesses `popcountBit1` and `exact2_4`, `S_4` plus negation reduction to five 2,048-table chunks proving `(35192, 28800, 1544)`. |
| `B3Variety/MultiOutputPopcount.lean` | `23 / 8` | Multi-output `DAG4` semantics, optimal shared full-adder constructions (2, 4, and 5 gates), 16-point measurability soundness, `S_4` reduction to 256 first-gate helpers proving matching lower bounds. |
| `B3Variety.lean` | `0 / 0` | Root module importing all six submodules. |
| `Audit.lean` | `0 / 0` | Environment axiom auditor checking all public and private `B3Variety` declarations. |

Total written declarations across the six library modules: 127 public theorems, 21 private helper theorems (148 written theorems total), and 125 definitions and types. Including Lean equation and splitter lemmas, `Audit.lean` audits 755 public declarations (515 public theorems) and 964 total declarations.

## Verification

Run these commands from `certificates/b3_depth2_variety/` with Lean 4.37.1 installed (see `lean-toolchain`):

```bash
# 1. Build the library without Mathlib (zero errors, zero warnings)
lake build B3Variety

# 2. Run the environment axiom audit
lake env lean Audit.lean

# 3. Independently verify all compiled .olean terms with leanchecker
lake env leanchecker --fresh B3Variety

# 4. Verify file integrity
sha256sum -c SHA256SUMS
```

Expected audit output:

```text
B3Variety public declarations audited: 755
B3Variety total declarations audited (incl. private/aux): 964
B3Variety public theorems audited: 515
Distinct axioms used across all B3Variety declarations: [Quot.sound, Classical.choice, propext]
AXIOM AUDIT PASSED: only standard Lean axioms (propext, Classical.choice, Quot.sound); zero sorry, zero native_decide.
```

## Scope and boundaries

- **Proved in Lean vs external integer enumeration.** All four-variable theorems in the table above, plus `mem_L2_5_canonical_iff`, `|D_A| = 30,496`, `parity5_in_L2_5`, and `maj5_not_in_L2_5`, are formally proved inside Lean 4.

- **Unformalized Python census figures.** Exact four-variable NPN class counts (131 of 222 in `L_2(4)`, 80 at distance 1, 11 at distance 2), the full five-variable union count (`|L_2(5)| = 397,968`), and the five-variable lower bound (`rho_2(5) >= 8` at witness `0xe28e2b1d`) come from exact integer Python enumeration and are not formalized in this Lean package.

- **Quadratic bent classification.** `SymmetricAndBent.lean` classifies all `28 * 32 = 896` quadratic bent functions (`quadFn4 G a c`). On four variables, Rothaus's bound (`deg <= n/2`) implies every bent function is quadratic; Rothaus's degree bound itself is not formalized here.

- **Kernel reduction only.** Every finite reduction (`decide` and `rfl`) runs inside Lean's kernel type checker and is rechecked independently by `leanchecker --fresh B3Variety`.
