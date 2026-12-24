# Three-input tables, permutation parity, and thermometer codes: a Lean 4 proof

This folder is a small Lean 4 project. It proves, with no external library, a set of exact facts about yes/no functions of three bits: when they can be undone by shuffles, how well straight-line formulas approximate them, and why sensors with ordered thresholds never need the complicated ones.

It is a formal companion to the parity wall in [pull request 7](https://github.com/Foundation-0/ramanujan/pull/7). That work checks the wall by enumeration at small sizes and argues the general case in prose; here the statement for every number of wires is machine-checked.

## Plain-English overview

**The objects.** A three-input table takes three bits and returns one bit. There are 8 possible inputs, so there are 2^8 = 256 tables. Some processors evaluate any such table in one instruction.

**One question, three answers that always agree.** Take any table and ask:

1. Written as a polynomial with XOR as addition, does it contain the term `x1 x2 x3`?
2. Does it output 1 on an odd number of the 8 inputs?
3. Turn the table into a reversible step on four wires: keep `x`, and flip a fourth bit `y` when the table says 1. That step shuffles 16 words. Is it an odd shuffle, meaning it takes an odd number of two-item swaps to build?

The three answers are the same for every table. Exactly 128 tables say yes and 128 say no.

**The parity wall.** A reversible gate that touches three wires, on a machine with four or more wires, leaves at least one wire idle. The gate does the same thing whether the idle wire is 0 or 1. So it is two copies of one shuffle, and two copies of anything is even. A chain of even shuffles is even. Hence no chain of such gates, however long, can make an odd shuffle, including the reversible step of any of those 128 tables. An ordinary circuit with a temporary wire can: two table lookups suffice to swap words 14 and 15 and leave the other 14 words alone.

**How far tables are from simple.** The simplest tables are the 16 affine ones: XOR of some inputs, possibly negated. Every table can be turned into an affine one by changing at most 2 of its 8 outputs, and some tables (majority, for example) need 2. The hardest tables to approximate are the quadratic ones. The cubic ones are always just 1 change away.

**Thermometer codes.** Compare one reading with three ordered thresholds. The three answers can only be `000`, `001`, `011` or `111`. Whatever outputs you want on those four words, exactly one affine table produces them. So a single sensor channel never needs anything beyond XOR.

**When channels mix.** With two thresholds from one channel and one from another, six words are possible, and some functions now need a quadratic term (`x2 AND x3` is one). They still never need a cubic: if even one of the 8 words cannot occur, its output is free, and choosing it well removes the cubic term. A cubic table is forced only when all 8 words can occur. Mixing channels is therefore necessary for cubics, but not sufficient.

## What is proved

An input word is read as bits `x1 x2 x3`, most significant first. "Even" and "odd" refer to `parity`, the number of inversions mod 2. `parity_comp` proves it is a homomorphism and `parity_swap` that every transposition is odd, so it is the usual sign.

| Statement | Lean name | File |
|---|---|---|
| Sign of a composition is the product of signs, for injective self-maps of `Fin N`, all `N` | `parity_comp` | `Sign.lean` |
| Any product of `k` transpositions has parity `k mod 2` | `parity_swapProduct` | `Sign.lean` |
| Each table has exactly one polynomial, and `anf` computes it | `anf_unique` | `Table.lean` |
| **Theorem 1.** Cubic coefficient is 1 iff weight is odd iff the four-wire lift is odd | `lop3_cubic_iff_odd_weight_iff_odd_lift` | `Table.lean` |
| **1a.** 128 odd lifts, 128 even lifts | `odd_even_split` | `Table.lean` |
| **1b.** For all `n >= 4`, any three distinct wires, any permutation of their patterns: the gate is even | `spectator_cancellation` | `Wires.lean` |
| No circuit of such gates, of any length, is odd | `parity_wall` | `Wires.lean` |
| **1c.** Two lookups and one temporary wire swap words 14 and 15; this is odd | `twoLookups_eq_swap`, `twoLookups_odd` | `Wires.lean` |
| No reversible three-wire circuit on four wires computes the lift of a cubic table | `cubic_lift_not_reversible_circuit` | `Wires.lean` |
| At `n = 3` a gate can be odd, so `n >= 4` is needed | `three_wires_can_be_odd` | `Wires.lean` |
| **Theorem 2.** `sum of W_f(u)^2 = 64` for every table | `parseval` | `Walsh.lean` |
| Degree census 2, 14, 112, 128 and 70 balanced tables | `degree_census` | `Walsh.lean` |
| Covering radius of the 16 affine tables is exactly 2 | `affine_covering_radius_two_tight` | `Walsh.lean` |
| Distance to affine, peak coefficient and support, by degree | `spectrum_by_degree` | `Walsh.lean` |
| **Theorem 3.** Unique affine completion on `{000, 001, 011, 111}` | `thermometer_unique_affine_completion` | `Thermometer.lean` |
| On one channel every table agrees with an affine table with even lift | `one_channel_is_affine` | `Thermometer.lean` |
| Two channels: `x2 AND x3` has no affine completion | `two_channels_not_affine` | `Thermometer.lean` |
| If any one word is illegal, a completion with cubic coefficient 0 exists | `even_completion_of_missing_word` | `Thermometer.lean` |
| **Bonus.** Clebsch graph on 4-bit words, joined by `{1, 2, 4, 8, 15}`: eigenvalues 5 (once), 1 (ten times), -3 (five times) | `clebsch_spectrum`, `chi_orthogonal` | `Clebsch.lean` |
| Cut prices: 1/32 at eigenvalue -3, and 3/64 for the average of three such cuts with one at eigenvalue 1 | `cut_prices` | `Clebsch.lean` |
| Every induced-matching cut is a signed character with eigenvalue -3 | `inducedMatching_cut` | `Matching.lean` |

Spectrum by degree, for every table:

| Degree | Tables | Distance to nearest affine | Largest `abs W` | Nonzero `W` |
|---|---|---|---|---|
| 0 or 1 | 2 + 14 | 0 | 8 | 1 |
| 2 | 112 | 2 | 4 | 4 |
| 3 | 128 | 1 | 6 | 8 |

The zero table is counted as degree 0.

## How to check it

Needs only the Lean toolchain named in `lean-toolchain` (4.37.1). There are no dependencies to download.

```bash
cd certificates/lop3_parity_thermometer
lake build
lake env lean Audit.lean
lake env leanchecker --fresh Lop3Parity
```

| Check | Result |
|---|---|
| `lake build` | succeeds, no warnings |
| `Audit.lean` | 111 theorems checked; only `propext`, `Classical.choice` and `Quot.sound` are used |
| `leanchecker --fresh Lop3Parity` | exit code 0, no output (every proof, including the Lean core it uses, replayed by the kernel; about 90 s) |
| `sorry`, `native_decide`, declared axioms | none |

`Audit.lean` walks every declaration in the project, not only the ones in the table above, and stops with an error if any depends on another axiom.

The 256-table facts are settled by `decide +kernel`: the Lean kernel itself evaluates all cases. No compiled code is trusted. The statements about all `n` are ordinary proofs, not enumeration.

## Limits

- The parity wall says odd permutations are out of reach. It does not say every even permutation is reachable; that is not proved here.
- The thermometer results concern which outputs are possible on legal words. A cubic table wired to a single channel still has an odd lift as a table on all 8 words; it just agrees with an even affine table on every word that occurs.
- The table facts are for three inputs only.
- The individual facts are standard or elementary. The contribution is the machine-checked statement of them together.

See [WHY_PEEL.md](WHY_PEEL.md) for the reasoning, layer by layer.
