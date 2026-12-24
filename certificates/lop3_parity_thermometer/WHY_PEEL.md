# Why the results hold, layer by layer

Each layer explains the one above it. The last layer is a fact that needs no further explanation.

## Cubic term = odd weight = odd lift

1. **Observation.** For all 256 tables the coefficient of `x1 x2 x3`, the number of ones mod 2, and the sign of the four-wire lift agree.
2. **Mechanism, polynomial side.** The coefficient of a monomial is the XOR of the table over all inputs below that monomial. Every input is below `111`, so the top coefficient is the XOR of all 8 outputs, which is the weight mod 2.
3. **Mechanism, shuffle side.** The lift sends `(x, y)` to `(x, y XOR f x)`. For each `x` with `f x = 1` it swaps the neighbours `(x, 0)` and `(x, 1)`. These swaps do not overlap, so there is one inversion per output 1 (`inversions_lift`).
4. **Bedrock.** Both sides count the ones of `f`, and both keep only whether the count is odd.

## The parity wall

1. **Observation.** For `n >= 4`, every gate on three wires is an even permutation of the `2^n` words.
2. **Mechanism.** Some wire `s` is idle, since three wires cannot cover four. Split the gate `g` as "act only when `s` is 1" after "act only when `s` is 0". Flipping `s` turns one half into the other.
3. **Deeper reason.** Sign is a homomorphism, so conjugating by the flip does not change it. The two halves have equal signs, and the product of two equal signs is `+1` (`even_of_duplicated`). The proof never needs the number of copies, `2^(n-3)`, only that they come in pairs.
4. **Bedrock.** Twice any number is even.

## Why sign is a homomorphism

1. **Observation.** `parity (p after q) = parity p XOR parity q`.
2. **Mechanism.** The composite reverses a pair exactly when one of `q` (on the pair) or `p` (on its image under `q`) reverses it, but not both.
3. **Deeper reason.** Summing over all pairs, `q` only rearranges the pairs, so the second count is the number of inversions of `p`. Pairs reversed twice are lost from the total two at a time.
4. **Bedrock.** `a XOR b = a + b - 2ab` for bits, and `2ab` vanishes mod 2.

## Covering radius exactly 2

1. **Observation.** Every table is within 2 changes of an affine table, and majority needs 2.
2. **Mechanism.** The distance from `f` to the nearest affine table is `(8 - M) / 2`, where `M` is the largest absolute Walsh coefficient.
3. **Deeper reason.** The eight squares sum to 64, so the largest square is at least 8 and `M` is at least 3. Each coefficient is a sum of eight signs, hence even, so `M` is at least 4. That gives distance at most 2. Majority has `M = 4`.
4. **Bedrock.** The largest of eight numbers is at least their average, and eight odd numbers have an even sum.

In Lean the bound is checked by the kernel over all 256 tables; `parseval` and `nonlinearity_spec` record the two ingredients of this argument.

## One thermometer channel is affine

1. **Observation.** Any outputs on `000, 001, 011, 111` come from exactly one affine table.
2. **Mechanism.** Walk along the chain. The first word fixes the constant. Each later word turns on one new input, and the change in output fixes that input's coefficient.
3. **Deeper reason.** The four legal words are affinely independent, and an affine table has four free coefficients. Four independent equations in four unknowns have one solution.
4. **Bedrock.** A step that changes one bit reveals exactly one coefficient.

## When a cubic is forced

1. **Observation.** If any word cannot occur, a completion with no cubic term exists.
2. **Mechanism.** The output on the missing word is free. Flipping it changes the weight by one, and so flips the cubic coefficient.
3. **Bedrock.** The cubic coefficient is the XOR of all 8 outputs, so any single unconstrained output controls it.

So channel mixing is needed to leave the affine tables, but a cubic is forced only if all 8 words occur.

## Clebsch spectrum

1. **Observation.** The eigenvalues are 5, 1 and -3, with multiplicities 1, 10 and 5.
2. **Mechanism.** The graph is defined by XOR differences, so each sign character is an eigenvector, and its eigenvalue is the sum of its values on `1, 2, 4, 8, 15`.
3. **Deeper reason.** If the character uses `w` of the four bits, the single-bit words contribute `4 - 2w` and `15` contributes `(-1)^w`. For `w = 0, 1, 2, 3, 4` the totals are 5, 1, 1, -3, -3.
4. **Bedrock.** There are 1, 4, 6, 4, 1 characters with those `w`, giving 1, 4 + 6 and 4 + 1.

## What would falsify these results

- A table whose cubic coefficient, weight parity and lift sign do not all agree.
- A circuit of reversible three-wire gates on four or more wires that computes an odd permutation.
- A table more than 2 changes away from all 16 affine tables, or an affine table within 1 change of majority.
- Outputs on `000, 001, 011, 111` with no affine completion, or with two.
- An axiom outside the three standard ones in the audit, or a failure of the kernel replay.
