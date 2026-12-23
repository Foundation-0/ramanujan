# Why the results hold, layer by layer

Each layer explains the one above it. The last layer is a fact that needs no further explanation.

## Gap 3/n at t = 1

1. **Observation.** The exact `t = 1` spectrum has largest nontrivial eigenvalue `(n-3)/n`, so the gap is `3/n`.
2. **Mechanism.** With one string, a gate changes the string by XOR with a mask `d` whose bits lie on the chosen 3 wires. The uniform `sigma` makes the 3 chosen bits uniform whatever they were, so the distribution of `d` does not depend on the string. The walk is therefore a convolution on `{0,1}^n`. Convolutions are diagonalized by the Walsh-Hadamard characters `(-1)^(S . x)`.
3. **Deeper reason.** A character `S` keeps its value exactly when the chosen triple misses `S`. If the triple touches `S`, the uniform `sigma` makes the touched bits uniform and the character averages to 0. So `lambda_S = P(triple misses S) = C(n-|S|,3)/C(n,3)`. The largest value with `S` nonempty is at `|S| = 1`: `C(n-1,3)/C(n,3) = (n-3)/n`.
4. **Bedrock.** A triple contains a given wire with probability `3/n`. Until a gate touches the first wire, the first bit cannot change.

## First-bit eigenvector for every t

1. **Observation.** `T s = (1 - 3/n) s` exactly at every tested `(n, t)`.
2. **Mechanism.** The gate set is closed under inverse, so `T` is symmetric and `(T s)(y)` is the average of `s(g y)` over gates. `s` reads only bit 0 of the first string, and the gate acts on that string as it would with `t = 1`.
3. **Deeper reason.** The same count as above. With probability `1 - 3/n` the bit is untouched; otherwise it becomes uniform and contributes 0.
4. **Bedrock.** The other strings in the tuple are irrelevant to bit 0 of the first string.

## Parity wall: gap exactly 0 at t = 2^n - 1 and t = 2^n

1. **Observation.** For `n >= 4` every gate is an even permutation of the `2^n` strings (all 161,280 gates at `n = 4`, all 403,200 at `n = 5`). At `n = 3` half the gates are odd.
2. **Mechanism.** A gate on wires `w` acts as `sigma` on the 3 bits of `w` and leaves the other `n - 3` bits fixed. It is therefore `2^(n-3)` disjoint copies of `sigma`, one per setting of the untouched bits. Its sign is `sign(sigma)^(2^(n-3))`, which is `+1` once `2^(n-3)` is even, that is for `n >= 4`.
3. **Deeper reason.** The sign of a permutation is a group homomorphism from the symmetric group `S_(2^n)` onto `{+1, -1}`. Its kernel is the alternating group `A_(2^n)`. All gates lie in that kernel, so every circuit does too: the walk can never leave `A_(2^n)`, while the set of all permutations is `S_(2^n)`, twice as large. With `t = 2^n` distinct strings (or `2^n - 1`, which forces the last one), the output tuple names the whole permutation. The function "sign of that permutation" is a nonzero bias (even and odd permutations are equally many), and every gate leaves it unchanged. That gives eigenvalue exactly 1 on a bias, so the gap is 0.
4. **Bedrock.** `2^(n-3)` is even for `n >= 4`, and the sign of a product is the product of the signs.

## What would falsify these results

- A single odd gate at some `n >= 4`. The script enumerates every gate at `n = 4` and `n = 5` and would fail on it.
- A `t = 1` character whose exact eigenvalue differs from `C(n-|S|,3)/C(n,3)`, or any nontrivial eigenvalue above `(n-3)/n`.
- A state where `T s` differs from `(1 - 3/n) s` by any nonzero fraction.
- A closed-form or generated transition entry that disagrees with direct enumeration of all `C(n,3) * 8!` gates.
- For the comparison: an `n` in the table where `((n-3)d)^2 <= 4n^2(d-1)`.
