/-!
# The Clebsch graph on four-bit words

Vertices are the sixteen 4-bit words; `x` and `y` are joined when `x XOR y` is one of
`1, 2, 4, 8, 15`. The sixteen sign characters are orthogonal eigenvectors.
-/

namespace Lop3.Clebsch

/-- The five connection words. -/
def gens : List (Fin 16) := [1, 2, 4, 8, 15]

/-- Adjacency. -/
def adj (x y : Fin 16) : Bool := gens.contains (x ^^^ y)

/-- The character `(-1)^(number of common ones of m and x)`. -/
def chi (m x : Fin 16) : Int :=
  let b := m.val &&& x.val
  if (b.testBit 0 ^^ b.testBit 1 ^^ b.testBit 2 ^^ b.testBit 3) then -1 else 1

def sum16 (f : Fin 16 → Int) : Int := ((List.finRange 16).map f).sum

/-- The eigenvalue belonging to `chi m`. -/
def eigenvalue (m : Fin 16) : Int := (gens.map (chi m)).sum

/-- The adjacency matrix is symmetric, has zero diagonal, and has five ones per row. -/
theorem adj_regular :
    (∀ x y, adj x y = adj y x) ∧ (∀ x, adj x x = false) ∧
    (∀ x, (List.finRange 16).countP (adj x) = 5) := by decide +kernel

/-- Each character is an eigenvector of the adjacency matrix. -/
theorem chi_eigenvector : ∀ m x : Fin 16,
    (sum16 fun y => if adj x y then chi m y else 0) = eigenvalue m * chi m x := by
  decide +kernel

/-- The sixteen characters are pairwise orthogonal, so they are a full eigenbasis and the
counts below are the multiplicities. -/
theorem chi_orthogonal : ∀ m k : Fin 16,
    (sum16 fun x => chi m x * chi k x) = if m = k then 16 else 0 := by
  decide +kernel

/-- **Spectrum.** Eigenvalue 5 once, 1 ten times, -3 five times, and nothing else. -/
theorem clebsch_spectrum :
    (List.finRange 16).countP (fun m => eigenvalue m == 5) = 1 ∧
    (List.finRange 16).countP (fun m => eigenvalue m == 1) = 10 ∧
    (List.finRange 16).countP (fun m => eigenvalue m == -3) = 5 ∧
    (∀ m, eigenvalue m = 5 ∨ eigenvalue m = 1 ∨ eigenvalue m = -3) := by
  decide +kernel

/-! ### Cut prices -/

/-- Number of edges whose two ends get the same sign. The price of the cut is this over 256. -/
def uncut (v : Fin 16 → Int) : Nat :=
  ((List.finRange 16).map fun x =>
    (List.finRange 16).countP fun y => x < y && adj x y && v x == v y).sum

/-- **Cut prices.** Every character with eigenvalue -3 has price `8/256 = 1/32`; every one with
eigenvalue 1 has price `24/256 = 3/32`. Three of the first and one of the second average to
`(3 * 8 + 24) / (4 * 256) = 3/64`. The fractions are stated cross-multiplied. -/
theorem cut_prices :
    (∀ m, eigenvalue m = -3 → 32 * uncut (chi m) = 1 * 256) ∧
    (∀ m, eigenvalue m = 1 → 32 * uncut (chi m) = 3 * 256) ∧
    64 * (3 * uncut (chi 7) + uncut (chi 1)) = 3 * (4 * 256) := by
  decide +kernel

end Lop3.Clebsch
