import Lop3Parity.Table

/-!
# Walsh-Hadamard transform, degree census, covering radius

All arithmetic is in the integers. "Affine" means a table of the form
`c0 XOR c1 x1 XOR c2 x2 XOR c3 x3`.
-/

namespace Lop3

/-- Sum of eight integers. -/
def sum8 (f : Fin 8 → Int) : Int := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- `(-1)^b`. -/
def sgn (b : Bool) : Int := if b then -1 else 1

/-- The inner product `u1 x1 XOR u2 x2 XOR u3 x3`. -/
def dot (u x : Fin 8) : Bool := (x1 u && x1 x) ^^ (x2 u && x2 x) ^^ (x3 u && x3 x)

/-- `W_f(u) = Σ_x (-1)^(f x XOR ⟨u, x⟩)`. -/
def walsh (f : Table) (u : Fin 8) : Int := sum8 fun x => sgn (f x ^^ dot u x)

/-- **Parseval.** The squares of the eight coefficients sum to 64. -/
theorem parseval (f : Table) : (sum8 fun u => walsh f u * walsh f u) = 64 := by
  refine forall_table (P := fun f => (sum8 fun u => walsh f u * walsh f u) = 64) ?_ f
  decide +kernel

/-- The transform is its own inverse up to the factor 8. -/
theorem walsh_inversion (f : Table) (x : Fin 8) :
    (sum8 fun u => walsh f u * sgn (dot u x)) = 8 * sgn (f x) := by
  refine forall_table
    (P := fun f => ∀ x, (sum8 fun u => walsh f u * sgn (dot u x)) = 8 * sgn (f x)) ?_ f x
  decide +kernel

/-! ### Degree census -/

/-- Number of variables in the monomial indexed by `s`. -/
def monomialDegree (s : Fin 8) : Nat := (x1 s).toNat + (x2 s).toNat + (x3 s).toNat

/-- Largest degree of a monomial present in the polynomial of `f` (0 for the zero table). -/
def degree (f : Table) : Nat :=
  (List.finRange 8).foldl (fun d s => if anf f s then max d (monomialDegree s) else d) 0

/-- **Census.** Degrees 0, 1, 2, 3 occur for 2, 14, 112, 128 tables; 70 tables are balanced. -/
theorem degree_census :
    tableCount (fun f => degree f == 0) = 2 ∧
    tableCount (fun f => degree f == 1) = 14 ∧
    tableCount (fun f => degree f == 2) = 112 ∧
    tableCount (fun f => degree f == 3) = 128 ∧
    tableCount (fun f => weight f == 4) = 70 := by
  decide +kernel

/-- Degree 3 means exactly that the cubic coefficient is 1. -/
theorem degree_eq_three_iff (f : Table) : degree f = 3 ↔ cubicCoeff f = true := by
  refine forall_table (P := fun f => degree f = 3 ↔ cubicCoeff f = true) ?_ f
  decide +kernel

/-! ### Affine tables and the covering radius -/

/-- The table `c0 XOR c1 x1 XOR c2 x2 XOR c3 x3`. -/
def affine (c0 c1 c2 c3 : Bool) : Table :=
  fun x => c0 ^^ (c1 && x1 x) ^^ (c2 && x2 x) ^^ (c3 && x3 x)

/-- Different coefficients give different tables, so there are exactly 16 affine tables. -/
theorem affine_injective (c0 c1 c2 c3 d0 d1 d2 d3 : Bool)
    (h : affine c0 c1 c2 c3 = affine d0 d1 d2 d3) :
    c0 = d0 ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h4 := congrFun h 4
  revert h0 h1 h2 h4
  clear h
  revert c0 c1 c2 c3 d0 d1 d2 d3
  decide +kernel

/-- Affine is the same as degree at most 1. -/
theorem degree_le_one_iff (f : Table) :
    degree f ≤ 1 ↔ ∃ c0 c1 c2 c3, f = affine c0 c1 c2 c3 := by
  constructor
  · refine forall_table (P := fun f => degree f ≤ 1 → ∃ c0 c1 c2 c3, f = affine c0 c1 c2 c3)
      (fun t ht => ?_) f
    have h : ∀ t : Fin 256, degree (tbl t) ≤ 1 → ∀ x, tbl t x =
        affine (anf (tbl t) 0) (anf (tbl t) 4) (anf (tbl t) 2) (anf (tbl t) 1) x := by
      decide +kernel
    exact ⟨_, _, _, _, funext (h t ht)⟩
  · rintro ⟨c0, c1, c2, c3, rfl⟩
    revert c0 c1 c2 c3
    decide +kernel

/-- Hamming distance: the number of inputs on which two tables differ. -/
def dist (f g : Table) : Nat := (List.finRange 8).countP fun x => f x != g x

/-- The majority table: `true` when at least two inputs are `true`. -/
def majority : Table := tbl 0xE8

/-- **Theorem 2.** The covering radius of the affine tables is exactly 2: every table is within
distance 2 of an affine table, and majority is at distance at least 2 from all of them. -/
theorem affine_covering_radius_two_tight :
    (∀ f : Table, ∃ c0 c1 c2 c3, dist f (affine c0 c1 c2 c3) ≤ 2) ∧
    (∃ f : Table, ∀ c0 c1 c2 c3, 2 ≤ dist f (affine c0 c1 c2 c3)) := by
  constructor
  · refine forall_table (P := fun f => ∃ c0 c1 c2 c3, dist f (affine c0 c1 c2 c3) ≤ 2) ?_
    decide +kernel
  · refine ⟨majority, ?_⟩
    decide +kernel

/-- Largest absolute Walsh coefficient. -/
def peak (f : Table) : Nat := (List.finRange 8).foldl (fun m u => max m (walsh f u).natAbs) 0

/-- Distance to the nearest affine table, read off the largest Walsh coefficient. -/
def nonlinearity (f : Table) : Nat := (8 - peak f) / 2

/-- `nonlinearity` really is the distance to the nearest affine table. -/
theorem nonlinearity_spec (f : Table) :
    (∀ c0 c1 c2 c3, nonlinearity f ≤ dist f (affine c0 c1 c2 c3)) ∧
    (∃ c0 c1 c2 c3, dist f (affine c0 c1 c2 c3) = nonlinearity f) := by
  refine forall_table (P := fun f =>
    (∀ c0 c1 c2 c3, nonlinearity f ≤ dist f (affine c0 c1 c2 c3)) ∧
    (∃ c0 c1 c2 c3, dist f (affine c0 c1 c2 c3) = nonlinearity f)) ?_ f
  decide +kernel

/-- Number of nonzero Walsh coefficients. -/
def support (f : Table) : Nat := (List.finRange 8).countP fun u => walsh f u != 0

/-- The degree fixes the distance to the affine tables, the largest Walsh coefficient and the
number of nonzero ones. The hardest tables to approximate are the quadratics, not the cubics. -/
theorem spectrum_by_degree (f : Table) :
    (degree f ≤ 1 → nonlinearity f = 0 ∧ peak f = 8 ∧ support f = 1) ∧
    (degree f = 2 → nonlinearity f = 2 ∧ peak f = 4 ∧ support f = 4) ∧
    (degree f = 3 → nonlinearity f = 1 ∧ peak f = 6 ∧ support f = 8) := by
  refine forall_table (P := fun f =>
    (degree f ≤ 1 → nonlinearity f = 0 ∧ peak f = 8 ∧ support f = 1) ∧
    (degree f = 2 → nonlinearity f = 2 ∧ peak f = 4 ∧ support f = 4) ∧
    (degree f = 3 → nonlinearity f = 1 ∧ peak f = 6 ∧ support f = 8)) ?_ f
  decide +kernel

end Lop3
