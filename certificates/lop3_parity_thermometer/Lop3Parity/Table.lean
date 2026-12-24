import Lop3Parity.Sign

/-!
# Three-input truth tables: cubic coefficient = weight parity = sign of the lift

An input word `x : Fin 8` is read as the bits `x1 x2 x3`, most significant first,
so `7 = 111`. A table is any function `Fin 8 → Bool`.
-/

namespace Lop3

/-- A Boolean function of three bits. -/
abbrev Table := Fin 8 → Bool

def x1 (x : Fin 8) : Bool := x.val.testBit 2
def x2 (x : Fin 8) : Bool := x.val.testBit 1
def x3 (x : Fin 8) : Bool := x.val.testBit 0

/-! ### The 256 tables, numbered -/

/-- Table number `t`: bit `x` of `t` is the output on input `x`. -/
def tbl (t : Fin 256) : Table := fun x => t.val.testBit x.val

/-- The number of a table. -/
def code (f : Table) : Fin 256 :=
  Fin.ofNat 256 ((f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat
    + 16 * (f 4).toNat + 32 * (f 5).toNat + 64 * (f 6).toNat + 128 * (f 7).toNat)

/-- The table with the eight listed outputs. -/
def mk (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Table
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7

theorem eq_mk (f : Table) : f = mk (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) := by
  funext x
  match x with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl

theorem tbl_code_mk : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ x : Fin 8,
    tbl (code (mk b0 b1 b2 b3 b4 b5 b6 b7)) x = mk b0 b1 b2 b3 b4 b5 b6 b7 x := by
  decide +kernel

/-- Every table has a number. -/
theorem tbl_code (f : Table) : tbl (code f) = f := by
  rw [eq_mk f]; exact funext (tbl_code_mk _ _ _ _ _ _ _ _)

/-- Different numbers give different tables. With `tbl_code`, there are exactly 256 tables. -/
theorem code_tbl : ∀ t : Fin 256, code (tbl t) = t := by decide +kernel

/-- To prove something about every table it is enough to check the 256 numbered ones. -/
theorem forall_table {P : Table → Prop} (h : ∀ t : Fin 256, P (tbl t)) (f : Table) : P f :=
  tbl_code f ▸ h (code f)

/-- How many of the 256 tables satisfy `P`. -/
def tableCount (P : Table → Bool) : Nat := (List.finRange 256).countP fun t => P (tbl t)

/-! ### Algebraic normal form -/

/-- XOR of eight bits. -/
def xor8 (f : Fin 8 → Bool) : Bool :=
  f 0 ^^ f 1 ^^ f 2 ^^ f 3 ^^ f 4 ^^ f 5 ^^ f 6 ^^ f 7

/-- The monomial indexed by `s`: the product of those `xi` whose bit is set in `s`. -/
def monomial (s x : Fin 8) : Bool :=
  (!x1 s || x1 x) && (!x2 s || x2 x) && (!x3 s || x3 x)

/-- The polynomial over the two-element field with coefficients `c`. -/
def evalPoly (c : Fin 8 → Bool) : Table := fun x => xor8 fun s => c s && monomial s x

/-- Coefficient of monomial `s` in the polynomial of `f`: XOR of `f` over the subwords of `s`. -/
def anf (f : Table) : Fin 8 → Bool := fun s => xor8 fun x => f x && monomial x s

/-- The coefficient of `x1 x2 x3`. -/
def cubicCoeff (f : Table) : Bool := anf f 7

theorem evalPoly_anf (f : Table) : evalPoly (anf f) = f := by
  refine forall_table (P := fun f => evalPoly (anf f) = f) (fun t => ?_) f
  have h : ∀ t : Fin 256, ∀ x, evalPoly (anf (tbl t)) x = tbl t x := by decide +kernel
  exact funext (h t)

theorem anf_evalPoly (c : Fin 8 → Bool) : anf (evalPoly c) = c := by
  refine forall_table (P := fun c => anf (evalPoly c) = c) (fun t => ?_) c
  have h : ∀ t : Fin 256, ∀ x, anf (evalPoly (tbl t)) x = tbl t x := by decide +kernel
  exact funext (h t)

/-- Each table is given by exactly one polynomial, and `anf` finds its coefficients. -/
theorem anf_unique (f : Table) (c : Fin 8 → Bool) : evalPoly c = f ↔ c = anf f :=
  ⟨fun h => by rw [← h, anf_evalPoly], fun h => by rw [h, evalPoly_anf]⟩

/-! ### Weight and lift -/

/-- Number of inputs on which `f` is `true`. -/
def weight (f : Table) : Nat := (List.finRange 8).countP f

/-- The four-wire word `(x, y)` as the number `2 x + y`. -/
def word (x : Fin 8) (y : Bool) : Fin 16 := ⟨2 * x.val + y.toNat, by cases y <;> simp <;> omega⟩

/-- The input part `x` of a four-wire word. -/
def wordX (w : Fin 16) : Fin 8 := ⟨w.val / 2, by omega⟩

/-- The target bit `y` of a four-wire word. -/
def wordY (w : Fin 16) : Bool := w.val % 2 == 1

/-- The reversible lift `(x, y) ↦ (x, y XOR f x)` on four wires. -/
def lift (f : Table) (w : Fin 16) : Fin 16 := word (wordX w) (wordY w ^^ f (wordX w))

theorem wordX_word : ∀ x y, wordX (word x y) = x := by decide +kernel
theorem wordY_word : ∀ x y, wordY (word x y) = y := by decide +kernel
theorem word_eta : ∀ w, word (wordX w) (wordY w) = w := by decide +kernel

theorem lift_word (f : Table) (x : Fin 8) (y : Bool) :
    lift f (word x y) = word x (y ^^ f x) := by
  rw [lift, wordX_word, wordY_word]

theorem lift_lift (f : Table) (w : Fin 16) : lift f (lift f w) = w := by
  rw [show lift f w = word (wordX w) (wordY w ^^ f (wordX w)) from rfl, lift_word,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false, word_eta]

theorem lift_inj (f : Table) : Inj (lift f) := by
  intro v w h
  rw [← lift_lift f v, h, lift_lift]

theorem lift_table (t : Fin 256) :
    (cubicCoeff (tbl t) = (weight (tbl t) % 2 == 1)) ∧
    (inversions (lift (tbl t)) = weight (tbl t)) := by
  revert t; decide +kernel

/-- The lift of `f` has exactly one inversion per input with `f x = true`. -/
theorem inversions_lift (f : Table) : inversions (lift f) = weight f :=
  forall_table (P := fun f => inversions (lift f) = weight f) (fun t => (lift_table t).2) f

theorem cubicCoeff_eq_weight (f : Table) : cubicCoeff f = (weight f % 2 == 1) :=
  forall_table (P := fun f => cubicCoeff f = (weight f % 2 == 1)) (fun t => (lift_table t).1) f

theorem parity_lift (f : Table) : parity (lift f) = cubicCoeff f := by
  rw [cubicCoeff_eq_weight, parity, inversions_lift]

/-- **Theorem 1.** For every three-input table: the `x1 x2 x3` coefficient is 1, exactly when
the number of ones is odd, exactly when the four-wire lift is an odd permutation. -/
theorem lop3_cubic_iff_odd_weight_iff_odd_lift (f : Table) :
    (cubicCoeff f = true ↔ weight f % 2 = 1) ∧
    (weight f % 2 = 1 ↔ parity (lift f) = true) := by
  rw [parity_lift, cubicCoeff_eq_weight, beq_iff_eq]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Corollary 1a.** Exactly 128 of the 256 tables lift to odd permutations, 128 to even ones. -/
theorem odd_even_split :
    tableCount (fun f => parity (lift f)) = 128 ∧
    tableCount (fun f => !parity (lift f)) = 128 := by
  simp only [parity_lift]
  decide +kernel

end Lop3
