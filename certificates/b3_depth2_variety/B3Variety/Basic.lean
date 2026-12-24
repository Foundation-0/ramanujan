/-
Basic definitions for three-input Boolean gate circuits on four and five variables.
Zero external libraries (pure Lean 4 Init).
-/

namespace B3Variety

/-- A three-input Boolean gate (one of 256 functions `{0,1}^3 -> {0,1}`). -/
abbrev Gate3 := Bool → Bool → Bool → Bool

/-- A three-variable Boolean function. -/
abbrev Fn3 := Bool → Bool → Bool → Bool

/-- A four-variable Boolean function `{0,1}^4 -> {0,1}`. -/
abbrev Fn4 := Bool → Bool → Bool → Bool → Bool

/-- A five-variable Boolean function `{0,1}^5 -> {0,1}`. -/
abbrev Fn5 := Bool → Bool → Bool → Bool → Bool → Bool

/-- Convert a Boolean to 0 or 1. -/
@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Bit index in `0..7` for three inputs `(a, b, c)` with `a + 2b + 4c`. -/
@[inline] def idx3 (a b c : Bool) : Nat :=
  b2n a + 2 * b2n b + 4 * b2n c

/-- Bit index in `0..15` for four inputs `(x0, x1, x2, x3)` with `x0 + 2x1 + 4x2 + 8x3`. -/
@[inline] def idx4 (x0 x1 x2 x3 : Bool) : Nat :=
  b2n x0 + 2 * b2n x1 + 4 * b2n x2 + 8 * b2n x3

/-- Evaluate a gate code `code < 256` on three Booleans. -/
@[inline] def evalGate3 (code : Nat) (a b c : Bool) : Bool :=
  (code / (2 ^ idx3 a b c)) % 2 == 1

/-- Encode any `Gate3` as a natural number in `0..255`. -/
def encodeGate3 (g : Gate3) : Nat :=
  b2n (g false false false)
  + 2 * b2n (g true false false)
  + 4 * b2n (g false true false)
  + 8 * b2n (g true true false)
  + 16 * b2n (g false false true)
  + 32 * b2n (g true false true)
  + 64 * b2n (g false true true)
  + 128 * b2n (g true true true)

theorem encodeGate3_lt (g : Gate3) : encodeGate3 g < 256 := by
  unfold encodeGate3 b2n
  cases g false false false <;> cases g true false false <;>
  cases g false true false <;> cases g true true false <;>
  cases g false false true <;> cases g true false true <;>
  cases g false true true <;> cases g true true true <;> decide

theorem evalGate3_encodeGate3 (g : Gate3) (a b c : Bool) :
    evalGate3 (encodeGate3 g) a b c = g a b c := by
  cases a <;> cases b <;> cases c <;>
  unfold evalGate3 encodeGate3 idx3 b2n <;>
  cases g false false false <;> cases g true false false <;>
  cases g false true false <;> cases g true true false <;>
  cases g false false true <;> cases g true false true <;>
  cases g false true true <;> cases g true true true <;> rfl

/-- Evaluate a 16-bit truth table code `t` as a four-variable Boolean function. -/
@[inline] def ofTable4 (t : Nat) : Fn4 :=
  fun x0 x1 x2 x3 => (t / (2 ^ idx4 x0 x1 x2 x3)) % 2 == 1

/-- Encode a four-variable Boolean function as a 16-bit natural number. -/
def toTable4 (f : Fn4) : Nat :=
  b2n (f false false false false)
  + 2 * b2n (f true false false false)
  + 4 * b2n (f false true false false)
  + 8 * b2n (f true true false false)
  + 16 * b2n (f false false true false)
  + 32 * b2n (f true false true false)
  + 64 * b2n (f false true true false)
  + 128 * b2n (f true true true false)
  + 256 * b2n (f false false false true)
  + 512 * b2n (f true false false true)
  + 1024 * b2n (f false true false true)
  + 2048 * b2n (f true true false true)
  + 4096 * b2n (f false false true true)
  + 8192 * b2n (f true false true true)
  + 16384 * b2n (f false true true true)
  + 32768 * b2n (f true true true true)

/-- Extensional equality on `Fn4`. -/
theorem fn4_ext {f g : Fn4} (h : ∀ x0 x1 x2 x3, f x0 x1 x2 x3 = g x0 x1 x2 x3) : f = g := by
  funext x0 x1 x2 x3
  exact h x0 x1 x2 x3

/-- Extensional equality on `Fn5`. -/
theorem fn5_ext {f g : Fn5} (h : ∀ x0 x1 x2 x3 x4, f x0 x1 x2 x3 x4 = g x0 x1 x2 x3 x4) : f = g := by
  funext x0 x1 x2 x3 x4
  exact h x0 x1 x2 x3 x4

/-- Sum a `Nat`-valued function over all `Bool`. -/
@[inline] def sumBool (f : Bool → Nat) : Nat := f false + f true

/-- Sum a `Nat`-valued function over `Bool^2`. -/
@[inline] def sumBool2 (f : Bool → Bool → Nat) : Nat :=
  sumBool fun a => sumBool fun b => f a b

/-- Sum a `Nat`-valued function over `Bool^3`. -/
@[inline] def sumBool3 (f : Bool → Bool → Bool → Nat) : Nat :=
  sumBool fun a => sumBool2 fun b c => f a b c

/-- Sum a `Nat`-valued function over `Bool^4`. -/
@[inline] def sumBool4 (f : Bool → Bool → Bool → Bool → Nat) : Nat :=
  sumBool fun a => sumBool3 fun b c d => f a b c d

/-- Exact Hamming distance between two four-variable Boolean functions. -/
def hammingDist4 (f g : Fn4) : Nat :=
  sumBool4 fun x0 x1 x2 x3 => if f x0 x1 x2 x3 == g x0 x1 x2 x3 then 0 else 1

/-- Exact Hamming weight (number of `true` outputs) of a four-variable Boolean function. -/
def weight4 (f : Fn4) : Nat :=
  sumBool4 fun x0 x1 x2 x3 => b2n (f x0 x1 x2 x3)

theorem hammingDist4_self (f : Fn4) : hammingDist4 f f = 0 := by
  unfold hammingDist4 sumBool4 sumBool3 sumBool2 sumBool
  simp

theorem hammingDist4_comm (f g : Fn4) : hammingDist4 f g = hammingDist4 g f := by
  have hbit : ∀ a b : Bool, (if (a == b) then (0 : Nat) else 1) = (if (b == a) then 0 else 1) := by
    intro a b; cases a <;> cases b <;> rfl
  unfold hammingDist4 sumBool4 sumBool3 sumBool2 sumBool
  simp only [hbit]

theorem sumBool_add (f g : Bool → Nat) :
    sumBool (fun b => f b + g b) = sumBool f + sumBool g := by
  simp only [sumBool]; omega

theorem sumBool_le {f g : Bool → Nat} (h : ∀ b, f b ≤ g b) :
    sumBool f ≤ sumBool g := by
  simp only [sumBool]
  have h0 := h false; have h1 := h true; omega

theorem sumBool4_add (f g : Bool → Bool → Bool → Bool → Nat) :
    sumBool4 (fun a b c d => f a b c d + g a b c d) = sumBool4 f + sumBool4 g := by
  simp only [sumBool4, sumBool3, sumBool2, sumBool]; omega

theorem sumBool4_le {f g : Bool → Bool → Bool → Bool → Nat}
    (h : ∀ a b c d, f a b c d ≤ g a b c d) :
    sumBool4 f ≤ sumBool4 g := by
  apply sumBool_le; intro a
  apply sumBool_le; intro b
  apply sumBool_le; intro c
  apply sumBool_le; intro d
  exact h a b c d

theorem sumBool4_eq_zero {f : Bool → Bool → Bool → Bool → Nat}
    (h : sumBool4 f = 0) (a b c d : Bool) : f a b c d = 0 := by
  simp only [sumBool4, sumBool3, sumBool2, sumBool] at h
  cases a <;> cases b <;> cases c <;> cases d <;> omega

theorem hammingDist4_triangle (f g h : Fn4) :
    hammingDist4 f h ≤ hammingDist4 f g + hammingDist4 g h := by
  have hbit : ∀ a b c : Bool,
      (if (a == c) then (0 : Nat) else 1) ≤
      (if (a == b) then 0 else 1) + (if (b == c) then 0 else 1) := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  unfold hammingDist4
  rw [← sumBool4_add]
  exact sumBool4_le fun x0 x1 x2 x3 => hbit _ _ _

theorem hammingDist4_eq_zero_iff (f g : Fn4) : hammingDist4 f g = 0 ↔ f = g := by
  constructor
  · intro h
    apply fn4_ext
    intro x0 x1 x2 x3
    have h0 := sumBool4_eq_zero h x0 x1 x2 x3
    cases hf : f x0 x1 x2 x3 <;> cases hg : g x0 x1 x2 x3 <;> simp [hf, hg] at h0 ⊢
  · intro h; subst h; exact hammingDist4_self f

/-- Evaluate `f : Fn4` on a vector `v : Fin 4 -> Bool`. -/
@[inline] def evalVec4 (f : Fn4) (v : Fin 4 → Bool) : Bool :=
  f (v 0) (v 1) (v 2) (v 3)

/-- Build `Fn4` from a function on `Fin 4 -> Bool`. -/
@[inline] def fromVec4 (F : (Fin 4 → Bool) → Bool) : Fn4 :=
  fun x0 x1 x2 x3 => F fun
    | ⟨0, _⟩ => x0
    | ⟨1, _⟩ => x1
    | ⟨2, _⟩ => x2
    | ⟨3, _⟩ => x3

/-- Projection wires on four variables. -/
def wire4 (k : Fin 4) : Fn4 :=
  match k with
  | ⟨0, _⟩ => fun x0 _ _ _ => x0
  | ⟨1, _⟩ => fun _ x1 _ _ => x1
  | ⟨2, _⟩ => fun _ _ x2 _ => x2
  | ⟨3, _⟩ => fun _ _ _ x3 => x3

/-- Flip coordinate `k` of a 4-bit input vector. -/
def flipVar4 (k : Fin 4) (v : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => if i = k then !(v i) else v i

/-- `f` depends on variable `k` if flipping `k` changes the output somewhere. -/
def DependsOn4 (f : Fn4) (k : Fin 4) : Prop :=
  ∃ v : Fin 4 → Bool, evalVec4 f v ≠ evalVec4 f (flipVar4 k v)

/-- `f` is independent of variable `k`. -/
def IndepOf4 (f : Fn4) (k : Fin 4) : Prop :=
  ∀ v : Fin 4 → Bool, evalVec4 f v = evalVec4 f (flipVar4 k v)

/-- Depth-1 `B_3` variety `L_1(4)`: computable by one 3-input gate on variables. -/
def InL1_4 (f : Fn4) : Prop :=
  ∃ (i j k : Fin 4) (g : Gate3),
    ∀ x0 x1 x2 x3, f x0 x1 x2 x3 = g (wire4 i x0 x1 x2 x3) (wire4 j x0 x1 x2 x3) (wire4 k x0 x1 x2 x3)

/-- Given distinct `c, d : Fin 4`, return the remaining two coordinates `(a, b)` in ascending order. -/
def otherTwo (c d : Fin 4) : Fin 4 × Fin 4 :=
  match c.val, d.val with
  | 0, 1 | 1, 0 => (⟨2, by omega⟩, ⟨3, by omega⟩)
  | 0, 2 | 2, 0 => (⟨1, by omega⟩, ⟨3, by omega⟩)
  | 0, 3 | 3, 0 => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | 1, 2 | 2, 1 => (⟨0, by omega⟩, ⟨3, by omega⟩)
  | 1, 3 | 3, 1 => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | _, _        => (⟨0, by omega⟩, ⟨1, by omega⟩)

/-- Place `(xa, xb, xc, xd)` into the four coordinates determined by an ordered cut `(c, d)`. -/
def placeCut4 (c d : Fin 4) (xa xb xc xd : Bool) : Fin 4 → Bool :=
  let ab := otherTwo c d
  fun i =>
    if i = c then xc
    else if i = d then xd
    else if i = ab.1 then xa
    else xb

/-- Evaluate `f` at cut coordinates `(xa, xb, xc, xd)`. -/
@[inline] def evalCut4 (f : Fn4) (c d : Fin 4) (xa xb xc xd : Bool) : Bool :=
  evalVec4 f (placeCut4 c d xa xb xc xd)

/-- Depth-2 `B_3` variety along a fixed ordered cut `(c, d)`:
    `f(x) = h(g(x_a, x_b, x_c), x_c, x_d)`. -/
def InL2Cut4 (f : Fn4) (c d : Fin 4) : Prop :=
  c ≠ d ∧ ∃ (g h : Gate3),
    let ab := otherTwo c d
    ∀ x0 x1 x2 x3,
      f x0 x1 x2 x3 =
        h (g (wire4 ab.1 x0 x1 x2 x3) (wire4 ab.2 x0 x1 x2 x3) (wire4 c x0 x1 x2 x3))
          (wire4 c x0 x1 x2 x3) (wire4 d x0 x1 x2 x3)

/-- Depth-2 `B_3` variety `L_2(4)`: union of `InL2Cut4` over all 12 ordered cuts `(c, d)`. -/
def InL2_4 (f : Fn4) : Prop :=
  ∃ (c d : Fin 4), InL2Cut4 f c d

/-- Depth-3 `B_3` variety `L_3(4)`: three gates `h(g1(x_a,x_b,x_c), g2(x_a,x_b,x_c), x_d)`. -/
def InL3_4 (f : Fn4) : Prop :=
  ∃ (g1 g2 h : Gate3),
    ∀ x0 x1 x2 x3, f x0 x1 x2 x3 = h (g1 x0 x1 x2) (g2 x0 x1 x2) x3

/-- Pair of outputs `(f|_{xc=v, xd=false}, f|_{xc=v, xd=true})` for a fixed `(xa, xb)`. -/
@[inline] def fiberPair4 (f : Fn4) (c d : Fin 4) (v xa xb : Bool) : Bool × Bool :=
  (evalCut4 f c d xa xb v false, evalCut4 f c d xa xb v true)

/-- Check whether `p : Bool × Bool` appears among four pairs. -/
@[inline] def memPairs4 (p q0 q1 q2 q3 : Bool × Bool) : Bool :=
  (p == q0) || (p == q1) || (p == q2) || (p == q3)

/-- Cardinality of the set `{q0, q1, q2, q3}` in `Bool × Bool`. -/
def cardPairs4 (q0 q1 q2 q3 : Bool × Bool) : Nat :=
  b2n (memPairs4 (false, false) q0 q1 q2 q3)
  + b2n (memPairs4 (false, true) q0 q1 q2 q3)
  + b2n (memPairs4 (true, false) q0 q1 q2 q3)
  + b2n (memPairs4 (true, true) q0 q1 q2 q3)

/-- Fiber image cardinality at `x_c = v` along ordered cut `(c, d)`. -/
def fiberCard4 (f : Fn4) (c d : Fin 4) (v : Bool) : Nat :=
  cardPairs4
    (fiberPair4 f c d v false false)
    (fiberPair4 f c d v true false)
    (fiberPair4 f c d v false true)
    (fiberPair4 f c d v true true)

/-- Excess over 2 for a single `x_c = v` half. -/
@[inline] def halfExcess4 (f : Fn4) (c d : Fin 4) (v : Bool) : Nat :=
  fiberCard4 f c d v - 2

/-- Total cut excess `max(0, card_0 - 2) + max(0, card_1 - 2)` on ordered cut `(c, d)`. -/
def cutExcess4 (f : Fn4) (c d : Fin 4) : Nat :=
  halfExcess4 f c d false + halfExcess4 f c d true

/-- List of all 12 ordered cuts `(c, d)` with `c != d`. -/
def allCuts4 : List (Fin 4 × Fin 4) :=
  [ (⟨0, by omega⟩, ⟨1, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨3, by omega⟩),
    (⟨1, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨1, by omega⟩, ⟨3, by omega⟩),
    (⟨2, by omega⟩, ⟨0, by omega⟩), (⟨2, by omega⟩, ⟨1, by omega⟩), (⟨2, by omega⟩, ⟨3, by omega⟩),
    (⟨3, by omega⟩, ⟨0, by omega⟩), (⟨3, by omega⟩, ⟨1, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩) ]

/-- Minimum cut excess over all 12 ordered cuts. -/
def minCutExcess4 (f : Fn4) : Nat :=
  allCuts4.foldl (fun acc cd => min acc (cutExcess4 f cd.1 cd.2)) 4

/-- Output negation symmetry on `Fn4`. -/
def negOut4 (f : Fn4) : Fn4 := fun x0 x1 x2 x3 => !(f x0 x1 x2 x3)

/-- Adjacent variable swaps generating `S_4`. -/
def swap01_4 (f : Fn4) : Fn4 := fun x0 x1 x2 x3 => f x1 x0 x2 x3
def swap12_4 (f : Fn4) : Fn4 := fun x0 x1 x2 x3 => f x0 x2 x1 x3
def swap23_4 (f : Fn4) : Fn4 := fun x0 x1 x2 x3 => f x0 x1 x3 x2

/-- Named four-variable functions. -/
def parity4 : Fn4 := fun x0 x1 x2 x3 => x0 ^^ x1 ^^ x2 ^^ x3
def and4 : Fn4 := fun x0 x1 x2 x3 => x0 && x1 && x2 && x3
def or4 : Fn4 := fun x0 x1 x2 x3 => x0 || x1 || x2 || x3
def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Hamming weight of a 4-bit input vector. -/
@[inline] def inputWeight4 (x0 x1 x2 x3 : Bool) : Nat :=
  b2n x0 + b2n x1 + b2n x2 + b2n x3

/-- Symmetric four-variable function specified by its values at input weights `0..4`. -/
def sym4 (s0 s1 s2 s3 s4 : Bool) : Fn4 :=
  fun x0 x1 x2 x3 =>
    match inputWeight4 x0 x1 x2 x3 with
    | 0 => s0
    | 1 => s1
    | 2 => s2
    | 3 => s3
    | _ => s4

def th2_4 : Fn4 := sym4 false false true true true
def th3_4 : Fn4 := sym4 false false false true true
def exact1_4 : Fn4 := sym4 false true false false false
def exact2_4 : Fn4 := sym4 false false true false false
def popcountBit1 : Fn4 := sym4 false false true true false

/-- Five-variable projections. -/
def wire5 (k : Fin 5) : Fn5 :=
  match k with
  | ⟨0, _⟩ => fun x0 _ _ _ _ => x0
  | ⟨1, _⟩ => fun _ x1 _ _ _ => x1
  | ⟨2, _⟩ => fun _ _ x2 _ _ => x2
  | ⟨3, _⟩ => fun _ _ _ x3 _ => x3
  | ⟨4, _⟩ => fun _ _ _ _ x4 => x4

/-- Disjoint 3+2 depth-2 `B_3` circuit on 5 variables: `h(g(x_a0, x_a1, x_a2), x_b0, x_b1)`. -/
def InL2_5_Disjoint (f : Fn5) : Prop :=
  ∃ (a0 a1 a2 b0 b1 : Fin 5) (g h : Gate3),
    a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ b0 ≠ b1 ∧
    a0 ≠ b0 ∧ a0 ≠ b1 ∧ a1 ≠ b0 ∧ a1 ≠ b1 ∧ a2 ≠ b0 ∧ a2 ≠ b1 ∧
    ∀ x0 x1 x2 x3 x4,
      f x0 x1 x2 x3 x4 =
        h (g (wire5 a0 x0 x1 x2 x3 x4) (wire5 a1 x0 x1 x2 x3 x4) (wire5 a2 x0 x1 x2 x3 x4))
          (wire5 b0 x0 x1 x2 x3 x4) (wire5 b1 x0 x1 x2 x3 x4)

/-- A 5-variable function embedded from a 4-variable `L_2(4)` function by ignoring variable `e`. -/
def Embed4 (e : Fin 5) (f4 : Fn4) : Fn5 :=
  match e with
  | ⟨0, _⟩ => fun _ x1 x2 x3 x4 => f4 x1 x2 x3 x4
  | ⟨1, _⟩ => fun x0 _ x2 x3 x4 => f4 x0 x2 x3 x4
  | ⟨2, _⟩ => fun x0 x1 _ x3 x4 => f4 x0 x1 x3 x4
  | ⟨3, _⟩ => fun x0 x1 x2 _ x4 => f4 x0 x1 x2 x4
  | ⟨4, _⟩ => fun x0 x1 x2 x3 _ => f4 x0 x1 x2 x3

/-- Full 5-variable depth-2 `B_3` variety `L_2(5)`: disjoint 3+2 circuits or embedded 4-var `L_2(4)`. -/
def InL2_5 (f : Fn5) : Prop :=
  InL2_5_Disjoint f ∨ ∃ (e : Fin 5) (f4 : Fn4), InL2_4 f4 ∧ f = Embed4 e f4

/-- Five-variable majority (`MAJ_5`) and parity (`PARITY_5`). -/
def maj5 : Fn5 :=
  fun x0 x1 x2 x3 x4 => b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 ≥ 3

def parity5 : Fn5 :=
  fun x0 x1 x2 x3 x4 => x0 ^^ x1 ^^ x2 ^^ x3 ^^ x4

/-- Exhaustive case split on `Fin 4` without Mathlib. -/
macro "fin4_cases" x:ident : tactic =>
  `(tactic| (obtain ⟨_ | _ | _ | _ | _, _⟩ := $x <;> try omega))

/-- Exhaustive case split on `Fin 5` without Mathlib. -/
macro "fin5_cases" x:ident : tactic =>
  `(tactic| (obtain ⟨_ | _ | _ | _ | _ | _, _⟩ := $x <;> try omega))

end B3Variety
