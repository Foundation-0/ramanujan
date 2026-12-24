/-
Exact classification of all 32 four-variable symmetric Boolean functions (10 in L_2(4),
22 outside L_2(4)) and exact graph-theoretic classification of all 896 four-variable bent
functions (27 * 32 = 864 in L_2(4) via a degree-1 vertex, 1 * 32 = 32 outside = K_4).
-/
import B3Variety.SpectralObstruction

namespace B3Variety

/-! ### Part 1: Complete Classification of All 32 Four-Variable Symmetric Functions -/

/-- Exact cardinality of `{p0, p1, p2}` in `Bool × Bool`. -/
def cardPairs3 (p0 p1 p2 : Bool × Bool) : Nat :=
  cardPairs4 p0 p1 p2 p2

/-- For every symmetric function `sym4 s0 s1 s2 s3 s4`, every ordered cut `(c, d)` has
    identical fiber cardinalities `card{(s0,s1),(s1,s2),(s2,s3)}` at `x_c = false` and
    `card{(s1,s2),(s2,s3),(s3,s4)}` at `x_c = true`. -/
theorem sym4_fiberCard4 (s0 s1 s2 s3 s4 : Bool) (c d : Fin 4) (hcd : c ≠ d) :
    fiberCard4 (sym4 s0 s1 s2 s3 s4) c d false = cardPairs3 (s0, s1) (s1, s2) (s2, s3) ∧
    fiberCard4 (sym4 s0 s1 s2 s3 s4) c d true  = cardPairs3 (s1, s2) (s2, s3) (s3, s4) := by
  have h1 : ∀ (a b : Bool),
      cardPairs4 (s0, s1) (s1, s2) (s1, s2) (s2, s3) = cardPairs3 (s0, s1) (s1, s2) (s2, s3) := by
    intro _ _; cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide
  have h2 : cardPairs4 (s1, s2) (s2, s3) (s2, s3) (s3, s4) = cardPairs3 (s1, s2) (s2, s3) (s3, s4) := by
    cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> decide
  fin4_cases c <;> fin4_cases d
  all_goals
    first
    | exact absurd rfl hcd
    | (constructor
       · change cardPairs4 (s0, s1) (s1, s2) (s1, s2) (s2, s3) = _
         exact h1 false false
       · change cardPairs4 (s1, s2) (s2, s3) (s2, s3) (s3, s4) = _
         exact h2)

/-- Exact algebraic iff criterion for all 32 symmetric 4-variable Boolean functions. -/
theorem sym4_in_L2_4_iff (s0 s1 s2 s3 s4 : Bool) :
    InL2_4 (sym4 s0 s1 s2 s3 s4) ↔
    cardPairs3 (s0, s1) (s1, s2) (s2, s3) ≤ 2 ∧ cardPairs3 (s1, s2) (s2, s3) (s3, s4) ≤ 2 := by
  rw [mem_L2_4_iff_exists_cut_fiber_card_le_two]
  constructor
  · rintro ⟨c, d, hcd, h0, h1⟩
    have hf := sym4_fiberCard4 s0 s1 s2 s3 s4 c d hcd
    rw [hf.1] at h0; rw [hf.2] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_, ?_⟩
    · rw [(sym4_fiberCard4 s0 s1 s2 s3 s4 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).1]; exact h0
    · rw [(sym4_fiberCard4 s0 s1 s2 s3 s4 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).2]; exact h1

/-- Decidable check for whether `sym4 s0 s1 s2 s3 s4` belongs to `L_2(4)`. -/
def sym4InL2Bool (s0 s1 s2 s3 s4 : Bool) : Bool :=
  decide (cardPairs3 (s0, s1) (s1, s2) (s2, s3) ≤ 2 ∧ cardPairs3 (s1, s2) (s2, s3) (s3, s4) ≤ 2)

/-- Exact census of all 32 four-variable symmetric functions: 10 in `L_2(4)` and 22 outside `L_2(4)`. -/
def countSym4InL2 : Nat :=
  sumBool fun s0 => sumBool fun s1 => sumBool fun s2 => sumBool fun s3 => sumBool fun s4 =>
    b2n (sym4InL2Bool s0 s1 s2 s3 s4)

theorem countSym4InL2_eq_10 : countSym4InL2 = 10 := by decide

theorem countSym4NotInL2_eq_22 : 32 - countSym4InL2 = 22 := by decide

/-- Named symmetric functions inside `L_2(4)`: `PARITY_4`, `AND_4`, `OR_4`. -/
theorem parity4_eq_sym4 : parity4 = sym4 false true false true false := by
  apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

theorem and4_eq_sym4 : and4 = sym4 false false false false true := by
  apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

theorem or4_eq_sym4 : or4 = sym4 false true true true true := by
  apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

theorem parity4_in_L2_4 : InL2_4 parity4 := by
  rw [parity4_eq_sym4, sym4_in_L2_4_iff]; decide

theorem and4_in_L2_4 : InL2_4 and4 := by
  rw [and4_eq_sym4, sym4_in_L2_4_iff]; decide

theorem or4_in_L2_4 : InL2_4 or4 := by
  rw [or4_eq_sym4, sym4_in_L2_4_iff]; decide

/-- Named symmetric functions OUTSIDE `L_2(4)` (requiring 3 gates):
    `TH_2^4`, `TH_3^4`, `EXACT_2^4`, and `popcountBit1`. -/
theorem th2_4_not_in_L2_4 : ¬ InL2_4 th2_4 := by
  rw [th2_4, sym4_in_L2_4_iff]; decide

theorem th3_4_not_in_L2_4 : ¬ InL2_4 th3_4 := by
  rw [th3_4, sym4_in_L2_4_iff]; decide

theorem exact2_4_not_in_L2_4 : ¬ InL2_4 exact2_4 := by
  rw [exact2_4, sym4_in_L2_4_iff]; decide

theorem popcountBit1_not_in_L2_4 : ¬ InL2_4 popcountBit1 := by
  rw [popcountBit1, sym4_in_L2_4_iff]; decide

/-- Unification identity: the middle bit `b_1` of 4-bit popcount equals `q_{K_4}`! -/
theorem popcountBit1_eq_quadK4 : popcountBit1 = quadK4 := by
  apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

/-! ### Part 2: Complete Structural Classification of 4-Variable Bent Functions (864 vs 32) -/

/-- Simple graph on 4 vertices `{0, 1, 2, 3}` encoding the 6 quadratic monomials `x_i x_j`. -/
structure Graph4 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool
deriving DecidableEq

/-- Complete graph `K_4`. -/
def completeK4 : Graph4 := ⟨true, true, true, true, true, true⟩

/-- Quadratic Boolean function associated to graph `G`, linear vector `(l0, l1, l2, l3)`, and constant `c0`. -/
def quadFn4 (G : Graph4) (l0 l1 l2 l3 c0 : Bool) : Fn4 :=
  fun x0 x1 x2 x3 =>
    (G.e01 && x0 && x1) ^^ (G.e02 && x0 && x2) ^^ (G.e03 && x0 && x3) ^^
    (G.e12 && x1 && x2) ^^ (G.e13 && x1 && x3) ^^ (G.e23 && x2 && x3) ^^
    (l0 && x0) ^^ (l1 && x1) ^^ (l2 && x2) ^^ (l3 && x3) ^^ c0

/-- Parity of the number of perfect matchings of `G` (`det(A_G) mod 2`).
    A 4-vertex quadratic form is bent iff this Boolean is `true`. -/
def hasOddPerfectMatchings (G : Graph4) : Bool :=
  (G.e01 && G.e23) ^^ (G.e02 && G.e13) ^^ (G.e03 && G.e12)

/-- Edge indicator on unordered pairs `{i, j}` (`i != j`). -/
def hasEdge (G : Graph4) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => G.e01
  | 0, 2 | 2, 0 => G.e02
  | 0, 3 | 3, 0 => G.e03
  | 1, 2 | 2, 1 => G.e12
  | 1, 3 | 3, 1 => G.e13
  | 2, 3 | 3, 2 => G.e23
  | _, _        => false

/-- Degree of vertex `v` in `G`. -/
def vertexDeg (G : Graph4) (v : Fin 4) : Nat :=
  b2n (hasEdge G v ⟨0, by omega⟩) + b2n (hasEdge G v ⟨1, by omega⟩) +
  b2n (hasEdge G v ⟨2, by omega⟩) + b2n (hasEdge G v ⟨3, by omega⟩)

/-- Exact count of 4-vertex graphs with an odd number of perfect matchings: `28`
    (`27` with a degree-1 vertex + `1` complete graph `K_4`), yielding `28 * 32 = 896`
    quadratic bent functions (`864` in `L_2(4)`, `32` outside `L_2(4)`). -/
def countBentGraphs : Nat :=
  sumBool fun e01 => sumBool fun e02 => sumBool fun e03 =>
  sumBool fun e12 => sumBool fun e13 => sumBool fun e23 =>
    b2n (hasOddPerfectMatchings ⟨e01, e02, e03, e12, e13, e23⟩)

theorem countBentGraphs_eq_28 : countBentGraphs = 28 := by decide

theorem bent_counts_arithmetic :
    28 * 32 = 896 ∧ 27 * 32 = 864 ∧ 1 * 32 = 32 ∧ 864 + 32 = 896 := by decide

local instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
local instance : Std.Associative Bool.and := ⟨Bool.and_assoc⟩
local instance : Std.Commutative Bool.and := ⟨Bool.and_comm⟩

/-- Adding any linear/affine term `l(x) XOR c0` permutes and negates Walsh coefficients,
    preserving `IsBent4`. -/
theorem isBent4_xor_affine (f : Fn4) (l0 l1 l2 l3 c0 : Bool) :
    IsBent4 (fun x0 x1 x2 x3 =>
      f x0 x1 x2 x3 ^^ (l0 && x0) ^^ (l1 && x1) ^^ (l2 && x2) ^^ (l3 && x3) ^^ c0) ↔
    IsBent4 f := by
  have hshift : ∀ u0 u1 u2 u3,
      walsh4 (fun x0 x1 x2 x3 =>
        f x0 x1 x2 x3 ^^ (l0 && x0) ^^ (l1 && x1) ^^ (l2 && x2) ^^ (l3 && x3) ^^ c0) u0 u1 u2 u3 =
      pm1 c0 * walsh4 f (u0 ^^ l0) (u1 ^^ l1) (u2 ^^ l2) (u3 ^^ l3) := by
    intro u0 u1 u2 u3
    have hpt : ∀ x0 x1 x2 x3,
        pm1 ((f x0 x1 x2 x3 ^^ (l0 && x0) ^^ (l1 && x1) ^^ (l2 && x2) ^^ (l3 && x3) ^^ c0) ^^
             dot4 u0 u1 u2 u3 x0 x1 x2 x3) =
        pm1 c0 * pm1 (f x0 x1 x2 x3 ^^ dot4 (u0 ^^ l0) (u1 ^^ l1) (u2 ^^ l2) (u3 ^^ l3) x0 x1 x2 x3) := by
      intro x0 x1 x2 x3
      have hdist : ∀ a b x : Bool, ((a && x) ^^ (b && x)) = ((b ^^ a) && x) := by
        intro a b x; cases a <;> cases b <;> cases x <;> rfl
      have hpm : ∀ a b : Bool, pm1 (a ^^ b) = pm1 a * pm1 b := by
        intro a b; cases a <;> cases b <;> rfl
      have hbit :
          ((f x0 x1 x2 x3 ^^ (l0 && x0) ^^ (l1 && x1) ^^ (l2 && x2) ^^ (l3 && x3) ^^ c0) ^^
           dot4 u0 u1 u2 u3 x0 x1 x2 x3) =
          (c0 ^^ (f x0 x1 x2 x3 ^^ dot4 (u0 ^^ l0) (u1 ^^ l1) (u2 ^^ l2) (u3 ^^ l3) x0 x1 x2 x3)) := by
        unfold dot4
        rw [← hdist l0 u0 x0, ← hdist l1 u1 x1, ← hdist l2 u2 x2, ← hdist l3 u3 x3]
        ac_rfl
      rw [hbit, hpm]
    unfold walsh4 sumIntBool4 sumIntBool
    simp only [hpt]
    cases c0
    · simp [pm1]
    · simp [pm1]; omega
  have hsq : ∀ u0 u1 u2 u3,
      let w := walsh4 (fun x0 x1 x2 x3 =>
        f x0 x1 x2 x3 ^^ (l0 && x0) ^^ (l1 && x1) ^^ (l2 && x2) ^^ (l3 && x3) ^^ c0) u0 u1 u2 u3
      w * w = walsh4 f (u0 ^^ l0) (u1 ^^ l1) (u2 ^^ l2) (u3 ^^ l3) *
              walsh4 f (u0 ^^ l0) (u1 ^^ l1) (u2 ^^ l2) (u3 ^^ l3) := by
    intro u0 u1 u2 u3
    dsimp only
    rw [hshift]
    cases c0
    · simp [pm1]
    · simp [pm1, Int.neg_mul_neg]
  constructor
  · intro hb u0 u1 u2 u3
    have h := hb (u0 ^^ l0) (u1 ^^ l1) (u2 ^^ l2) (u3 ^^ l3)
    rw [hsq] at h
    have hx : ∀ a b : Bool, (a ^^ b) ^^ b = a := by intro a b; cases a <;> cases b <;> rfl
    simpa [hx] using h
  · intro hb u0 u1 u2 u3
    rw [hsq]
    exact hb _ _ _ _

/-- A quadratic function `quadFn4 G l c0` is bent iff `G` has an odd number of perfect matchings. -/
theorem quadFn4_isBent4_iff (G : Graph4) (l0 l1 l2 l3 c0 : Bool) :
    IsBent4 (quadFn4 G l0 l1 l2 l3 c0) ↔ hasOddPerfectMatchings G = true := by
  have heq : quadFn4 G l0 l1 l2 l3 c0 =
      (fun x0 x1 x2 x3 =>
        quadFn4 G false false false false false x0 x1 x2 x3 ^^
        (l0 && x0) ^^ (l1 && x1) ^^ (l2 && x2) ^^ (l3 && x3) ^^ c0) := by
    apply fn4_ext; intro x0 x1 x2 x3
    simp [quadFn4]
  rw [heq, isBent4_xor_affine, ← isBent4Bool_iff]
  rcases G with ⟨e01, e02, e03, e12, e13, e23⟩
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> decide

/-- Structural Graph Lemma: EVERY 4-vertex bent graph `G ≠ K_4` has a vertex `d` of degree 1
    with a unique neighbor `c != d` (since `K_4 \ {e}` and `C_4` both have 2 matchings!). -/
theorem bent_nonK4_has_deg1_vertex (G : Graph4)
    (hb : hasOddPerfectMatchings G = true) (hne : G ≠ completeK4) :
    ∃ (c d : Fin 4), c ≠ d ∧
      hasEdge G d c = true ∧
      ∀ u : Fin 4, u ≠ d → u ≠ c → hasEdge G d u = false := by
  rcases G with ⟨e01, e02, e03, e12, e13, e23⟩
  cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23
  all_goals
    first
    | exact absurd hb (by decide)
    | exact absurd rfl hne
    | (refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨2, by omega⟩, ⟨0, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨3, by omega⟩, ⟨0, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨3, by omega⟩, ⟨1, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    | (refine ⟨⟨3, by omega⟩, ⟨2, by omega⟩, by decide, rfl, fun u h1 h2 => ?_⟩;
       fin4_cases u <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)

/-- General Algebraic Separation Lemma: if vertex `d` has no edges to `{a, b}` in `G`, then
    for EVERY linear part `(l0, l1, l2, l3)` and constant `c0`, `quadFn4 G l0 l1 l2 l3 c0`
    is computed by the explicit 2-gate circuit `g(x_a, x_b, x_c) XOR ((e_{cd} && x_c XOR l_d) && x_d)`. -/
theorem quadFn4_in_L2_4_of_deg1 (G : Graph4) (l0 l1 l2 l3 c0 : Bool) (c d : Fin 4) (hcd : c ≠ d)
    (hisol : ∀ u : Fin 4, u ≠ d → u ≠ c → hasEdge G d u = false) :
    InL2_4 (quadFn4 G l0 l1 l2 l3 c0) := by
  let ld : Bool := match d.val with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3
  refine ⟨c, d, hcd,
          fun xa xb xc => evalCut4 (quadFn4 G l0 l1 l2 l3 c0) c d xa xb xc false,
          fun u xc xd => u ^^ (((hasEdge G d c && xc) ^^ ld) && xd), ?_⟩
  dsimp only
  intro x0 x1 x2 x3
  have hdist : ∀ a b x : Bool, ((a ^^ b) && x) = ((a && x) ^^ (b && x)) := by
    intro a b x; cases a <;> cases b <;> cases x <;> rfl
  have hbx : ∀ a b : Bool, (a != b) = (a ^^ b) := by intro a b; cases a <;> cases b <;> rfl
  rcases G with ⟨e01, e02, e03, e12, e13, e23⟩
  have he : ∀ u : Fin 4, u ≠ d → u ≠ c → hasEdge ⟨e01, e02, e03, e12, e13, e23⟩ d u = false := hisol
  fin4_cases c <;> fin4_cases d
  all_goals
    first
    | exact absurd rfl hcd
    | (have h0 := he ⟨0, by omega⟩
       have h1 := he ⟨1, by omega⟩
       have h2 := he ⟨2, by omega⟩
       have h3 := he ⟨3, by omega⟩
       simp only [hasEdge, Fin.mk.injEq, ne_eq] at h0 h1 h2 h3
       simp [quadFn4, evalCut4, evalVec4, placeCut4, otherTwo, wire4, hasEdge, ld]
       try rw [h0 (by omega) (by omega)]
       try rw [h1 (by omega) (by omega)]
       try rw [h2 (by omega) (by omega)]
       try rw [h3 (by omega) (by omega)]
       simp only [hbx, Bool.false_and, Bool.false_xor, hdist]
       ac_rfl)

/-- Main Bent-Inclusion Theorem: ALL `27 * 32 = 864` translates of every bent graph `G ≠ K_4`
    lie in `L_2(4)`. -/
theorem bent_nonK4_in_L2_4 (G : Graph4) (l0 l1 l2 l3 c0 : Bool)
    (hb : hasOddPerfectMatchings G = true) (hne : G ≠ completeK4) :
    InL2_4 (quadFn4 G l0 l1 l2 l3 c0) := by
  rcases bent_nonK4_has_deg1_vertex G hb hne with ⟨c, d, hcd, _, hisol⟩
  exact quadFn4_in_L2_4_of_deg1 G l0 l1 l2 l3 c0 c d hcd hisol

/-- Main Bent-Obstruction Theorem: ALL `32` translates of `K_4` have `cutExcess4 = 2` on
    ALL 12 ordered cuts `(c, d)` (hence NONE lies in `L_2(4)`, and all sit at distance 2). -/
theorem bent_K4_cutExcess_eq_two (l0 l1 l2 l3 c0 : Bool) (c d : Fin 4) (hcd : c ≠ d) :
    cutExcess4 (quadFn4 completeK4 l0 l1 l2 l3 c0) c d = 2 := by
  have hall :
      ∀ (l0 l1 l2 l3 c0 : Bool),
        allCuts4.all (fun cd => decide (cutExcess4 (quadFn4 completeK4 l0 l1 l2 l3 c0) cd.1 cd.2 = 2)) = true := by
    decide
  have hmem : (c, d) ∈ allCuts4 := by
    fin4_cases c <;> fin4_cases d <;> first | exact absurd rfl hcd | simp [allCuts4]
  have h := List.all_eq_true.mp (hall l0 l1 l2 l3 c0) (c, d) hmem
  exact decide_eq_true_eq.mp h

theorem bent_K4_not_in_L2_4 (l0 l1 l2 l3 c0 : Bool) :
    ¬ InL2_4 (quadFn4 completeK4 l0 l1 l2 l3 c0) := by
  rw [mem_L2_4_iff_exists_cut_fiber_card_le_two]
  rintro ⟨c, d, hcd, h0, h1⟩
  have hex := bent_K4_cutExcess_eq_two l0 l1 l2 l3 c0 c d hcd
  unfold cutExcess4 halfExcess4 at hex
  omega

/-- Complete algebraic dichotomy for quadratic bent functions on 4 variables:
    `quadFn4 G l c0 in L_2(4)` iff `G != completeK4`. -/
theorem bent_quad_in_L2_4_iff (G : Graph4) (l0 l1 l2 l3 c0 : Bool)
    (hb : hasOddPerfectMatchings G = true) :
    InL2_4 (quadFn4 G l0 l1 l2 l3 c0) ↔ G ≠ completeK4 := by
  constructor
  · intro hin heq; subst heq; exact bent_K4_not_in_L2_4 l0 l1 l2 l3 c0 hin
  · exact bent_nonK4_in_L2_4 G l0 l1 l2 l3 c0 hb

end B3Variety
