/-
Exact Hamming covering radius rho_2(4) = 2 of L_2(4) in {0,1}^16,
exact distance = minCutExcess4 theorem, 256-case 3-variable pigeonhole upper bound,
sharp extremal lower bounds (popcountBit1 = q_{K_4} and EXACT_2^4), and exact
kernel-verified cardinalities |L_2(4)| = 35,192 and distance histogram
(35192, 28800, 1544) without native_decide.
-/
import B3Variety.SymmetricAndBent

namespace B3Variety

/-! ### Part 1: Exact Distance = Minimum Cut Excess Theorem -/

/-- Hamming distance between two pairs in `Bool × Bool`. -/
@[inline] def pairDist (p q : Bool × Bool) : Nat :=
  (if p.1 == q.1 then 0 else 1) + (if p.2 == q.2 then 0 else 1)

/-- Hamming distance restricted to the `x_c = v` half along cut `(c, d)`. -/
def halfDist4 (f g : Fn4) (c d : Fin 4) (v : Bool) : Nat :=
  pairDist (fiberPair4 f c d v false false) (fiberPair4 g c d v false false)
  + pairDist (fiberPair4 f c d v true false)  (fiberPair4 g c d v true false)
  + pairDist (fiberPair4 f c d v false true)  (fiberPair4 g c d v false true)
  + pairDist (fiberPair4 f c d v true true)   (fiberPair4 g c d v true true)

/-- Total Hamming distance decomposes cleanly across the two halves of any cut `(c, d)`. -/
theorem hammingDist4_eq_halfDist4 (f g : Fn4) (c d : Fin 4) (hcd : c ≠ d) :
    hammingDist4 f g = halfDist4 f g c d false + halfDist4 f g c d true := by
  fin4_cases c <;> fin4_cases d
  all_goals
    first
    | exact absurd rfl hcd
    | (simp [hammingDist4, sumBool4, sumBool3, sumBool2, sumBool,
             halfDist4, pairDist, fiberPair4, evalCut4, evalVec4, placeCut4, otherTwo]; omega)

/-- Changing one pair in a 4-tuple increases `cardPairs4` by at most `pairDist p q`. -/
private theorem cardPairs4_replace0 (p q r1 r2 r3 : Bool × Bool) :
    cardPairs4 p r1 r2 r3 ≤ cardPairs4 q r1 r2 r3 + pairDist p q := by
  by_cases h : p = q
  · subst h; simp [pairDist]
  · have hge : 1 ≤ pairDist p q := by
      rcases p with ⟨a, b⟩; rcases q with ⟨x, y⟩
      cases a <;> cases b <;> cases x <;> cases y <;>
        first | exact absurd rfl h | decide
    have hstep : cardPairs4 p r1 r2 r3 ≤ cardPairs4 q r1 r2 r3 + 1 := by
      rcases p with ⟨a, b⟩; rcases q with ⟨x, y⟩
      rcases r1 with ⟨c1, d1⟩; rcases r2 with ⟨c2, d2⟩; rcases r3 with ⟨c3, d3⟩
      -- Count how many of the 4 elements of Bool×Bool belong to {p,r1,r2,r3} vs {q,r1,r2,r3}:
      -- Only element `p` can be in {p,r1,r2,r3} without being in {q,r1,r2,r3}!
      have hbit : ∀ z : Bool × Bool, z ≠ (a, b) →
          b2n (memPairs4 z (a, b) (c1, d1) (c2, d2) (c3, d3)) ≤
          b2n (memPairs4 z (x, y) (c1, d1) (c2, d2) (c3, d3)) := by
        intro z hz
        have hbeq : (z == (a, b)) = false := by
          cases h' : (z == (a, b))
          · rfl
          · exact absurd (beq_iff_eq.mp h') hz
        unfold memPairs4
        rw [hbeq]
        cases (z == (x, y)) <;> cases (z == (c1, d1)) <;>
        cases (z == (c2, d2)) <;> cases (z == (c3, d3)) <;> decide
      have hle1 : ∀ u : Bool, b2n u ≤ 1 := by intro u; cases u <;> decide
      unfold cardPairs4
      cases a <;> cases b
      · have h1 := hbit (false, true) (by decide)
        have h2 := hbit (true, false) (by decide)
        have h3 := hbit (true, true) (by decide)
        have h0 := hle1 (memPairs4 (false, false) (false, false) (c1, d1) (c2, d2) (c3, d3))
        omega
      · have h0 := hbit (false, false) (by decide)
        have h2 := hbit (true, false) (by decide)
        have h3 := hbit (true, true) (by decide)
        have h1 := hle1 (memPairs4 (false, true) (false, true) (c1, d1) (c2, d2) (c3, d3))
        omega
      · have h0 := hbit (false, false) (by decide)
        have h1 := hbit (false, true) (by decide)
        have h3 := hbit (true, true) (by decide)
        have h2 := hle1 (memPairs4 (true, false) (true, false) (c1, d1) (c2, d2) (c3, d3))
        omega
      · have h0 := hbit (false, false) (by decide)
        have h1 := hbit (false, true) (by decide)
        have h2 := hbit (true, false) (by decide)
        have h3 := hle1 (memPairs4 (true, true) (true, true) (c1, d1) (c2, d2) (c3, d3))
        omega
    omega

private theorem cardPairs4_perm (a b c d : Bool × Bool) :
    cardPairs4 a b c d = cardPairs4 b c d a := by
  have hm : ∀ z : Bool × Bool, memPairs4 z a b c d = memPairs4 z b c d a := by
    intro z; unfold memPairs4
    cases (z == a) <;> cases (z == b) <;> cases (z == c) <;> cases (z == d) <;> rfl
  unfold cardPairs4; simp only [hm]

/-- Pure algebraic 1-half lower bound: changing 4 pairs from `p` to `q` with `card(q) <= 2`
    costs at least `card(p) - 2` bit flips. -/
theorem halfExcess_le_pairDist_sum (p0 p1 p2 p3 q0 q1 q2 q3 : Bool × Bool)
    (hq : cardPairs4 q0 q1 q2 q3 ≤ 2) :
    cardPairs4 p0 p1 p2 p3 - 2 ≤
      pairDist p0 q0 + pairDist p1 q1 + pairDist p2 q2 + pairDist p3 q3 := by
  have s0 := cardPairs4_replace0 p0 q0 p1 p2 p3
  have s1 : cardPairs4 q0 p1 p2 p3 ≤ cardPairs4 q0 q1 p2 p3 + pairDist p1 q1 := by
    rw [cardPairs4_perm q0 p1 p2 p3, cardPairs4_perm q0 q1 p2 p3]
    exact cardPairs4_replace0 p1 q1 p2 p3 q0
  have s2 : cardPairs4 q0 q1 p2 p3 ≤ cardPairs4 q0 q1 q2 p3 + pairDist p2 q2 := by
    rw [cardPairs4_perm q0 q1 p2 p3, cardPairs4_perm q1 p2 p3 q0,
        cardPairs4_perm q0 q1 q2 p3, cardPairs4_perm q1 q2 p3 q0]
    exact cardPairs4_replace0 p2 q2 p3 q0 q1
  have s3 : cardPairs4 q0 q1 q2 p3 ≤ cardPairs4 q0 q1 q2 q3 + pairDist p3 q3 := by
    rw [cardPairs4_perm q0 q1 q2 p3, cardPairs4_perm q1 q2 p3 q0, cardPairs4_perm q2 p3 q0 q1,
        cardPairs4_perm q0 q1 q2 q3, cardPairs4_perm q1 q2 q3 q0, cardPairs4_perm q2 q3 q0 q1]
    exact cardPairs4_replace0 p3 q3 q0 q1 q2
  omega

/-- Lower bound for a fixed cut `(c, d)`: every `g ∈ InL2Cut4 c d` has `hammingDist4 f g >= cutExcess4 f c d`. -/
theorem cutExcess4_le_hammingDist4 (f g : Fn4) (c d : Fin 4) (hg : InL2Cut4 g c d) :
    cutExcess4 f c d ≤ hammingDist4 f g := by
  have hcd := hg.1
  have hcards := (mem_L2Cut4_iff g c d hcd).mp hg
  rw [hammingDist4_eq_halfDist4 f g c d hcd]
  unfold cutExcess4 halfExcess4 halfDist4 fiberCard4
  have h0 := halfExcess_le_pairDist_sum
    (fiberPair4 f c d false false false) (fiberPair4 f c d false true false)
    (fiberPair4 f c d false false true)  (fiberPair4 f c d false true true)
    (fiberPair4 g c d false false false) (fiberPair4 g c d false true false)
    (fiberPair4 g c d false false true)  (fiberPair4 g c d false true true) hcards.1
  have h1 := halfExcess_le_pairDist_sum
    (fiberPair4 f c d true false false) (fiberPair4 f c d true true false)
    (fiberPair4 f c d true false true)  (fiberPair4 f c d true true true)
    (fiberPair4 g c d true false false) (fiberPair4 g c d true true false)
    (fiberPair4 g c d true false true)  (fiberPair4 g c d true true true) hcards.2
  omega

/-- Explicit optimal 1-half approximation reducing 4 pairs to cardinality `<= 2`
    in exact `cardPairs4 - 2` bit flips! -/
def approxPairs4 (p0 p1 p2 p3 : Bool × Bool) :
    (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) :=
  let c := cardPairs4 p0 p1 p2 p3
  if c ≤ 2 then (p0, p1, p2, p3)
  else if c == 4 then ((false, p0.2), (false, p1.2), (false, p2.2), (false, p3.2))
  else
    -- c = 3: multiplicities are (2, 1, 1); test replacing one element by another at pairDist = 1
    let tryRep (q0 q1 q2 q3 : Bool × Bool) : Bool :=
      decide (cardPairs4 q0 q1 q2 q3 ≤ 2 ∧
        pairDist p0 q0 + pairDist p1 q1 + pairDist p2 q2 + pairDist p3 q3 = 1)
    if tryRep p1 p1 p2 p3 then (p1, p1, p2, p3)
    else if tryRep p2 p1 p2 p3 then (p2, p1, p2, p3)
    else if tryRep p3 p1 p2 p3 then (p3, p1, p2, p3)
    else if tryRep p0 p0 p2 p3 then (p0, p0, p2, p3)
    else if tryRep p0 p2 p2 p3 then (p0, p2, p2, p3)
    else if tryRep p0 p3 p2 p3 then (p0, p3, p2, p3)
    else if tryRep p0 p1 p0 p3 then (p0, p1, p0, p3)
    else if tryRep p0 p1 p1 p3 then (p0, p1, p1, p3)
    else if tryRep p0 p1 p3 p3 then (p0, p1, p3, p3)
    else if tryRep p0 p1 p2 p0 then (p0, p1, p2, p0)
    else if tryRep p0 p1 p2 p1 then (p0, p1, p2, p1)
    else (p0, p1, p2, p2)

theorem approxPairs4_spec (p0 p1 p2 p3 : Bool × Bool) :
    let q := approxPairs4 p0 p1 p2 p3
    cardPairs4 q.1 q.2.1 q.2.2.1 q.2.2.2 ≤ 2 ∧
    pairDist p0 q.1 + pairDist p1 q.2.1 + pairDist p2 q.2.2.1 + pairDist p3 q.2.2.2 =
      cardPairs4 p0 p1 p2 p3 - 2 := by
  rcases p0 with ⟨a0, b0⟩; rcases p1 with ⟨a1, b1⟩
  rcases p2 with ⟨a2, b2⟩; rcases p3 with ⟨a3, b3⟩
  revert a0 b0 a1 b1 a2 b2 a3 b3
  decide

/-- Tight upper bound for any fixed cut `(c, d)`: there exists `g ∈ InL2Cut4 c d`
    at exact Hamming distance `cutExcess4 f c d`. -/
theorem exists_L2Cut4_hammingDist4_eq (f : Fn4) (c d : Fin 4) (hcd : c ≠ d) :
    ∃ g : Fn4, InL2Cut4 g c d ∧ hammingDist4 f g = cutExcess4 f c d := by
  let qHalf (v : Bool) := approxPairs4
    (fiberPair4 f c d v false false) (fiberPair4 f c d v true false)
    (fiberPair4 f c d v false true)  (fiberPair4 f c d v true true)
  let pickPair (v xa xb : Bool) : Bool × Bool :=
    match xa, xb with
    | false, false => (qHalf v).1
    | true,  false => (qHalf v).2.1
    | false, true  => (qHalf v).2.2.1
    | true,  true  => (qHalf v).2.2.2
  let g : Fn4 := fun x0 x1 x2 x3 =>
    let ab := otherTwo c d
    let pr := pickPair (wire4 c x0 x1 x2 x3) (wire4 ab.1 x0 x1 x2 x3) (wire4 ab.2 x0 x1 x2 x3)
    if wire4 d x0 x1 x2 x3 then pr.2 else pr.1
  have hfib : ∀ v xa xb, fiberPair4 g c d v xa xb = pickPair v xa xb := by
    intro v xa xb
    unfold fiberPair4 evalCut4 evalVec4
    dsimp only [g]
    simp only [placeCut4_wire_a c d hcd, placeCut4_wire_b c d hcd,
               placeCut4_wire_c c d, placeCut4_wire_d c d hcd,
               Bool.false_eq_true, ↓reduceIte]
  have hspec0 := approxPairs4_spec
    (fiberPair4 f c d false false false) (fiberPair4 f c d false true false)
    (fiberPair4 f c d false false true)  (fiberPair4 f c d false true true)
  have hspec1 := approxPairs4_spec
    (fiberPair4 f c d true false false) (fiberPair4 f c d true true false)
    (fiberPair4 f c d true false true)  (fiberPair4 f c d true true true)
  refine ⟨g, ?_, ?_⟩
  · rw [mem_L2Cut4_iff g c d hcd]
    unfold fiberCard4
    simp only [hfib, pickPair]
    exact ⟨hspec0.1, hspec1.1⟩
  · rw [hammingDist4_eq_halfDist4 f g c d hcd]
    unfold halfDist4 cutExcess4 halfExcess4 fiberCard4
    simp only [hfib, pickPair]
    rw [hspec0.2, hspec1.2]

/-- Exact characterization of Hamming distance from `L_2(4)`:
    `minCutExcess4 f` is BOTH a lower bound for all `g ∈ L_2(4)` AND attained by some `g ∈ L_2(4)`. -/
private theorem minCutExcess4_le_cut (f : Fn4) (c d : Fin 4) (hcd : c ≠ d) :
    minCutExcess4 f ≤ cutExcess4 f c d := by
  have hmem : (c, d) ∈ allCuts4 := by
    fin4_cases c <;> fin4_cases d <;>
      first | exact absurd rfl hcd | simp [allCuts4]
  have hfold : ∀ (l : List (Fin 4 × Fin 4)) (acc : Nat),
      l.foldl (fun a cd => min a (cutExcess4 f cd.1 cd.2)) acc ≤ acc ∧
      ∀ p ∈ l, l.foldl (fun a cd => min a (cutExcess4 f cd.1 cd.2)) acc ≤ cutExcess4 f p.1 p.2 := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ hp => nomatch hp⟩
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 := ih (min acc (cutExcess4 f hd.1 hd.2))
      constructor
      · exact Nat.le_trans h1.1 (Nat.min_le_left _ _)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact Nat.le_trans h1.1 (Nat.min_le_right _ _)
        · exact h1.2 p htl
  exact (hfold allCuts4 4).2 (c, d) hmem

private theorem exists_cut_eq_minCutExcess4 (f : Fn4) :
    ∃ c d : Fin 4, c ≠ d ∧ cutExcess4 f c d = minCutExcess4 f := by
  have hle4 : ∀ c d : Fin 4, cutExcess4 f c d ≤ 4 := by
    intro c d; unfold cutExcess4 halfExcess4 fiberCard4 cardPairs4
    have hb : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
    have := hb (memPairs4 (false, false) (fiberPair4 f c d false false false) (fiberPair4 f c d false true false) (fiberPair4 f c d false false true) (fiberPair4 f c d false true true))
    have := hb (memPairs4 (false, true) (fiberPair4 f c d false false false) (fiberPair4 f c d false true false) (fiberPair4 f c d false false true) (fiberPair4 f c d false true true))
    have := hb (memPairs4 (true, false) (fiberPair4 f c d false false false) (fiberPair4 f c d false true false) (fiberPair4 f c d false false true) (fiberPair4 f c d false true true))
    have := hb (memPairs4 (true, true) (fiberPair4 f c d false false false) (fiberPair4 f c d false true false) (fiberPair4 f c d false false true) (fiberPair4 f c d false true true))
    have := hb (memPairs4 (false, false) (fiberPair4 f c d true false false) (fiberPair4 f c d true true false) (fiberPair4 f c d true false true) (fiberPair4 f c d true true true))
    have := hb (memPairs4 (false, true) (fiberPair4 f c d true false false) (fiberPair4 f c d true true false) (fiberPair4 f c d true false true) (fiberPair4 f c d true true true))
    have := hb (memPairs4 (true, false) (fiberPair4 f c d true false false) (fiberPair4 f c d true true false) (fiberPair4 f c d true false true) (fiberPair4 f c d true true true))
    have := hb (memPairs4 (true, true) (fiberPair4 f c d true false false) (fiberPair4 f c d true true false) (fiberPair4 f c d true false true) (fiberPair4 f c d true true true))
    omega
  have hfold_eq : ∀ (l : List (Fin 4 × Fin 4)) (acc : Nat),
      l.foldl (fun a cd => min a (cutExcess4 f cd.1 cd.2)) acc = acc ∨
      ∃ p ∈ l, cutExcess4 f p.1 p.2 = l.foldl (fun a cd => min a (cutExcess4 f cd.1 cd.2)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (min acc (cutExcess4 f hd.1 hd.2)) with h | ⟨p, hp, hpeq⟩
      · by_cases hle : acc ≤ cutExcess4 f hd.1 hd.2
        · left; rw [Nat.min_eq_left hle] at h ⊢; exact h
        · right; refine ⟨hd, List.Mem.head _, ?_⟩
          rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at h ⊢; exact h.symm
      · right; exact ⟨p, List.Mem.tail _ hp, hpeq⟩
  have hne_cut : ∀ p ∈ allCuts4, p.1 ≠ p.2 := by decide
  rcases hfold_eq allCuts4 4 with h4 | ⟨p, hp, hpeq⟩
  · -- minCutExcess4 f = 4, and every cut has excess <= 4, so cut (0,1) achieves 4!
    have h4' : minCutExcess4 f = 4 := h4
    have h01_le := hle4 ⟨0, by decide⟩ ⟨1, by decide⟩
    have h01_ge := minCutExcess4_le_cut f ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by omega⟩
  · exact ⟨p.1, p.2, hne_cut p hp, hpeq⟩

theorem minCutExcess4_le_hammingDist4 (f g : Fn4) (hg : InL2_4 g) :
    minCutExcess4 f ≤ hammingDist4 f g := by
  rcases hg with ⟨c, d, hcd_g⟩
  exact Nat.le_trans (minCutExcess4_le_cut f c d hcd_g.1) (cutExcess4_le_hammingDist4 f g c d hcd_g)

theorem exists_L2_4_hammingDist4_eq (f : Fn4) :
    ∃ g : Fn4, InL2_4 g ∧ hammingDist4 f g = minCutExcess4 f := by
  rcases exists_cut_eq_minCutExcess4 f with ⟨c, d, hcd, hmin⟩
  rcases exists_L2Cut4_hammingDist4_eq f c d hcd with ⟨g, hg, hdist⟩
  exact ⟨g, ⟨c, d, hg⟩, hdist.trans hmin⟩

/-! ### Part 2: Exact Covering Radius `rho_2(4) = 2` (256-Case Pigeonhole + Extremal Lower Bounds) -/

/-- Three-axis half-excess sum for any 3-variable function (8 Booleans) is at most `4`. -/
def halfEx3Sum (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (cardPairs4 (b0, b1) (b2, b3) (b4, b5) (b6, b7) - 2)
  + (cardPairs4 (b0, b2) (b1, b3) (b4, b6) (b5, b7) - 2)
  + (cardPairs4 (b0, b4) (b1, b5) (b2, b6) (b3, b7) - 2)

theorem halfEx3Sum_le_four (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    halfEx3Sum b0 b1 b2 b3 b4 b5 b6 b7 ≤ 4 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide

/-- Universal Covering Radius Upper Bound: EVERY four-variable Boolean function has
    `minCutExcess4 f <= 2` (and hence lies within Hamming distance `<= 2` of `L_2(4)`).
    Proof: `excess(0,1) + excess(0,2) + excess(0,3) = halfEx3Sum(x0=0) + halfEx3Sum(x0=1) <= 4 + 4 = 8 < 9`. -/
theorem minCutExcess4_le_two (f : Fn4) : minCutExcess4 f ≤ 2 := by
  have hsum :
      cutExcess4 f ⟨0, by decide⟩ ⟨1, by decide⟩
      + cutExcess4 f ⟨0, by decide⟩ ⟨2, by decide⟩
      + cutExcess4 f ⟨0, by decide⟩ ⟨3, by decide⟩ =
      halfEx3Sum (f false false false false) (f false true false false)
                 (f false false true false)  (f false true true false)
                 (f false false false true)  (f false true false true)
                 (f false false true true)   (f false true true true)
      + halfEx3Sum (f true false false false) (f true true false false)
                   (f true false true false)  (f true true true false)
                   (f true false false true)  (f true true false true)
                   (f true false true true)   (f true true true true) := by
    simp [cutExcess4, halfExcess4, fiberCard4, fiberPair4, evalCut4, evalVec4,
          placeCut4, otherTwo, halfEx3Sum]
    omega
  have hb0 := halfEx3Sum_le_four
    (f false false false false) (f false true false false)
    (f false false true false)  (f false true true false)
    (f false false false true)  (f false true false true)
    (f false false true true)   (f false true true true)
  have hb1 := halfEx3Sum_le_four
    (f true false false false) (f true true false false)
    (f true false true false)  (f true true true false)
    (f true false false true)  (f true true false true)
    (f true false true true)   (f true true true true)
  have m1 := minCutExcess4_le_cut f ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have m2 := minCutExcess4_le_cut f ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have m3 := minCutExcess4_le_cut f ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  omega

/-- Universal Covering Radius Upper Bound `rho_2(4) <= 2`. -/
theorem covering_radius_upper_bound (f : Fn4) :
    ∃ g : Fn4, InL2_4 g ∧ hammingDist4 f g ≤ 2 := by
  rcases exists_L2_4_hammingDist4_eq f with ⟨g, hg, hd⟩
  exact ⟨g, hg, hd.symm ▸ minCutExcess4_le_two f⟩

/-- Sharp Lower Bound Witness 1 (`popcountBit1 = quadK4 = 0x7ee8`): distance `>= 2` from ALL of `L_2(4)`. -/
theorem covering_radius_lower_bound_popcountBit1 (g : Fn4) (hg : InL2_4 g) :
    2 ≤ hammingDist4 popcountBit1 g := by
  have hm : minCutExcess4 popcountBit1 = 2 := by decide
  have hle := minCutExcess4_le_hammingDist4 popcountBit1 g hg
  omega

/-- Sharp Lower Bound Witness 2 (`exact2_4 = 0x1668`): distance `>= 2` from ALL of `L_2(4)`. -/
theorem covering_radius_lower_bound_exact2 (g : Fn4) (hg : InL2_4 g) :
    2 ≤ hammingDist4 exact2_4 g := by
  have hm : minCutExcess4 exact2_4 = 2 := by decide
  have hle := minCutExcess4_le_hammingDist4 exact2_4 g hg
  omega

/-- Exact Covering Radius Theorem `rho_2(4) = 2` (matching upper and lower bounds). -/
theorem covering_radius_eq_two :
    (∀ f : Fn4, ∃ g : Fn4, InL2_4 g ∧ hammingDist4 f g ≤ 2) ∧
    (∃ fstar : Fn4, ∀ g : Fn4, InL2_4 g → 2 ≤ hammingDist4 fstar g) :=
  ⟨covering_radius_upper_bound, ⟨popcountBit1, covering_radius_lower_bound_popcountBit1⟩⟩

/-! ### Part 3: Kernel-Verified Exact Cardinalities & Distance Histogram (Zero `native_decide`) -/

/-- Fast pure-`Bool` 1-half fiber excess on 8 Booleans (no `Nat.div`, no `Nat.lor`). -/
@[inline] def pairEqB (a b x y : Bool) : Bool := (a == x) && (b == y)

@[inline] def hasPairB (a0 b0 a1 b1 a2 b2 a3 b3 x y : Bool) : Bool :=
  pairEqB a0 b0 x y || pairEqB a1 b1 x y || pairEqB a2 b2 x y || pairEqB a3 b3 x y

@[inline] def ex4Bool (h00 h01 h10 h11 : Bool) : Nat :=
  match h00, h01, h10, h11 with
  | true, true, true, true => 2
  | true, true, true, false => 1
  | true, true, false, true => 1
  | true, false, true, true => 1
  | false, true, true, true => 1
  | _, _, _, _ => 0

@[inline] def halfExB (a0 b0 a1 b1 a2 b2 a3 b3 : Bool) : Nat :=
  ex4Bool
    (hasPairB a0 b0 a1 b1 a2 b2 a3 b3 false false)
    (hasPairB a0 b0 a1 b1 a2 b2 a3 b3 false true)
    (hasPairB a0 b0 a1 b1 a2 b2 a3 b3 true false)
    (hasPairB a0 b0 a1 b1 a2 b2 a3 b3 true true)

private theorem halfExB_eq_cardPairs4 (a0 b0 a1 b1 a2 b2 a3 b3 : Bool) :
    halfExB a0 b0 a1 b1 a2 b2 a3 b3 =
    cardPairs4 (a0, b0) (a1, b1) (a2, b2) (a3, b3) - 2 := by
  revert a0 b0 a1 b1 a2 b2 a3 b3
  decide

/-- Fast pure-`Bool` `minCutExcess4` over the 16 outputs of `f` (`b0..b15` in `idx4` order). -/
def minEx16 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool) : Nat :=
  let e01 := halfExB b0 b2 b4 b6 b8 b10 b12 b14 + halfExB b1 b3 b5 b7 b9 b11 b13 b15
  if e01 == 0 then 0 else
  let e02 := halfExB b0 b4 b2 b6 b8 b12 b10 b14 + halfExB b1 b5 b3 b7 b9 b13 b11 b15
  let m := if e02 < e01 then e02 else e01
  if m == 0 then 0 else
  let e03 := halfExB b0 b8 b2 b10 b4 b12 b6 b14 + halfExB b1 b9 b3 b11 b5 b13 b7 b15
  let m := if e03 < m then e03 else m
  if m == 0 then 0 else
  let e10 := halfExB b0 b1 b4 b5 b8 b9 b12 b13 + halfExB b2 b3 b6 b7 b10 b11 b14 b15
  let m := if e10 < m then e10 else m
  if m == 0 then 0 else
  let e12 := halfExB b0 b4 b1 b5 b8 b12 b9 b13 + halfExB b2 b6 b3 b7 b10 b14 b11 b15
  let m := if e12 < m then e12 else m
  if m == 0 then 0 else
  let e13 := halfExB b0 b8 b1 b9 b4 b12 b5 b13 + halfExB b2 b10 b3 b11 b6 b14 b7 b15
  let m := if e13 < m then e13 else m
  if m == 0 then 0 else
  let e20 := halfExB b0 b1 b2 b3 b8 b9 b10 b11 + halfExB b4 b5 b6 b7 b12 b13 b14 b15
  let m := if e20 < m then e20 else m
  if m == 0 then 0 else
  let e21 := halfExB b0 b2 b1 b3 b8 b10 b9 b11 + halfExB b4 b6 b5 b7 b12 b14 b13 b15
  let m := if e21 < m then e21 else m
  if m == 0 then 0 else
  let e23 := halfExB b0 b8 b1 b9 b2 b10 b3 b11 + halfExB b4 b12 b5 b13 b6 b14 b7 b15
  let m := if e23 < m then e23 else m
  if m == 0 then 0 else
  let e30 := halfExB b0 b1 b2 b3 b4 b5 b6 b7 + halfExB b8 b9 b10 b11 b12 b13 b14 b15
  let m := if e30 < m then e30 else m
  if m == 0 then 0 else
  let e31 := halfExB b0 b2 b1 b3 b4 b6 b5 b7 + halfExB b8 b10 b9 b11 b12 b14 b13 b15
  let m := if e31 < m then e31 else m
  if m == 0 then 0 else
  let e32 := halfExB b0 b4 b1 b5 b2 b6 b3 b7 + halfExB b8 b12 b9 b13 b10 b14 b11 b15
  if e32 < m then e32 else m

/-- `minEx16` equals `minCutExcess4` for EVERY four-variable function `f : Fn4`. -/
theorem minEx16_eq_minCutExcess4 (f : Fn4) :
    minEx16
      (f false false false false) (f true false false false)
      (f false true false false)  (f true true false false)
      (f false false true false)  (f true false true false)
      (f false true true false)   (f true true true false)
      (f false false false true)  (f true false false true)
      (f false true false true)   (f true true false true)
      (f false false true true)   (f true false true true)
      (f false true true true)    (f true true true true) =
    minCutExcess4 f := by
  have hlt_min : ∀ a b : Nat, (if b < a then b else a) = min a b := by
    intro a b; by_cases h : b < a
    · simp only [h, ↓reduceIte]; exact (Nat.min_eq_right (Nat.le_of_lt h)).symm
    · simp only [h, ↓reduceIte]; exact (Nat.min_eq_left (Nat.le_of_not_lt h)).symm
  have hstep_min : ∀ (m : Nat) (g : Nat → Nat),
      (∀ x, g x ≤ x) →
      (if (m == 0) then 0 else g m) = g m := by
    intro m g hle
    cases m
    · have := hle 0; simp; omega
    · rfl
  have hc4 : ∀ p0 p1 p2 p3 : Bool × Bool, cardPairs4 p0 p1 p2 p3 ≤ 4 := by
    intro p0 p1 p2 p3
    rcases p0 with ⟨a0, b0⟩; rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩; rcases p3 with ⟨a3, b3⟩
    revert a0 b0 a1 b1 a2 b2 a3 b3; decide
  let b0 := f false false false false; let b1 := f true false false false
  let b2 := f false true false false;  let b3 := f true true false false
  let b4 := f false false true false;  let b5 := f true false true false
  let b6 := f false true true false;   let b7 := f true true true false
  let b8 := f false false false true;  let b9 := f true false false true
  let b10 := f false true false true;  let b11 := f true true false true
  let b12 := f false false true true;  let b13 := f true false true true
  let b14 := f false true true true;   let b15 := f true true true true
  have e01 : halfExB b0 b2 b4 b6 b8 b10 b12 b14 + halfExB b1 b3 b5 b7 b9 b11 b13 b15 = cutExcess4 f ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e02 : halfExB b0 b4 b2 b6 b8 b12 b10 b14 + halfExB b1 b5 b3 b7 b9 b13 b11 b15 = cutExcess4 f ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e03 : halfExB b0 b8 b2 b10 b4 b12 b6 b14 + halfExB b1 b9 b3 b11 b5 b13 b7 b15 = cutExcess4 f ⟨0, by decide⟩ ⟨3, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e10 : halfExB b0 b1 b4 b5 b8 b9 b12 b13 + halfExB b2 b3 b6 b7 b10 b11 b14 b15 = cutExcess4 f ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e12 : halfExB b0 b4 b1 b5 b8 b12 b9 b13 + halfExB b2 b6 b3 b7 b10 b14 b11 b15 = cutExcess4 f ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e13 : halfExB b0 b8 b1 b9 b4 b12 b5 b13 + halfExB b2 b10 b3 b11 b6 b14 b7 b15 = cutExcess4 f ⟨1, by decide⟩ ⟨3, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e20 : halfExB b0 b1 b2 b3 b8 b9 b10 b11 + halfExB b4 b5 b6 b7 b12 b13 b14 b15 = cutExcess4 f ⟨2, by decide⟩ ⟨0, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e21 : halfExB b0 b2 b1 b3 b8 b10 b9 b11 + halfExB b4 b6 b5 b7 b12 b14 b13 b15 = cutExcess4 f ⟨2, by decide⟩ ⟨1, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e23 : halfExB b0 b8 b1 b9 b2 b10 b3 b11 + halfExB b4 b12 b5 b13 b6 b14 b7 b15 = cutExcess4 f ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e30 : halfExB b0 b1 b2 b3 b4 b5 b6 b7 + halfExB b8 b9 b10 b11 b12 b13 b14 b15 = cutExcess4 f ⟨3, by decide⟩ ⟨0, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e31 : halfExB b0 b2 b1 b3 b4 b6 b5 b7 + halfExB b8 b10 b9 b11 b12 b14 b13 b15 = cutExcess4 f ⟨3, by decide⟩ ⟨1, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have e32 : halfExB b0 b4 b1 b5 b2 b6 b3 b7 + halfExB b8 b12 b9 b13 b10 b14 b11 b15 = cutExcess4 f ⟨3, by decide⟩ ⟨2, by decide⟩ := by
    rw [halfExB_eq_cardPairs4, halfExB_eq_cardPairs4]; rfl
  have h01le : cutExcess4 f ⟨0, by decide⟩ ⟨1, by decide⟩ ≤ 4 := by
    unfold cutExcess4 halfExcess4 fiberCard4
    have h1 := hc4 (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ false false false)
                   (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ false true false)
                   (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ false false true)
                   (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ false true true)
    have h2 := hc4 (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ true false false)
                   (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ true true false)
                   (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ true false true)
                   (fiberPair4 f ⟨0, by decide⟩ ⟨1, by decide⟩ true true true)
    omega
  change minEx16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 = minCutExcess4 f
  unfold minEx16 minCutExcess4 allCuts4
  simp only [List.foldl_cons, List.foldl_nil, e01, e02, e03, e10, e12, e13,
             e20, e21, e23, e30, e31, e32, hlt_min]
  rw [Nat.min_eq_right h01le]
  -- Eliminate all 11 early-exit `if (m == 0)` guards in one linear pass (ZERO exponential split!)
  have hle_min : ∀ x y z : Nat, x ≤ y → min x z ≤ y := fun x y z h => Nat.le_trans (Nat.min_le_left x z) h
  have hchain : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat,
      (if (a0 == 0) then 0 else
       if (min a0 a1 == 0) then 0 else
       if (min (min a0 a1) a2 == 0) then 0 else
       if (min (min (min a0 a1) a2) a3 == 0) then 0 else
       if (min (min (min (min a0 a1) a2) a3) a4 == 0) then 0 else
       if (min (min (min (min (min a0 a1) a2) a3) a4) a5 == 0) then 0 else
       if (min (min (min (min (min (min a0 a1) a2) a3) a4) a5) a6 == 0) then 0 else
       if (min (min (min (min (min (min (min a0 a1) a2) a3) a4) a5) a6) a7 == 0) then 0 else
       if (min (min (min (min (min (min (min (min a0 a1) a2) a3) a4) a5) a6) a7) a8 == 0) then 0 else
       if (min (min (min (min (min (min (min (min (min a0 a1) a2) a3) a4) a5) a6) a7) a8) a9 == 0) then 0 else
       if (min (min (min (min (min (min (min (min (min (min a0 a1) a2) a3) a4) a5) a6) a7) a8) a9) a10 == 0) then 0 else
       min (min (min (min (min (min (min (min (min (min (min a0 a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) =
      min (min (min (min (min (min (min (min (min (min (min a0 a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    rw [hstep_min _ (fun m => min m a11) (fun x => Nat.min_le_left x a11)]
    rw [hstep_min _ (fun m => min (min m a10) a11) (fun x => hle_min _ _ _ (Nat.min_le_left x a10))]
    rw [hstep_min _ (fun m => min (min (min m a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a9)))]
    rw [hstep_min _ (fun m => min (min (min (min m a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a8))))]
    rw [hstep_min _ (fun m => min (min (min (min (min m a7) a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a7)))))]
    rw [hstep_min _ (fun m => min (min (min (min (min (min m a6) a7) a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a6))))))]
    rw [hstep_min _ (fun m => min (min (min (min (min (min (min m a5) a6) a7) a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a5)))))))]
    rw [hstep_min _ (fun m => min (min (min (min (min (min (min (min m a4) a5) a6) a7) a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a4))))))))]
    rw [hstep_min _ (fun m => min (min (min (min (min (min (min (min (min m a3) a4) a5) a6) a7) a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a3)))))))))]
    rw [hstep_min _ (fun m => min (min (min (min (min (min (min (min (min (min m a2) a3) a4) a5) a6) a7) a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a2))))))))))]
    exact hstep_min a0
      (fun m => min (min (min (min (min (min (min (min (min (min (min m a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11)
      (fun x => hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (hle_min _ _ _ (Nat.min_le_left x a1)))))))))))
  exact hchain
    (cutExcess4 f ⟨0, by decide⟩ ⟨1, by decide⟩) (cutExcess4 f ⟨0, by decide⟩ ⟨2, by decide⟩)
    (cutExcess4 f ⟨0, by decide⟩ ⟨3, by decide⟩) (cutExcess4 f ⟨1, by decide⟩ ⟨0, by decide⟩)
    (cutExcess4 f ⟨1, by decide⟩ ⟨2, by decide⟩) (cutExcess4 f ⟨1, by decide⟩ ⟨3, by decide⟩)
    (cutExcess4 f ⟨2, by decide⟩ ⟨0, by decide⟩) (cutExcess4 f ⟨2, by decide⟩ ⟨1, by decide⟩)
    (cutExcess4 f ⟨2, by decide⟩ ⟨3, by decide⟩) (cutExcess4 f ⟨3, by decide⟩ ⟨0, by decide⟩)
    (cutExcess4 f ⟨3, by decide⟩ ⟨1, by decide⟩) (cutExcess4 f ⟨3, by decide⟩ ⟨2, by decide⟩)

/-- Exact symmetry invariance of `minCutExcess4` under output negation `negOut4`
    and variable transpositions `swap01_4`, `swap12_4`, `swap23_4` (generating `S_4`). -/
theorem minCutExcess4_negOut4 (f : Fn4) : minCutExcess4 (negOut4 f) = minCutExcess4 f := by
  have hneg : ∀ (c d : Fin 4) (v : Bool), fiberCard4 (negOut4 f) c d v = fiberCard4 f c d v := by
    intro c d v
    unfold fiberCard4 fiberPair4 evalCut4 evalVec4 negOut4
    generalize f _ _ _ _ = a0; generalize f _ _ _ _ = b0
    generalize f _ _ _ _ = a1; generalize f _ _ _ _ = b1
    generalize f _ _ _ _ = a2; generalize f _ _ _ _ = b2
    generalize f _ _ _ _ = a3; generalize f _ _ _ _ = b3
    revert a0 b0 a1 b1 a2 b2 a3 b3; decide
  have hcut : ∀ c d : Fin 4, cutExcess4 (negOut4 f) c d = cutExcess4 f c d := fun c d => by
    unfold cutExcess4 halfExcess4; rw [hneg, hneg]
  unfold minCutExcess4 allCuts4
  simp only [List.foldl_cons, List.foldl_nil, hcut]

private theorem fiberCard4_swap_perm :
    ∀ a0 b0 a1 b1 a2 b2 a3 b3 : Bool,
      cardPairs4 (a0, b0) (a1, b1) (a2, b2) (a3, b3) =
      cardPairs4 (a0, b0) (a2, b2) (a1, b1) (a3, b3) := by
  intro a0 b0 a1 b1 a2 b2 a3 b3
  have hm : ∀ z : Bool × Bool,
      memPairs4 z (a0, b0) (a1, b1) (a2, b2) (a3, b3) =
      memPairs4 z (a0, b0) (a2, b2) (a1, b1) (a3, b3) := by
    intro z; unfold memPairs4
    cases (z == (a0, b0)) <;> cases (z == (a1, b1)) <;>
    cases (z == (a2, b2)) <;> cases (z == (a3, b3)) <;> rfl
  unfold cardPairs4; simp only [hm]

private theorem minCutExcess4_perm_cuts (f g : Fn4)
    (hcuts : ∀ c d : Fin 4, c ≠ d → ∃ c' d' : Fin 4, c' ≠ d' ∧ cutExcess4 f c d = cutExcess4 g c' d')
    (hcuts' : ∀ c d : Fin 4, c ≠ d → ∃ c' d' : Fin 4, c' ≠ d' ∧ cutExcess4 g c d = cutExcess4 f c' d') :
    minCutExcess4 f = minCutExcess4 g := by
  apply Nat.le_antisymm
  · rcases exists_cut_eq_minCutExcess4 g with ⟨c, d, hcd, hmin⟩
    rcases hcuts' c d hcd with ⟨c', d', hc'd', heq⟩
    rw [← hmin, heq]
    exact minCutExcess4_le_cut f c' d' hc'd'
  · rcases exists_cut_eq_minCutExcess4 f with ⟨c, d, hcd, hmin⟩
    rcases hcuts c d hcd with ⟨c', d', hc'd', heq⟩
    rw [← hmin, heq]
    exact minCutExcess4_le_cut g c' d' hc'd'

theorem minCutExcess4_swap01 (f : Fn4) : minCutExcess4 (swap01_4 f) = minCutExcess4 f := by
  let sw (k : Fin 4) : Fin 4 :=
    match k.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
  have hce : ∀ c d : Fin 4, c ≠ d → cutExcess4 (swap01_4 f) c d = cutExcess4 f (sw c) (sw d) := by
    intro c d hcd
    fin4_cases c <;> fin4_cases d
    all_goals
      first
      | exact absurd rfl hcd
      | (simp [cutExcess4, halfExcess4, fiberCard4, fiberPair4, evalCut4, evalVec4,
               placeCut4, otherTwo, swap01_4, sw]
         try (congr 1 <;> apply congrArg (· - 2) (fiberCard4_swap_perm _ _ _ _ _ _ _ _)))
  have hsw_inv : ∀ k : Fin 4, sw (sw k) = k := by intro k; fin4_cases k <;> rfl
  have hsw_ne : ∀ c d : Fin 4, c ≠ d → sw c ≠ sw d := by
    intro c d hcd heq; apply hcd
    have := congrArg sw heq; rwa [hsw_inv, hsw_inv] at this
  apply minCutExcess4_perm_cuts
  · intro c d hcd; exact ⟨sw c, sw d, hsw_ne c d hcd, hce c d hcd⟩
  · intro c d hcd; exact ⟨sw c, sw d, hsw_ne c d hcd, by rw [hce (sw c) (sw d) (hsw_ne c d hcd), hsw_inv, hsw_inv]⟩

theorem minCutExcess4_swap12 (f : Fn4) : minCutExcess4 (swap12_4 f) = minCutExcess4 f := by
  let sw (k : Fin 4) : Fin 4 :=
    match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
  have hce : ∀ c d : Fin 4, c ≠ d → cutExcess4 (swap12_4 f) c d = cutExcess4 f (sw c) (sw d) := by
    intro c d hcd
    fin4_cases c <;> fin4_cases d
    all_goals
      first
      | exact absurd rfl hcd
      | (simp [cutExcess4, halfExcess4, fiberCard4, fiberPair4, evalCut4, evalVec4,
               placeCut4, otherTwo, swap12_4, sw]
         try (congr 1 <;> apply congrArg (· - 2) (fiberCard4_swap_perm _ _ _ _ _ _ _ _)))
  have hsw_inv : ∀ k : Fin 4, sw (sw k) = k := by intro k; fin4_cases k <;> rfl
  have hsw_ne : ∀ c d : Fin 4, c ≠ d → sw c ≠ sw d := by
    intro c d hcd heq; apply hcd
    have := congrArg sw heq; rwa [hsw_inv, hsw_inv] at this
  apply minCutExcess4_perm_cuts
  · intro c d hcd; exact ⟨sw c, sw d, hsw_ne c d hcd, hce c d hcd⟩
  · intro c d hcd; exact ⟨sw c, sw d, hsw_ne c d hcd, by rw [hce (sw c) (sw d) (hsw_ne c d hcd), hsw_inv, hsw_inv]⟩

theorem minCutExcess4_swap23 (f : Fn4) : minCutExcess4 (swap23_4 f) = minCutExcess4 f := by
  let sw (k : Fin 4) : Fin 4 :=
    match k.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩ | _ => ⟨2, by decide⟩
  have hce : ∀ c d : Fin 4, c ≠ d → cutExcess4 (swap23_4 f) c d = cutExcess4 f (sw c) (sw d) := by
    intro c d hcd
    fin4_cases c <;> fin4_cases d
    all_goals
      first
      | exact absurd rfl hcd
      | (simp [cutExcess4, halfExcess4, fiberCard4, fiberPair4, evalCut4, evalVec4,
               placeCut4, otherTwo, swap23_4, sw]
         try (congr 1 <;> apply congrArg (· - 2) (fiberCard4_swap_perm _ _ _ _ _ _ _ _)))
  have hsw_inv : ∀ k : Fin 4, sw (sw k) = k := by intro k; fin4_cases k <;> rfl
  have hsw_ne : ∀ c d : Fin 4, c ≠ d → sw c ≠ sw d := by
    intro c d hcd heq; apply hcd
    have := congrArg sw heq; rwa [hsw_inv, hsw_inv] at this
  apply minCutExcess4_perm_cuts
  · intro c d hcd; exact ⟨sw c, sw d, hsw_ne c d hcd, hce c d hcd⟩
  · intro c d hcd; exact ⟨sw c, sw d, hsw_ne c d hcd, by rw [hce (sw c) (sw d) (hsw_ne c d hcd), hsw_inv, hsw_inv]⟩

/-- 3-tuple addition for distance histograms `(count_d0, count_d1, count_d2)`. -/
@[inline] def addH3 (x y : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

@[inline] def sumH3 (g : Bool → Nat × Nat × Nat) : Nat × Nat × Nat :=
  addH3 (g false) (g true)

/-- Distance histogram over the `2048` functions with fixed weight-0 bit `b0` and
    weight-1 bits `(b1, b2, b4, b8)`. -/
def histChunkW1 (b0 b1 b2 b4 b8 : Bool) : Nat × Nat × Nat :=
  sumH3 fun b3 => sumH3 fun b5 => sumH3 fun b6 => sumH3 fun b7 =>
  sumH3 fun b9 => sumH3 fun b10 => sumH3 fun b11 =>
  sumH3 fun b12 => sumH3 fun b13 => sumH3 fun b14 => sumH3 fun b15 =>
    match minEx16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 with
    | 0 => (1, 0, 0)
    | 1 => (0, 1, 0)
    | _ => (0, 0, 1)

/-- Full distance histogram over ALL `65,536` four-variable Boolean functions. -/
def totalDistHist4 : Nat × Nat × Nat :=
  sumH3 fun b0 => sumH3 fun b1 => sumH3 fun b2 => sumH3 fun b4 => sumH3 fun b8 =>
    histChunkW1 b0 b1 b2 b4 b8

/-- Congruence lemma for `sumH3` avoiding `whnf` expansion of nested sums. -/
private theorem sumH3_congr {f g : Bool → Nat × Nat × Nat} (h : ∀ b, f b = g b) :
    sumH3 f = sumH3 g := by
  rw [funext h]

/-- Re-indexing lemma for `sumH3`: negating a summed Boolean preserves the sum. -/
private theorem sumH3_neg (g : Bool → Nat × Nat × Nat) :
    sumH3 (fun b => g (!b)) = sumH3 g := by
  unfold sumH3 addH3; simp only [Bool.not_false, Bool.not_true]
  exact Prod.ext (Nat.add_comm _ _) (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _))

/-- Re-indexing lemma for `sumH3`: swapping two adjacent summed Booleans preserves the sum. -/
private theorem sumH3_comm (g : Bool → Bool → Nat × Nat × Nat) :
    (sumH3 fun a => sumH3 fun b => g a b) = (sumH3 fun b => sumH3 fun a => g a b) := by
  unfold sumH3 addH3
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only; omega)

/-- Output negation symmetry of `histChunkW1`: negating all 5 fixed bits gives the exact same histogram! -/
theorem histChunkW1_neg (b0 b1 b2 b4 b8 : Bool) :
    histChunkW1 (!b0) (!b1) (!b2) (!b4) (!b8) = histChunkW1 b0 b1 b2 b4 b8 := by
  have hpt : ∀ b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15 : Bool,
      minEx16 (!b0) (!b1) (!b2) (!b3) (!b4) (!b5) (!b6) (!b7)
              (!b8) (!b9) (!b10) (!b11) (!b12) (!b13) (!b14) (!b15) =
      minEx16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    intro b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15
    let f : Fn4 := fun x0 x1 x2 x3 =>
      match x0, x1, x2, x3 with
      | false, false, false, false => b0  | true, false, false, false => b1
      | false, true, false, false  => b2  | true, true, false, false  => b3
      | false, false, true, false  => b4  | true, false, true, false  => b5
      | false, true, true, false   => b6  | true, true, true, false   => b7
      | false, false, false, true  => b8  | true, false, false, true  => b9
      | false, true, false, true   => b10 | true, true, false, true   => b11
      | false, false, true, true   => b12 | true, false, true, true   => b13
      | false, true, true, true    => b14 | true, true, true, true    => b15
    have h1 := minEx16_eq_minCutExcess4 (negOut4 f)
    have h2 := minEx16_eq_minCutExcess4 f
    have h3 := minCutExcess4_negOut4 f
    exact h1.trans (h3.trans h2.symm)
  unfold histChunkW1
  rw [← sumH3_neg]; apply sumH3_congr; intro b3
  rw [← sumH3_neg]; apply sumH3_congr; intro b5
  rw [← sumH3_neg]; apply sumH3_congr; intro b6
  rw [← sumH3_neg]; apply sumH3_congr; intro b7
  rw [← sumH3_neg]; apply sumH3_congr; intro b9
  rw [← sumH3_neg]; apply sumH3_congr; intro b10
  rw [← sumH3_neg]; apply sumH3_congr; intro b11
  rw [← sumH3_neg]; apply sumH3_congr; intro b12
  rw [← sumH3_neg]; apply sumH3_congr; intro b13
  rw [← sumH3_neg]; apply sumH3_congr; intro b14
  rw [← sumH3_neg]; apply sumH3_congr; intro b15
  rw [hpt]

/-- `S_4` transposition symmetries of `histChunkW1` on `(b1, b2, b4, b8)`. -/
theorem histChunkW1_swap01 (b0 b1 b2 b4 b8 : Bool) :
    histChunkW1 b0 b2 b1 b4 b8 = histChunkW1 b0 b1 b2 b4 b8 := by
  have hpt : ∀ b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15 : Bool,
      minEx16 b0 b2 b1 b3 b4 b6 b5 b7 b8 b10 b9 b11 b12 b14 b13 b15 =
      minEx16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    intro b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15
    let f : Fn4 := fun x0 x1 x2 x3 =>
      match x0, x1, x2, x3 with
      | false, false, false, false => b0  | true, false, false, false => b1
      | false, true, false, false  => b2  | true, true, false, false  => b3
      | false, false, true, false  => b4  | true, false, true, false  => b5
      | false, true, true, false   => b6  | true, true, true, false   => b7
      | false, false, false, true  => b8  | true, false, false, true  => b9
      | false, true, false, true   => b10 | true, true, false, true   => b11
      | false, false, true, true   => b12 | true, false, true, true   => b13
      | false, true, true, true    => b14 | true, true, true, true    => b15
    exact (minEx16_eq_minCutExcess4 (swap01_4 f)).trans
          ((minCutExcess4_swap01 f).trans (minEx16_eq_minCutExcess4 f).symm)
  unfold histChunkW1
  apply sumH3_congr; intro b3
  rw [sumH3_comm]; apply sumH3_congr; intro b5; apply sumH3_congr; intro b6
  apply sumH3_congr; intro b7
  rw [sumH3_comm]; apply sumH3_congr; intro b9; apply sumH3_congr; intro b10
  apply sumH3_congr; intro b11; apply sumH3_congr; intro b12
  rw [sumH3_comm]; apply sumH3_congr; intro b13; apply sumH3_congr; intro b14
  apply sumH3_congr; intro b15
  rw [hpt]

theorem histChunkW1_swap12 (b0 b1 b2 b4 b8 : Bool) :
    histChunkW1 b0 b1 b4 b2 b8 = histChunkW1 b0 b1 b2 b4 b8 := by
  have hpt : ∀ b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15 : Bool,
      minEx16 b0 b1 b4 b5 b2 b3 b6 b7 b8 b9 b12 b13 b10 b11 b14 b15 =
      minEx16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    intro b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15
    let f : Fn4 := fun x0 x1 x2 x3 =>
      match x0, x1, x2, x3 with
      | false, false, false, false => b0  | true, false, false, false => b1
      | false, true, false, false  => b2  | true, true, false, false  => b3
      | false, false, true, false  => b4  | true, false, true, false  => b5
      | false, true, true, false   => b6  | true, true, true, false   => b7
      | false, false, false, true  => b8  | true, false, false, true  => b9
      | false, true, false, true   => b10 | true, true, false, true   => b11
      | false, false, true, true   => b12 | true, false, true, true   => b13
      | false, true, true, true    => b14 | true, true, true, true    => b15
    exact (minEx16_eq_minCutExcess4 (swap12_4 f)).trans
          ((minCutExcess4_swap12 f).trans (minEx16_eq_minCutExcess4 f).symm)
  have hswap22 : ∀ g : Bool → Bool → Bool → Bool → Nat × Nat × Nat,
      (sumH3 fun a => sumH3 fun b => sumH3 fun c => sumH3 fun d => g a b c d) =
      (sumH3 fun c => sumH3 fun d => sumH3 fun a => sumH3 fun b => g a b c d) := by
    intro g
    refine Eq.trans ?_ (Eq.trans (sumH3_comm (fun a c => sumH3 fun b => sumH3 fun d => g a b c d)) ?_)
    · apply sumH3_congr; intro a; exact sumH3_comm (fun b c => sumH3 fun d => g a b c d)
    · apply sumH3_congr; intro c
      refine Eq.trans ?_ (sumH3_comm (fun a d => sumH3 fun b => g a b c d))
      apply sumH3_congr; intro a; exact sumH3_comm (fun b d => g a b c d)
  unfold histChunkW1
  rw [sumH3_comm]; apply sumH3_congr; intro b3; apply sumH3_congr; intro b5
  apply sumH3_congr; intro b6; apply sumH3_congr; intro b7; apply sumH3_congr; intro b9
  rw [hswap22]; apply sumH3_congr; intro b10; apply sumH3_congr; intro b11
  apply sumH3_congr; intro b12; apply sumH3_congr; intro b13
  apply sumH3_congr; intro b14; apply sumH3_congr; intro b15
  rw [hpt]

theorem histChunkW1_swap23 (b0 b1 b2 b4 b8 : Bool) :
    histChunkW1 b0 b1 b2 b8 b4 = histChunkW1 b0 b1 b2 b4 b8 := by
  have hpt : ∀ b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15 : Bool,
      minEx16 b0 b1 b2 b3 b8 b9 b10 b11 b4 b5 b6 b7 b12 b13 b14 b15 =
      minEx16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
    intro b3 b5 b6 b7 b9 b10 b11 b12 b13 b14 b15
    let f : Fn4 := fun x0 x1 x2 x3 =>
      match x0, x1, x2, x3 with
      | false, false, false, false => b0  | true, false, false, false => b1
      | false, true, false, false  => b2  | true, true, false, false  => b3
      | false, false, true, false  => b4  | true, false, true, false  => b5
      | false, true, true, false   => b6  | true, true, true, false   => b7
      | false, false, false, true  => b8  | true, false, false, true  => b9
      | false, true, false, true   => b10 | true, true, false, true   => b11
      | false, false, true, true   => b12 | true, false, true, true   => b13
      | false, true, true, true    => b14 | true, true, true, true    => b15
    exact (minEx16_eq_minCutExcess4 (swap23_4 f)).trans
          ((minCutExcess4_swap23 f).trans (minEx16_eq_minCutExcess4 f).symm)
  have hmove3 : ∀ g : Bool → Bool → Bool → Bool → Nat × Nat × Nat,
      (sumH3 fun a => sumH3 fun b => sumH3 fun c => sumH3 fun x => g a b c x) =
      (sumH3 fun x => sumH3 fun a => sumH3 fun b => sumH3 fun c => g a b c x) := by
    intro g
    have s1 : (sumH3 fun a => sumH3 fun b => sumH3 fun c => sumH3 fun x => g a b c x) =
              (sumH3 fun a => sumH3 fun b => sumH3 fun x => sumH3 fun c => g a b c x) := by
      apply sumH3_congr; intro a; apply sumH3_congr; intro b; exact sumH3_comm (fun c x => g a b c x)
    have s2 : (sumH3 fun a => sumH3 fun b => sumH3 fun x => sumH3 fun c => g a b c x) =
              (sumH3 fun a => sumH3 fun x => sumH3 fun b => sumH3 fun c => g a b c x) := by
      apply sumH3_congr; intro a; exact sumH3_comm (fun b x => sumH3 fun c => g a b c x)
    have s3 : (sumH3 fun a => sumH3 fun x => sumH3 fun b => sumH3 fun c => g a b c x) =
              (sumH3 fun x => sumH3 fun a => sumH3 fun b => sumH3 fun c => g a b c x) :=
      sumH3_comm (fun a x => sumH3 fun b => sumH3 fun c => g a b c x)
    exact s1.trans (s2.trans s3)
  have hswap3 : ∀ g : Bool → Bool → Bool → Bool → Bool → Bool → Nat × Nat × Nat,
      (sumH3 fun a => sumH3 fun b => sumH3 fun c => sumH3 fun x => sumH3 fun y => sumH3 fun z => g a b c x y z) =
      (sumH3 fun x => sumH3 fun y => sumH3 fun z => sumH3 fun a => sumH3 fun b => sumH3 fun c => g a b c x y z) := by
    intro g
    refine Eq.trans (hmove3 (fun a b c x => sumH3 fun y => sumH3 fun z => g a b c x y z)) ?_
    apply sumH3_congr; intro x
    refine Eq.trans (hmove3 (fun a b c y => sumH3 fun z => g a b c x y z)) ?_
    apply sumH3_congr; intro y
    exact hmove3 (fun a b c z => g a b c x y z)
  unfold histChunkW1
  apply sumH3_congr; intro b3
  rw [hswap3]
  apply sumH3_congr; intro b5; apply sumH3_congr; intro b6; apply sumH3_congr; intro b7
  apply sumH3_congr; intro b9; apply sumH3_congr; intro b10; apply sumH3_congr; intro b11
  apply sumH3_congr; intro b12; apply sumH3_congr; intro b13
  apply sumH3_congr; intro b14; apply sumH3_congr; intro b15
  rw [hpt]

/-- Five pure-kernel chunk computations (2,048 tables each, zero `native_decide`!). -/
theorem chunk_C0 : histChunkW1 false false false false false = (1490, 552, 6) := by rfl
theorem chunk_C1 : histChunkW1 false true false false false  = (1259, 762, 27) := by rfl
theorem chunk_C2 : histChunkW1 false true true false false   = (1052, 942, 54) := by rfl
theorem chunk_C3 : histChunkW1 false true true true false    = (951, 1032, 65) := by rfl
theorem chunk_C4 : histChunkW1 false true true true true     = (954, 1020, 74) := by rfl

/-- Exact distance histogram across ALL `65,536` four-variable Boolean functions:
    `dist = 0: 35,192`, `dist = 1: 28,800`, `dist = 2: 1,544` (`total = 65,536`). -/
theorem distance_histogram_4var : totalDistHist4 = (35192, 28800, 1544) := by
  -- Express all 32 `(b0, b1, b2, b4, b8)` chunks in terms of C0..C4 via symmetry
  have hF0000 : histChunkW1 false false false false false = (1490, 552, 6) := chunk_C0
  have hF1000 : histChunkW1 false true false false false  = (1259, 762, 27) := chunk_C1
  have hF0100 : histChunkW1 false false true false false  = (1259, 762, 27) := by
    rw [← histChunkW1_swap01]; exact hF1000
  have hF0010 : histChunkW1 false false false true false  = (1259, 762, 27) := by
    rw [← histChunkW1_swap12]; exact hF0100
  have hF0001 : histChunkW1 false false false false true  = (1259, 762, 27) := by
    rw [← histChunkW1_swap23]; exact hF0010
  have hF1100 : histChunkW1 false true true false false   = (1052, 942, 54) := chunk_C2
  have hF1010 : histChunkW1 false true false true false   = (1052, 942, 54) := by
    rw [← histChunkW1_swap12]; exact hF1100
  have hF1001 : histChunkW1 false true false false true   = (1052, 942, 54) := by
    rw [← histChunkW1_swap23]; exact hF1010
  have hF0110 : histChunkW1 false false true true false   = (1052, 942, 54) := by
    rw [← histChunkW1_swap01]; exact hF1010
  have hF0101 : histChunkW1 false false true false true   = (1052, 942, 54) := by
    rw [← histChunkW1_swap23]; exact hF0110
  have hF0011 : histChunkW1 false false false true true   = (1052, 942, 54) := by
    rw [← histChunkW1_swap12]; exact hF0101
  have hF1110 : histChunkW1 false true true true false    = (951, 1032, 65) := chunk_C3
  have hF1101 : histChunkW1 false true true false true    = (951, 1032, 65) := by
    rw [← histChunkW1_swap23]; exact hF1110
  have hF1011 : histChunkW1 false true false true true    = (951, 1032, 65) := by
    rw [← histChunkW1_swap12]; exact hF1101
  have hF0111 : histChunkW1 false false true true true    = (951, 1032, 65) := by
    rw [← histChunkW1_swap01]; exact hF1011
  have hF1111 : histChunkW1 false true true true true     = (954, 1020, 74) := chunk_C4
  -- True `b0 = true` chunks follow immediately by `histChunkW1_neg`
  have hneg : ∀ b1 b2 b4 b8, histChunkW1 true b1 b2 b4 b8 = histChunkW1 false (!b1) (!b2) (!b4) (!b8) := by
    intro b1 b2 b4 b8
    have := histChunkW1_neg false (!b1) (!b2) (!b4) (!b8)
    simpa using this
  unfold totalDistHist4 sumH3 addH3
  simp only [hneg, Bool.not_false, Bool.not_true,
             hF0000, hF1000, hF0100, hF0010, hF0001,
             hF1100, hF1010, hF1001, hF0110, hF0101, hF0011,
             hF1110, hF1101, hF1011, hF0111, hF1111]

/-- Exact cardinalities `|L_2(4)| = 35,192`, `|L_3(4) \ L_2(4)| = 30,344`,
    `|dist = 1| = 28,800`, `|dist = 2| = 1,544`. -/
theorem card_L2_4_eq_35192 : totalDistHist4.1 = 35192 := by
  rw [distance_histogram_4var]

theorem card_dist1_eq_28800 : totalDistHist4.2.1 = 28800 := by
  rw [distance_histogram_4var]

theorem card_extremal_dist2_eq_1544 : totalDistHist4.2.2 = 1544 := by
  rw [distance_histogram_4var]

theorem card_L3_minus_L2_eq_30344 : 65536 - totalDistHist4.1 = 30344 := by
  rw [distance_histogram_4var]; rfl

end B3Variety
