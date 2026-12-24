/-
Exact Walsh-Hadamard transform over Int on {0,1}^4, Parseval's identity,
positive invariants of L_2(4) (all affine functions and all functions of
weight <= 3 or >= 13), and sharp refutations of naive spectral / GL(4, F_2)
characterizations (mixed bent pair and mixed nonlinearity-1 pair).
-/
import B3Variety.AshenhurstCurtis

namespace B3Variety

/-- Sign `(-1)^b` in `Int`. -/
@[inline] def pm1 (b : Bool) : Int := if b then -1 else 1

/-- Inner product `<u, x> mod 2` on `Bool^4`. -/
@[inline] def dot4 (u0 u1 u2 u3 x0 x1 x2 x3 : Bool) : Bool :=
  (u0 && x0) ^^ (u1 && x1) ^^ (u2 && x2) ^^ (u3 && x3)

/-- Sum an `Int`-valued function over `Bool^4`. -/
@[inline] def sumIntBool (f : Bool → Int) : Int := f false + f true

@[inline] def sumIntBool4 (f : Bool → Bool → Bool → Bool → Int) : Int :=
  sumIntBool fun a => sumIntBool fun b => sumIntBool fun c => sumIntBool fun d => f a b c d

/-- Exact Walsh-Hadamard coefficient `W_f(u) = sum_x (-1)^{f(x) XOR <u, x>}` in `Int`. -/
def walsh4 (f : Fn4) (u0 u1 u2 u3 : Bool) : Int :=
  sumIntBool4 fun x0 x1 x2 x3 => pm1 (f x0 x1 x2 x3 ^^ dot4 u0 u1 u2 u3 x0 x1 x2 x3)

/-- A four-variable Boolean function is bent iff `W_f(u)^2 = 16` (`|W_f(u)| = 4`) for all `u`. -/
def IsBent4 (f : Fn4) : Prop :=
  ∀ u0 u1 u2 u3, walsh4 f u0 u1 u2 u3 * walsh4 f u0 u1 u2 u3 = 16

/-- Universal Boolean quantifier over `Bool^4`. -/
def allBool4 (p : Bool → Bool → Bool → Bool → Bool) : Bool :=
  let a3 (u0 : Bool) :=
    let a2 (u1 : Bool) :=
      let a1 (u2 : Bool) := p u0 u1 u2 false && p u0 u1 u2 true
      a1 false && a1 true
    a2 false && a2 true
  a3 false && a3 true

theorem allBool4_eq_true_iff (p : Bool → Bool → Bool → Bool → Bool) :
    allBool4 p = true ↔ ∀ u0 u1 u2 u3, p u0 u1 u2 u3 = true := by
  unfold allBool4
  simp only [Bool.and_eq_true]
  constructor
  · intro h u0 u1 u2 u3
    cases u0 <;> cases u1 <;> cases u2 <;> cases u3
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2.1
    · exact h.1.1.2.2
    · exact h.1.2.1.1
    · exact h.1.2.1.2
    · exact h.1.2.2.1
    · exact h.1.2.2.2
    · exact h.2.1.1.1
    · exact h.2.1.1.2
    · exact h.2.1.2.1
    · exact h.2.1.2.2
    · exact h.2.2.1.1
    · exact h.2.2.1.2
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · intro h
    exact ⟨⟨⟨⟨h _ _ _ _, h _ _ _ _⟩, ⟨h _ _ _ _, h _ _ _ _⟩⟩,
            ⟨⟨h _ _ _ _, h _ _ _ _⟩, ⟨h _ _ _ _, h _ _ _ _⟩⟩⟩,
           ⟨⟨⟨h _ _ _ _, h _ _ _ _⟩, ⟨h _ _ _ _, h _ _ _ _⟩⟩,
            ⟨⟨h _ _ _ _, h _ _ _ _⟩, ⟨h _ _ _ _, h _ _ _ _⟩⟩⟩⟩

/-- Decidable check for bentness on `Fn4`. -/
def isBent4Bool (f : Fn4) : Bool :=
  allBool4 fun u0 u1 u2 u3 => decide (walsh4 f u0 u1 u2 u3 * walsh4 f u0 u1 u2 u3 = 16)

theorem isBent4Bool_iff (f : Fn4) : isBent4Bool f = true ↔ IsBent4 f := by
  unfold isBent4Bool IsBent4
  rw [allBool4_eq_true_iff]
  simp only [decide_eq_true_eq]

/-- Fast helper to certify `¬ InL2_4 f` via closed `decide` over `allCuts4`. -/
theorem not_inL2_4_of_decide (f : Fn4)
    (h : allCuts4.all (fun cd => decide (fiberCard4 f cd.1 cd.2 false > 2 ∨ fiberCard4 f cd.1 cd.2 true > 2)) = true) :
    ¬ InL2_4 f := by
  rw [mem_L2_4_iff_exists_cut_fiber_card_le_two]
  rintro ⟨c, d, hcd, h0, h1⟩
  have hmem : (c, d) ∈ allCuts4 := by
    fin4_cases c <;> fin4_cases d
    all_goals
      first
      | exact absurd rfl hcd
      | (simp [allCuts4])
  rw [List.all_eq_true] at h
  have hbad := h (c, d) hmem
  rw [decide_eq_true_eq] at hbad
  dsimp only at hbad
  omega

/-- Fast Butterfly (FWHT) computation of the 16 Walsh coefficients, proved equal to `walsh4`. -/
private theorem pm1_xor_true (a : Bool) : pm1 (a ^^ true) = -pm1 a := by
  cases a <;> rfl

private theorem pm1_sq (a : Bool) : pm1 a * pm1 a = 1 := by
  cases a <;> rfl

/-- Exact 1-step Parseval identity: `(a + b)^2 + (a - b)^2 = 2(a^2 + b^2)`. -/
private theorem sq_add_sub (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

/-- Parseval's identity on `{0,1}^4`: `sum_u W_f(u)^2 = 256` for EVERY `f : Fn4`.
    Proved purely algebraically by 4 applications of the butterfly identity
    `(a + b)^2 + (a - b)^2 = 2(a^2 + b^2)` (zero enumeration over 65,536 functions). -/
theorem walsh4_parseval (f : Fn4) :
    sumIntBool4 (fun u0 u1 u2 u3 => walsh4 f u0 u1 u2 u3 * walsh4 f u0 u1 u2 u3) = 256 := by
  -- Express walsh4 recursively via 4 butterfly stages
  let w3 (a0 : Bool) (u1 u2 u3 : Bool) : Int :=
    sumIntBool fun x1 => sumIntBool fun x2 => sumIntBool fun x3 =>
      pm1 (f a0 x1 x2 x3 ^^ ((u1 && x1) ^^ ((u2 && x2) ^^ (u3 && x3))))
  let w2 (a0 a1 : Bool) (u2 u3 : Bool) : Int :=
    sumIntBool fun x2 => sumIntBool fun x3 =>
      pm1 (f a0 a1 x2 x3 ^^ ((u2 && x2) ^^ (u3 && x3)))
  let w1 (a0 a1 a2 : Bool) (u3 : Bool) : Int :=
    sumIntBool fun x3 => pm1 (f a0 a1 a2 x3 ^^ (u3 && x3))
  have hxt : ∀ a b : Bool, pm1 (a ^^ (true ^^ b)) = -pm1 (a ^^ b) := by
    intro a b; cases a <;> cases b <;> rfl
  have hxf : ∀ a b : Bool, pm1 (a ^^ (false ^^ b)) = pm1 (a ^^ b) := by
    intro a b; cases a <;> cases b <;> rfl
  have hw4 : ∀ u0 u1 u2 u3,
      walsh4 f u0 u1 u2 u3 =
        if u0 then w3 false u1 u2 u3 - w3 true u1 u2 u3
        else w3 false u1 u2 u3 + w3 true u1 u2 u3 := by
    intro u0 u1 u2 u3
    have hdot_split : ∀ x0 x1 x2 x3,
        dot4 u0 u1 u2 u3 x0 x1 x2 x3 = ((u0 && x0) ^^ ((u1 && x1) ^^ ((u2 && x2) ^^ (u3 && x3)))) := by
      intro x0 x1 x2 x3; unfold dot4; ac_rfl
    cases u0
    · simp only [walsh4, w3, sumIntBool4, sumIntBool, hdot_split, Bool.false_and, hxf,
                 Bool.false_eq_true, ↓reduceIte]
    · simp only [walsh4, w3, sumIntBool4, sumIntBool, hdot_split, Bool.and_false,
                 Bool.and_true, hxf, hxt, ↓reduceIte]; omega
  have hw3 : ∀ a0 u1 u2 u3,
      w3 a0 u1 u2 u3 =
        if u1 then w2 a0 false u2 u3 - w2 a0 true u2 u3
        else w2 a0 false u2 u3 + w2 a0 true u2 u3 := by
    intro a0 u1 u2 u3
    cases u1
    · simp only [w3, w2, sumIntBool, Bool.false_and, hxf, Bool.false_eq_true, ↓reduceIte]
    · simp only [w3, w2, sumIntBool, Bool.and_false, Bool.and_true,
                 hxf, hxt, ↓reduceIte]; omega
  have hw2 : ∀ a0 a1 u2 u3,
      w2 a0 a1 u2 u3 =
        if u2 then w1 a0 a1 false u3 - w1 a0 a1 true u3
        else w1 a0 a1 false u3 + w1 a0 a1 true u3 := by
    intro a0 a1 u2 u3
    cases u2
    · simp only [w2, w1, sumIntBool, Bool.false_and, hxf, Bool.false_eq_true, ↓reduceIte]
    · simp only [w2, w1, sumIntBool, Bool.and_false, Bool.and_true,
                 hxf, hxt, ↓reduceIte]; omega
  have hw1_sq : ∀ a0 a1 a2,
      w1 a0 a1 a2 false * w1 a0 a1 a2 false + w1 a0 a1 a2 true * w1 a0 a1 a2 true = 4 := by
    intro a0 a1 a2
    have h0 : w1 a0 a1 a2 false = pm1 (f a0 a1 a2 false) + pm1 (f a0 a1 a2 true) := by
      simp [w1, sumIntBool]
    have h1' : w1 a0 a1 a2 true = pm1 (f a0 a1 a2 false) - pm1 (f a0 a1 a2 true) := by
      simp only [w1, sumIntBool, Bool.true_and, Bool.xor_false, pm1_xor_true]; omega
    rw [h0, h1', sq_add_sub, pm1_sq, pm1_sq]; rfl
  have hw2_sq : ∀ a0 a1,
      (sumIntBool fun u2 => sumIntBool fun u3 => w2 a0 a1 u2 u3 * w2 a0 a1 u2 u3) = 16 := by
    intro a0 a1
    simp only [sumIntBool, hw2, Bool.false_eq_true, ↓reduceIte]
    have s0 := sq_add_sub (w1 a0 a1 false false) (w1 a0 a1 true false)
    have s1 := sq_add_sub (w1 a0 a1 false true) (w1 a0 a1 true true)
    have k0 := hw1_sq a0 a1 false
    have k1 := hw1_sq a0 a1 true
    omega
  have hw3_sq : ∀ a0,
      (sumIntBool fun u1 => sumIntBool fun u2 => sumIntBool fun u3 =>
        w3 a0 u1 u2 u3 * w3 a0 u1 u2 u3) = 64 := by
    intro a0
    simp only [sumIntBool, hw3, Bool.false_eq_true, ↓reduceIte]
    have s00 := sq_add_sub (w2 a0 false false false) (w2 a0 true false false)
    have s01 := sq_add_sub (w2 a0 false false true) (w2 a0 true false true)
    have s10 := sq_add_sub (w2 a0 false true false) (w2 a0 true true false)
    have s11 := sq_add_sub (w2 a0 false true true) (w2 a0 true true true)
    have k0 := hw2_sq a0 false
    have k1 := hw2_sq a0 true
    simp only [sumIntBool] at k0 k1
    omega
  simp only [sumIntBool4, sumIntBool, hw4, Bool.false_eq_true, ↓reduceIte]
  have s000 := sq_add_sub (w3 false false false false) (w3 true false false false)
  have s001 := sq_add_sub (w3 false false false true) (w3 true false false true)
  have s010 := sq_add_sub (w3 false false true false) (w3 true false true false)
  have s011 := sq_add_sub (w3 false false true true) (w3 true false true true)
  have s100 := sq_add_sub (w3 false true false false) (w3 true true false false)
  have s101 := sq_add_sub (w3 false true false true) (w3 true true false true)
  have s110 := sq_add_sub (w3 false true true false) (w3 true true true false)
  have s111 := sq_add_sub (w3 false true true true) (w3 true true true true)
  have k0 := hw3_sq false
  have k1 := hw3_sq true
  simp only [sumIntBool] at k0 k1
  omega

/-- Every affine four-variable function (algebraic degree <= 1) lies in `L_2(4)`. -/
def affine4 (c0 a0 a1 a2 a3 : Bool) : Fn4 :=
  fun x0 x1 x2 x3 => c0 ^^ (a0 && x0) ^^ (a1 && x1) ^^ (a2 && x2) ^^ (a3 && x3)

theorem affine4_in_L2_4 (c0 a0 a1 a2 a3 : Bool) : InL2_4 (affine4 c0 a0 a1 a2 a3) := by
  refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by decide,
          fun x0 x1 x2 => c0 ^^ (a0 && x0) ^^ (a1 && x1) ^^ (a2 && x2),
          fun u _ x3 => u ^^ (a3 && x3), ?_⟩
  dsimp only
  intro x0 x1 x2 x3
  simp [affine4, wire4, otherTwo]

/-- Positive Weight-Wall Invariant: EVERY four-variable Boolean function with Hamming weight `<= 3`
    lies in `L_2(4)` (pure algebraic proof, zero 65,536 enumeration). -/
theorem weight_le_three_in_L2_4 (f : Fn4) (hw : weight4 f ≤ 3) : InL2_4 f := by
  have h3pts : ∃ (p q r : Bool × Bool × Bool × Bool),
      ∀ x0 x1 x2 x3, f x0 x1 x2 x3 = true →
        (x0, x1, x2, x3) = p ∨ (x0, x1, x2, x3) = q ∨ (x0, x1, x2, x3) = r := by
    -- Extract the list of true points (length = weight4 f <= 3)
    let pts : List (Bool × Bool × Bool × Bool) :=
      [ (false, false, false, false), (false, false, false, true),
        (false, false, true, false),  (false, false, true, true),
        (false, true, false, false),  (false, true, false, true),
        (false, true, true, false),   (false, true, true, true),
        (true, false, false, false),  (true, false, false, true),
        (true, false, true, false),   (true, false, true, true),
        (true, true, false, false),   (true, true, false, true),
        (true, true, true, false),    (true, true, true, true) ].filter
        (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2)
    have hlen : pts.length = weight4 f := by
      have hfl : ∀ (x : Bool × Bool × Bool × Bool) (xs : List (Bool × Bool × Bool × Bool)),
          (List.filter (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) (x :: xs)).length =
          b2n (f x.1 x.2.1 x.2.2.1 x.2.2.2) +
          (List.filter (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) xs).length := by
        intro x xs
        cases hfx : f x.1 x.2.1 x.2.2.1 x.2.2.2 <;> simp [List.filter, b2n, hfx] <;> omega
      unfold pts weight4 sumBool4 sumBool3 sumBool2 sumBool
      simp only [hfl, List.filter_nil, List.length_nil]
      omega
    have hmem : ∀ x0 x1 x2 x3, f x0 x1 x2 x3 = true → (x0, x1, x2, x3) ∈ pts := by
      intro x0 x1 x2 x3 hf
      unfold pts
      rw [List.mem_filter]
      constructor
      · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
      · exact hf
    have hle : pts.length ≤ 3 := by omega
    match hpts : pts with
    | [] =>
      refine ⟨(false, false, false, false), (false, false, false, false), (false, false, false, false), ?_⟩
      intro x0 x1 x2 x3 hf
      have hm := hmem x0 x1 x2 x3 hf; cases hm
    | [p] =>
      refine ⟨p, p, p, fun x0 x1 x2 x3 hf => ?_⟩
      have hm := hmem x0 x1 x2 x3 hf
      simp only [List.mem_singleton] at hm; exact Or.inl hm
    | [p, q] =>
      refine ⟨p, q, q, fun x0 x1 x2 x3 hf => ?_⟩
      have hm := hmem x0 x1 x2 x3 hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    | [p, q, r] =>
      refine ⟨p, q, r, fun x0 x1 x2 x3 hf => ?_⟩
      have hm := hmem x0 x1 x2 x3 hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm
    | _ :: _ :: _ :: _ :: _ =>
      simp at hle
  -- Now prove the 3-point geometric lemma: for ANY 3 points p, q, r in Bool^4,
  -- there exists a cut (c, d) such that any f supported on {p, q, r} has fiberCard <= 2 on both halves!
  -- Wait: a cut (c, d) works for EVERY f supported on {p, q, r} iff in neither half x_c=0 nor x_c=1
  -- do two points of {p, q, r} appear with one having x_d=0 and the other having x_d=1 (on different (xa,xb))!
  -- In fact, in any half with <= 1 point from {p, q, r}, fiberCard <= 2 ALWAYS!
  -- In a half with 2 points from {p, q, r}, fiberCard <= 2 ALWAYS if those 2 points AGREE on x_d!
  -- And if all 3 points lie in one half, there is a coordinate c separating them (unless p=q=r)!
  rcases h3pts with ⟨⟨p0, p1, p2, p3⟩, ⟨q0, q1, q2, q3⟩, ⟨r0, r1, r2, r3⟩, hsupp⟩
  -- Define a helper: on a fixed cut (c, d), if in each half v, every pair in {p, q, r} with x_c = v
  -- agrees on x_d (so at most 1 of (true,false) and (false,true) can appear? Wait: even simpler,
  -- if at most 1 of the 4 (xa,xb) slots has a point in {p,q,r}, OR all points in that half have the SAME x_d,
  -- then the fiber pairs are a subset of {(false,false), (true,false)} or {(false,false), (false,true)} -> card <= 2!).
  -- Check by a tiny 4-coord pigeonhole lemma:
  -- For any 3 points P, Q, R in Bool^4, there exist c != d such that for BOTH v in Bool,
  -- either <= 1 of {P,Q,R} has coord c = v, OR all points in {P,Q,R} with coord c = v have the SAME coord d!
  have hcut_exists : ∃ c d : Fin 4, c ≠ d ∧
      ∀ v : Bool,
        (∀ u1 u2 : Bool × Bool × Bool × Bool,
          (u1 = (p0,p1,p2,p3) ∨ u1 = (q0,q1,q2,q3) ∨ u1 = (r0,r1,r2,r3)) →
          (u2 = (p0,p1,p2,p3) ∨ u2 = (q0,q1,q2,q3) ∨ u2 = (r0,r1,r2,r3)) →
          wire4 c u1.1 u1.2.1 u1.2.2.1 u1.2.2.2 = v →
          wire4 c u2.1 u2.2.1 u2.2.2.1 u2.2.2.2 = v →
          wire4 d u1.1 u1.2.1 u1.2.2.1 u1.2.2.2 = wire4 d u2.1 u2.2.1 u2.2.2.1 u2.2.2.2) := by
    -- By translating by P (XOR), WLOG P = (0,0,0,0), so only (q, r) vary (Bool^8 = 256 cases)!
    let dq0 := p0 ^^ q0; let dq1 := p1 ^^ q1; let dq2 := p2 ^^ q2; let dq3 := p3 ^^ q3
    let dr0 := p0 ^^ r0; let dr1 := p1 ^^ r1; let dr2 := p2 ^^ r2; let dr3 := p3 ^^ r3
    -- Find (c, d) cleanly via a computable lookup over all 12 ordered cuts (proved in 1 `decide`!).
    let cutGood (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) (cd : Fin 4 × Fin 4) : Bool :=
      let c := cd.1; let d := cd.2
      let ac := wire4 c a0 a1 a2 a3; let ad := wire4 d a0 a1 a2 a3
      let bc := wire4 c b0 b1 b2 b3; let bd := wire4 d b0 b1 b2 b3
      (!(!ac) || !ad) && (!(!bc) || !bd) && (!(ac && bc) || (ad == bd))
    let pickCut (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : Fin 4 × Fin 4 :=
      match allCuts4.find? (cutGood a0 a1 a2 a3 b0 b1 b2 b3) with
      | some cd => cd
      | none    => (⟨0, by decide⟩, ⟨1, by decide⟩)
    have hdiff_all :
        ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
          let cd := pickCut a0 a1 a2 a3 b0 b1 b2 b3
          cd.1 ≠ cd.2 ∧ cutGood a0 a1 a2 a3 b0 b1 b2 b3 cd = true := by
      decide
    have hd_spec := hdiff_all dq0 dq1 dq2 dq3 dr0 dr1 dr2 dr3
    let cd := pickCut dq0 dq1 dq2 dq3 dr0 dr1 dr2 dr3
    have hcd : cd.1 ≠ cd.2 := hd_spec.1
    have hcg : cutGood dq0 dq1 dq2 dq3 dr0 dr1 dr2 dr3 cd = true := hd_spec.2
    refine ⟨cd.1, cd.2, hcd, fun v u1 u2 hu1 hu2 hc1 hc2 => ?_⟩
    have hwx : ∀ k : Fin 4,
        wire4 k dq0 dq1 dq2 dq3 = (wire4 k p0 p1 p2 p3 ^^ wire4 k q0 q1 q2 q3) ∧
        wire4 k dr0 dr1 dr2 dr3 = (wire4 k p0 p1 p2 p3 ^^ wire4 k r0 r1 r2 r3) := by
      intro k; fin4_cases k <;> simp [wire4, dq0, dq1, dq2, dq3, dr0, dr1, dr2, dr3]
    have hwc := hwx cd.1
    have hwd := hwx cd.2
    have hcg' :
        (∀ x0 x1 x2 y0 y1 y2 : Bool,
          let ac := x0 ^^ x1; let bc := x0 ^^ x2
          let ad := y0 ^^ y1; let bd := y0 ^^ y2
          ((!(!ac) || !ad) && (!(!bc) || !bd) && (!(ac && bc) || (ad == bd))) = true →
          (x0 = v → x1 = v → y0 = y1) ∧
          (x0 = v → x2 = v → y0 = y2) ∧
          (x1 = v → x2 = v → y1 = y2)) := by
      intro x0 x1 x2 y0 y1 y2
      cases v <;> cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> cases y2 <;> decide
    dsimp only [cutGood] at hcg
    rw [hwc.1, hwc.2, hwd.1, hwd.2] at hcg
    have htri := hcg'
      (wire4 cd.1 p0 p1 p2 p3) (wire4 cd.1 q0 q1 q2 q3) (wire4 cd.1 r0 r1 r2 r3)
      (wire4 cd.2 p0 p1 p2 p3) (wire4 cd.2 q0 q1 q2 q3) (wire4 cd.2 r0 r1 r2 r3) hcg
    rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with rfl | rfl | rfl
    · rfl
    · exact htri.1 hc1 hc2
    · exact htri.2.1 hc1 hc2
    · exact (htri.1 hc2 hc1).symm
    · rfl
    · exact htri.2.2 hc1 hc2
    · exact (htri.2.1 hc2 hc1).symm
    · exact (htri.2.2 hc2 hc1).symm
    · rfl
  rcases hcut_exists with ⟨c, d, hcd, hsame_d⟩
  rw [mem_L2_4_iff_exists_cut_fiber_card_le_two]
  have hhalf : ∀ v : Bool, fiberCard4 f c d v ≤ 2 := by
    intro v
    rw [fiberCard4, cardPairs4_le_two_iff]
    by_cases hex : ∃ xa xb, evalCut4 f c d xa xb v true = true
    · rcases hex with ⟨xa0, xb0, htrue0⟩
      have hfl : ∀ xa xb, evalCut4 f c d xa xb v false = false := by
        intro xa xb
        cases hval : evalCut4 f c d xa xb v false
        · rfl
        · exfalso
          have hs0 := hsupp _ _ _ _ htrue0
          have hs1 := hsupp _ _ _ _ hval
          have hc0 := placeCut4_wire_c c d xa0 xb0 v true
          have hc1 := placeCut4_wire_c c d xa xb v false
          have hdeq := hsame_d v _ _ hs0 hs1 hc0 hc1
          rw [placeCut4_wire_d c d hcd, placeCut4_wire_d c d hcd] at hdeq
          exact Bool.noConfusion hdeq
      refine ⟨(false, false), (false, true), ?_, ?_, ?_, ?_⟩
      all_goals
        unfold fiberPair4
        rw [hfl]
        cases evalCut4 f c d _ _ v true <;> simp
    · have htr : ∀ xa xb, evalCut4 f c d xa xb v true = false := by
        intro xa xb
        cases hval : evalCut4 f c d xa xb v true
        · rfl
        · exact absurd ⟨xa, xb, hval⟩ hex
      refine ⟨(false, false), (true, false), ?_, ?_, ?_, ?_⟩
      all_goals
        unfold fiberPair4
        rw [htr]
        cases evalCut4 f c d _ _ v false <;> simp
  exact ⟨c, d, hcd, hhalf false, hhalf true⟩

/-- `InL2_4` is closed under output negation `negOut4`. -/
theorem inL2_4_negOut4 {f : Fn4} (h : InL2_4 f) : InL2_4 (negOut4 f) := by
  rcases h with ⟨c, d, hcd, g, hgate, hf⟩
  refine ⟨c, d, hcd, g, fun u v w => !(hgate u v w), ?_⟩
  dsimp only
  intro x0 x1 x2 x3
  simp [negOut4, hf]

/-- Weight of `negOut4 f` is `16 - weight4 f`. -/
theorem weight4_negOut4 (f : Fn4) : weight4 (negOut4 f) + weight4 f = 16 := by
  have hb : ∀ b : Bool, b2n (!b) + b2n b = 1 := by intro b; cases b <;> rfl
  unfold weight4 negOut4
  rw [← sumBool4_add]
  simp only [hb]
  rfl

/-- Positive Weight-Wall Invariant (complement): EVERY `f : Fn4` with `weight4 f >= 13` lies in `L_2(4)`. -/
theorem weight_ge_thirteen_in_L2_4 (f : Fn4) (hw : 13 ≤ weight4 f) : InL2_4 f := by
  have hneg : weight4 (negOut4 f) ≤ 3 := by
    have := weight4_negOut4 f; omega
  have hin := inL2_4_negOut4 (weight_le_three_in_L2_4 (negOut4 f) hneg)
  have hinv : negOut4 (negOut4 f) = f := by
    apply fn4_ext; intro x0 x1 x2 x3; simp [negOut4]
  rwa [hinv] at hin

/-- Sharpness of the weight wall: `exact1_4` has Hamming weight `4` and is NOT in `L_2(4)`. -/
theorem exact1_4_weight_and_not_in_L2_4 :
    weight4 exact1_4 = 4 ∧ ¬ InL2_4 exact1_4 :=
  ⟨by decide, not_inL2_4_of_decide exact1_4 (by decide)⟩

/-! ### Sharp Refutation of Naive Spectral & `GL(4, F_2)` Criteria -/

/-- Canonical split bent function `x0*x1 XOR x2*x3` (`0x7888`). -/
def bentSplit4 : Fn4 := fun x0 x1 x2 x3 => (x0 && x1) ^^ (x2 && x3)

/-- Complete-graph quadratic bent function `q_{K_4}` (`0x7ee8`), also equal to `popcountBit1`. -/
def quadK4 : Fn4 :=
  fun x0 x1 x2 x3 =>
    (x0 && x1) ^^ (x0 && x2) ^^ (x0 && x3) ^^ (x1 && x2) ^^ (x1 && x3) ^^ (x2 && x3)

/-- Linearly shifted `K_4` bent function `q_{K_4} XOR x2` (`0x8e18`). -/
def bentK4Shift : Fn4 := fun x0 x1 x2 x3 => quadK4 x0 x1 x2 x3 ^^ x2

/-- Explicit invertible linear map `A in GL(4, F_2)` and its inverse `A^{-1}`. -/
def glMap (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  (x0 ^^ x2, x1 ^^ x2, x0 ^^ x1 ^^ x2, x3)

def glMapInv (y0 y1 y2 y3 : Bool) : Bool × Bool × Bool × Bool :=
  (y1 ^^ y2, y0 ^^ y2, y0 ^^ y1 ^^ y2, y3)

theorem glMap_left_inv (x0 x1 x2 x3 : Bool) :
    let y := glMap x0 x1 x2 x3
    glMapInv y.1 y.2.1 y.2.2.1 y.2.2.2 = (x0, x1, x2, x3) := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

theorem glMap_right_inv (y0 y1 y2 y3 : Bool) :
    let x := glMapInv y0 y1 y2 y3
    glMap x.1 x.2.1 x.2.2.1 x.2.2.2 = (y0, y1, y2, y3) := by
  cases y0 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl

theorem bentSplit4_comp_glMap :
    ∀ x0 x1 x2 x3,
      let y := glMap x0 x1 x2 x3
      bentSplit4 y.1 y.2.1 y.2.2.1 y.2.2.2 = bentK4Shift x0 x1 x2 x3 := by
  intro x0 x1 x2 x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

theorem bentSplit4_isBent_and_in_L2_4 : IsBent4 bentSplit4 ∧ InL2_4 bentSplit4 := by
  constructor
  · exact (isBent4Bool_iff bentSplit4).mp (by decide)
  · refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by decide,
            fun x0 x1 _ => x0 && x1, fun u x2 x3 => u ^^ (x2 && x3), ?_⟩
    dsimp only
    intro x0 x1 x2 x3
    simp [bentSplit4, wire4, otherTwo]

theorem bentK4Shift_isBent_and_not_in_L2_4 : IsBent4 bentK4Shift ∧ ¬ InL2_4 bentK4Shift :=
  ⟨(isBent4Bool_iff bentK4Shift).mp (by decide),
   not_inL2_4_of_decide bentK4Shift (by decide)⟩

/-- Non-invariance under `GL(4, F_2)`: `bentSplit4` is in `L_2(4)`, `bentK4Shift = bentSplit4 o A`
    is NOT in `L_2(4)`, yet both are bent (`|W_f(u)| = 4` for all 16 masks `u`), proving no
    `GL(4, F_2)`-invariant spectral quantity can separate `L_2(4)` from its complement. -/
theorem L2_4_not_GL4_invariant :
    InL2_4 bentSplit4 ∧ ¬ InL2_4 bentK4Shift ∧
    IsBent4 bentSplit4 ∧ IsBent4 bentK4Shift ∧
    (∀ x0 x1 x2 x3,
      let y := glMap x0 x1 x2 x3
      bentSplit4 y.1 y.2.1 y.2.2.1 y.2.2.2 = bentK4Shift x0 x1 x2 x3) :=
  ⟨bentSplit4_isBent_and_in_L2_4.2, bentK4Shift_isBent_and_not_in_L2_4.2,
   bentSplit4_isBent_and_in_L2_4.1, bentK4Shift_isBent_and_not_in_L2_4.1,
   bentSplit4_comp_glMap⟩

/-- Minimal nonlinearity (`NL = 1`, `max |W| = 14`) mixed-membership counterexample pair:
    `deltaZero4` (`0x0001`, in `L_2(4)`) vs `parity4FlipZero` (`0x6997`, NOT in `L_2(4)`). -/
def deltaZero4 : Fn4 := fun x0 x1 x2 x3 => (!x0) && (!x1) && (!x2) && (!x3)
def parity4FlipZero : Fn4 := fun x0 x1 x2 x3 => parity4 x0 x1 x2 x3 ^^ deltaZero4 x0 x1 x2 x3

theorem nl1_mixed_membership :
    InL2_4 deltaZero4 ∧ ¬ InL2_4 parity4FlipZero ∧
    (∀ u0 u1 u2 u3,
      walsh4 deltaZero4 u0 u1 u2 u3 =
        if (!u0) && (!u1) && (!u2) && (!u3) then 14 else -2) ∧
    (∀ u0 u1 u2 u3,
      walsh4 parity4FlipZero u0 u1 u2 u3 =
        if u0 && u1 && u2 && u3 then 14 else -2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply weight_le_three_in_L2_4
    decide
  · exact not_inL2_4_of_decide parity4FlipZero (by decide)
  · intro u0 u1 u2 u3
    cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> decide
  · intro u0 u1 u2 u3
    cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> decide

end B3Variety
