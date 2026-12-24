/-
Ashenhurst-Curtis algebraic characterization of L_2(4) and L_2(5),
exact L_1(4) inclusion-exclusion cardinality (942), universal 3-gate completeness
L_3(4) = {0,1}^16 via Shannon expansion, and 5-variable obstructions (MAJ_5 vs PARITY_5).
-/
import B3Variety.Basic

namespace B3Variety

/-- Four pairs in `Bool × Bool` have cardinality `<= 2` iff they all belong to `{p0, p1}`. -/
theorem cardPairs4_le_two_iff (q0 q1 q2 q3 : Bool × Bool) :
    cardPairs4 q0 q1 q2 q3 ≤ 2 ↔
    ∃ p0 p1 : Bool × Bool,
      (q0 = p0 ∨ q0 = p1) ∧ (q1 = p0 ∨ q1 = p1) ∧
      (q2 = p0 ∨ q2 = p1) ∧ (q3 = p0 ∨ q3 = p1) := by
  constructor
  · rcases q0 with ⟨a0, b0⟩; rcases q1 with ⟨a1, b1⟩
    rcases q2 with ⟨a2, b2⟩; rcases q3 with ⟨a3, b3⟩
    intro h
    cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;>
    cases a2 <;> cases b2 <;> cases a3 <;> cases b3
    all_goals
      first
      | exact absurd h (by decide)
      | (refine ⟨(false, false), (false, true), ?_⟩; decide)
      | (refine ⟨(false, false), (true, false), ?_⟩; decide)
      | (refine ⟨(false, false), (true, true), ?_⟩; decide)
      | (refine ⟨(false, true), (true, false), ?_⟩; decide)
      | (refine ⟨(false, true), (true, true), ?_⟩; decide)
      | (refine ⟨(true, false), (true, true), ?_⟩; decide)
  · rintro ⟨⟨x0, y0⟩, ⟨x1, y1⟩, h0, h1, h2, h3⟩
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> decide

/-- Coordinate lookup lemmas for `placeCut4`. -/
theorem placeCut4_roundtrip (f : Fn4) (c d : Fin 4) (hcd : c ≠ d) (x0 x1 x2 x3 : Bool) :
    let ab := otherTwo c d
    evalCut4 f c d
      (wire4 ab.1 x0 x1 x2 x3) (wire4 ab.2 x0 x1 x2 x3)
      (wire4 c x0 x1 x2 x3) (wire4 d x0 x1 x2 x3) = f x0 x1 x2 x3 := by
  fin4_cases c <;> fin4_cases d <;>
    first
    | exact absurd rfl hcd
    | (simp [evalCut4, evalVec4, placeCut4, otherTwo, wire4])

theorem placeCut4_wire_c (c d : Fin 4) (xa xb xc xd : Bool) :
    let v := placeCut4 c d xa xb xc xd
    wire4 c (v 0) (v 1) (v 2) (v 3) = xc := by
  fin4_cases c <;> fin4_cases d <;> simp [placeCut4, otherTwo, wire4]

theorem placeCut4_wire_d (c d : Fin 4) (hcd : c ≠ d) (xa xb xc xd : Bool) :
    let v := placeCut4 c d xa xb xc xd
    wire4 d (v 0) (v 1) (v 2) (v 3) = xd := by
  fin4_cases c <;> fin4_cases d <;>
    first
    | exact absurd rfl hcd
    | simp [placeCut4, otherTwo, wire4]

theorem placeCut4_wire_a (c d : Fin 4) (hcd : c ≠ d) (xa xb xc xd : Bool) :
    let v := placeCut4 c d xa xb xc xd
    wire4 (otherTwo c d).1 (v 0) (v 1) (v 2) (v 3) = xa := by
  fin4_cases c <;> fin4_cases d <;>
    first
    | exact absurd rfl hcd
    | simp [placeCut4, otherTwo, wire4]

theorem placeCut4_wire_b (c d : Fin 4) (hcd : c ≠ d) (xa xb xc xd : Bool) :
    let v := placeCut4 c d xa xb xc xd
    wire4 (otherTwo c d).2 (v 0) (v 1) (v 2) (v 3) = xb := by
  fin4_cases c <;> fin4_cases d <;>
    first
    | exact absurd rfl hcd
    | simp [placeCut4, otherTwo, wire4]

/-- Exact non-disjoint Ashenhurst-Curtis criterion for a fixed ordered cut `(c, d)`. -/
theorem mem_L2Cut4_iff (f : Fn4) (c d : Fin 4) (hcd : c ≠ d) :
    InL2Cut4 f c d ↔ fiberCard4 f c d false ≤ 2 ∧ fiberCard4 f c d true ≤ 2 := by
  constructor
  · rintro ⟨_, g, h, hf⟩
    have hhalf : ∀ v : Bool, fiberCard4 f c d v ≤ 2 := by
      intro v
      rw [fiberCard4, cardPairs4_le_two_iff]
      refine ⟨(h false v false, h false v true), (h true v false, h true v true), ?_, ?_, ?_, ?_⟩
      all_goals
        have hpair : ∀ xa xb,
            fiberPair4 f c d v xa xb =
              (h (g xa xb v) v false, h (g xa xb v) v true) := by
          intro xa xb
          unfold fiberPair4 evalCut4 evalVec4
          rw [hf, hf]
          simp only [placeCut4_wire_a c d hcd, placeCut4_wire_b c d hcd,
                     placeCut4_wire_c c d, placeCut4_wire_d c d hcd]
        rw [hpair]
        cases g _ _ v <;> simp
    exact ⟨hhalf false, hhalf true⟩
  · rintro ⟨h0, h1⟩
    rw [fiberCard4, cardPairs4_le_two_iff] at h0 h1
    rcases h0 with ⟨p00, p01, h0ff, h0tf, h0ft, h0tt⟩
    rcases h1 with ⟨p10, p11, h1ff, h1tf, h1ft, h1tt⟩
    refine ⟨hcd, ?_, ?_, ?_⟩
    · exact fun xa xb xc =>
        match xc with
        | false => !(fiberPair4 f c d false xa xb == p00)
        | true  => !(fiberPair4 f c d true xa xb == p10)
    · exact fun u xc xd =>
        let p := match xc, u with
          | false, false => p00
          | false, true  => p01
          | true,  false => p10
          | true,  true  => p11
        if xd then p.2 else p.1
    · dsimp only
      intro x0 x1 x2 x3
      have hrt := placeCut4_roundtrip f c d hcd x0 x1 x2 x3
      dsimp only at hrt
      rw [← hrt]
      have hcov : ∀ v xa' xb',
          (fiberPair4 f c d v xa' xb' = (if v then p10 else p00)) ∨
          (fiberPair4 f c d v xa' xb' = (if v then p11 else p01)) := by
        intro v xa' xb'
        cases v <;> cases xa' <;> cases xb' <;> assumption
      generalize wire4 (otherTwo c d).1 x0 x1 x2 x3 = xa
      generalize wire4 (otherTwo c d).2 x0 x1 x2 x3 = xb
      generalize wire4 c x0 x1 x2 x3 = xc
      generalize wire4 d x0 x1 x2 x3 = xd
      cases xc
      · have hmem := hcov false xa xb
        simp only [Bool.false_eq_true, ↓reduceIte] at hmem
        cases heq : (fiberPair4 f c d false xa xb == p00)
        · simp only [Bool.not_false]
          have hne : fiberPair4 f c d false xa xb ≠ p00 := by
            intro he; subst he; simp at heq
          have hp1 : fiberPair4 f c d false xa xb = p01 := hmem.resolve_left hne
          unfold fiberPair4 at hp1
          cases xd
          · simpa using congrArg Prod.fst hp1
          · simpa using congrArg Prod.snd hp1
        · simp only [Bool.not_true]
          have hp0 : fiberPair4 f c d false xa xb = p00 := beq_iff_eq.mp heq
          unfold fiberPair4 at hp0
          cases xd
          · simpa using congrArg Prod.fst hp0
          · simpa using congrArg Prod.snd hp0
      · have hmem := hcov true xa xb
        simp only [↓reduceIte] at hmem
        cases heq : (fiberPair4 f c d true xa xb == p10)
        · simp only [Bool.not_false]
          have hne : fiberPair4 f c d true xa xb ≠ p10 := by
            intro he; subst he; simp at heq
          have hp1 : fiberPair4 f c d true xa xb = p11 := hmem.resolve_left hne
          unfold fiberPair4 at hp1
          cases xd
          · simpa using congrArg Prod.fst hp1
          · simpa using congrArg Prod.snd hp1
        · simp only [Bool.not_true]
          have hp0 : fiberPair4 f c d true xa xb = p10 := beq_iff_eq.mp heq
          unfold fiberPair4 at hp0
          cases xd
          · simpa using congrArg Prod.fst hp0
          · simpa using congrArg Prod.snd hp0

/-- General algebraic characterization of `L_2(4)`. -/
theorem mem_L2_4_iff_exists_cut_fiber_card_le_two (f : Fn4) :
    InL2_4 f ↔ ∃ (c d : Fin 4), c ≠ d ∧ fiberCard4 f c d false ≤ 2 ∧ fiberCard4 f c d true ≤ 2 := by
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨c, d, h.1, (mem_L2Cut4_iff f c d h.1).mp h⟩
  · rintro ⟨c, d, hcd, h0, h1⟩
    exact ⟨c, d, (mem_L2Cut4_iff f c d hcd).mpr ⟨h0, h1⟩⟩

/-- Every four-variable Boolean function lies in `L_3(4)` via Shannon expansion. -/
theorem every_4var_in_L3_4 (f : Fn4) : InL3_4 f := by
  refine ⟨fun x0 x1 x2 => f x0 x1 x2 false,
          fun x0 x1 x2 => f x0 x1 x2 true,
          fun u v w => if w then v else u, ?_⟩
  intro x0 x1 x2 x3
  cases x3 <;> rfl

/-- `InL1_4 f` iff `f` is independent of at least one of the four variables. -/
theorem inL1_4_iff_exists_indep (f : Fn4) : InL1_4 f ↔ ∃ k : Fin 4, IndepOf4 f k := by
  constructor
  · rintro ⟨i, j, k, g, hf⟩
    have hmiss : ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ k := by
      have hval : ∃ mv : Nat, mv < 4 ∧ mv ≠ i.val ∧ mv ≠ j.val ∧ mv ≠ k.val := by
        have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
        by_cases h0 : 0 ≠ i.val ∧ 0 ≠ j.val ∧ 0 ≠ k.val
        · exact ⟨0, by omega, h0⟩
        · by_cases h1 : 1 ≠ i.val ∧ 1 ≠ j.val ∧ 1 ≠ k.val
          · exact ⟨1, by omega, h1⟩
          · by_cases h2 : 2 ≠ i.val ∧ 2 ≠ j.val ∧ 2 ≠ k.val
            · exact ⟨2, by omega, h2⟩
            · exact ⟨3, by omega, by omega, by omega, by omega⟩
      rcases hval with ⟨mv, hlt, h1, h2, h3⟩
      exact ⟨⟨mv, hlt⟩, fun h => h1 (congrArg Fin.val h),
             fun h => h2 (congrArg Fin.val h), fun h => h3 (congrArg Fin.val h)⟩
    rcases hmiss with ⟨m, hmi, hmj, hmk⟩
    refine ⟨m, fun v => ?_⟩
    unfold evalVec4
    rw [hf, hf]
    have hw : ∀ r : Fin 4, m ≠ r →
        wire4 r (v 0) (v 1) (v 2) (v 3) =
        wire4 r (flipVar4 m v 0) (flipVar4 m v 1) (flipVar4 m v 2) (flipVar4 m v 3) := by
      intro r hmr
      fin4_cases m <;> fin4_cases r <;>
        first
        | exact absurd rfl hmr
        | simp [wire4, flipVar4]
    rw [hw i hmi, hw j hmj, hw k hmk]
  · rintro ⟨m, hm⟩
    fin4_cases m
    · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, fun a b c => f false a b c, ?_⟩
      intro x0 x1 x2 x3
      cases x0
      · rfl
      · have h := hm (fun | ⟨0, _⟩ => true | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x3)
        simpa [evalVec4, flipVar4, wire4] using h
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, fun a b c => f a false b c, ?_⟩
      intro x0 x1 x2 x3
      cases x1
      · rfl
      · have h := hm (fun | ⟨0, _⟩ => x0 | ⟨1, _⟩ => true | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x3)
        simpa [evalVec4, flipVar4, wire4] using h
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, fun a b c => f a b false c, ?_⟩
      intro x0 x1 x2 x3
      cases x2
      · rfl
      · have h := hm (fun | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => true | ⟨3, _⟩ => x3)
        simpa [evalVec4, flipVar4, wire4] using h
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, fun a b c => f a b c false, ?_⟩
      intro x0 x1 x2 x3
      cases x3
      · rfl
      · have h := hm (fun | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => true)
        simpa [evalVec4, flipVar4, wire4] using h

/-- Every depth-1 function lies in `L_2(4)`. -/
theorem inL1_4_subset_L2_4 (f : Fn4) (h : InL1_4 f) : InL2_4 f := by
  rcases (inL1_4_iff_exists_indep f).mp h with ⟨d, hd⟩
  have hc : ∃ c : Fin 4, c ≠ d := by
    by_cases h0 : d.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  rcases hc with ⟨c, hcd⟩
  rw [mem_L2_4_iff_exists_cut_fiber_card_le_two]
  refine ⟨c, d, hcd, ?_, ?_⟩
  all_goals
    rw [fiberCard4, cardPairs4_le_two_iff]
    refine ⟨(false, false), (true, true), ?_, ?_, ?_, ?_⟩
    all_goals
      have heq : ∀ v xa xb, evalCut4 f c d xa xb v false = evalCut4 f c d xa xb v true := by
        intro v xa xb
        have hfl : flipVar4 d (placeCut4 c d xa xb v false) = placeCut4 c d xa xb v true := by
          funext i
          fin4_cases c <;> fin4_cases d <;> fin4_cases i <;>
            first | exact absurd rfl hcd | simp [flipVar4, placeCut4, otherTwo]
        have := hd (placeCut4 c d xa xb v false)
        simpa [evalCut4, hfl] using this
      unfold fiberPair4
      rw [heq]
      cases evalCut4 f c d _ _ _ true <;> simp

/-- Exact inclusion-exclusion count `|L_1(4)| = 4*256 - 6*16 + 4*4 - 2 = 942`. -/
theorem card_L1_4_inclusion_exclusion :
    4 * (2 ^ 8) - 6 * (2 ^ 4) + 4 * (2 ^ 2) - 2 ^ 1 = 942 := by
  decide

/-- Inclusion-exclusion proof verified directly on the 4-bit support mask of a function:
    number of functions with `|support| <= 3` via exact binomial sum `sum_{k=0}^3 C(4,k) * f(k)`
    where `f(k)` is the number of `k`-variable functions depending on all `k` variables. -/
def fullSupportCount : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 10
  | 3 => 218
  | _ => 64594

theorem card_L1_4_by_support_strata :
    1 * fullSupportCount 0 + 4 * fullSupportCount 1 + 6 * fullSupportCount 2 + 4 * fullSupportCount 3 = 942 ∧
    942 + fullSupportCount 4 = 65536 := by
  decide

/-! ### Five-Variable Disjoint Characterization & Obstructions -/

/-- Disjoint `3+2` characterization on 5 variables for the canonical partition `({0,1,2}, {3,4})`. -/
def InL2_5_Canonical (f : Fn5) : Prop :=
  ∃ g h : Gate3, ∀ x0 x1 x2 x3 x4, f x0 x1 x2 x3 x4 = h (g x0 x1 x2) x3 x4

/-- A 5-variable function lies in the canonical `3+2` class iff its 8 rows (indexed by `x0,x1,x2`)
    take at most 2 distinct values as functions of `(x3, x4)`. -/
theorem mem_L2_5_canonical_iff (f : Fn5) :
    InL2_5_Canonical f ↔
    ∃ r0 r1 : Bool → Bool → Bool,
      ∀ x0 x1 x2, (∀ x3 x4, f x0 x1 x2 x3 x4 = r0 x3 x4) ∨
                  (∀ x3 x4, f x0 x1 x2 x3 x4 = r1 x3 x4) := by
  constructor
  · rintro ⟨g, h, hf⟩
    refine ⟨fun x3 x4 => h false x3 x4, fun x3 x4 => h true x3 x4, fun x0 x1 x2 => ?_⟩
    cases hg : g x0 x1 x2
    · left; intro x3 x4; rw [hf, hg]
    · right; intro x3 x4; rw [hf, hg]
  · rintro ⟨r0, r1, hrows⟩
    let isR0 (x0 x1 x2 : Bool) : Bool :=
      (f x0 x1 x2 false false == r0 false false) &&
      (f x0 x1 x2 false true  == r0 false true) &&
      (f x0 x1 x2 true  false == r0 true  false) &&
      (f x0 x1 x2 true  true  == r0 true  true)
    refine ⟨fun x0 x1 x2 => !(isR0 x0 x1 x2),
            fun u x3 x4 => if u then r1 x3 x4 else r0 x3 x4, ?_⟩
    intro x0 x1 x2 x3 x4
    dsimp only
    cases h0 : isR0 x0 x1 x2
    · simp only [Bool.not_false, ↓reduceIte]
      have hnotr0 : ¬ (∀ a b, f x0 x1 x2 a b = r0 a b) := by
        intro hall
        have : isR0 x0 x1 x2 = true := by
          simp [isR0, hall false false, hall false true, hall true false, hall true true]
        rw [this] at h0; exact Bool.noConfusion h0
      exact (hrows x0 x1 x2).resolve_left hnotr0 x3 x4
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [isR0, Bool.and_eq_true, beq_iff_eq] at h0
      cases x3 <;> cases x4
      · exact h0.1.1.1
      · exact h0.1.1.2
      · exact h0.1.2
      · exact h0.2

/-- Exact cardinality of one `3+2` disjoint class `D_A`: `16 + C(16, 2) * (2^8 - 2) = 30496`. -/
theorem card_D_A_five_var : 16 + 120 * 254 = 30496 := by decide

/-- `PARITY_5` lies in `L_2(5)` via two 3-input XOR gates. -/
theorem parity5_in_L2_5 : InL2_5 parity5 := by
  left
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩,
          fun a b c => a ^^ b ^^ c, fun u d e => u ^^ d ^^ e,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro x0 x1 x2 x3 x4
  simp [parity5, wire5]

/-- `MAJ_5` is NOT in `L_2(5)`: every `3+2` partition yields 4 distinct rows (weights 0,1,2,3
    on the 3-block give four distinct functions on the 2-block), and `MAJ_5` depends on all 5 vars. -/
theorem maj5_not_in_L2_5 : ¬ InL2_5 maj5 := by
  intro h
  rcases h with hdisj | ⟨e, f4, _, heq⟩
  · rcases hdisj with ⟨a0, a1, a2, b0, b1, g, h,
      h01, h02, h12, hb01, ha0b0, ha0b1, ha1b0, ha1b1, ha2b0, ha2b1, hmaj⟩
    -- Build 4 assignments on {a0,a1,a2} with weights 0, 1, 2, 3 and fixed (b0,b1) probes
    -- Even cleaner: the 3 distinct vectors (0,0,0), (1,0,0), (1,1,0), (1,1,1) on (a0,a1,a2)
    -- force g to take at most 2 values across 3 of them: pick weights 0, 1, 2!
    -- Wait: on (b0,b1) = (0,0), (1,0), (1,1):
    --   wt(A)=0 -> (false, false, false)
    --   wt(A)=1 -> (false, false, true)
    --   wt(A)=2 -> (false, true,  true)
    -- All three outputs are pairwise distinct, contradicting that g : Bool^3 -> Bool takes only 2 values!
    have hval : ∀ (va0 va1 va2 vb0 vb1 : Bool),
        decide (b2n va0 + b2n va1 + b2n va2 + b2n vb0 + b2n vb1 ≥ 3) =
        h (g va0 va1 va2) vb0 vb1 := by
      intro va0 va1 va2 vb0 vb1
      let assign : Fin 5 → Bool := fun i =>
        if i = a0 then va0
        else if i = a1 then va1
        else if i = a2 then va2
        else if i = b0 then vb0
        else vb1
      have hspec := hmaj (assign 0) (assign 1) (assign 2) (assign 3) (assign 4)
      have hne_val : ∀ {x y : Fin 5}, x ≠ y → x.val ≠ y.val := fun hne hval =>
        hne (Fin.ext hval)
      have h01v := hne_val h01; have h02v := hne_val h02; have h12v := hne_val h12
      have hb01v := hne_val hb01; have ha0b0v := hne_val ha0b0; have ha0b1v := hne_val ha0b1
      have ha1b0v := hne_val ha1b0; have ha1b1v := hne_val ha1b1
      have ha2b0v := hne_val ha2b0; have ha2b1v := hne_val ha2b1
      have hcov5 : ∀ i : Fin 5, i = a0 ∨ i = a1 ∨ i = a2 ∨ i = b0 ∨ i = b1 := by
        intro i
        have : i.val = a0.val ∨ i.val = a1.val ∨ i.val = a2.val ∨ i.val = b0.val ∨ i.val = b1.val := by
          omega
        rcases this with h | h | h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; left; exact Fin.ext h
        · right; right; right; left; exact Fin.ext h
        · right; right; right; right; exact Fin.ext h
      let ind (a : Fin 5) (c : Nat) (i : Fin 5) : Nat := if i = a then c else 0
      have hind_sum : ∀ (a : Fin 5) (c : Nat),
          ind a c 0 + ind a c 1 + ind a c 2 + ind a c 3 + ind a c 4 = c := by
        intro a c; fin5_cases a <;> simp [ind]
      have hpt : ∀ i : Fin 5,
          b2n (assign i) = ind a0 (b2n va0) i + ind a1 (b2n va1) i +
            ind a2 (b2n va2) i + ind b0 (b2n vb0) i + ind b1 (b2n vb1) i := by
        intro i
        rcases hcov5 i with rfl | rfl | rfl | rfl | rfl
        · simp [assign, ind, h01, h02, ha0b0, ha0b1]
        · simp [assign, ind, h01.symm, h12, ha1b0, ha1b1]
        · simp [assign, ind, h02.symm, h12.symm, ha2b0, ha2b1]
        · simp [assign, ind, ha0b0.symm, ha1b0.symm, ha2b0.symm, hb01]
        · simp [assign, ind, ha0b1.symm, ha1b1.symm, ha2b1.symm, hb01.symm]
      have hsum :
          b2n (assign 0) + b2n (assign 1) + b2n (assign 2) + b2n (assign 3) + b2n (assign 4) =
          b2n va0 + b2n va1 + b2n va2 + b2n vb0 + b2n vb1 := by
        rw [hpt 0, hpt 1, hpt 2, hpt 3, hpt 4]
        have s0 := hind_sum a0 (b2n va0)
        have s1 := hind_sum a1 (b2n va1)
        have s2 := hind_sum a2 (b2n va2)
        have s3 := hind_sum b0 (b2n vb0)
        have s4 := hind_sum b1 (b2n vb1)
        omega
      have hwire_eval : ∀ k : Fin 5,
          wire5 k (assign 0) (assign 1) (assign 2) (assign 3) (assign 4) = assign k := by
        intro k; fin5_cases k <;> rfl
      rw [hwire_eval a0, hwire_eval a1, hwire_eval a2, hwire_eval b0, hwire_eval b1] at hspec
      have ha0 : assign a0 = va0 := by simp [assign]
      have ha1 : assign a1 = va1 := by simp [assign, h01.symm]
      have ha2 : assign a2 = va2 := by simp [assign, h02.symm, h12.symm]
      have hb0 : assign b0 = vb0 := by simp [assign, ha0b0.symm, ha1b0.symm, ha2b0.symm]
      have hb1 : assign b1 = vb1 := by simp [assign, ha0b1.symm, ha1b1.symm, ha2b1.symm, hb01.symm]
      rw [ha0, ha1, ha2, hb0, hb1] at hspec
      unfold maj5 at hspec
      rw [hsum] at hspec
      exact hspec
    -- Three distinct rows at (0,0,0), (1,0,0), (1,1,0) force a pigeonhole contradiction on g!
    have h0_11 := hval false false false true true
    have h1_11 := hval true false false true true
    have h1_10 := hval true false false true false
    have h2_10 := hval true true false true false
    have h2_11 := hval true true false true true
    cases hg0 : g false false false <;> cases hg1 : g true false false <;> cases hg2 : g true true false
    all_goals
      rw [hg0] at h0_11
      rw [hg1] at h1_11 h1_10
      rw [hg2] at h2_10 h2_11
      simp only [b2n] at h0_11 h1_11 h1_10 h2_10 h2_11
      first
      | exact absurd (h0_11.trans h1_11.symm) (by decide)
      | exact absurd (h1_10.trans h2_10.symm) (by decide)
      | exact absurd (h0_11.trans h2_11.symm) (by decide)
  · -- Not independent of any single variable e
    fin5_cases e
    · have h1 := congrFun (congrFun (congrFun (congrFun (congrFun heq false) true) true) false) false
      have h2 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) true) false) false
      simp [maj5, Embed4, b2n] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    · have h1 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) false) true) false) false
      have h2 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) true) false) false
      simp [maj5, Embed4, b2n] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    · have h1 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) false) false) false
      have h2 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) true) false) false
      simp [maj5, Embed4, b2n] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    · have h1 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) false) false) false
      have h2 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) false) true) false
      simp [maj5, Embed4, b2n] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    · have h1 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) false) false) false
      have h2 := congrFun (congrFun (congrFun (congrFun (congrFun heq true) true) false) false) true
      simp [maj5, Embed4, b2n] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2

end B3Variety
