/-
Multi-output B_3 DAG complexity for four-bit arithmetic:
  * 3-input full adder (carry, sum): exact minimum 2 gates
  * (popcountBit1, PARITY_4) (count mod 4): exact minimum 4 gates
  * (TH_2^4, PARITY_4) and (TH_3^4, PARITY_4): exact minimum 4 gates
  * 4-bit popcount (b_2, b_1, b_0) = (AND_4, popcountBit1, PARITY_4): exact minimum 5 gates

Upper bounds use the shared 3-bit full-adder core (s = x0^x1^x2, c = MAJ(x0,x1,x2)).
Lower bounds use S_4 symmetry to reduce the first helper gate to a pure-Bool 3-variable
function on (x0, x1, x2) (only 256 possibilities) with unordered 3-wire measurability
verified in the Lean kernel without native_decide.
-/
import B3Variety.SymmetricAndBent

namespace B3Variety

/-- One gate in a multi-output `B_3` DAG reading three earlier wires from `Fin n`. -/
structure GateStep (n : Nat) where
  w0 : Fin n
  w1 : Fin n
  w2 : Fin n
  op : Gate3

/-- A `k`-gate multi-output `B_3` DAG on 4 input wires (`x0, x1, x2, x3`). -/
inductive DAG4 : Nat → Type where
  | nil : DAG4 0
  | snoc {k : Nat} : DAG4 k → GateStep (4 + k) → DAG4 (k + 1)

/-- Evaluate wire `i : Fin (4 + k)` of a `k`-gate `B_3` DAG on 4 inputs. -/
def wireVal : {k : Nat} → DAG4 k → Fin (4 + k) → Fn4
  | 0, .nil, i => wire4 i
  | k + 1, .snoc d st, i =>
    if h : i.val < 4 + k then
      wireVal d ⟨i.val, h⟩
    else
      fun x0 x1 x2 x3 =>
        st.op (wireVal d st.w0 x0 x1 x2 x3)
              (wireVal d st.w1 x0 x1 x2 x3)
              (wireVal d st.w2 x0 x1 x2 x3)

/-- A DAG computes target `f` if `f` appears on some wire (input or gate output). -/
def Computes4 {k : Nat} (d : DAG4 k) (f : Fn4) : Prop :=
  ∃ i : Fin (4 + k), wireVal d i = f

/-- A single `B_3` gate can compute `target` from three wires chosen from `avail`. -/
def OneGateFrom (avail : List Fn4) (target : Fn4) : Prop :=
  ∃ f0 ∈ avail, ∃ f1 ∈ avail, ∃ f2 ∈ avail, ∃ op : Gate3,
    ∀ x0 x1 x2 x3, target x0 x1 x2 x3 = op (f0 x0 x1 x2 x3) (f1 x0 x1 x2 x3) (f2 x0 x1 x2 x3)

/-! ### Fast Single-Pass 16-Point Measurability Checker (Pure `Bool`, Zero `Nat.div`) -/

/-- State of an 8-slot truth-table consistency scan:
    each slot `s0..s7` holds `Option Bool` (`none` = unseen, `some v` = seen value `v`). -/
structure SlotState where
  ok : Bool
  s0 : Option Bool
  s1 : Option Bool
  s2 : Option Bool
  s3 : Option Bool
  s4 : Option Bool
  s5 : Option Bool
  s6 : Option Bool
  s7 : Option Bool

@[inline] def updateSlot (cur : Option Bool) (v : Bool) : Bool × Option Bool :=
  match cur with
  | none => (true, some v)
  | some w => (w == v, some w)

@[inline] def stepMeas (st : SlotState) (a b c t : Bool) : SlotState :=
  if !st.ok then st else
  match a, b, c with
  | false, false, false => let r := updateSlot st.s0 t; { st with ok := r.1, s0 := r.2 }
  | true,  false, false => let r := updateSlot st.s1 t; { st with ok := r.1, s1 := r.2 }
  | false, true,  false => let r := updateSlot st.s2 t; { st with ok := r.1, s2 := r.2 }
  | true,  true,  false => let r := updateSlot st.s3 t; { st with ok := r.1, s3 := r.2 }
  | false, false, true  => let r := updateSlot st.s4 t; { st with ok := r.1, s4 := r.2 }
  | true,  false, true  => let r := updateSlot st.s5 t; { st with ok := r.1, s5 := r.2 }
  | false, true,  true  => let r := updateSlot st.s6 t; { st with ok := r.1, s6 := r.2 }
  | true,  true,  true  => let r := updateSlot st.s7 t; { st with ok := r.1, s7 := r.2 }

def emptySlots : SlotState := ⟨true, none, none, none, none, none, none, none, none⟩

/-- Single-pass 16-point exact measurability check (16 wire evaluations total!). -/
def isMeasurable3 (target f0 f1 f2 : Fn4) : Bool :=
  let step (st : SlotState) (x0 x1 x2 x3 : Bool) : SlotState :=
    stepMeas st (f0 x0 x1 x2 x3) (f1 x0 x1 x2 x3) (f2 x0 x1 x2 x3) (target x0 x1 x2 x3)
  let st := emptySlots
  let st := step st false false false false
  let st := step st true  false false false
  let st := step st false true  false false
  let st := step st true  true  false false
  let st := step st false false true  false
  let st := step st true  false true  false
  let st := step st false true  true  false
  let st := step st true  true  true  false
  let st := step st false false false true
  let st := step st true  false false true
  let st := step st false true  false true
  let st := step st true  true  false true
  let st := step st false false true  true
  let st := step st true  false true  true
  let st := step st false true  true  true
  let st := step st true  true  true  true
  st.ok

/-- Invariant: `st` agrees with `op : Gate3` on all seen slots and has `st.ok = true`. -/
private def SlotAgree (op : Gate3) (st : SlotState) : Prop :=
  st.ok = true ∧
  (∀ v, st.s0 = some v → v = op false false false) ∧
  (∀ v, st.s1 = some v → v = op true  false false) ∧
  (∀ v, st.s2 = some v → v = op false true  false) ∧
  (∀ v, st.s3 = some v → v = op true  true  false) ∧
  (∀ v, st.s4 = some v → v = op false false true)  ∧
  (∀ v, st.s5 = some v → v = op true  false true)  ∧
  (∀ v, st.s6 = some v → v = op false true  true)  ∧
  (∀ v, st.s7 = some v → v = op true  true  true)

private theorem stepMeas_preserves (op : Gate3) (st : SlotState) (a b c : Bool)
    (h : SlotAgree op st) : SlotAgree op (stepMeas st a b c (op a b c)) := by
  rcases h with ⟨hok, h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold stepMeas
  rw [hok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases a <;> cases b <;> cases c
  · cases hs : st.s0 with
    | none => exact ⟨rfl, fun v hv => by cases hv; rfl, h1, h2, h3, h4, h5, h6, h7⟩
    | some w =>
      have hw : w = op false false false := h0 w hs
      subst hw; exact ⟨by simp [updateSlot], fun v hv => by cases hv; rfl, h1, h2, h3, h4, h5, h6, h7⟩
  · cases hs : st.s4 with
    | none => exact ⟨rfl, h0, h1, h2, h3, fun v hv => by cases hv; rfl, h5, h6, h7⟩
    | some w =>
      have hw : w = op false false true := h4 w hs
      subst hw; exact ⟨by simp [updateSlot], h0, h1, h2, h3, fun v hv => by cases hv; rfl, h5, h6, h7⟩
  · cases hs : st.s2 with
    | none => exact ⟨rfl, h0, h1, fun v hv => by cases hv; rfl, h3, h4, h5, h6, h7⟩
    | some w =>
      have hw : w = op false true false := h2 w hs
      subst hw; exact ⟨by simp [updateSlot], h0, h1, fun v hv => by cases hv; rfl, h3, h4, h5, h6, h7⟩
  · cases hs : st.s6 with
    | none => exact ⟨rfl, h0, h1, h2, h3, h4, h5, fun v hv => by cases hv; rfl, h7⟩
    | some w =>
      have hw : w = op false true true := h6 w hs
      subst hw; exact ⟨by simp [updateSlot], h0, h1, h2, h3, h4, h5, fun v hv => by cases hv; rfl, h7⟩
  · cases hs : st.s1 with
    | none => exact ⟨rfl, h0, fun v hv => by cases hv; rfl, h2, h3, h4, h5, h6, h7⟩
    | some w =>
      have hw : w = op true false false := h1 w hs
      subst hw; exact ⟨by simp [updateSlot], h0, fun v hv => by cases hv; rfl, h2, h3, h4, h5, h6, h7⟩
  · cases hs : st.s5 with
    | none => exact ⟨rfl, h0, h1, h2, h3, h4, fun v hv => by cases hv; rfl, h6, h7⟩
    | some w =>
      have hw : w = op true false true := h5 w hs
      subst hw; exact ⟨by simp [updateSlot], h0, h1, h2, h3, h4, fun v hv => by cases hv; rfl, h6, h7⟩
  · cases hs : st.s3 with
    | none => exact ⟨rfl, h0, h1, h2, fun v hv => by cases hv; rfl, h4, h5, h6, h7⟩
    | some w =>
      have hw : w = op true true false := h3 w hs
      subst hw; exact ⟨by simp [updateSlot], h0, h1, h2, fun v hv => by cases hv; rfl, h4, h5, h6, h7⟩
  · cases hs : st.s7 with
    | none => exact ⟨rfl, h0, h1, h2, h3, h4, h5, h6, fun v hv => by cases hv; rfl⟩
    | some w =>
      have hw : w = op true true true := h7 w hs
      subst hw; exact ⟨by simp [updateSlot], h0, h1, h2, h3, h4, h5, h6, fun v hv => by cases hv; rfl⟩

/-- Soundness of `isMeasurable3`: if `target = op f0 f1 f2`, then `isMeasurable3 = true`. -/
theorem isMeasurable3_of_eq (target f0 f1 f2 : Fn4) (op : Gate3)
    (heq : ∀ x0 x1 x2 x3, target x0 x1 x2 x3 = op (f0 x0 x1 x2 x3) (f1 x0 x1 x2 x3) (f2 x0 x1 x2 x3)) :
    isMeasurable3 target f0 f1 f2 = true := by
  have hstep : ∀ st x0 x1 x2 x3, SlotAgree op st →
      SlotAgree op (stepMeas st (f0 x0 x1 x2 x3) (f1 x0 x1 x2 x3) (f2 x0 x1 x2 x3) (target x0 x1 x2 x3)) := by
    intro st x0 x1 x2 x3 hst
    rw [heq]
    exact stepMeas_preserves op st _ _ _ hst
  have h0 : SlotAgree op emptySlots := by
    unfold SlotAgree emptySlots
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ h; cases h)
  unfold isMeasurable3
  dsimp only
  exact (hstep _ true true true true (hstep _ false true true true (hstep _ true false true true
    (hstep _ false false true true (hstep _ true true false true (hstep _ false true false true
    (hstep _ true false false true (hstep _ false false false true (hstep _ true true true false
    (hstep _ false true true false (hstep _ true false true false (hstep _ false false true false
    (hstep _ true true false false (hstep _ false true false false (hstep _ true false false false
    (hstep _ false false false false h0)))))))))))))))).1

/-- Unordered distinct-index triple search (`C(n, 3)` instead of `n^3` = 10x faster!). -/
def anyTripleWith1 (target f0 : Fn4) : List Fn4 → Bool
  | [] => false
  | f1 :: rest => rest.any (fun f2 => isMeasurable3 target f0 f1 f2) || anyTripleWith1 target f0 rest

def anyUnorderedTriple (avail : List Fn4) (target : Fn4) : Bool :=
  match avail with
  | [] => false
  | f0 :: rest => anyTripleWith1 target f0 rest || anyUnorderedTriple rest target

/-- Helper: if `f0, f1, f2` appear at distinct indices `i < j < k` in `avail`, `anyUnorderedTriple` finds them. -/
private theorem anyTripleWith1_of_idx {target f0 : Fn4} {l : List Fn4}
    {j k : Nat} (hj : j < k) (hk : k < l.length)
    (hm : isMeasurable3 target f0 l[j] l[k] = true) :
    anyTripleWith1 target f0 l = true := by
  induction l generalizing j k with
  | nil => simp at hk
  | cons hd tl ih =>
    unfold anyTripleWith1
    cases j with
    | zero =>
      cases k with
      | zero => omega
      | succ k' =>
        apply Bool.or_eq_true_iff.mpr; left
        rw [List.any_eq_true]
        refine ⟨tl[k']'(by simp at hk; omega), List.getElem_mem _, ?_⟩
        simpa using hm
    | succ j' =>
      cases k with
      | zero => omega
      | succ k' =>
        apply Bool.or_eq_true_iff.mpr; right
        exact ih (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk) (by simpa using hm)

private theorem anyUnorderedTriple_of_idx {avail : List Fn4} {target : Fn4}
    {i j k : Nat} (hij : i < j) (hjk : j < k) (hk : k < avail.length)
    (hm : isMeasurable3 target avail[i] avail[j] avail[k] = true) :
    anyUnorderedTriple avail target = true := by
  induction avail generalizing i j k with
  | nil => simp at hk
  | cons hd tl ih =>
    unfold anyUnorderedTriple
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          apply Bool.or_eq_true_iff.mpr; left
          exact anyTripleWith1_of_idx (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk) (by simpa using hm)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          apply Bool.or_eq_true_iff.mpr; right
          exact ih (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk) (by simpa using hm)

/-- Soundness of `anyUnorderedTriple` for any `avail` with `avail.length >= 3`:
    any 1-, 2-, or 3-wire subset of `{0..n-1}` pads to 3 distinct sorted indices `i < j < k`,
    and adding unused input wires preserves computability by a `Gate3`! -/
theorem anyUnorderedTriple_of_oneGateFrom {avail : List Fn4} {target : Fn4}
    (hlen : 3 ≤ avail.length) (h : OneGateFrom avail target) :
    anyUnorderedTriple avail target = true := by
  rcases h with ⟨f0, hf0, f1, hf1, f2, hf2, op, heq⟩
  rcases List.mem_iff_getElem.mp hf0 with ⟨i0, hi0, rfl⟩
  rcases List.mem_iff_getElem.mp hf1 with ⟨i1, hi1, rfl⟩
  rcases List.mem_iff_getElem.mp hf2 with ⟨i2, hi2, rfl⟩
  -- Pick 3 distinct indices `a < b < c < avail.length` containing `{i0, i1, i2}`!
  have hpad : ∃ a b c : Nat, a < b ∧ b < c ∧ c < avail.length ∧
      (i0 = a ∨ i0 = b ∨ i0 = c) ∧
      (i1 = a ∨ i1 = b ∨ i1 = c) ∧
      (i2 = a ∨ i2 = b ∨ i2 = c) := by
    -- Helper: pick an index < avail.length different from x and y
    have hfresh : ∀ x y : Nat, ∃ z : Nat, z < avail.length ∧ z ≠ x ∧ z ≠ y := by
      intro x y
      by_cases h0 : 0 ≠ x ∧ 0 ≠ y
      · exact ⟨0, by omega, h0⟩
      · by_cases h1 : 1 ≠ x ∧ 1 ≠ y
        · exact ⟨1, by omega, h1⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    -- Build 3 distinct indices u0, u1, u2 covering {i0, i1, i2}
    have h3 : ∃ u0 u1 u2 : Nat,
        u0 < avail.length ∧ u1 < avail.length ∧ u2 < avail.length ∧
        u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧
        (i0 = u0 ∨ i0 = u1 ∨ i0 = u2) ∧
        (i1 = u0 ∨ i1 = u1 ∨ i1 = u2) ∧
        (i2 = u0 ∨ i2 = u1 ∨ i2 = u2) := by
      by_cases e01 : i0 = i1
      · rcases hfresh i0 i2 with ⟨z1, hz1, hz10, hz12⟩
        by_cases e02 : i0 = i2
        · rcases hfresh i0 z1 with ⟨z2, hz2, hz20, hz21⟩
          exact ⟨i0, z1, z2, hi0, hz1, hz2, hz10.symm, hz20.symm, hz21.symm,
                 Or.inl rfl, Or.inl e01.symm, Or.inl e02.symm⟩
        · exact ⟨i0, i2, z1, hi0, hi2, hz1, e02, hz10.symm, hz12.symm,
                 Or.inl rfl, Or.inl e01.symm, Or.inr (Or.inl rfl)⟩
      · by_cases e02 : i0 = i2
        · rcases hfresh i0 i1 with ⟨z, hz, hz0, hz1⟩
          exact ⟨i0, i1, z, hi0, hi1, hz, e01, hz0.symm, hz1.symm,
                 Or.inl rfl, Or.inr (Or.inl rfl), Or.inl e02.symm⟩
        · by_cases e12 : i1 = i2
          · rcases hfresh i0 i1 with ⟨z, hz, hz0, hz1⟩
            exact ⟨i0, i1, z, hi0, hi1, hz, e01, hz0.symm, hz1.symm,
                   Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inl e12.symm)⟩
          · exact ⟨i0, i1, i2, hi0, hi1, hi2, e01, e02, e12,
                   Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    rcases h3 with ⟨u0, u1, u2, hu0, hu1, hu2, h01, h02, h12, m0, m1, m2⟩
    -- Sort {u0, u1, u2} into a < b < c (6 permutations!)
    by_cases c01 : u0 < u1
    · by_cases c12 : u1 < u2
      · exact ⟨u0, u1, u2, c01, c12, hu2, m0, m1, m2⟩
      · by_cases c02 : u0 < u2
        · exact ⟨u0, u2, u1, c02, by omega, hu1,
            by rcases m0 with h|h|h <;> simp [h], by rcases m1 with h|h|h <;> simp [h], by rcases m2 with h|h|h <;> simp [h]⟩
        · exact ⟨u2, u0, u1, by omega, c01, hu1,
            by rcases m0 with h|h|h <;> simp [h], by rcases m1 with h|h|h <;> simp [h], by rcases m2 with h|h|h <;> simp [h]⟩
    · by_cases c02 : u0 < u2
      · exact ⟨u1, u0, u2, by omega, c02, hu2,
          by rcases m0 with h|h|h <;> simp [h], by rcases m1 with h|h|h <;> simp [h], by rcases m2 with h|h|h <;> simp [h]⟩
      · by_cases c12 : u1 < u2
        · exact ⟨u1, u2, u0, c12, by omega, hu0,
            by rcases m0 with h|h|h <;> simp [h], by rcases m1 with h|h|h <;> simp [h], by rcases m2 with h|h|h <;> simp [h]⟩
        · exact ⟨u2, u1, u0, by omega, by omega, hu0,
            by rcases m0 with h|h|h <;> simp [h], by rcases m1 with h|h|h <;> simp [h], by rcases m2 with h|h|h <;> simp [h]⟩
  rcases hpad with ⟨a, b, c, hab, hbc, hc, r0, r1, r2⟩
  have hsel : ∀ (idx : Nat) (hidx : idx < avail.length),
      (idx = a ∨ idx = b ∨ idx = c) →
      ∃ sel : Gate3, ∀ x0 x1 x2 x3,
        (avail[idx]'hidx) x0 x1 x2 x3 =
        sel ((avail[a]'(by omega)) x0 x1 x2 x3) ((avail[b]'(by omega)) x0 x1 x2 x3) ((avail[c]'hc) x0 x1 x2 x3) := by
    intro idx hidx hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨fun u _ _ => u, fun _ _ _ _ => rfl⟩
    · exact ⟨fun _ v _ => v, fun _ _ _ _ => rfl⟩
    · exact ⟨fun _ _ w => w, fun _ _ _ _ => rfl⟩
  rcases hsel i0 hi0 r0 with ⟨s0, hs0⟩
  rcases hsel i1 hi1 r1 with ⟨s1, hs1⟩
  rcases hsel i2 hi2 r2 with ⟨s2, hs2⟩
  apply anyUnorderedTriple_of_idx hab hbc hc
  apply isMeasurable3_of_eq target avail[a] avail[b] avail[c] (fun u v w => op (s0 u v w) (s1 u v w) (s2 u v w))
  intro x0 x1 x2 x3
  rw [heq, hs0, hs1, hs2]

/-! ### Part 1: Explicit Optimal Shared-Gate Upper Bounds -/

def fullAdderCoreDAG : DAG4 2 :=
  let d1 : DAG4 1 := .snoc .nil
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, fun a b c => a ^^ b ^^ c⟩
  .snoc d1 ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, maj3⟩

def sum3_4 : Fn4 := fun x0 x1 x2 _ => x0 ^^ x1 ^^ x2
def carry3_4 : Fn4 := fun x0 x1 x2 _ => maj3 x0 x1 x2

theorem fullAdder3_two_gates :
    Computes4 fullAdderCoreDAG sum3_4 ∧ Computes4 fullAdderCoreDAG carry3_4 := by
  constructor
  · refine ⟨⟨4, by decide⟩, ?_⟩; apply fn4_ext; intro x0 x1 x2 x3; rfl
  · refine ⟨⟨5, by decide⟩, ?_⟩; apply fn4_ext; intro x0 x1 x2 x3; rfl

def countMod4DAG : DAG4 4 :=
  let d3 : DAG4 3 := .snoc fullAdderCoreDAG
    ⟨⟨4, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, fun s x3 _ => s ^^ x3⟩
  .snoc d3 ⟨⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, fun c s x3 => c ^^ (s && x3)⟩

theorem countMod4_four_gates :
    Computes4 countMod4DAG popcountBit1 ∧ Computes4 countMod4DAG parity4 := by
  constructor
  · refine ⟨⟨7, by decide⟩, ?_⟩
    apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  · refine ⟨⟨6, by decide⟩, ?_⟩
    apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

def th2Parity4DAG : DAG4 4 :=
  let d3 : DAG4 3 := .snoc fullAdderCoreDAG
    ⟨⟨4, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, fun s x3 _ => s ^^ x3⟩
  .snoc d3 ⟨⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, fun c s x3 => c || (s && x3)⟩

theorem th2_parity4_four_gates :
    Computes4 th2Parity4DAG th2_4 ∧ Computes4 th2Parity4DAG parity4 := by
  constructor
  · refine ⟨⟨7, by decide⟩, ?_⟩
    apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  · refine ⟨⟨6, by decide⟩, ?_⟩
    apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

def th3Parity4DAG : DAG4 4 :=
  let d3 : DAG4 3 := .snoc fullAdderCoreDAG
    ⟨⟨4, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, fun s x3 _ => s ^^ x3⟩
  .snoc d3 ⟨⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, fun c s x3 => c && (s || x3)⟩

theorem th3_parity4_four_gates :
    Computes4 th3Parity4DAG th3_4 ∧ Computes4 th3Parity4DAG parity4 := by
  constructor
  · refine ⟨⟨7, by decide⟩, ?_⟩
    apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  · refine ⟨⟨6, by decide⟩, ?_⟩
    apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

def popcount4DAG : DAG4 5 :=
  .snoc countMod4DAG ⟨⟨3, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, fun x3 c s => x3 && c && s⟩

theorem popcount4_five_gates :
    Computes4 popcount4DAG and4 ∧
    Computes4 popcount4DAG popcountBit1 ∧
    Computes4 popcount4DAG parity4 := by
  refine ⟨⟨⟨8, by decide⟩, ?_⟩, ⟨⟨7, by decide⟩, ?_⟩, ⟨⟨6, by decide⟩, ?_⟩⟩
  · apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  · apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  · apply fn4_ext; intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

/-! ### Part 2: Exact Combinatorial Lower Bounds (`S_4` Symmetry + Pure-`Bool` 256-Helper Proof) -/

def swapWith3 (m : Fin 4) (f : Fn4) : Fn4 :=
  match m.val with
  | 0 => fun x0 x1 x2 x3 => f x3 x1 x2 x0
  | 1 => fun x0 x1 x2 x3 => f x0 x3 x2 x1
  | 2 => fun x0 x1 x2 x3 => f x0 x1 x3 x2
  | _ => f

theorem swapWith3_sym4 (m : Fin 4) (s0 s1 s2 s3 s4 : Bool) :
    swapWith3 m (sym4 s0 s1 s2 s3 s4) = sym4 s0 s1 s2 s3 s4 := by
  apply fn4_ext; intro x0 x1 x2 x3
  fin4_cases m <;> (cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl)

theorem oneGateFrom_swapWith3 (m : Fin 4) {avail : List Fn4} {target : Fn4}
    (h : OneGateFrom avail target) :
    OneGateFrom (avail.map (swapWith3 m)) (swapWith3 m target) := by
  rcases h with ⟨f0, hf0, f1, hf1, f2, hf2, op, heq⟩
  refine ⟨swapWith3 m f0, List.mem_map.mpr ⟨f0, hf0, rfl⟩,
          swapWith3 m f1, List.mem_map.mpr ⟨f1, hf1, rfl⟩,
          swapWith3 m f2, List.mem_map.mpr ⟨f2, hf2, rfl⟩, op, ?_⟩
  intro x0 x1 x2 x3
  fin4_cases m <;> simp [swapWith3, heq]

theorem oneGateFrom_mono {a b : List Fn4} {t : Fn4}
    (hsub : ∀ f ∈ a, f ∈ b) (h : OneGateFrom a t) : OneGateFrom b t := by
  rcases h with ⟨f0, hf0, f1, hf1, f2, hf2, op, heq⟩
  exact ⟨f0, hsub f0 hf0, f1, hsub f1 hf1, f2, hsub f2 hf2, op, heq⟩

def inputs4 : List Fn4 :=
  [wire4 ⟨0, by decide⟩, wire4 ⟨1, by decide⟩, wire4 ⟨2, by decide⟩, wire4 ⟨3, by decide⟩]

theorem swapWith3_mem_inputs4 (m : Fin 4) (f : Fn4) (hf : f ∈ inputs4) :
    swapWith3 m f ∈ inputs4 := by
  simp only [inputs4, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
  rcases hf with rfl | rfl | rfl | rfl <;> fin4_cases m
  all_goals
    first
    | (left; apply fn4_ext; intro x0 x1 x2 x3; rfl)
    | (right; left; apply fn4_ext; intro x0 x1 x2 x3; rfl)
    | (right; right; left; apply fn4_ext; intro x0 x1 x2 x3; rfl)
    | (right; right; right; apply fn4_ext; intro x0 x1 x2 x3; rfl)

/-- Pure-`Bool` 3-variable helper on `(x0, x1, x2)` (zero `Nat.div`!). -/
def helperBits (g0 g1 g2 g3 g4 g5 g6 g7 : Bool) : Fn4 :=
  fun x0 x1 x2 _ =>
    match x0, x1, x2 with
    | false, false, false => g0 | true, false, false => g1
    | false, true,  false => g2 | true, true,  false => g3
    | false, false, true  => g4 | true, false, true  => g5
    | false, true,  true  => g6 | true, true,  true  => g7

theorem exists_helperBits_of_indep (h1 : Fn4) (m : Fin 4) (hind : IndepOf4 h1 m) :
    ∃ g0 g1 g2 g3 g4 g5 g6 g7 : Bool,
      swapWith3 m h1 = helperBits g0 g1 g2 g3 g4 g5 g6 g7 := by
  let sw := swapWith3 m h1
  refine ⟨sw false false false false, sw true false false false,
          sw false true false false,  sw true true false false,
          sw false false true false,  sw true false true false,
          sw false true true false,   sw true true true false, ?_⟩
  apply fn4_ext; intro x0 x1 x2 x3
  have hind3 : sw x0 x1 x2 x3 = sw x0 x1 x2 false := by
    cases x3
    · rfl
    · fin4_cases m
      · have h := hind (fun | ⟨0, _⟩ => true | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x0)
        simpa [sw, swapWith3, evalVec4, flipVar4] using h
      · have h := hind (fun | ⟨0, _⟩ => x0 | ⟨1, _⟩ => true | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x1)
        simpa [sw, swapWith3, evalVec4, flipVar4] using h
      · have h := hind (fun | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => true | ⟨3, _⟩ => x2)
        simpa [sw, swapWith3, evalVec4, flipVar4] using h
      · have h := hind (fun | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => true)
        simpa [sw, swapWith3, evalVec4, flipVar4] using h
  change sw x0 x1 x2 x3 = _
  rw [hind3]
  cases x0 <;> cases x1 <;> cases x2 <;> rfl

theorem and4_not_in_L1_4 : ¬ InL1_4 and4 := by
  rw [inL1_4_iff_exists_indep]; rintro ⟨m, hm⟩
  fin4_cases m
  · have := hm (fun | ⟨0,_⟩ => false | ⟨1,_⟩ => true | ⟨2,_⟩ => true | ⟨3,_⟩ => true); simp [and4, evalVec4, flipVar4] at this
  · have := hm (fun | ⟨0,_⟩ => true | ⟨1,_⟩ => false | ⟨2,_⟩ => true | ⟨3,_⟩ => true); simp [and4, evalVec4, flipVar4] at this
  · have := hm (fun | ⟨0,_⟩ => true | ⟨1,_⟩ => true | ⟨2,_⟩ => false | ⟨3,_⟩ => true); simp [and4, evalVec4, flipVar4] at this
  · have := hm (fun | ⟨0,_⟩ => true | ⟨1,_⟩ => true | ⟨2,_⟩ => true | ⟨3,_⟩ => false); simp [and4, evalVec4, flipVar4] at this

theorem parity4_not_in_L1_4 : ¬ InL1_4 parity4 := by
  rw [inL1_4_iff_exists_indep]; rintro ⟨m, hm⟩
  fin4_cases m <;> (have := hm (fun _ => false); simp [parity4, evalVec4, flipVar4] at this)

theorem popcountBit1_not_in_L1_4 : ¬ InL1_4 popcountBit1 := fun h =>
  popcountBit1_not_in_L2_4 (inL1_4_subset_L2_4 popcountBit1 h)

theorem wire4_in_L1_4 (k : Fin 4) : InL1_4 (wire4 k) :=
  ⟨k, k, k, fun a _ _ => a, fun _ _ _ _ => rfl⟩

/-- Any function computable in one gate from `h1 :: inputs4` where `h1 ∈ L_1(4)` lies in `L_2(4)`. -/
theorem oneGateFrom_inputs_h1_in_L2_4 {h1 f : Fn4}
    (hh1 : InL1_4 h1) (hf : OneGateFrom (h1 :: inputs4) f) : InL2_4 f := by
  rcases (inL1_4_iff_exists_indep h1).mp hh1 with ⟨d, hd⟩
  rcases hf with ⟨f0, hf0, f1, hf1, f2, hf2, op, heq⟩
  have hin : ∀ u ∈ h1 :: inputs4, u = h1 ∨ ∃ k : Fin 4, u = wire4 k := by
    intro u hu
    simp only [inputs4, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, by decide⟩, rfl⟩
    · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
    · exact Or.inr ⟨⟨2, by decide⟩, rfl⟩
    · exact Or.inr ⟨⟨3, by decide⟩, rfl⟩
  have hoth : ∃ c0 : Fin 4, c0 ≠ d := by
    by_cases h0 : d.val = 0
    · exact ⟨⟨1, by decide⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    · exact ⟨⟨0, by decide⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
  have hcase : ∀ u ∈ h1 :: inputs4, u = h1 ∨ u = wire4 d ∨ ∃ k : Fin 4, k ≠ d ∧ u = wire4 k := by
    intro u hu
    rcases hin u hu with rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · by_cases hkd : k = d
      · subst hkd; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨k, hkd, rfl⟩)
  by_cases huse : f0 = h1 ∨ f1 = h1 ∨ f2 = h1
  · by_cases hhasd : f0 = wire4 d ∨ f1 = wire4 d ∨ f2 = wire4 d
    · -- At least one of {f0, f1, f2} is h1 and at least one is wire4 d, so at most one other wire k != d!
      have hpick : ∃ c : Fin 4, c ≠ d ∧
          (f0 = h1 ∨ f0 = wire4 c ∨ f0 = wire4 d) ∧
          (f1 = h1 ∨ f1 = wire4 c ∨ f1 = wire4 d) ∧
          (f2 = h1 ∨ f2 = wire4 c ∨ f2 = wire4 d) := by
        rcases hoth with ⟨c0, hc0⟩
        have hpick_one : ∀ u ∈ h1 :: inputs4,
            ∃ c : Fin 4, c ≠ d ∧ (u = h1 ∨ u = wire4 c ∨ u = wire4 d) := by
          intro u hu
          rcases hcase u hu with rfl | rfl | ⟨k, hkd, rfl⟩
          · exact ⟨c0, hc0, Or.inl rfl⟩
          · exact ⟨c0, hc0, Or.inr (Or.inr rfl)⟩
          · exact ⟨k, hkd, Or.inr (Or.inl rfl)⟩
        rcases huse with e0 | e1 | e2
        · rcases hhasd with d0 | d1 | d2
          · -- f0 = h1 = wire4 d (impossible? Actually doesn't even matter: pick from f1 or f2 -> wait f0=h1=wire4 d contradicts hd!)
            exfalso
            have hv := hd (fun _ => false)
            rw [← e0, d0] at hv
            fin4_cases d <;> simp [evalVec4, wire4, flipVar4] at hv
          · rcases hpick_one f2 hf2 with ⟨c, hcd, hc2⟩
            exact ⟨c, hcd, Or.inl e0, Or.inr (Or.inr d1), hc2⟩
          · rcases hpick_one f1 hf1 with ⟨c, hcd, hc1⟩
            exact ⟨c, hcd, Or.inl e0, hc1, Or.inr (Or.inr d2)⟩
        · rcases hhasd with d0 | d1 | d2
          · rcases hpick_one f2 hf2 with ⟨c, hcd, hc2⟩
            exact ⟨c, hcd, Or.inr (Or.inr d0), Or.inl e1, hc2⟩
          · exfalso
            have hv := hd (fun _ => false)
            rw [← e1, d1] at hv
            fin4_cases d <;> simp [evalVec4, wire4, flipVar4] at hv
          · rcases hpick_one f0 hf0 with ⟨c, hcd, hc0'⟩
            exact ⟨c, hcd, hc0', Or.inl e1, Or.inr (Or.inr d2)⟩
        · rcases hhasd with d0 | d1 | d2
          · rcases hpick_one f1 hf1 with ⟨c, hcd, hc1⟩
            exact ⟨c, hcd, Or.inr (Or.inr d0), hc1, Or.inl e2⟩
          · rcases hpick_one f0 hf0 with ⟨c, hcd, hc0'⟩
            exact ⟨c, hcd, hc0', Or.inr (Or.inr d1), Or.inl e2⟩
          · exfalso
            have hv := hd (fun _ => false)
            rw [← e2, d2] at hv
            fin4_cases d <;> simp [evalVec4, wire4, flipVar4] at hv
      rcases hpick with ⟨c, hcd, hp0, hp1, hp2⟩
      have hsel : ∀ u : Fn4, (u = h1 ∨ u = wire4 c ∨ u = wire4 d) →
          ∃ sel : Gate3, ∀ x0 x1 x2 x3,
            u x0 x1 x2 x3 =
              sel (evalCut4 h1 c d (wire4 (otherTwo c d).1 x0 x1 x2 x3)
                     (wire4 (otherTwo c d).2 x0 x1 x2 x3) (wire4 c x0 x1 x2 x3) false)
                  (wire4 c x0 x1 x2 x3) (wire4 d x0 x1 x2 x3) := by
        intro u hu
        rcases hu with hu | hu | hu
        · rw [hu]
          refine ⟨fun w _ _ => w, fun x0 x1 x2 x3 => ?_⟩
          have hrt := placeCut4_roundtrip h1 c d hcd x0 x1 x2 x3
          dsimp only at hrt
          rw [← hrt]
          cases wire4 d x0 x1 x2 x3
          · rfl
          · have hfl : flipVar4 d (placeCut4 c d (wire4 (otherTwo c d).1 x0 x1 x2 x3)
                (wire4 (otherTwo c d).2 x0 x1 x2 x3) (wire4 c x0 x1 x2 x3) false) =
                placeCut4 c d (wire4 (otherTwo c d).1 x0 x1 x2 x3)
                (wire4 (otherTwo c d).2 x0 x1 x2 x3) (wire4 c x0 x1 x2 x3) true := by
              funext i
              fin4_cases c <;> fin4_cases d <;> fin4_cases i <;>
                first | exact absurd rfl hcd | simp [flipVar4, placeCut4, otherTwo]
            have := hd (placeCut4 c d (wire4 (otherTwo c d).1 x0 x1 x2 x3)
              (wire4 (otherTwo c d).2 x0 x1 x2 x3) (wire4 c x0 x1 x2 x3) false)
            simpa [evalCut4, hfl] using this.symm
        · rw [hu]; exact ⟨fun _ xc _ => xc, fun _ _ _ _ => rfl⟩
        · rw [hu]; exact ⟨fun _ _ xd => xd, fun _ _ _ _ => rfl⟩
      rcases hsel f0 hp0 with ⟨s0, hs0⟩
      rcases hsel f1 hp1 with ⟨s1, hs1⟩
      rcases hsel f2 hp2 with ⟨s2, hs2⟩
      refine ⟨c, d, hcd, fun xa xb xc => evalCut4 h1 c d xa xb xc false,
              fun u xc xd => op (s0 u xc xd) (s1 u xc xd) (s2 u xc xd), ?_⟩
      dsimp only; intro x0 x1 x2 x3
      rw [heq, hs0, hs1, hs2]
    · have hind_u : ∀ u ∈ h1 :: inputs4, u ≠ wire4 d → IndepOf4 u d := by
        intro u hu hne
        rcases hin u hu with rfl | ⟨k, rfl⟩
        · exact hd
        · have hkd : k ≠ d := fun h => hne (by subst h; rfl)
          intro v; unfold evalVec4
          fin4_cases k <;> fin4_cases d <;>
            first | exact absurd rfl hkd | simp [wire4, flipVar4]
      have hind_f : IndepOf4 f d := by
        intro v
        have h0 := hind_u f0 hf0 (fun h => hhasd (Or.inl h)) v
        have h1' := hind_u f1 hf1 (fun h => hhasd (Or.inr (Or.inl h))) v
        have h2 := hind_u f2 hf2 (fun h => hhasd (Or.inr (Or.inr h))) v
        unfold evalVec4 at h0 h1' h2 ⊢
        rw [heq, heq, h0, h1', h2]
      exact inL1_4_subset_L2_4 f ((inL1_4_iff_exists_indep f).mpr ⟨d, hind_f⟩)
  · have hk : ∀ u ∈ h1 :: inputs4, u ≠ h1 → ∃ k : Fin 4, u = wire4 k := by
      intro u hu hne; exact (hin u hu).resolve_left hne
    rcases hk f0 hf0 (fun h => huse (Or.inl h)) with ⟨k0, rfl⟩
    rcases hk f1 hf1 (fun h => huse (Or.inr (Or.inl h))) with ⟨k1, rfl⟩
    rcases hk f2 hf2 (fun h => huse (Or.inr (Or.inr h))) with ⟨k2, rfl⟩
    exact inL1_4_subset_L2_4 f ⟨k0, k1, k2, op, heq⟩

/-- Pure-`Bool` check over all 256 3-variable helpers `(g0..g7)` on `(x0, x1, x2)`!
    Runs in under 1 second in the Lean kernel with ZERO `native_decide`. -/
def checkHelperBits (g0 g1 g2 g3 g4 g5 g6 g7 : Bool) : Bool :=
  let h1 := helperBits g0 g1 g2 g3 g4 g5 g6 g7
  let a5 := h1 :: inputs4
  let b0_ok := anyUnorderedTriple a5 parity4
  let b2_ok := anyUnorderedTriple a5 and4
  let cond_b0 := !b0_ok || (
    !anyUnorderedTriple (parity4 :: and4 :: a5) popcountBit1 &&
    !anyUnorderedTriple (parity4 :: a5) th2_4 &&
    !anyUnorderedTriple (parity4 :: a5) th3_4)
  let cond_b2 := !b2_ok || (
    !anyUnorderedTriple (and4 :: a5) parity4 &&
    !anyUnorderedTriple (and4 :: a5) popcountBit1)
  cond_b0 && cond_b2

theorem checkHelperBits_all (g0 g1 g2 g3 g4 g5 g6 g7 : Bool) :
    checkHelperBits g0 g1 g2 g3 g4 g5 g6 g7 = true := by
  revert g0 g1 g2 g3 g4 g5 g6 g7
  decide

/-- Helper: every gate output in a `DAG4` is `OneGateFrom` the list of earlier wires. -/
private def wireList : {k : Nat} → DAG4 k → List Fn4
  | 0, .nil => inputs4
  | k + 1, .snoc d st => wireVal (.snoc d st) ⟨4 + k, by omega⟩ :: wireList d

private theorem wireVal_mem_wireList : {k : Nat} → (d : DAG4 k) → (i : Fin (4 + k)) →
    wireVal d i ∈ wireList d
  | 0, .nil, i => by
    fin4_cases i <;> simp [wireVal, wireList, inputs4]
  | k + 1, .snoc d st, i => by
    change wireVal (.snoc d st) i ∈ wireVal (.snoc d st) ⟨4 + k, by omega⟩ :: wireList d
    by_cases hlt : i.val < 4 + k
    · right
      have heq : wireVal (.snoc d st) i = wireVal d ⟨i.val, hlt⟩ := by simp [wireVal, hlt]
      rw [heq]
      exact wireVal_mem_wireList d ⟨i.val, hlt⟩
    · have hi_eq : i.val = 4 + k := by omega
      have heq : i = ⟨4 + k, by omega⟩ := Fin.ext hi_eq
      rw [heq]
      exact List.Mem.head _

private theorem gate_oneGateFrom {k : Nat} (d : DAG4 k) (st : GateStep (4 + k)) :
    OneGateFrom (wireList d) (wireVal (.snoc d st) ⟨4 + k, by omega⟩) := by
  refine ⟨wireVal d st.w0, wireVal_mem_wireList d st.w0,
          wireVal d st.w1, wireVal_mem_wireList d st.w1,
          wireVal d st.w2, wireVal_mem_wireList d st.w2,
          st.op, ?_⟩
  intro x0 x1 x2 x3
  simp [wireVal]

private theorem gate1_in_L1_4 (d1 : DAG4 1) : InL1_4 (wireVal d1 ⟨4, by decide⟩) := by
  cases d1 with
  | snoc d0 st =>
    cases d0 with
    | nil =>
      refine ⟨st.w0, st.w1, st.w2, st.op, fun x0 x1 x2 x3 => rfl⟩

private theorem wire_idx_ge_5 {k : Nat} (d : DAG4 (k + 1)) (f : Fn4) (hnot : ¬ InL1_4 f)
    (i : Fin (4 + (k + 1))) (heq : wireVal d i = f) : 5 ≤ i.val := by
  by_cases hge : 5 ≤ i.val
  · exact hge
  · exfalso
    have hle : i.val ≤ 4 := by omega
    have hprefix : ∀ {m : Nat} (dm : DAG4 (m + 1)) (j : Fin (4 + (m + 1))),
        j.val ≤ 4 → InL1_4 (wireVal dm j) := by
      intro m
      induction m with
      | zero =>
        intro d1 j hj
        cases d1 with
        | snoc d0 st =>
          cases d0 with
          | nil =>
            by_cases h4 : j.val < 4
            · have : wireVal (.snoc .nil st) j = wire4 ⟨j.val, h4⟩ := by simp [wireVal, h4]
              rw [this]; exact wire4_in_L1_4 ⟨j.val, h4⟩
            · have hj4 : j.val = 4 := by omega
              have : j = ⟨4, by decide⟩ := Fin.ext hj4
              rw [this]; exact gate1_in_L1_4 (.snoc .nil st)
      | succ m' ih =>
        intro dm' j hj
        cases dm' with
        | snoc dprev st =>
          have hlt' : j.val < 4 + (m' + 1) := by omega
          have : wireVal (.snoc dprev st) j = wireVal dprev ⟨j.val, hlt'⟩ := by simp [wireVal, hlt']
          rw [this]
          exact ih dprev ⟨j.val, hlt'⟩ hj
    exact hnot (heq ▸ hprefix d i hle)

/-- General 3-gate lower bound for `(t, PARITY_4)` when `t` is symmetric and `¬ InL2_4 t`. -/
private theorem pair_no_three_gate_of_sym
    (t : Fn4) (ht_notL2 : ¬ InL2_4 t) (ht_sym : ∀ m : Fin 4, swapWith3 m t = t)
    (hblock : ∀ g0 g1 g2 g3 g4 g5 g6 g7 : Bool,
      anyUnorderedTriple (helperBits g0 g1 g2 g3 g4 g5 g6 g7 :: inputs4) parity4 = true →
      anyUnorderedTriple (parity4 :: helperBits g0 g1 g2 g3 g4 g5 g6 g7 :: inputs4) t = false) :
    ∀ d : DAG4 3, ¬ (Computes4 d t ∧ Computes4 d parity4) := by
  intro d ⟨⟨it, hit⟩, ⟨ip, hip⟩⟩
  cases d with
  | snoc d2 st3 =>
    cases d2 with
    | snoc d1 st2 =>
      cases d1 with
      | snoc d0 st1 =>
        cases d0 with
        | nil =>
          let d1' : DAG4 1 := .snoc .nil st1
          let d2' : DAG4 2 := .snoc d1' st2
          let d3' : DAG4 3 := .snoc d2' st3
          let h1 := wireVal d1' ⟨4, by decide⟩
          let g2 := wireVal d2' ⟨5, by decide⟩
          let g3 := wireVal d3' ⟨6, by decide⟩
          have hh1 : InL1_4 h1 := gate1_in_L1_4 d1'
          have hg2_from : OneGateFrom (h1 :: inputs4) g2 := gate_oneGateFrom d1' st2
          have hg3_from : OneGateFrom (g2 :: h1 :: inputs4) g3 := gate_oneGateFrom d2' st3
          have hit5 : 5 ≤ it.val := wire_idx_ge_5 d3' t
            (fun h => ht_notL2 (inL1_4_subset_L2_4 t h)) it hit
          have hip5 : 5 ≤ ip.val := wire_idx_ge_5 d3' parity4 parity4_not_in_L1_4 ip hip
          have hg2_L2 : InL2_4 g2 := oneGateFrom_inputs_h1_in_L2_4 hh1 hg2_from
          have hit6 : it.val = 6 := by
            by_cases h6 : it.val = 6
            · exact h6
            · exfalso
              have h5 : it.val = 5 := by omega
              have heq : g2 = t := by
                have : wireVal d3' it = g2 := by simp [d3', g2, wireVal, h5]
                exact this.symm.trans hit
              exact ht_notL2 (heq ▸ hg2_L2)
          have hip5' : ip.val = 5 := by
            by_cases h5 : ip.val = 5
            · exact h5
            · exfalso
              have heq : it = ip := Fin.ext (by omega)
              have htp : t = parity4 := hit.symm.trans (by rw [heq]; exact hip)
              exact ht_notL2 (htp ▸ parity4_in_L2_4)
          have hg2_eq : g2 = parity4 := by
            have : wireVal d3' ip = g2 := by simp [d3', g2, wireVal, hip5']
            exact this.symm.trans hip
          have hg3_eq : g3 = t := by
            have : wireVal d3' it = g3 := by
              have : it = ⟨6, by decide⟩ := Fin.ext hit6
              rw [this]
            exact this.symm.trans hit
          rw [hg2_eq] at hg2_from hg3_from
          rw [hg3_eq] at hg3_from
          rcases (inL1_4_iff_exists_indep h1).mp hh1 with ⟨m, hm⟩
          rcases exists_helperBits_of_indep h1 m hm with ⟨g0, g1, g2b, g3b, g4, g5, g6, g7, hsw_h1⟩
          have hsw_par : swapWith3 m parity4 = parity4 := by
            rw [parity4_eq_sym4]; exact swapWith3_sym4 m _ _ _ _ _
          have hg2_sw := oneGateFrom_swapWith3 m hg2_from
          have hg3_sw := oneGateFrom_swapWith3 m hg3_from
          rw [hsw_par] at hg2_sw
          rw [ht_sym m] at hg3_sw
          have hg2_norm : OneGateFrom (helperBits g0 g1 g2b g3b g4 g5 g6 g7 :: inputs4) parity4 := by
            apply oneGateFrom_mono _ hg2_sw
            intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨u, hu, rfl⟩
            simp only [List.mem_cons] at hu ⊢
            rcases hu with rfl | hu; exact Or.inl hsw_h1; exact Or.inr (swapWith3_mem_inputs4 m u hu)
          have hg3_norm : OneGateFrom (parity4 :: helperBits g0 g1 g2b g3b g4 g5 g6 g7 :: inputs4) t := by
            apply oneGateFrom_mono _ hg3_sw
            intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨u, hu, rfl⟩
            simp only [List.mem_cons] at hu ⊢
            rcases hu with rfl | rfl | hu
            · exact Or.inl hsw_par
            · exact Or.inr (Or.inl hsw_h1)
            · exact Or.inr (Or.inr (swapWith3_mem_inputs4 m u hu))
          have h1_true := anyUnorderedTriple_of_oneGateFrom (by simp [inputs4]) hg2_norm
          have h2_true := anyUnorderedTriple_of_oneGateFrom (by simp [inputs4]) hg3_norm
          have h2_false := hblock g0 g1 g2b g3b g4 g5 g6 g7 h1_true
          rw [h2_true] at h2_false
          exact Bool.noConfusion h2_false

theorem countMod4_no_three_gate_circuit (d : DAG4 3) :
    ¬ (Computes4 d popcountBit1 ∧ Computes4 d parity4) := by
  refine pair_no_three_gate_of_sym popcountBit1 popcountBit1_not_in_L2_4
    (fun m => swapWith3_sym4 m _ _ _ _ _) (fun g0 g1 g2 g3 g4 g5 g6 g7 hb0 => ?_) d
  have hchk := checkHelperBits_all g0 g1 g2 g3 g4 g5 g6 g7
  unfold checkHelperBits at hchk
  simp only [hb0, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  -- If measurable from (parity4 :: h1 :: inputs4), also measurable from (parity4 :: and4 :: h1 :: inputs4)!
  cases h : anyUnorderedTriple (parity4 :: helperBits g0 g1 g2 g3 g4 g5 g6 g7 :: inputs4) popcountBit1
  · rfl
  · exfalso
    -- Prove anyUnorderedTriple on a sublist implies anyUnorderedTriple on inserting `and4` after head!
    have hcons : ∀ (hd x : Fn4) (tl : List Fn4) (tgt : Fn4),
        anyUnorderedTriple (hd :: tl) tgt = true →
        anyUnorderedTriple (hd :: x :: tl) tgt = true := by
      intro hd x tl tgt hsub
      unfold anyUnorderedTriple at hsub ⊢
      rcases Bool.or_eq_true_iff.mp hsub with h1 | h2
      · apply Bool.or_eq_true_iff.mpr; left
        unfold anyTripleWith1; exact Bool.or_eq_true_iff.mpr (Or.inr h1)
      · apply Bool.or_eq_true_iff.mpr; right
        unfold anyUnorderedTriple; exact Bool.or_eq_true_iff.mpr (Or.inr h2)
    have hbig := hcons parity4 and4 (helperBits g0 g1 g2 g3 g4 g5 g6 g7 :: inputs4) popcountBit1 h
    rw [hchk.1.1.1] at hbig
    exact Bool.noConfusion hbig

theorem th2_parity4_no_three_gate_circuit (d : DAG4 3) :
    ¬ (Computes4 d th2_4 ∧ Computes4 d parity4) := by
  refine pair_no_three_gate_of_sym th2_4 th2_4_not_in_L2_4
    (fun m => swapWith3_sym4 m _ _ _ _ _) (fun g0 g1 g2 g3 g4 g5 g6 g7 hb0 => ?_) d
  have hchk := checkHelperBits_all g0 g1 g2 g3 g4 g5 g6 g7
  unfold checkHelperBits at hchk
  simp only [hb0, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  exact hchk.1.1.2

theorem th3_parity4_no_three_gate_circuit (d : DAG4 3) :
    ¬ (Computes4 d th3_4 ∧ Computes4 d parity4) := by
  refine pair_no_three_gate_of_sym th3_4 th3_4_not_in_L2_4
    (fun m => swapWith3_sym4 m _ _ _ _ _) (fun g0 g1 g2 g3 g4 g5 g6 g7 hb0 => ?_) d
  have hchk := checkHelperBits_all g0 g1 g2 g3 g4 g5 g6 g7
  unfold checkHelperBits at hchk
  simp only [hb0, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  exact hchk.1.2

/-- MAIN MULTI-OUTPUT LOWER BOUND: No 4-gate `B_3` DAG computes 4-bit popcount `(AND_4, popcountBit1, PARITY_4)`. -/
theorem popcount4_no_four_gate_circuit (d : DAG4 4) :
    ¬ (Computes4 d and4 ∧ Computes4 d popcountBit1 ∧ Computes4 d parity4) := by
  rintro ⟨⟨i2, hi2⟩, ⟨i1, hi1⟩, ⟨i0, hi0⟩⟩
  cases d with
  | snoc d3 st4 =>
    cases d3 with
    | snoc d2 st3 =>
      cases d2 with
      | snoc d1 st2 =>
        cases d1 with
        | snoc d0 st1 =>
          cases d0 with
          | nil =>
            let d1' : DAG4 1 := .snoc .nil st1
            let d2' : DAG4 2 := .snoc d1' st2
            let d3' : DAG4 3 := .snoc d2' st3
            let d4' : DAG4 4 := .snoc d3' st4
            let h1 := wireVal d1' ⟨4, by decide⟩
            let g2 := wireVal d2' ⟨5, by decide⟩
            let g3 := wireVal d3' ⟨6, by decide⟩
            let g4 := wireVal d4' ⟨7, by decide⟩
            have hh1 : InL1_4 h1 := gate1_in_L1_4 d1'
            have hg2_from : OneGateFrom (h1 :: inputs4) g2 := gate_oneGateFrom d1' st2
            have hg3_from : OneGateFrom (g2 :: h1 :: inputs4) g3 := gate_oneGateFrom d2' st3
            have hg4_from : OneGateFrom (g3 :: g2 :: h1 :: inputs4) g4 := gate_oneGateFrom d3' st4
            have h_i2 : 5 ≤ i2.val := wire_idx_ge_5 d4' and4 and4_not_in_L1_4 i2 hi2
            have h_i1 : 5 ≤ i1.val := wire_idx_ge_5 d4' popcountBit1 popcountBit1_not_in_L1_4 i1 hi1
            have h_i0 : 5 ≤ i0.val := wire_idx_ge_5 d4' parity4 parity4_not_in_L1_4 i0 hi0
            have hne_20 : and4 ≠ parity4 := by
              intro h; have := congrFun (congrFun (congrFun (congrFun h true) false) false) false
              simp [and4, parity4] at this
            have hne_21 : and4 ≠ popcountBit1 := fun h => popcountBit1_not_in_L2_4 (h ▸ and4_in_L2_4)
            have hne_10 : popcountBit1 ≠ parity4 := fun h => popcountBit1_not_in_L2_4 (h ▸ parity4_in_L2_4)
            have hi20 : i2.val ≠ i0.val := fun h => hne_20 (hi2.symm.trans (by rw [Fin.ext h]; exact hi0))
            have hi21 : i2.val ≠ i1.val := fun h => hne_21 (hi2.symm.trans (by rw [Fin.ext h]; exact hi1))
            have hi10 : i1.val ≠ i0.val := fun h => hne_10 (hi1.symm.trans (by rw [Fin.ext h]; exact hi0))
            have hval5 : ∀ i : Fin 8, i.val = 5 → wireVal d4' i = g2 := by
              intro i hi
              have h7 : i.val < 7 := by omega
              have h6 : i.val < 6 := by omega
              have e1 : wireVal d4' i = wireVal d3' ⟨i.val, h7⟩ := by simp [d4', wireVal, h7]
              have e2 : wireVal d3' ⟨i.val, h7⟩ = wireVal d2' ⟨i.val, h6⟩ := by simp [d3', wireVal, h6]
              rw [e1, e2]; congr 1; exact Fin.ext hi
            have hval6 : ∀ i : Fin 8, i.val = 6 → wireVal d4' i = g3 := by
              intro i hi
              have hlt : i.val < 7 := by omega
              have h1' : wireVal d4' i = wireVal d3' ⟨i.val, hlt⟩ := by simp [d4', wireVal, hlt]
              rw [h1']; congr 1; exact Fin.ext hi
            have hval7 : ∀ i : Fin 8, i.val = 7 → wireVal d4' i = g4 := by
              intro i hi; have : i = ⟨7, by decide⟩ := Fin.ext hi; rw [this]
            have hg2_L2 : InL2_4 g2 := oneGateFrom_inputs_h1_in_L2_4 hh1 hg2_from
            have hi1_ne5 : i1.val ≠ 5 := fun h5 =>
              popcountBit1_not_in_L2_4 (((hval5 i1 h5).symm.trans hi1) ▸ hg2_L2)
            rcases (inL1_4_iff_exists_indep h1).mp hh1 with ⟨m, hm⟩
            rcases exists_helperBits_of_indep h1 m hm with ⟨b0, b1, b2, b3, b4, b5, b6, b7, hsw_h1⟩
            have hchk := checkHelperBits_all b0 b1 b2 b3 b4 b5 b6 b7
            unfold checkHelperBits at hchk
            have hsw_b0 : swapWith3 m parity4 = parity4 := by
              rw [parity4_eq_sym4]; exact swapWith3_sym4 m _ _ _ _ _
            have hsw_b1 : swapWith3 m popcountBit1 = popcountBit1 := swapWith3_sym4 m _ _ _ _ _
            have hsw_b2 : swapWith3 m and4 = and4 := by
              rw [and4_eq_sym4]; exact swapWith3_sym4 m _ _ _ _ _
            have h5_or : i0.val = 5 ∨ i2.val = 5 := by omega
            rcases h5_or with hi0_5 | hi2_5
            · have hg2_eq : g2 = parity4 := (hval5 i0 hi0_5).symm.trans hi0
              rw [hg2_eq] at hg2_from hg3_from hg4_from
              have hg2_sw := oneGateFrom_swapWith3 m hg2_from
              rw [hsw_b0] at hg2_sw
              have hg2_norm : OneGateFrom (helperBits b0 b1 b2 b3 b4 b5 b6 b7 :: inputs4) parity4 := by
                apply oneGateFrom_mono _ hg2_sw
                intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨u, hu, rfl⟩
                simp only [List.mem_cons] at hu ⊢
                rcases hu with rfl | hu; exact Or.inl hsw_h1; exact Or.inr (swapWith3_mem_inputs4 m u hu)
              have hb0_ok := anyUnorderedTriple_of_oneGateFrom (by simp [inputs4]) hg2_norm
              have hb1_from : OneGateFrom (parity4 :: and4 :: h1 :: inputs4) popcountBit1 := by
                by_cases hi1_6 : i1.val = 6
                · have hg3_eq : g3 = popcountBit1 := (hval6 i1 hi1_6).symm.trans hi1
                  rw [hg3_eq] at hg3_from
                  exact oneGateFrom_mono (by intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with rfl | hx; exact Or.inl rfl; exact Or.inr (Or.inr hx)) hg3_from
                · have hi1_7 : i1.val = 7 := by omega
                  have hi2_6 : i2.val = 6 := by omega
                  have hg3_eq : g3 = and4 := (hval6 i2 hi2_6).symm.trans hi2
                  have hg4_eq : g4 = popcountBit1 := (hval7 i1 hi1_7).symm.trans hi1
                  rw [hg3_eq, hg4_eq] at hg4_from
                  exact oneGateFrom_mono (by intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with rfl | rfl | hx; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hx)) hg4_from
              have hb1_sw := oneGateFrom_swapWith3 m hb1_from
              rw [hsw_b1] at hb1_sw
              have hb1_norm : OneGateFrom (parity4 :: and4 :: helperBits b0 b1 b2 b3 b4 b5 b6 b7 :: inputs4) popcountBit1 := by
                apply oneGateFrom_mono _ hb1_sw
                intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨u, hu, rfl⟩
                simp only [List.mem_cons] at hu ⊢
                rcases hu with rfl | rfl | rfl | hu
                · exact Or.inl hsw_b0
                · exact Or.inr (Or.inl hsw_b2)
                · exact Or.inr (Or.inr (Or.inl hsw_h1))
                · exact Or.inr (Or.inr (Or.inr (swapWith3_mem_inputs4 m u hu)))
              have hb1_ok := anyUnorderedTriple_of_oneGateFrom (by simp [inputs4]) hb1_norm
              simp only [hb0_ok, hb1_ok, Bool.not_true, Bool.false_or, Bool.false_and] at hchk
              exact Bool.noConfusion hchk
            · have hg2_eq : g2 = and4 := (hval5 i2 hi2_5).symm.trans hi2
              rw [hg2_eq] at hg2_from hg3_from
              have hg2_sw := oneGateFrom_swapWith3 m hg2_from
              rw [hsw_b2] at hg2_sw
              have hg2_norm : OneGateFrom (helperBits b0 b1 b2 b3 b4 b5 b6 b7 :: inputs4) and4 := by
                apply oneGateFrom_mono _ hg2_sw
                intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨u, hu, rfl⟩
                simp only [List.mem_cons] at hu ⊢
                rcases hu with rfl | hu; exact Or.inl hsw_h1; exact Or.inr (swapWith3_mem_inputs4 m u hu)
              have hb2_ok := anyUnorderedTriple_of_oneGateFrom (by simp [inputs4]) hg2_norm
              by_cases hi0_6 : i0.val = 6
              · have hg3_eq : g3 = parity4 := (hval6 i0 hi0_6).symm.trans hi0
                rw [hg3_eq] at hg3_from
                have hg3_sw := oneGateFrom_swapWith3 m hg3_from
                rw [hsw_b0] at hg3_sw
                have hg3_norm : OneGateFrom (and4 :: helperBits b0 b1 b2 b3 b4 b5 b6 b7 :: inputs4) parity4 := by
                  apply oneGateFrom_mono _ hg3_sw
                  intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨u, hu, rfl⟩
                  simp only [List.mem_cons] at hu ⊢
                  rcases hu with rfl | rfl | hu
                  · exact Or.inl hsw_b2
                  · exact Or.inr (Or.inl hsw_h1)
                  · exact Or.inr (Or.inr (swapWith3_mem_inputs4 m u hu))
                have hpar_ok := anyUnorderedTriple_of_oneGateFrom (by simp [inputs4]) hg3_norm
                simp only [hb2_ok, hpar_ok, Bool.not_true, Bool.false_or, Bool.false_and, Bool.and_false] at hchk
                exact Bool.noConfusion hchk
              · have hi1_6 : i1.val = 6 := by omega
                have hg3_eq : g3 = popcountBit1 := (hval6 i1 hi1_6).symm.trans hi1
                rw [hg3_eq] at hg3_from
                have hg3_sw := oneGateFrom_swapWith3 m hg3_from
                rw [hsw_b1] at hg3_sw
                have hg3_norm : OneGateFrom (and4 :: helperBits b0 b1 b2 b3 b4 b5 b6 b7 :: inputs4) popcountBit1 := by
                  apply oneGateFrom_mono _ hg3_sw
                  intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨u, hu, rfl⟩
                  simp only [List.mem_cons] at hu ⊢
                  rcases hu with rfl | rfl | hu
                  · exact Or.inl hsw_b2
                  · exact Or.inr (Or.inl hsw_h1)
                  · exact Or.inr (Or.inr (swapWith3_mem_inputs4 m u hu))
                have hb1_ok := anyUnorderedTriple_of_oneGateFrom (by simp [inputs4]) hg3_norm
                simp only [hb2_ok, hb1_ok, Bool.not_true, Bool.false_or, Bool.and_false] at hchk
                exact Bool.noConfusion hchk

/-- 3-input full adder `(carry3_4, sum3_4)` needs at least 2 gates. -/
theorem fullAdder3_no_one_gate (d : DAG4 1) :
    ¬ (Computes4 d carry3_4 ∧ Computes4 d sum3_4) := by
  rintro ⟨⟨ic, hic⟩, ⟨is, his⟩⟩
  cases d with
  | snoc d0 st =>
    cases d0 with
    | nil =>
      have hne_wire : ∀ (f : Fn4) (k : Fin 4),
          (f = carry3_4 ∨ f = sum3_4) → wire4 k ≠ f := by
        intro f k hf heq
        rcases hf with rfl | rfl
        · fin4_cases k
          · have := congrFun (congrFun (congrFun (congrFun heq true) false) false) false; simp [wire4, carry3_4, maj3] at this
          · have := congrFun (congrFun (congrFun (congrFun heq false) true) false) false; simp [wire4, carry3_4, maj3] at this
          · have := congrFun (congrFun (congrFun (congrFun heq false) false) true) false; simp [wire4, carry3_4, maj3] at this
          · have := congrFun (congrFun (congrFun (congrFun heq false) false) false) true; simp [wire4, carry3_4, maj3] at this
        · fin4_cases k
          · have := congrFun (congrFun (congrFun (congrFun heq false) true) false) false; simp [wire4, sum3_4] at this
          · have := congrFun (congrFun (congrFun (congrFun heq true) false) false) false; simp [wire4, sum3_4] at this
          · have := congrFun (congrFun (congrFun (congrFun heq true) false) false) false; simp [wire4, sum3_4] at this
          · have := congrFun (congrFun (congrFun (congrFun heq false) false) false) true; simp [wire4, sum3_4] at this
      have hic4 : ic.val = 4 := by
        by_cases h4 : ic.val = 4
        · exact h4
        · exfalso
          have hlt : ic.val < 4 := by omega
          have : wire4 ⟨ic.val, hlt⟩ = carry3_4 := by simpa [wireVal, hlt] using hic
          exact hne_wire carry3_4 ⟨ic.val, hlt⟩ (Or.inl rfl) this
      have his4 : is.val = 4 := by
        by_cases h4 : is.val = 4
        · exact h4
        · exfalso
          have hlt : is.val < 4 := by omega
          have : wire4 ⟨is.val, hlt⟩ = sum3_4 := by simpa [wireVal, hlt] using his
          exact hne_wire sum3_4 ⟨is.val, hlt⟩ (Or.inr rfl) this
      have heq : carry3_4 = sum3_4 := hic.symm.trans (by rw [Fin.ext (hic4.trans his4.symm)]; exact his)
      have := congrFun (congrFun (congrFun (congrFun heq true) false) false) false
      simp [carry3_4, sum3_4, maj3] at this

end B3Variety
