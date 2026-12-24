import Lop3Parity.Table

/-!
# The parity wall: an idle wire makes every gate even

States are `n`-bit words. A gate picks three distinct wires and permutes their eight
patterns arbitrarily. If at least one wire is left idle, the gate is an even permutation
of all `2^n` words, and so is any circuit of such gates.
-/

namespace Lop3

/-- A self-map of `n`-bit words, as a self-map of `Fin (2^n)`. -/
def onFin {n : Nat} (g : BitVec n → BitVec n) (i : Fin (2 ^ n)) : Fin (2 ^ n) :=
  (g (BitVec.ofFin i)).toFin

/-- `true` when `g` is an odd permutation of the `2^n` words. -/
def wordParity {n : Nat} (g : BitVec n → BitVec n) : Bool := parity (onFin g)

theorem onFin_inj {n : Nat} {g : BitVec n → BitVec n} (hg : Inj g) : Inj (onFin g) := by
  intro x y h
  have h1 : g (BitVec.ofFin x) = g (BitVec.ofFin y) := BitVec.toFin_inj.mp h
  exact congrArg BitVec.toFin (hg _ _ h1)

theorem wordParity_comp {n : Nat} (g h : BitVec n → BitVec n) (hg : Inj g) (hh : Inj h) :
    wordParity (fun x => g (h x)) = (wordParity g ^^ wordParity h) :=
  parity_comp (onFin g) (onFin h) (onFin_inj hg) (onFin_inj hh)

/-! ### The duplication argument -/

/-- Suppose `g` keeps the bit `b`, and commutes with an involution `X` that flips `b`.
Then `g` is two copies of one permutation, one on each side of `b`, so it is even. -/
theorem even_of_duplicated {n : Nat} (g X : BitVec n → BitVec n) (b : BitVec n → Bool)
    (hg : Inj g) (hXX : ∀ x, X (X x) = x) (hbX : ∀ x, b (X x) = !b x)
    (hbg : ∀ x, b (g x) = b x) (hcomm : ∀ x, g (X x) = X (g x)) :
    wordParity g = false := by
  have hX : Inj X := fun x y h => by rw [← hXX x, h, hXX]
  let half : Bool → BitVec n → BitVec n := fun c x => if b x = c then g x else x
  have hhalf : ∀ c, Inj (half c) := by
    intro c x y h
    have h' : (if b x = c then g x else x) = (if b y = c then g y else y) := h
    by_cases hx : b x = c <;> by_cases hy : b y = c
    · rw [ite_eq_left hx, ite_eq_left hy] at h'; exact hg _ _ h'
    · rw [ite_eq_left hx, ite_eq_right hy] at h'
      exact absurd (by rw [← h', hbg, hx]) hy
    · rw [ite_eq_right hx, ite_eq_left hy] at h'
      exact absurd (by rw [h', hbg, hy]) hx
    · rw [ite_eq_right hx, ite_eq_right hy] at h'; exact h'
  have e1 : g = fun x => half true (half false x) := by
    funext x
    show g x = if b (if b x = false then g x else x) = true
      then g (if b x = false then g x else x) else (if b x = false then g x else x)
    cases hx : b x
    · simp [hbg, hx]
    · simp [hx]
  have e2 : half true = fun x => X (half false (X x)) := by
    funext x
    show (if b x = true then g x else x) = X (if b (X x) = false then g (X x) else X x)
    cases hx : b x
    · simp [hbX, hx, hXX]
    · simp [hbX, hx, hcomm, hXX]
  have p1 := wordParity_comp (half true) (half false) (hhalf _) (hhalf _)
  have p2 := wordParity_comp X (fun x => half false (X x)) hX
    fun x y h => hX _ _ (hhalf _ _ _ h)
  have p3 := wordParity_comp (half false) X (hhalf _) hX
  rw [← e1] at p1
  rw [← e2, p3] at p2
  rw [p1, p2]
  cases wordParity X <;> cases wordParity (half false) <;> rfl

/-! ### Gates on three wires -/

/-- Build an `n`-bit word from its bits. -/
def ofBits {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.iunfoldr (fun i (_ : Unit) => ((), f i)) ()).2

theorem getLsbD_ofBits {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (ofBits f).getLsbD i.val = f i :=
  BitVec.iunfoldr_getLsbD (fun _ => ()) i (fun _ => rfl)

theorem word_ext {n : Nat} {x y : BitVec n} (h : ∀ i : Fin n, x.getLsbD i.val = y.getLsbD i.val) :
    x = y := BitVec.eq_of_getLsbD_eq fun i hi => h ⟨i, hi⟩

/-- The three bits on the chosen wires. -/
def readWires {n : Nat} (w : Fin 3 → Fin n) (x : BitVec n) : BitVec 3 :=
  ofBits fun j => x.getLsbD (w j).val

/-- Apply `σ` to the bits on wires `w 0, w 1, w 2`; every other wire is untouched. -/
def gate {n : Nat} (w : Fin 3 → Fin n) (σ : BitVec 3 → BitVec 3) (x : BitVec n) : BitVec n :=
  ofBits fun i =>
    if i = w 0 then (σ (readWires w x)).getLsbD 0
    else if i = w 1 then (σ (readWires w x)).getLsbD 1
    else if i = w 2 then (σ (readWires w x)).getLsbD 2
    else x.getLsbD i.val

theorem gate_on {n : Nat} (w : Fin 3 → Fin n) (hw : Inj w) (σ : BitVec 3 → BitVec 3)
    (x : BitVec n) (j : Fin 3) :
    (gate w σ x).getLsbD (w j).val = (σ (readWires w x)).getLsbD j.val := by
  have h10 : w 1 ≠ w 0 := fun h => absurd (hw _ _ h) (by decide)
  have h20 : w 2 ≠ w 0 := fun h => absurd (hw _ _ h) (by decide)
  have h21 : w 2 ≠ w 1 := fun h => absurd (hw _ _ h) (by decide)
  rw [gate, getLsbD_ofBits]
  match j with
  | 0 => simp
  | 1 => simp [h10]
  | 2 => simp [h20, h21]

theorem gate_off {n : Nat} (w : Fin 3 → Fin n) (σ : BitVec 3 → BitVec 3) (x : BitVec n)
    (i : Fin n) (hi : ∀ j, w j ≠ i) : (gate w σ x).getLsbD i.val = x.getLsbD i.val := by
  rw [gate, getLsbD_ofBits, ite_eq_right (hi 0).symm, ite_eq_right (hi 1).symm, ite_eq_right (hi 2).symm]

theorem readWires_gate {n : Nat} (w : Fin 3 → Fin n) (hw : Inj w) (σ : BitVec 3 → BitVec 3)
    (x : BitVec n) : readWires w (gate w σ x) = σ (readWires w x) := by
  apply word_ext
  intro j
  rw [readWires, getLsbD_ofBits, gate_on w hw]

theorem gate_inj {n : Nat} (w : Fin 3 → Fin n) (hw : Inj w) (σ : BitVec 3 → BitVec 3)
    (hσ : Inj σ) : Inj (gate w σ) := by
  intro x y h
  have hr : readWires w x = readWires w y := by
    apply hσ
    rw [← readWires_gate w hw σ x, ← readWires_gate w hw σ y, h]
  apply word_ext
  intro i
  by_cases hi : ∃ j, w j = i
  · obtain ⟨j, rfl⟩ := hi
    have := congrArg (fun v => v.getLsbD j.val) hr
    simpa only [readWires, getLsbD_ofBits] using this
  · have hi' : ∀ j, w j ≠ i := fun j e => hi ⟨j, e⟩
    rw [← gate_off w σ x i hi', h, gate_off w σ y i hi']

/-- Flip wire `s`. -/
def flipWire {n : Nat} (s : Fin n) (x : BitVec n) : BitVec n :=
  ofBits fun i => if i = s then !x.getLsbD i.val else x.getLsbD i.val

theorem getLsbD_flipWire {n : Nat} (s : Fin n) (x : BitVec n) (i : Fin n) :
    (flipWire s x).getLsbD i.val = if i = s then !x.getLsbD i.val else x.getLsbD i.val := by
  rw [flipWire, getLsbD_ofBits]

/-- A gate with an idle wire `s` is even. -/
theorem gate_even_of_idle {n : Nat} (w : Fin 3 → Fin n) (hw : Inj w)
    (σ : BitVec 3 → BitVec 3) (hσ : Inj σ) (s : Fin n) (hs : ∀ j, w j ≠ s) :
    wordParity (gate w σ) = false := by
  refine even_of_duplicated (gate w σ) (flipWire s) (fun x => x.getLsbD s.val)
    (gate_inj w hw σ hσ) ?_ ?_ ?_ ?_
  · intro x
    apply word_ext
    intro i
    rw [getLsbD_flipWire, getLsbD_flipWire]
    split <;> simp
  · intro x
    show (flipWire s x).getLsbD s.val = _
    rw [getLsbD_flipWire, ite_eq_left rfl]
  · intro x; exact gate_off w σ x s hs
  · intro x
    have hr : readWires w (flipWire s x) = readWires w x := by
      apply word_ext
      intro j
      rw [readWires, readWires, getLsbD_ofBits, getLsbD_ofBits, getLsbD_flipWire,
        ite_eq_right (hs j)]
    apply word_ext
    intro i
    rw [getLsbD_flipWire]
    by_cases hi : ∃ j, w j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [ite_eq_right (hs j), gate_on w hw, gate_on w hw, hr]
    · have hi' : ∀ j, w j ≠ i := fun j e => hi ⟨j, e⟩
      rw [gate_off w σ _ i hi', gate_off w σ _ i hi', getLsbD_flipWire]

/-- Three wires cannot cover four or more. -/
theorem exists_idle {n : Nat} (hn : 4 ≤ n) (w : Fin 3 → Fin n) : ∃ s, ∀ j, w j ≠ s := by
  have key : ∃ k, k < 4 ∧ (w 0).val ≠ k ∧ (w 1).val ≠ k ∧ (w 2).val ≠ k := by
    by_cases h0 : (w 0).val ≠ 0 ∧ (w 1).val ≠ 0 ∧ (w 2).val ≠ 0
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : (w 0).val ≠ 1 ∧ (w 1).val ≠ 1 ∧ (w 2).val ≠ 1
    · exact ⟨1, by omega, h1⟩
    by_cases h2 : (w 0).val ≠ 2 ∧ (w 1).val ≠ 2 ∧ (w 2).val ≠ 2
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, by omega, by omega, by omega⟩
  obtain ⟨k, hk, h0, h1, h2⟩ := key
  refine ⟨⟨k, by omega⟩, fun j e => ?_⟩
  have e' : (w j).val = k := congrArg Fin.val e
  match j with
  | 0 => exact h0 e'
  | 1 => exact h1 e'
  | 2 => exact h2 e'

/-- **Corollary 1b.** On `n ≥ 4` wires, every permutation of the patterns of any three
distinct wires is an even permutation of the `2^n` words. -/
theorem spectator_cancellation {n : Nat} (hn : 4 ≤ n) (w : Fin 3 → Fin n) (hw : Inj w)
    (σ : BitVec 3 → BitVec 3) (hσ : Inj σ) : wordParity (gate w σ) = false := by
  obtain ⟨s, hs⟩ := exists_idle hn w
  exact gate_even_of_idle w hw σ hσ s hs

/-! ### Circuits -/

/-- A reversible gate: three distinct wires and a permutation of their patterns. -/
structure Gate (n : Nat) where
  wires : Fin 3 → Fin n
  distinct : Inj wires
  perm : BitVec 3 → BitVec 3
  reversible : Inj perm

/-- Run a list of gates, last one first. -/
def run {n : Nat} : List (Gate n) → BitVec n → BitVec n
  | [], x => x
  | g :: l, x => gate g.wires g.perm (run l x)

theorem run_inj {n : Nat} (l : List (Gate n)) : Inj (run l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons g l ih => exact fun x y h => ih _ _ (gate_inj _ g.distinct _ g.reversible _ _ h)

/-- **The parity wall.** On `n ≥ 4` wires no circuit of three-wire reversible gates, of any
length, computes an odd permutation. -/
theorem parity_wall {n : Nat} (hn : 4 ≤ n) (l : List (Gate n)) : wordParity (run l) = false := by
  induction l with
  | nil => exact parity_id
  | cons g l ih =>
    have h := wordParity_comp (gate g.wires g.perm) (run l)
      (gate_inj _ g.distinct _ g.reversible) (run_inj l)
    have e : run (g :: l) = fun x => gate g.wires g.perm (run l x) := rfl
    rw [e, h, spectator_cancellation hn _ g.distinct _ g.reversible, ih]; rfl

/-! ### Corollary 1c: an odd permutation from two table lookups and one temporary wire -/

/-- One ordinary (non-reversible) lookup: output bit of table `f` on inputs `a b c`. -/
def lookup (f : Table) (a b c : Bool) : Bool :=
  f (Fin.ofNat 8 (4 * a.toNat + 2 * b.toNat + c.toNat))

/-- Table 0x80: AND of three bits. -/
def and3 : Table := tbl 0x80

/-- Table 0x66: XOR of the last two inputs, ignoring the first. -/
def xorLast : Table := tbl 0x66

/-- Wires `a b c z` (most significant first) plus one temporary wire `t`:
first `t := a AND b AND c`, then `z := z XOR t`. Two lookups in total. -/
def twoLookups (v : BitVec 4) : BitVec 4 :=
  let a := v.getLsbD 3
  let b := v.getLsbD 2
  let c := v.getLsbD 1
  let z := v.getLsbD 0
  let t := lookup and3 a b c
  BitVec.ofNat 4 (8 * a.toNat + 4 * b.toNat + 2 * c.toNat + (lookup xorLast false z t).toNat)

/-- **Corollary 1c.** The two-lookup circuit swaps the words 14 and 15 and fixes the rest. -/
theorem twoLookups_eq_swap : ∀ i : Fin 16, onFin twoLookups i = swap 14 15 i := by
  decide +kernel

theorem twoLookups_odd : wordParity twoLookups = true := by
  have h : onFin twoLookups = swap (14 : Fin 16) 15 := funext twoLookups_eq_swap
  rw [wordParity, h]
  exact parity_swap _ _ (by decide)

/-- It is the lift of the AND table. -/
theorem twoLookups_eq_lift : ∀ i : Fin 16, onFin twoLookups i = lift and3 i := by
  decide +kernel

/-- So no circuit of reversible three-wire gates on the same four wires computes it. -/
theorem twoLookups_not_reversible_circuit (l : List (Gate 4)) : run l ≠ twoLookups := by
  intro h
  have h1 := parity_wall (Nat.le_refl 4) l
  rw [h, twoLookups_odd] at h1
  cases h1

/-- More generally, no such circuit computes the lift of any table with cubic coefficient 1. -/
theorem cubic_lift_not_reversible_circuit (f : Table) (hf : cubicCoeff f = true)
    (l : List (Gate 4)) : onFin (run l) ≠ lift f := by
  intro h
  have h1 : parity (onFin (run l)) = false := parity_wall (Nat.le_refl 4) l
  rw [h, parity_lift, hf] at h1
  cases h1

/-- Exchange the three-bit patterns 6 and 7. -/
def swap67 (x : BitVec 3) : BitVec 3 := if x = 6 then 7 else if x = 7 then 6 else x

theorem swap67_inj : Inj swap67 := by
  have h : ∀ x y : Fin 8, swap67 (BitVec.ofFin x) = swap67 (BitVec.ofFin y) → x = y := by
    decide +kernel
  exact fun x y e => congrArg BitVec.ofFin (h x.toFin y.toFin e)

/-- The hypothesis `4 ≤ n` is needed: with three wires and none idle, a gate can be odd. -/
theorem three_wires_can_be_odd : wordParity (gate (fun j : Fin 3 => j) swap67) = true := by
  decide +kernel

end Lop3
