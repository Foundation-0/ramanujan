import Lop3Parity.Walsh

/-!
# Thermometer codes: four legal words, one affine completion

Three ordered thresholds of one reading can only produce `000, 001, 011, 111`.
-/

namespace Lop3

/-- The legal words `000, 001, 011, 111`. -/
def chain : Fin 4 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7

/-- The legal words are the ones that never drop from 1 to 0 when read left to right. -/
theorem chain_iff_ordered : ∀ x : Fin 8, (∃ i, chain i = x) ↔
    ((x1 x = true → x2 x = true) ∧ (x2 x = true → x3 x = true)) := by
  decide +kernel

/-- **Theorem 3.** Any choice of outputs on the four legal words extends to exactly one
affine table. -/
theorem thermometer_unique_affine_completion (g : Fin 4 → Bool) :
    ∃ c0 c1 c2 c3, (∀ i, affine c0 c1 c2 c3 (chain i) = g i) ∧
      ∀ d0 d1 d2 d3, (∀ i, affine d0 d1 d2 d3 (chain i) = g i) →
        d0 = c0 ∧ d1 = c1 ∧ d2 = c2 ∧ d3 = c3 := by
  have a : ∀ c0 c1 c2 c3 : Bool,
      affine c0 c1 c2 c3 (chain 0) = c0 ∧
      affine c0 c1 c2 c3 (chain 1) = (c0 ^^ c3) ∧
      affine c0 c1 c2 c3 (chain 2) = (c0 ^^ c2 ^^ c3) ∧
      affine c0 c1 c2 c3 (chain 3) = (c0 ^^ c1 ^^ c2 ^^ c3) := by decide +kernel
  refine ⟨g 0, g 2 ^^ g 3, g 1 ^^ g 2, g 0 ^^ g 1, ?_, ?_⟩
  · intro i
    obtain ⟨h0, h1, h2, h3⟩ := a (g 0) (g 2 ^^ g 3) (g 1 ^^ g 2) (g 0 ^^ g 1)
    match i with
    | 0 => exact h0
    | 1 => rw [h1]; cases g 0 <;> cases g 1 <;> rfl
    | 2 => rw [h2]; cases g 0 <;> cases g 1 <;> cases g 2 <;> rfl
    | 3 => rw [h3]; cases g 0 <;> cases g 1 <;> cases g 2 <;> cases g 3 <;> rfl
  · intro d0 d1 d2 d3 h
    obtain ⟨h0, h1, h2, h3⟩ := a d0 d1 d2 d3
    rw [← h 0, ← h 1, ← h 2, ← h 3, h0, h1, h2, h3]
    cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

/-- Affine tables have degree at most 1, cubic coefficient 0, and an even lift. -/
theorem affine_even (c0 c1 c2 c3 : Bool) :
    degree (affine c0 c1 c2 c3) ≤ 1 ∧ cubicCoeff (affine c0 c1 c2 c3) = false ∧
    parity (lift (affine c0 c1 c2 c3)) = false := by
  have h : ∀ c0 c1 c2 c3 : Bool, cubicCoeff (affine c0 c1 c2 c3) = false := by decide +kernel
  exact ⟨(degree_le_one_iff _).mpr ⟨_, _, _, _, rfl⟩, h .., by rw [parity_lift, h]⟩

/-- **One channel is always affine.** On the legal words of one thermometer channel, every
table, whatever its degree, agrees with an affine table whose lift is even. -/
theorem one_channel_is_affine (f : Table) :
    ∃ a : Table, (∀ i, a (chain i) = f (chain i)) ∧ degree a ≤ 1 ∧ parity (lift a) = false := by
  obtain ⟨c0, c1, c2, c3, h, _⟩ := thermometer_unique_affine_completion fun i => f (chain i)
  exact ⟨affine c0 c1 c2 c3, h, (affine_even ..).1, (affine_even ..).2.2⟩

/-! ### Mixing channels -/

/-- Two thresholds of one channel on `x1 x2`, one threshold of another channel on `x3`:
the pair `x1 x2` is ordered and `x3` is free. Six of the eight words are legal. -/
def twoChannelLegal (x : Fin 8) : Bool := !x1 x || x2 x

theorem twoChannelLegal_count : (List.finRange 8).countP twoChannelLegal = 6 := by
  decide +kernel

/-- **Two channels already need degree 2.** `x2 AND x3` agrees with no affine table on the
legal words of the two-channel layout. -/
theorem two_channels_not_affine :
    ∃ f : Table, degree f = 2 ∧ ∀ c0 c1 c2 c3,
      ∃ x, twoChannelLegal x = true ∧ affine c0 c1 c2 c3 x ≠ f x :=
  ⟨evalPoly fun s => s == 3, by decide +kernel⟩

/-- Change the output of `f` at the single word `m`. -/
def flipAt (m : Fin 8) (f : Table) : Table := fun x => if x = m then !f x else f x

/-- **One illegal word is enough to avoid cubics.** If some word `m` never occurs, every table
agrees off `m` with a table of cubic coefficient 0, whose lift is therefore even. -/
theorem even_completion_of_missing_word (m : Fin 8) (f : Table) :
    ∃ a : Table, (∀ x, x ≠ m → a x = f x) ∧ cubicCoeff a = false ∧ parity (lift a) = false := by
  have h : ∀ m : Fin 8, ∀ t : Fin 256,
      cubicCoeff (flipAt m (tbl t)) = !cubicCoeff (tbl t) := by decide +kernel
  have h' : cubicCoeff (flipAt m f) = !cubicCoeff f :=
    forall_table (P := fun f => cubicCoeff (flipAt m f) = !cubicCoeff f) (h m) f
  cases hf : cubicCoeff f
  · exact ⟨f, fun _ _ => rfl, hf, by rw [parity_lift, hf]⟩
  · refine ⟨flipAt m f, fun x hx => ?_, by rw [h', hf]; rfl, by rw [parity_lift, h', hf]; rfl⟩
    show (if x = m then !f x else f x) = f x
    rw [ite_eq_right hx]

end Lop3
