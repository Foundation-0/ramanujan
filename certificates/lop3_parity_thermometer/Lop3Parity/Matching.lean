import Lop3Parity.Clebsch

/-!
# Cuts of the Clebsch graph coming from induced matchings
-/

namespace Lop3.Clebsch

/-- Two edges `a d` and `b c` with four distinct ends and no edge between them. -/
def inducedMatching (a d b c : Fin 16) : Bool :=
  adj a d && (adj b c && (a != b && a != c && d != b && d != c &&
    !adj a b && !adj a c && !adj d b && !adj d c))

/-- The cut of an induced matching: -1 on words adjacent to exactly two of the four ends. -/
def matchingCut (a d b c x : Fin 16) : Int :=
  if (adj x a).toNat + (adj x d).toNat + (adj x b).toNat + (adj x c).toNat == 2 then -1 else 1

/-- **Every induced-matching cut is a character up to a global sign**, always one of the five
with eigenvalue -3. So every such cut has the best price, `1/32`. -/
theorem inducedMatching_cut : ∀ a d b c : Fin 16, inducedMatching a d b c = true →
    ∃ m, eigenvalue m = -3 ∧
      ((∀ x, matchingCut a d b c x = chi m x) ∨ (∀ x, matchingCut a d b c x = -chi m x)) := by
  decide +kernel

theorem uncut_neg (v : Fin 16 → Int) : uncut (fun x => -v x) = uncut v := by
  have h : ∀ a b : Int, (-a == -b) = (a == b) := by
    intro a b
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  simp only [uncut, h]

theorem inducedMatching_price (a d b c : Fin 16) (h : inducedMatching a d b c = true) :
    32 * uncut (matchingCut a d b c) = 256 := by
  obtain ⟨m, hm, hv | hv⟩ := inducedMatching_cut a d b c h
  · rw [funext hv]; exact cut_prices.1 m hm
  · rw [funext hv, uncut_neg]; exact cut_prices.1 m hm

/-- Induced matchings exist, so the two statements above are not vacuous. -/
theorem inducedMatching_exists : ∃ a d b c, inducedMatching a d b c = true := by
  decide +kernel

end Lop3.Clebsch
