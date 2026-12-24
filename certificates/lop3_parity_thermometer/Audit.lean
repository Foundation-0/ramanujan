import Lean
import Lop3Parity

/-!
Axiom audit. Run with `lake env lean Audit.lean`.
It walks every declaration of the `Lop3` namespace and fails if any of them depends on
anything besides `propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut theorems := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    if (`Lop3).isPrefixOf name then
      if info matches .axiomInfo _ then throwError "axiom declared: {name}"
      let axs ← liftCoreM (collectAxioms name)
      for a in axs do
        unless allowed.contains a do throwError "{name} depends on {a}"
        used := used.insert a
      if (info matches .thmInfo _) && !name.isInternal then theorems := theorems + 1
  if theorems == 0 then throwError "nothing was audited"
  logInfo m!"audited {theorems} theorems, axioms used: {used.toList}"

#print axioms Lop3.parity_comp
#print axioms Lop3.parity_swapProduct
#print axioms Lop3.anf_unique
#print axioms Lop3.lop3_cubic_iff_odd_weight_iff_odd_lift
#print axioms Lop3.odd_even_split
#print axioms Lop3.spectator_cancellation
#print axioms Lop3.parity_wall
#print axioms Lop3.twoLookups_odd
#print axioms Lop3.cubic_lift_not_reversible_circuit
#print axioms Lop3.parseval
#print axioms Lop3.degree_census
#print axioms Lop3.affine_covering_radius_two_tight
#print axioms Lop3.spectrum_by_degree
#print axioms Lop3.thermometer_unique_affine_completion
#print axioms Lop3.one_channel_is_affine
#print axioms Lop3.two_channels_not_affine
#print axioms Lop3.even_completion_of_missing_word
#print axioms Lop3.Clebsch.clebsch_spectrum
#print axioms Lop3.Clebsch.cut_prices
#print axioms Lop3.Clebsch.inducedMatching_cut
