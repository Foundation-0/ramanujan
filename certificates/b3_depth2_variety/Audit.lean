import Lean
import B3Variety

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def isB3VarietyDecl (n : Name) : Bool :=
  n.getRoot == `B3Variety ||
  (n.components.contains `B3Variety)

def auditMain : MetaM Unit := do
  let env ← getEnv
  let entries : List (Name × ConstantInfo) :=
    env.constants.fold (init := []) fun acc n info =>
      if isB3VarietyDecl n then (n, info) :: acc else acc
  let mut totalDecls : Nat := 0
  let mut publicDecls : Nat := 0
  let mut theoremCount : Nat := 0
  let mut allUsedAxioms : List Name := []
  let mut bad : List (Name × List Name) := []
  for (n, info) in entries do
    totalDecls := totalDecls + 1
    if n.getRoot == `B3Variety then
      publicDecls := publicDecls + 1
    match info with
    | ConstantInfo.thmInfo _ =>
      if n.getRoot == `B3Variety then
        theoremCount := theoremCount + 1
      let axs ← Lean.collectAxioms n
      for ax in axs.toList do
        if !allUsedAxioms.contains ax then
          allUsedAxioms := ax :: allUsedAxioms
      let badAx := axs.toList.filter (fun ax => !allowedAxioms.contains ax)
      if !badAx.isEmpty then
        bad := (n, badAx) :: bad
    | ConstantInfo.defnInfo _ | ConstantInfo.opaqueInfo _ =>
      let axs ← Lean.collectAxioms n
      for ax in axs.toList do
        if !allUsedAxioms.contains ax then
          allUsedAxioms := ax :: allUsedAxioms
      let badAx := axs.toList.filter (fun ax => !allowedAxioms.contains ax)
      if !badAx.isEmpty then
        bad := (n, badAx) :: bad
    | ConstantInfo.axiomInfo _ =>
      bad := (n, [n]) :: bad
    | _ => pure ()
  IO.println s!"B3Variety public declarations audited: {publicDecls}"
  IO.println s!"B3Variety total declarations audited (incl. private/aux): {totalDecls}"
  IO.println s!"B3Variety public theorems audited: {theoremCount}"
  IO.println s!"Distinct axioms used across all B3Variety declarations: {allUsedAxioms}"
  if bad.isEmpty then
    IO.println "AXIOM AUDIT PASSED: only standard Lean axioms (propext, Classical.choice, Quot.sound); zero sorry, zero native_decide."
  else
    for (n, axs) in bad do
      IO.eprintln s!"FORBIDDEN AXIOM on {n}: {axs}"
    throwError s!"Axiom audit failed with {bad.length} forbidden entries."

#eval auditMain
