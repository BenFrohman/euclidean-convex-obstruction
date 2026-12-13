/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import EuclideanConvexObstruction
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Enumerates every theorem written in the `EuclideanConvexObstruction` source files (no hand-kept
list, so no theorem can be skipped; compiler-generated structure lemmas and structure-field
projections are omitted), checks that each depends only on the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (in particular no `sorryAx`), and prints one
`[PASS]` line per theorem. Any other axiom aborts the audit with an error.

Run with: `lake env lean VerifyAxioms.lean`
-/

open Lean Elab Command

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut targets : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if n.isInternalDetail then continue
      -- skip compiler-generated structure lemmas and structure-field projections
      if env.isProjectionFn n then continue
      if let .str _ last := n then
        if ["inj", "injEq", "sizeOf_spec", "congr_simp"].contains last then continue
      match env.getModuleIdxFor? n with
      | some idx =>
        let modName := env.header.moduleNames[idx.toNat]!
        if (`EuclideanConvexObstruction).isPrefixOf modName then
          targets := targets.push n
      | none => pure ()
  let sorted := targets.qsort (fun a b => a.toString < b.toString)
  if sorted.isEmpty then
    throwError "AUDIT FAILED: no theorems found in EuclideanConvexObstruction"
  for decl in sorted do
    let axioms ← collectAxioms decl
    for ax in axioms do
      if ax ∉ allowedAxioms then
        throwError "AUDIT FAILED: '{decl}' depends on disallowed axiom '{ax}'"
    IO.println s!"[PASS] {decl} -> axioms: {axioms.toList}"
  IO.println s!"[SUMMARY] {sorted.size} theorems audited; all depend only on propext, Classical.choice, Quot.sound"
