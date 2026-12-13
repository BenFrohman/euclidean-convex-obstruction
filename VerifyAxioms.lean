/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import EuclideanConvexObstruction
import Lean.Util.CollectAxioms

open Lean Elab Command

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let targets := [
    ``ConvexObstruction.reflex_vertex_of_excess_multiplicity,
    ``ConvexObstruction.no_convex_euclidean_packing,
    ``ConvexObstruction.metric_dichotomy_witness,
    ``ConvexObstruction.no_interior_vertex_in_euclidean_seven_unfolding,
    ``ConvexObstruction.bcds_H1_corner_order,
    ``ConvexObstruction.bcds_non_conjugate_corner_cycles,
    ``ConvexObstruction.hyperbolicSevenTriangle_isHyperbolic,
    ``ConvexObstruction.hyperbolic_vertex_convex_of_le_seven,
    ``ConvexObstruction.hyperbolic_escape_exists_convex_unfolding,
    ``ConvexObstruction.witnessPackingVertex_hyperbolic_strictly_convex,
    ``ConvexObstruction.reflection2x2_sq,
    ``ConvexObstruction.reflection2x2_det,
    ``ConvexObstruction.liftBlockReflection_sq,
    ``ConvexObstruction.blockReflection8x8_sq,
    ``ConvexObstruction.blockReflection12x12_sq,
    ``ConvexObstruction.blockReflection14x14_sq,
    ``ConvexObstruction.bcds_H1_block14_involutions,
    ``ConvexObstruction.bcds_H2_block14_involutions
  ]
  for decl in targets do
    let axioms ← collectAxioms decl
    for ax in axioms do
      if ax ∉ allowedAxioms then
        throwError "AUDIT FAILED: '{decl}' depends on disallowed axiom '{ax}'"
    IO.println s!"[PASS] {decl} -> axioms: {axioms.toList}"
