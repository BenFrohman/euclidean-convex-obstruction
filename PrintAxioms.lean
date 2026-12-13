/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import EuclideanConvexObstruction

/-!
# Explicit `#print axioms` double-check

An independent second audit next to `VerifyAxioms.lean`: it names every public theorem of
`ConvexObstruction` explicitly and asks Lean to print the axioms it depends on. CI
(`scripts/check_print_axioms.py`) requires each printed line to be either
"does not depend on any axioms" or a subset of `propext`, `Classical.choice`,
`Quot.sound`, and requires this list to match the theorems enumerated by `VerifyAxioms.lean`.

Run with: `lake env lean PrintAxioms.lean`
-/

#print axioms ConvexObstruction.bcds_H1_block14_involutions
#print axioms ConvexObstruction.bcds_H1_corner_order
#print axioms ConvexObstruction.bcds_H2_block14_involutions
#print axioms ConvexObstruction.bcds_non_conjugate_corner_cycles
#print axioms ConvexObstruction.blockReflection12x12_sq
#print axioms ConvexObstruction.blockReflection14x14_sq
#print axioms ConvexObstruction.blockReflection8x8_sq
#print axioms ConvexObstruction.blockReflectionMatrix_sq
#print axioms ConvexObstruction.hyperbolicSevenTriangle_isHyperbolic
#print axioms ConvexObstruction.hyperbolic_escape_exists_convex_unfolding
#print axioms ConvexObstruction.hyperbolic_vertex_convex_of_le_seven
#print axioms ConvexObstruction.liftBlockReflection_sq
#print axioms ConvexObstruction.metric_dichotomy_witness
#print axioms ConvexObstruction.no_convex_euclidean_packing
#print axioms ConvexObstruction.no_interior_vertex_in_euclidean_seven_unfolding
#print axioms ConvexObstruction.reflection2x2_det
#print axioms ConvexObstruction.reflection2x2_sq
#print axioms ConvexObstruction.reflex_vertex_of_excess_multiplicity
#print axioms ConvexObstruction.reindex_mul_reindex
#print axioms ConvexObstruction.reindex_one_eq_one
#print axioms ConvexObstruction.witnessPackingVertex_hyperbolic_strictly_convex
