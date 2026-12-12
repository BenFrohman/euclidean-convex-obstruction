# Euclidean Convex Obstruction

Kernel-verified Lean 4 formalization of the Euclidean convex obstruction for triangle tilings and the hyperbolic escape.

## Build

```bash
lake build
lake env lean VerifyAxioms.lean
```

All audited theorems should print `[PASS]`.

## Structure

- `EuclideanConvexObstruction/Basic.lean` — base triangle, multiplicities, reflex vertex
- `EuclideanConvexObstruction/Gassmann7.lean` — Schreier unfoldings, BCDS H1/H2
- `EuclideanConvexObstruction/HyperbolicEscape.lean` — hyperbolic 7-triangle escape
- `EuclideanConvexObstruction/PlanarEmbedding.lean` — block reflections
- `EuclideanConvexObstruction/MainTheorem.lean` — no convex Euclidean packing + metric dichotomy

Headers follow the standard Frohman copyright block on line 1.
