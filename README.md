# Euclidean Convex Obstruction

[![Lean build and axiom audit](https://github.com/BenFrohman/euclidean-convex-obstruction/actions/workflows/ci.yml/badge.svg)](https://github.com/BenFrohman/euclidean-convex-obstruction/actions/workflows/ci.yml)
[![Lean header](https://github.com/BenFrohman/euclidean-convex-obstruction/actions/workflows/lean-header.yml/badge.svg)](https://github.com/BenFrohman/euclidean-convex-obstruction/actions/workflows/lean-header.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-blue)](lean-toolchain)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39?logo=orcid&logoColor=white)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25224140-blue.svg)](https://doi.org/10.5281/zenodo.25224140)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25224140.svg)](https://doi.org/10.5281/zenodo.25224140)

Lean 4 / Mathlib formalization of an angle-budget obstruction for triangle tilings: a Euclidean vertex that carries all three angle types and at least four tiles is reflex, so no convex unfolding contains it, while a hyperbolic triangle with angles `(π/7, π/7, π/7)` escapes this obstruction. The statements are about vertex angle multiplicities, not about planar geometric embeddings; see "What is and is not proved" below for the exact scope.

Author: Benjamin Stanley Frohman (ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.

AI-assistance disclosure: this repository was prepared with AI assistance from Grok. Benjamin Stanley Frohman is the sole author. Grok is not an author or co-author.

## What is and is not proved

Everything below is checked by the Lean kernel with only the standard axioms `propext`, `Classical.choice`, `Quot.sound` (0 `sorry`). The scope of each statement is exactly what Lean states, no more:

* **`TileUnfolding T k` is not a geometric object.** It is a number of vertices together with a list of vertex angle multiplicities `(nα, nβ, nγ)`. The parameter `k` is a phantom parameter: it does not constrain the data. There is no planar embedding of triangles, no adjacency, no tiling, and no proof that any multiplicity list comes from a real unfolding.
* **`reflex_vertex_of_excess_multiplicity`** (`Basic.lean`): for a Euclidean base triangle, a vertex with `nα, nβ, nγ ≥ 1` and `nα + nβ + nγ ≥ 4` has angle sum strictly greater than `π`. Fully proved.
* **`no_convex_euclidean_packing`** (`MainTheorem.lean`): for a Euclidean triangle, two `TileUnfolding`s cannot both be convex if one of them has such a packing vertex. The existence of the packing vertex (`hPack`: all three angle types present and at least 4 tiles) is an **explicit hypothesis**. It is not derived from a tiling or from a packing of triangles.
* **`no_interior_vertex_in_euclidean_seven_unfolding`** (`Gassmann7.lean`): in the Euclidean case a `GlobalAngleBudget T 7` has zero interior vertices. The total tile-angle identity, the polygon angle-sum law `(V − 2)π`, and the 9-gon boundary condition (`k = 7 → num_vertices = 9`) are **fields of the structure `GlobalAngleBudget`**, taken as hypotheses. They are not derived from a geometric unfolding.
* **`hyperbolic_escape_exists_convex_unfolding`** (`HyperbolicEscape.lean`): for the hyperbolic `(π/7, π/7, π/7)` triangle, a `TileUnfolding` is convex provided every vertex has at most 7 tiles. The per-vertex bound `≤ 7` (`hBound`) is an **explicit hypothesis**. `metric_dichotomy_witness` is a concrete numeric check on the single vertex `(2, 1, 1)`: reflex in every Euclidean triangle and strictly convex in the hyperbolic one.
* **Standalone lemmas, not wired into `MainTheorem.lean`.** `Gassmann7.lean` defines `SchreierUnfolding` and the concrete permutations `bcds_H1` and `bcds_H2` on `Fin 7` with their involution proofs; `PlanarEmbedding.lean` proves that block reflection matrices square to the identity (`reflection2x2_sq`, `liftBlockReflection_sq`, `blockReflectionMatrix_sq`). These are verified algebraic and combinatorial lemmas. No theorem connects them to `TileUnfolding`, `GlobalAngleBudget`, or the main theorem.

Not claimed: a classification of convex tilings, a geometric proof that unfoldings of seven triangles have a 9-gon boundary, or any statement about actual planar tilings.

## Build and verify

Lean toolchain: `leanprover/lean4:v4.37.0-rc2` (pinned in `lean-toolchain`; the CI builds with exactly this version).

```bash
git clone https://github.com/BenFrohman/euclidean-convex-obstruction && cd euclidean-convex-obstruction
lake exe cache get
lake build
lake env lean VerifyAxioms.lean   # [PASS] per theorem, then [SUMMARY]
lake env lean PrintAxioms.lean    # explicit #print axioms lines
lake env leanchecker EuclideanConvexObstruction.MainTheorem   # kernel replay of a module
```

All audited theorems print `[PASS]`. `VerifyAxioms.lean` enumerates every theorem in the library (no hand-kept list), and `PrintAxioms.lean` prints the explicit `#print axioms` lines, which `scripts/check_print_axioms.py` cross-checks against the `VerifyAxioms` output.

## Continuous integration

The workflow `Lean build and axiom audit` builds with the pinned toolchain, runs `VerifyAxioms.lean`, `PrintAxioms.lean` and the banned-keyword check (`sorry`, `admit`, `native_decide`, `axiom` declarations), replays every project module with the Lean kernel checker `leanchecker` (distributed with the toolchain), and uploads the artifact `lean-verification-bundle-<commit>` containing `lake-build.log`, `verify-axioms.log`, `print-axioms.log`, `banned-keywords.log`, `leanchecker.log`, `lake-manifest.json`, `lake-manifest.sha256`, and `kernel-certificate.{txt,json}`. The certificate is generated from the logs of the run, not written by hand.

## Structure

- `EuclideanConvexObstruction/Basic.lean` — base triangle, vertex multiplicities, `TileUnfolding`, reflex vertex lemma
- `EuclideanConvexObstruction/Gassmann7.lean` — `GlobalAngleBudget`, Schreier unfoldings, BCDS H1/H2
- `EuclideanConvexObstruction/HyperbolicEscape.lean` — hyperbolic (π/7, π/7, π/7) escape
- `EuclideanConvexObstruction/PlanarEmbedding.lean` — block reflections
- `EuclideanConvexObstruction/MainTheorem.lean` — `no_convex_euclidean_packing` and `metric_dichotomy_witness`

Headers follow the standard Frohman copyright block on line 1.

## License

Apache-2.0 (see `LICENSE` and `NOTICE`). Copyright (c) 2026 Benjamin Stanley Frohman.

The paper is licensed CC BY 4.0 (see `paper/LICENSE`; the paper source is `paper/euclidean-convex-obstruction-preprint.tex`).

## Cite

**Cite this version:** Benjamin Stanley Frohman, *Angle-Budget Obstructions for Triangle Unfoldings: A Kernel-Certified Lean 4 Formalization of a Euclidean Reflex-Vertex Lemma, a Seven-Tile Interior-Vertex Count and a Hyperbolic (π/7,π/7,π/7) Escape*, Zenodo, 15 December 2026, DOI [10.5281/zenodo.25224140](https://doi.org/10.5281/zenodo.25224140). Concept DOI (all versions): [10.5281/zenodo.25224139](https://doi.org/10.5281/zenodo.25224139). Source: https://github.com/BenFrohman/euclidean-convex-obstruction, archived commit `8cf12f1` (also cite the exact commit you use). See [CITATION.cff](CITATION.cff).

## Archival note

This work is published on Zenodo at [https://zenodo.org/records/25224140](https://zenodo.org/records/25224140) (version DOI [10.5281/zenodo.25224140](https://doi.org/10.5281/zenodo.25224140), concept DOI [10.5281/zenodo.25224139](https://doi.org/10.5281/zenodo.25224139)), published 15 December 2026. The deposited source archive `euclidean-convex-obstruction-8cf12f1-src.tar.gz` is a git archive of commit `8cf12f1` (the merge of pull request #5), together with the paper, the CI logs and the Lean verification bundle of that commit.

The paper and `truth-gate.lock.json` cite commit `7afcd9c`. The library Lean sources (`EuclideanConvexObstruction.lean` and `EuclideanConvexObstruction/*.lean`), `VerifyAxioms.lean`, `PrintAxioms.lean`, `lake-manifest.json` and `lean-toolchain` are byte-identical at `7afcd9c` and `8cf12f1`; the commits in between add the Truth Gate files, its workflow and the paper source, and register the `TruthGate` library in `lakefile.toml`.

## Truth Gate

The paper's principal statements are locked by an independent transcription in `TruthGate/Semantics.lean` and `truth-gate.lock.json`; see [TRUTH_GATE.md](TRUTH_GATE.md). The seven-tile statement is circular as built (V = 9 is equivalent to I = 0 given the angle identities) and no inhabitant of `GlobalAngleBudget T 7` is constructed; the paper says so. The paper source is `paper/euclidean-convex-obstruction-preprint.tex` (CC BY 4.0).
