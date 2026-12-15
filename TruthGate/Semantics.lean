/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import EuclideanConvexObstruction

/-!
# Truth Gate: the semantics lock for paper/euclidean-convex-obstruction-preprint.tex

Each lock entry <id> has paper_claim_<id>, an independent transcription written with the paper's quoted
structure declarations (BaseTriangle, VertexMultiplicity, TileUnfolding, GlobalAngleBudget) as vocabulary, but with every
derived predicate written out: the Euclidean and hyperbolic conditions are angle sums against pi, the angle of a vertex is
the multiplicity-weighted sum of the triangle angles, convexity is the angle bound at every vertex, and the hyperbolic
(pi/7, pi/7, pi/7) triangle is described by its three angles. It never refers to IsEuclidean, IsHyperbolic, IsConvex,
angle, hyperbolicSevenTriangle or witnessPackingVertex. Its doc comment carries the verbatim quote, the paper path and its
sha256. formal_claim_<id> is the type of the Lean theorem; intended_correspondence_<id> is proved in both directions
(never Iff.rfl); the public theorem <id>_locked is obtained only as (intended_correspondence_<id>).mp of the Lean theorem.

Scope (7 entries): the Euclidean reflex-vertex lemma, non-convexity under a packing vertex, the seven-tile angle budget,
and the hyperbolic (pi/7, pi/7, pi/7) escape with the one-vertex dichotomy. The standalone involution and block-reflection
lemmas are certified by CI but not locked here.

HONESTY NOTE (entry seven): no_interior_vertex_in_euclidean_seven_unfolding is circular as built. Given the two angle
identities of GlobalAngleBudget, its boundary_is_nine_gon field (V = 9) is equivalent to the conclusion I = 0, since
V + 2 I = 9. Both sides of the lock keep all three fields explicit, no inhabitant of GlobalAngleBudget T 7 is constructed,
and the non-vacuity of the hypotheses is not certified by this build. The paper says so plainly.

Approval: all entries are approved under the standing rule of 2026-12-15 (recorded in truth-gate.lock.json, field
approval), after checking the paper against the proven Lean statements.
-/

namespace ConvexObstructionTruthGate

open ConvexObstruction

-- BEGIN PAPER TRANSCRIPTION

/-- Reflex-vertex lemma for a Euclidean base triangle.
@paper: paper/euclidean-convex-obstruction-preprint.tex
@sha256: 2f8d2e199cd3e0925eeeb0a1876ef6e005c63d0f269b00fe5d7b5eae2161745d
@quote: "if the base triangle is Euclidean (\lean{hEuc}) and a vertex has all three angle types present and at least four tiles (\lean{hPack}), then its angle sum is strictly greater than $\pi$." -/
def paper_claim_reflex : Prop :=
  ∀ (T : BaseTriangle), T.α + T.β + T.γ = Real.pi →
    ∀ (v : VertexMultiplicity), (1 ≤ (v).nα ∧ 1 ≤ (v).nβ ∧ 1 ≤ (v).nγ ∧ 4 ≤ (v).nα + (v).nβ + (v).nγ) →
      Real.pi < ((v).nα : ℝ) * T.α + ((v).nβ : ℝ) * T.β + ((v).nγ : ℝ) * T.γ

/-- Non-convexity under a packing vertex (Euclidean base triangle).
@paper: paper/euclidean-convex-obstruction-preprint.tex
@sha256: 2f8d2e199cd3e0925eeeb0a1876ef6e005c63d0f269b00fe5d7b5eae2161745d
@quote: "for a Euclidean base triangle, if \emph{one of} two unfoldings contains a vertex with all three angle types and at least four tiles (the hypothesis \lean{hPack}), then the two unfoldings are not both convex." -/
def paper_claim_packing : Prop :=
  ∀ (T : BaseTriangle), T.α + T.β + T.γ = Real.pi →
    ∀ (k : ℕ) (Ω₁ Ω₂ : TileUnfolding T k),
      ((∃ v : Fin Ω₁.num_vertices, 1 ≤ (Ω₁.vertices v).nα ∧ 1 ≤ (Ω₁.vertices v).nβ ∧ 1 ≤ (Ω₁.vertices v).nγ ∧ 4 ≤ (Ω₁.vertices v).nα + (Ω₁.vertices v).nβ + (Ω₁.vertices v).nγ) ∨
        (∃ v : Fin Ω₂.num_vertices, 1 ≤ (Ω₂.vertices v).nα ∧ 1 ≤ (Ω₂.vertices v).nβ ∧ 1 ≤ (Ω₂.vertices v).nγ ∧ 4 ≤ (Ω₂.vertices v).nα + (Ω₂.vertices v).nβ + (Ω₂.vertices v).nγ)) →
      ¬ ((∀ v : Fin Ω₁.num_vertices, ((Ω₁.vertices v).nα : ℝ) * T.α + ((Ω₁.vertices v).nβ : ℝ) * T.β + ((Ω₁.vertices v).nγ : ℝ) * T.γ ≤ Real.pi) ∧
          (∀ v : Fin Ω₂.num_vertices, ((Ω₂.vertices v).nα : ℝ) * T.α + ((Ω₂.vertices v).nβ : ℝ) * T.β + ((Ω₂.vertices v).nγ : ℝ) * T.γ ≤ Real.pi))

/-- Seven-tile angle budget: no interior vertex. Circular as built (see the paper, Precise reading of this result).
@paper: paper/euclidean-convex-obstruction-preprint.tex
@sha256: 2f8d2e199cd3e0925eeeb0a1876ef6e005c63d0f269b00fe5d7b5eae2161745d
@quote: "In words: for a Euclidean base triangle and any \lean{GlobalAngleBudget T 7}, the number of interior vertices is zero."
@quote: "the theorem should be read as exactly that: it carries no information about the geometry of seven-triangle unfoldings beyond the three hypotheses." -/
def paper_claim_seven : Prop :=
  ∀ (T : BaseTriangle), T.α + T.β + T.γ = Real.pi →
    ∀ (B : GlobalAngleBudget T 7), B.interior_vertices = 0

/-- The (pi/7, pi/7, pi/7) triangle is hyperbolic: its angle sum is below pi.
@paper: paper/euclidean-convex-obstruction-preprint.tex
@sha256: 2f8d2e199cd3e0925eeeb0a1876ef6e005c63d0f269b00fe5d7b5eae2161745d
@quote: "That is, $\pi/7+\pi/7+\pi/7=3\pi/7<\pi$." -/
def paper_claim_hyp_triangle : Prop :=
  ∀ (T : BaseTriangle), T.α = Real.pi / 7 → T.β = Real.pi / 7 → T.γ = Real.pi / 7 → T.α + T.β + T.γ < Real.pi

/-- In the (pi/7, pi/7, pi/7) triangle a vertex with at most 7 tiles has angle at most pi.
@paper: paper/euclidean-convex-obstruction-preprint.tex
@sha256: 2f8d2e199cd3e0925eeeb0a1876ef6e005c63d0f269b00fe5d7b5eae2161745d
@quote: "the angle sum of a vertex with multiplicity at most $7$ is at most $7\cdot\pi/7=\pi$." -/
def paper_claim_hyp_vertex : Prop :=
  ∀ (T : BaseTriangle), T.α = Real.pi / 7 → T.β = Real.pi / 7 → T.γ = Real.pi / 7 →
    ∀ (v : VertexMultiplicity), v.nα + v.nβ + v.nγ ≤ 7 → ((v).nα : ℝ) * T.α + ((v).nβ : ℝ) * T.β + ((v).nγ : ℝ) * T.γ ≤ Real.pi

/-- Hyperbolic escape: a unfolding of the (pi/7, pi/7, pi/7) triangle with every vertex of multiplicity at most 7 is convex (universal implication).
@paper: paper/euclidean-convex-obstruction-preprint.tex
@sha256: 2f8d2e199cd3e0925eeeb0a1876ef6e005c63d0f269b00fe5d7b5eae2161745d
@quote: "for any \lean{TileUnfolding} of the hyperbolic seven-triangle, if every vertex has total multiplicity at most $7$ (the explicit hypothesis \lean{hBound}), then the unfolding is convex." -/
def paper_claim_hyp_escape : Prop :=
  ∀ (T : BaseTriangle), T.α = Real.pi / 7 → T.β = Real.pi / 7 → T.γ = Real.pi / 7 →
    ∀ (Ω : TileUnfolding T 7), (∀ v : Fin Ω.num_vertices, (Ω.vertices v).nα + (Ω.vertices v).nβ + (Ω.vertices v).nγ ≤ 7) →
      ∀ v : Fin Ω.num_vertices, ((Ω.vertices v).nα : ℝ) * T.α + ((Ω.vertices v).nβ : ℝ) * T.β + ((Ω.vertices v).nγ : ℝ) * T.γ ≤ Real.pi

/-- One-vertex metric dichotomy for multiplicities (2,1,1).
@paper: paper/euclidean-convex-obstruction-preprint.tex
@sha256: 2f8d2e199cd3e0925eeeb0a1876ef6e005c63d0f269b00fe5d7b5eae2161745d
@quote: "the single vertex with multiplicities $(2,1,1)$ is reflex (angle strictly greater than $\pi$) in \emph{every} Euclidean base triangle, and has angle $4\pi/7<\pi$ in the hyperbolic $(\pi/7,\pi/7,\pi/7)$ triangle." -/
def paper_claim_dichotomy : Prop :=
  (∀ (T : BaseTriangle), T.α + T.β + T.γ = Real.pi → Real.pi < 2 * T.α + 1 * T.β + 1 * T.γ) ∧
    (∀ (T : BaseTriangle), T.α = Real.pi / 7 → T.β = Real.pi / 7 → T.γ = Real.pi / 7 → 2 * T.α + 1 * T.β + 1 * T.γ < Real.pi)

-- END PAPER TRANSCRIPTION


/-- Statement of the Lean theorem `ConvexObstruction.reflex_vertex_of_excess_multiplicity`. -/
def formal_claim_reflex : Prop :=
  ∀ (T : BaseTriangle), T.IsEuclidean →
    ∀ (v : VertexMultiplicity), (1 ≤ (v).nα ∧ 1 ≤ (v).nβ ∧ 1 ≤ (v).nγ ∧ 4 ≤ (v).nα + (v).nβ + (v).nγ) →
      Real.pi < v.angle T

theorem intended_correspondence_reflex : formal_claim_reflex ↔ paper_claim_reflex := by
  constructor <;> intro h <;> simpa only [formal_claim_reflex, paper_claim_reflex, ConvexObstruction.BaseTriangle.IsEuclidean, ConvexObstruction.VertexMultiplicity.angle, ConvexObstruction.TileUnfolding.IsConvex] using h

theorem reflex_locked : paper_claim_reflex :=
  (intended_correspondence_reflex).mp @ConvexObstruction.reflex_vertex_of_excess_multiplicity

/-- Statement of the Lean theorem `ConvexObstruction.no_convex_euclidean_packing`. -/
def formal_claim_packing : Prop :=
  ∀ (T : BaseTriangle), T.IsEuclidean →
    ∀ (k : ℕ) (Ω₁ Ω₂ : TileUnfolding T k),
      ((∃ v : Fin Ω₁.num_vertices, 1 ≤ (Ω₁.vertices v).nα ∧ 1 ≤ (Ω₁.vertices v).nβ ∧ 1 ≤ (Ω₁.vertices v).nγ ∧ 4 ≤ (Ω₁.vertices v).nα + (Ω₁.vertices v).nβ + (Ω₁.vertices v).nγ) ∨
        (∃ v : Fin Ω₂.num_vertices, 1 ≤ (Ω₂.vertices v).nα ∧ 1 ≤ (Ω₂.vertices v).nβ ∧ 1 ≤ (Ω₂.vertices v).nγ ∧ 4 ≤ (Ω₂.vertices v).nα + (Ω₂.vertices v).nβ + (Ω₂.vertices v).nγ)) →
      ¬ (Ω₁.IsConvex ∧ Ω₂.IsConvex)

theorem intended_correspondence_packing : formal_claim_packing ↔ paper_claim_packing := by
  constructor <;> intro h <;> simpa only [formal_claim_packing, paper_claim_packing, ConvexObstruction.BaseTriangle.IsEuclidean, ConvexObstruction.VertexMultiplicity.angle, ConvexObstruction.TileUnfolding.IsConvex] using h

theorem packing_locked : paper_claim_packing :=
  (intended_correspondence_packing).mp @ConvexObstruction.no_convex_euclidean_packing

/-- Statement of the Lean theorem `ConvexObstruction.no_interior_vertex_in_euclidean_seven_unfolding`. -/
def formal_claim_seven : Prop :=
  ∀ (T : BaseTriangle), T.IsEuclidean →
    ∀ (B : GlobalAngleBudget T 7), B.interior_vertices = 0

theorem intended_correspondence_seven : formal_claim_seven ↔ paper_claim_seven := by
  constructor <;> intro h <;> simpa only [formal_claim_seven, paper_claim_seven, ConvexObstruction.BaseTriangle.IsEuclidean, ConvexObstruction.VertexMultiplicity.angle, ConvexObstruction.TileUnfolding.IsConvex] using h

theorem seven_locked : paper_claim_seven :=
  (intended_correspondence_seven).mp @ConvexObstruction.no_interior_vertex_in_euclidean_seven_unfolding

/-- Statement of the Lean theorem `ConvexObstruction.hyperbolicSevenTriangle_isHyperbolic`. -/
def formal_claim_hyp_triangle : Prop :=
  hyperbolicSevenTriangle.IsHyperbolic

theorem intended_correspondence_hyp_triangle : formal_claim_hyp_triangle ↔ paper_claim_hyp_triangle := by
  unfold formal_claim_hyp_triangle paper_claim_hyp_triangle
  constructor
  · intro h T hα hβ hγ
    have h' := h
    unfold BaseTriangle.IsHyperbolic at h'
    simp only [hyperbolicSevenTriangle] at h'
    rw [hα, hβ, hγ]
    exact h'
  · intro h
    exact h hyperbolicSevenTriangle rfl rfl rfl

theorem hyp_triangle_locked : paper_claim_hyp_triangle :=
  (intended_correspondence_hyp_triangle).mp @ConvexObstruction.hyperbolicSevenTriangle_isHyperbolic

/-- Statement of the Lean theorem `ConvexObstruction.hyperbolic_vertex_convex_of_le_seven`. -/
def formal_claim_hyp_vertex : Prop :=
  ∀ (v : VertexMultiplicity), v.nα + v.nβ + v.nγ ≤ 7 → v.angle hyperbolicSevenTriangle ≤ Real.pi

theorem intended_correspondence_hyp_vertex : formal_claim_hyp_vertex ↔ paper_claim_hyp_vertex := by
  unfold formal_claim_hyp_vertex paper_claim_hyp_vertex
  constructor
  · intro h T hα hβ hγ v hv
    have h' := h v hv
    unfold VertexMultiplicity.angle at h'
    simp only [hyperbolicSevenTriangle] at h'
    rw [hα, hβ, hγ]
    exact h'
  · intro h v hv
    exact h hyperbolicSevenTriangle rfl rfl rfl v hv

theorem hyp_vertex_locked : paper_claim_hyp_vertex :=
  (intended_correspondence_hyp_vertex).mp @ConvexObstruction.hyperbolic_vertex_convex_of_le_seven

/-- Statement of the Lean theorem `ConvexObstruction.hyperbolic_escape_exists_convex_unfolding`. -/
def formal_claim_hyp_escape : Prop :=
  ∀ (Ω : TileUnfolding hyperbolicSevenTriangle 7),
    (∀ v : Fin Ω.num_vertices, (Ω.vertices v).nα + (Ω.vertices v).nβ + (Ω.vertices v).nγ ≤ 7) → Ω.IsConvex

theorem intended_correspondence_hyp_escape : formal_claim_hyp_escape ↔ paper_claim_hyp_escape := by
  unfold formal_claim_hyp_escape paper_claim_hyp_escape
  constructor
  · intro h T hα hβ hγ Ω hb v
    have h' := h ⟨Ω.num_vertices, Ω.vertices⟩ hb v
    unfold VertexMultiplicity.angle at h'
    simp only [hyperbolicSevenTriangle] at h'
    rw [hα, hβ, hγ]
    exact h'
  · intro h Ω hb v
    exact h hyperbolicSevenTriangle rfl rfl rfl Ω hb v

theorem hyp_escape_locked : paper_claim_hyp_escape :=
  (intended_correspondence_hyp_escape).mp @ConvexObstruction.hyperbolic_escape_exists_convex_unfolding

/-- Statement of the Lean theorem `ConvexObstruction.metric_dichotomy_witness`. -/
def formal_claim_dichotomy : Prop :=
  (∀ T : BaseTriangle, T.IsEuclidean → Real.pi < witnessPackingVertex.angle T) ∧
    (witnessPackingVertex.angle hyperbolicSevenTriangle < Real.pi)

theorem intended_correspondence_dichotomy : formal_claim_dichotomy ↔ paper_claim_dichotomy := by
  unfold formal_claim_dichotomy paper_claim_dichotomy
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun T hT => ?_, fun T hα hβ hγ => ?_⟩
    · have h := h1 T hT
      simpa [VertexMultiplicity.angle, witnessPackingVertex] using h
    · unfold VertexMultiplicity.angle witnessPackingVertex hyperbolicSevenTriangle at h2
      norm_num at h2
      rw [hα, hβ, hγ]
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun T hT => ?_, ?_⟩
    · have h := h1 T hT
      simpa [VertexMultiplicity.angle, witnessPackingVertex] using h
    · have h := h2 hyperbolicSevenTriangle rfl rfl rfl
      simpa [VertexMultiplicity.angle, witnessPackingVertex, hyperbolicSevenTriangle] using h

theorem dichotomy_locked : paper_claim_dichotomy :=
  (intended_correspondence_dichotomy).mp @ConvexObstruction.metric_dichotomy_witness

end ConvexObstructionTruthGate
