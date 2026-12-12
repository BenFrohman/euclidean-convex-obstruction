/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace ConvexObstruction

structure BaseTriangle where
  α : ℝ
  β : ℝ
  γ : ℝ
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ

def BaseTriangle.IsEuclidean (T : BaseTriangle) : Prop :=
  T.α + T.β + T.γ = Real.pi

def BaseTriangle.IsHyperbolic (T : BaseTriangle) : Prop :=
  T.α + T.β + T.γ < Real.pi

structure VertexMultiplicity where
  nα : ℕ
  nβ : ℕ
  nγ : ℕ

def VertexMultiplicity.angle (v : VertexMultiplicity) (T : BaseTriangle) : ℝ :=
  (v.nα : ℝ) * T.α + (v.nβ : ℝ) * T.β + (v.nγ : ℝ) * T.γ

structure TileUnfolding (T : BaseTriangle) (k : ℕ) where
  num_vertices : ℕ
  vertices : Fin num_vertices → VertexMultiplicity

def TileUnfolding.IsConvex {T : BaseTriangle} {k : ℕ} (Ω : TileUnfolding T k) : Prop :=
  ∀ v : Fin Ω.num_vertices, (Ω.vertices v).angle T ≤ Real.pi

theorem reflex_vertex_of_excess_multiplicity
    {T : BaseTriangle} (hEuc : T.IsEuclidean) (v : VertexMultiplicity)
    (hPack : 1 ≤ v.nα ∧ 1 ≤ v.nβ ∧ 1 ≤ v.nγ ∧ 4 ≤ v.nα + v.nβ + v.nγ) :
    Real.pi < v.angle T := by
  rcases hPack with ⟨h1, h2, h3, hSum⟩
  unfold VertexMultiplicity.angle BaseTriangle.IsEuclidean at *
  have h1' : (1 : ℝ) ≤ v.nα := by exact_mod_cast h1
  have h2' : (1 : ℝ) ≤ v.nβ := by exact_mod_cast h2
  have h3' : (1 : ℝ) ≤ v.nγ := by exact_mod_cast h3
  have hCases : 2 ≤ v.nα ∨ 2 ≤ v.nβ ∨ 2 ≤ v.nγ := by omega
  rcases hCases with h2a | h2b | h2c
  · have h2a' : (2 : ℝ) ≤ v.nα := by exact_mod_cast h2a
    nlinarith [T.hα, T.hβ, T.hγ]
  · have h2b' : (2 : ℝ) ≤ v.nβ := by exact_mod_cast h2b
    nlinarith [T.hα, T.hβ, T.hγ]
  · have h2c' : (2 : ℝ) ≤ v.nγ := by exact_mod_cast h2c
    nlinarith [T.hα, T.hβ, T.hγ]

end ConvexObstruction
