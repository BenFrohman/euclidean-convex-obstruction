/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
module
public import EuclideanConvexObstruction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
@[expose] public section
namespace ConvexObstruction

noncomputable def hyperbolicSevenTriangle : BaseTriangle where
  α := Real.pi / 7
  β := Real.pi / 7
  γ := Real.pi / 7
  hα := div_pos Real.pi_pos (by norm_num)
  hβ := div_pos Real.pi_pos (by norm_num)
  hγ := div_pos Real.pi_pos (by norm_num)

theorem hyperbolicSevenTriangle_isHyperbolic :
    hyperbolicSevenTriangle.IsHyperbolic := by
  unfold BaseTriangle.IsHyperbolic hyperbolicSevenTriangle
  linarith [Real.pi_pos]

theorem hyperbolic_vertex_convex_of_le_seven
    (v : VertexMultiplicity) (hMax : v.nα + v.nβ + v.nγ ≤ 7) :
    v.angle hyperbolicSevenTriangle ≤ Real.pi := by
  have hMax' : (v.nα : ℝ) + (v.nβ : ℝ) + (v.nγ : ℝ) ≤ 7 := by
    exact_mod_cast hMax
  unfold VertexMultiplicity.angle hyperbolicSevenTriangle
  have hFactor :
      (v.nα : ℝ) * (Real.pi / 7) + (v.nβ : ℝ) * (Real.pi / 7) + (v.nγ : ℝ) * (Real.pi / 7) =
      ((v.nα : ℝ) + (v.nβ : ℝ) + (v.nγ : ℝ)) * (Real.pi / 7) := by
    ring
  rw [hFactor]
  nlinarith [Real.pi_pos]

theorem hyperbolic_escape_exists_convex_unfolding
    (Ω : TileUnfolding hyperbolicSevenTriangle 7)
    (hBound : ∀ v : Fin Ω.num_vertices,
      (Ω.vertices v).nα + (Ω.vertices v).nβ + (Ω.vertices v).nγ ≤ 7) :
    Ω.IsConvex := by
  intro v
  exact hyperbolic_vertex_convex_of_le_seven (Ω.vertices v) (hBound v)

def witnessPackingVertex : VertexMultiplicity where
  nα := 2
  nβ := 1
  nγ := 1

theorem witnessPackingVertex_hyperbolic_strictly_convex :
    witnessPackingVertex.angle hyperbolicSevenTriangle < Real.pi := by
  unfold VertexMultiplicity.angle witnessPackingVertex hyperbolicSevenTriangle
  norm_num
  linarith [Real.pi_pos]

end ConvexObstruction
