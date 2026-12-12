/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import EuclideanConvexObstruction.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ConvexObstruction

structure SchreierUnfolding (k : ℕ) where
  σa : Equiv.Perm (Fin k)
  σb : Equiv.Perm (Fin k)
  σc : Equiv.Perm (Fin k)
  inv_a : σa * σa = 1
  inv_b : σb * σb = 1
  inv_c : σc * σc = 1

structure GlobalAngleBudget (T : BaseTriangle) (k : ℕ) where
  Ω : TileUnfolding T k
  interior_vertices : ℕ
  total_tile_angle :
    (∑ v : Fin Ω.num_vertices, (Ω.vertices v).angle T) + (2 * Real.pi * interior_vertices)
      = (k : ℝ) * (T.α + T.β + T.γ)
  polygon_angle_sum_law :
    (∑ v : Fin Ω.num_vertices, (Ω.vertices v).angle T)
      = ((Ω.num_vertices : ℝ) - 2) * Real.pi
  boundary_is_nine_gon : k = 7 → Ω.num_vertices = 9

theorem no_interior_vertex_in_euclidean_seven_unfolding
    {T : BaseTriangle} (hEuc : T.IsEuclidean) (B : GlobalAngleBudget T 7) :
    B.interior_vertices = 0 := by
  have hV : B.Ω.num_vertices = 9 := B.boundary_is_nine_gon rfl
  have hTot := B.total_tile_angle
  have hPoly := B.polygon_angle_sum_law
  unfold BaseTriangle.IsEuclidean at hEuc
  rw [hEuc, hPoly, hV] at hTot
  -- (9 - 2) * π + 2 * π * interior = 7 * π
  -- Explicitly: 7 * π + 2 * π * interior = 7 * π
  have h7 : (9 : ℝ) - 2 = 7 := by norm_num
  have hEq : 7 * Real.pi + 2 * Real.pi * (B.interior_vertices : ℝ) = 7 * Real.pi := by
    calc
      7 * Real.pi + 2 * Real.pi * (B.interior_vertices : ℝ)
          = ((9 : ℝ) - 2) * Real.pi + 2 * Real.pi * (B.interior_vertices : ℝ) := by rw [h7]
        _ = (B.interior_vertices : ℝ) * 0 + 7 * Real.pi := by linarith [hTot]
        _ = 7 * Real.pi := by ring
  have hCancel : 2 * Real.pi * (B.interior_vertices : ℝ) = 0 := by linarith [hEq]
  have hZero : (B.interior_vertices : ℝ) = 0 := by nlinarith [Real.pi_pos, hCancel]
  exact Nat.cast_eq_zero.mp hZero

def bcds_H1 : SchreierUnfolding 7 where
  σa := Equiv.swap 0 1 * Equiv.swap 2 3
  σb := Equiv.swap 1 2 * Equiv.swap 4 5
  σc := Equiv.swap 2 4 * Equiv.swap 5 6
  inv_a := by decide
  inv_b := by decide
  inv_c := by decide

def bcds_H2 : SchreierUnfolding 7 where
  σa := Equiv.swap 0 1 * Equiv.swap 2 3
  σb := Equiv.swap 1 2 * Equiv.swap 4 5
  σc := Equiv.swap 3 4 * Equiv.swap 5 6
  inv_a := by decide
  inv_b := by decide
  inv_c := by decide

theorem bcds_H1_corner_order :
    ((bcds_H1.σa * bcds_H1.σb) ^ 4) 0 = 0 ∧
    (bcds_H1.σa * bcds_H1.σb) 0 ≠ 0 ∧
    ((bcds_H1.σa * bcds_H1.σb) ^ 2) 0 ≠ 0 := by
  decide

theorem bcds_non_conjugate_corner_cycles :
    ((bcds_H1.σb * bcds_H1.σc) ^ 5) 1 = 1 ∧
    ((bcds_H2.σb * bcds_H2.σc) ^ 5) 1 ≠ 1 := by
  decide

end ConvexObstruction
