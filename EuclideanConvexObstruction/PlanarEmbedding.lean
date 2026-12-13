/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
module
public import EuclideanConvexObstruction.Gassmann7
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace ConvexObstruction

open Matrix Real

noncomputable def reflection2x2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * θ), Real.sin (2 * θ);
     Real.sin (2 * θ), -Real.cos (2 * θ)]

theorem reflection2x2_sq (θ : ℝ) :
    reflection2x2 θ * reflection2x2 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [reflection2x2, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith [Real.cos_sq_add_sin_sq (2 * θ)]

theorem reflection2x2_det (θ : ℝ) :
    (reflection2x2 θ).det = -1 := by
  simp [reflection2x2, Matrix.det_fin_two]
  nlinarith [Real.cos_sq_add_sin_sq (2 * θ)]

noncomputable def liftBlockReflection {k : ℕ} (σ : Equiv.Perm (Fin k)) (θ : ℝ) :
    Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  Matrix.kroneckerMap (· * ·) (σ.permMatrix ℝ) (reflection2x2 θ)

theorem liftBlockReflection_sq {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ * σ = 1) (θ : ℝ) :
    liftBlockReflection σ θ * liftBlockReflection σ θ = 1 := by
  unfold liftBlockReflection
  rw [← Matrix.mul_kronecker_mul]
  have hPerm : σ.permMatrix ℝ * σ.permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, hσ, Matrix.permMatrix_one]
  rw [hPerm, reflection2x2_sq, Matrix.one_kronecker_one]

/-- The index equivalence `Fin k × Fin 2 ≃ Fin (2 * k)`: `finProdFinEquiv` lands in
`Fin (k * 2)`, and `finCongr` transports along `k * 2 = 2 * k`. -/
def blockIndexEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

/-- Reindexing a square matrix along an equivalence (on both sides) commutes with
multiplication. -/
theorem reindex_mul_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A B : Matrix m m ℝ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Reindexing the identity matrix along an equivalence gives the identity matrix. -/
theorem reindex_one_eq_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) : Matrix.reindex e e (1 : Matrix m m ℝ) = 1 := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- Reindex so the block layout matches Fin (2*k). -/
noncomputable def blockReflectionMatrix (k : ℕ) (σ : Equiv.Perm (Fin k)) (θ : ℝ) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.reindex (blockIndexEquiv k) (blockIndexEquiv k) (liftBlockReflection σ θ)

theorem blockReflectionMatrix_sq {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ * σ = 1) (θ : ℝ) :
    blockReflectionMatrix k σ θ * blockReflectionMatrix k σ θ = 1 := by
  unfold blockReflectionMatrix
  rw [reindex_mul_reindex, liftBlockReflection_sq hσ θ, reindex_one_eq_one]

noncomputable def blockReflection8x8 (σ : Equiv.Perm (Fin 4)) (θ : ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  blockReflectionMatrix 4 σ θ

noncomputable def blockReflection12x12 (σ : Equiv.Perm (Fin 6)) (θ : ℝ) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  blockReflectionMatrix 6 σ θ

noncomputable def blockReflection14x14 (σ : Equiv.Perm (Fin 7)) (θ : ℝ) :
    Matrix (Fin 14) (Fin 14) ℝ :=
  blockReflectionMatrix 7 σ θ

theorem blockReflection8x8_sq {σ : Equiv.Perm (Fin 4)} (hσ : σ * σ = 1) (θ : ℝ) :
    blockReflection8x8 σ θ * blockReflection8x8 σ θ = 1 :=
  blockReflectionMatrix_sq hσ θ

theorem blockReflection12x12_sq {σ : Equiv.Perm (Fin 6)} (hσ : σ * σ = 1) (θ : ℝ) :
    blockReflection12x12 σ θ * blockReflection12x12 σ θ = 1 :=
  blockReflectionMatrix_sq hσ θ

theorem blockReflection14x14_sq {σ : Equiv.Perm (Fin 7)} (hσ : σ * σ = 1) (θ : ℝ) :
    blockReflection14x14 σ θ * blockReflection14x14 σ θ = 1 :=
  blockReflectionMatrix_sq hσ θ
theorem bcds_H1_block14_involutions (θa θb θc : ℝ) :
    blockReflection14x14 bcds_H1.σa θa * blockReflection14x14 bcds_H1.σa θa = 1 ∧
    blockReflection14x14 bcds_H1.σb θb * blockReflection14x14 bcds_H1.σb θb = 1 ∧
    blockReflection14x14 bcds_H1.σc θc * blockReflection14x14 bcds_H1.σc θc = 1 :=
  ⟨blockReflection14x14_sq bcds_H1.inv_a θa,
   blockReflection14x14_sq bcds_H1.inv_b θb,
   blockReflection14x14_sq bcds_H1.inv_c θc⟩

theorem bcds_H2_block14_involutions (θa θb θc : ℝ) :
    blockReflection14x14 bcds_H2.σa θa * blockReflection14x14 bcds_H2.σa θa = 1 ∧
    blockReflection14x14 bcds_H2.σb θb * blockReflection14x14 bcds_H2.σb θb = 1 ∧
    blockReflection14x14 bcds_H2.σc θc * blockReflection14x14 bcds_H2.σc θc = 1 :=
  ⟨blockReflection14x14_sq bcds_H2.inv_a θa,
   blockReflection14x14_sq bcds_H2.inv_b θb,
   blockReflection14x14_sq bcds_H2.inv_c θc⟩

end ConvexObstruction
