/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
module
public import EuclideanConvexObstruction.Basic
public import EuclideanConvexObstruction.Gassmann7
public import EuclideanConvexObstruction.HyperbolicEscape
public import EuclideanConvexObstruction.PlanarEmbedding
@[expose] public section
namespace ConvexObstruction

theorem no_convex_euclidean_packing
    {T : BaseTriangle} (hEuc : T.IsEuclidean) {k : ℕ}
    (Ω₁ Ω₂ : TileUnfolding T k)
    (hPack :
      (∃ v : Fin Ω₁.num_vertices,
        1 ≤ (Ω₁.vertices v).nα ∧ 1 ≤ (Ω₁.vertices v).nβ ∧ 1 ≤ (Ω₁.vertices v).nγ ∧
        4 ≤ (Ω₁.vertices v).nα + (Ω₁.vertices v).nβ + (Ω₁.vertices v).nγ) ∨
      (∃ v : Fin Ω₂.num_vertices,
        1 ≤ (Ω₂.vertices v).nα ∧ 1 ≤ (Ω₂.vertices v).nβ ∧ 1 ≤ (Ω₂.vertices v).nγ ∧
        4 ≤ (Ω₂.vertices v).nα + (Ω₂.vertices v).nβ + (Ω₂.vertices v).nγ)) :
    ¬ (Ω₁.IsConvex ∧ Ω₂.IsConvex) := by
  rintro ⟨hConv₁, hConv₂⟩
  rcases hPack with ⟨v₁, hv₁⟩ | ⟨v₂, hv₂⟩
  · have hReflex := reflex_vertex_of_excess_multiplicity hEuc (Ω₁.vertices v₁) hv₁
    have hLe := hConv₁ v₁
    linarith
  · have hReflex := reflex_vertex_of_excess_multiplicity hEuc (Ω₂.vertices v₂) hv₂
    have hLe := hConv₂ v₂
    linarith

theorem metric_dichotomy_witness :
    (∀ T : BaseTriangle, T.IsEuclidean → Real.pi < witnessPackingVertex.angle T) ∧
    (witnessPackingVertex.angle hyperbolicSevenTriangle < Real.pi) := by
  constructor
  · intro T hEuc
    apply reflex_vertex_of_excess_multiplicity hEuc witnessPackingVertex
    unfold witnessPackingVertex
    decide
  · exact witnessPackingVertex_hyperbolic_strictly_convex

end ConvexObstruction
