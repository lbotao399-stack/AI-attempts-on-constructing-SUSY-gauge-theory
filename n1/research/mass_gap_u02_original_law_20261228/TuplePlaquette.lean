import XuGap.TupleConfig
import XuGap.MatrixCollar

/-!
# The full plaquette product in the two coordinate systems

The twelve ordered unequal axis choices contribute once per
unoriented plane by the prescribed strict upper-triangle test.
-/

noncomputable section
open Matrix Finset
open scoped Quaternion
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

theorem tupleConfig_plaquette (U : BoxGauge n) (x : Site n) (i j : Fin 4) :
    plaquette (tupleConfig n U) x i j = spinDoublet (squarePath U (tupleSite n x) i j) := by
  simp only [plaquette,tupleConfig_apply,tupleSite_step,matrixLink_fundamental,
    squarePath,← spinDoublet_star,← spinDoublet_mul]
  rfl

theorem upper_plane_product (f : Fin 4 → Fin 4 → ℝ) :
    (∏ i, ∏ j, if i < j then f i j else 1) =
    ∏ p : BoxPlane, f p.val.1 p.val.2 := by
  have he : (∏ p : Fin 4 × Fin 4,
      if p.1 < p.2 then f p.1 p.2 else 1) =
      ∏ p : BoxPlane, f p.val.1 p.val.2 := by
    rw [← Finset.prod_filter]
    exact Finset.prod_subtype (p := fun p : Fin 4 × Fin 4 => p.1 < p.2)
      (univ.filter (fun p => p.1 < p.2)) (fun _ => by simp) (fun p => f p.1 p.2)
  rwa [Fintype.prod_prod_type] at he

theorem tupleConfig_density (β : ℝ) (U : BoxGauge n) :
    ActualFiniteSU2OverlapU01.gaugeDensity β (tupleConfig n U) = XuGap.gaugeDensity β U := by
  rw [ActualFiniteSU2OverlapU01.gaugeDensity,XuGap.gaugeDensity]
  conv_rhs => rw [Fintype.prod_prod_type]
  apply Fintype.prod_equiv (tupleSite n)
  intro x
  simp only [tupleConfig_plaquette,matrixLink_weight]
  exact upper_plane_product (fun i j => faceWeight β (squarePath U (tupleSite n x) i j))

theorem tuple_continuous_iff {E : Type} [TopologicalSpace E] {f : Config n → E} :
    Continuous f ↔ Continuous (fun U => f (tupleConfig n U)) := by
  have hc := tupleConfig_continuous n
  have he := hc.isClosedEmbedding (tupleConfig_bijective n).1
  exact (he.isClosedMap.isQuotientMap hc (tupleConfig_bijective n).2).continuous_iff

theorem tuple_density_continuous (β : ℝ) :
    Continuous (ActualFiniteSU2OverlapU01.gaugeDensity (n := n) β) := by
  rw [tuple_continuous_iff]
  simp only [tupleConfig_density]
  exact gaugeDensity_continuous β

end XuGap

#print axioms XuGap.tupleConfig_plaquette
#print axioms XuGap.upper_plane_product
#print axioms XuGap.tupleConfig_density
#print axioms XuGap.tuple_continuous_iff
#print axioms XuGap.tuple_density_continuous
