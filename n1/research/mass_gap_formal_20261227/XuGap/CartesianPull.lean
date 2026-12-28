import XuGap.CartesianSpan

/-!
# Orthogonal pullback of Cartesian coordinate functions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

variable {d m : ℕ} {f g : AngleTest}

variable (S : Momentum ≃ₗᵢ[ℝ] Momentum)

def anglePull : AngleTest →L[ℂ] AngleTest :=
  let L : AngleTest →ₗ[ℂ] AngleTest :=
    { toFun := reangle S
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  L.mkContinuous 1 (fun f => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ω =>
      f.norm_coe_le_norm (sphereTurn S ω))

theorem anglePull_eval (f : AngleTest) (ω : UnitSphere₃) :
    anglePull S f ω = f (sphereTurn S ω) := rfl

theorem anglePull_mul (f g : AngleTest) :
    anglePull S (f*g) = anglePull S f * anglePull S g := rfl

theorem anglePull_one : anglePull S 1 = 1 := rfl

theorem anglePull_coord (j : Fin 4) :
    anglePull S (angleCoord j) =
      ∑ k : Fin 4, (S (euclidAxis k) j : ℂ) • angleCoord k := by
  apply ContinuousMap.ext
  intro ω
  have e := map_sum (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ)
    (fun k => ω.val k • S (euclidAxis k)) Finset.univ
  change (∑ k, ω.val k • S (euclidAxis k)) j =
    ∑ k, ω.val k * S (euclidAxis k) j at e
  simp_rw [← map_smul,← map_sum,euclid_sum_axes] at e
  rw [anglePull_eval,ContinuousMap.sum_apply]
  change (S ω.val j : ℂ) = ∑ k, (S (euclidAxis k) j : ℂ) * (ω.val k : ℂ)
  rw [e,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,mul_comm]

#print axioms XuGap.anglePull_eval
#print axioms XuGap.anglePull_mul
#print axioms XuGap.anglePull_one
#print axioms XuGap.anglePull_coord

end XuGap
