import RectangularLimit

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op SU2 Mat2 advance fundamental colorBasis)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

/-!
## The inverse near the identity without a rank or determinant assumption along the path
-/
section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem det_near_one {X : ℝ → Matrix I I ℂ}
    (u : Tendsto X (𝓝[≠] 0) (𝓝 1)) :
    ∀ᶠ t in 𝓝[≠] 0, IsUnit (X t).det := by
  have h : Tendsto (fun t => (X t).det) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def,id_eq,Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1 : Matrix I I ℂ)).comp u
  exact (h.eventually_ne one_ne_zero).mono fun t e => isUnit_iff_ne_zero.mpr e

theorem inv_near_one {X : ℝ → Matrix I I ℂ}
    (u : Tendsto X (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun t => (X t)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
  have d : Tendsto (fun t => (X t).det) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def,id_eq,Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1 : Matrix I I ℂ)).comp u
  have a : Tendsto (fun t => (X t).adjugate) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def,id_eq,Matrix.adjugate_one] using
      (continuous_id.matrix_adjugate.tendsto (1 : Matrix I I ℂ)).comp u
  have h := (d.inv₀ one_ne_zero).smul a
  rw [inv_one,one_smul] at h
  apply h.congr'
  filter_upwards [det_near_one u] with t v
  rw [Matrix.nonsing_inv_apply _ v,Units.val_inv_eq_inv_val,v.unit_spec]
end

/-!
## Two square auxiliary matrices give a two-sided inverse on the moving range
-/
section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def rangeInverse (R : Matrix I I ℂ) (X : Matrix J I ℂ) (Y : Matrix I J ℂ) :=
  R * Y * (X*Y)⁻¹

theorem moving_inverse (R : Matrix I I ℂ) (X : Matrix J I ℂ) (Y : Matrix I J ℂ)
    (r : R*R = R) (x : X*R = X)
    (z : IsUnit (X*Y).det) (w : IsUnit (Y*X + (1-R)).det) :
    let K := rangeInverse R X Y
    R*K = K ∧ X*K = 1 ∧ K*X = R := by
  let K := rangeInverse R X Y
  have a : R*K = K := by simp only [K,rangeInverse,←Matrix.mul_assoc,r]
  have b : X*K = 1 := by
    simp only [K,rangeInverse,←Matrix.mul_assoc,x,Matrix.mul_nonsing_inv _ z]
  refine ⟨a,b,?_⟩
  let W := Y*X + (1-R)
  have e : W*(K*X) = W*R := by
    have e₁ : W*K = Y := by
      rw [show W = _ from rfl,Matrix.add_mul,Matrix.mul_assoc,b,Matrix.mul_one,
        Matrix.sub_mul,Matrix.one_mul,a,sub_self,add_zero]
    rw [←Matrix.mul_assoc,e₁]
    simp only [W,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,r,sub_self,add_zero,
      Matrix.mul_assoc,x]
  have f := congrArg (fun S => W⁻¹*S) e
  simpa only [←Matrix.mul_assoc,Matrix.nonsing_inv_mul W w,Matrix.one_mul] using f
end

/-!
## A single free inverse suffices for both branches of the ordered difference
-/
section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem range_inverse_limit {R : ℝ → Matrix I I ℂ} {X : ℝ → Matrix J I ℂ}
    {R₀ : Matrix I I ℂ} {X₀ : Matrix J I ℂ} {Y : Matrix I J ℂ}
    (r : Tendsto R (𝓝[≠] 0) (𝓝 R₀)) (x : Tendsto X (𝓝[≠] 0) (𝓝 X₀))
    (yx : Y * X₀ = R₀) (xy : X₀ * Y = 1)
    (p : ∀ᶠ t in 𝓝[≠] 0, R t * R t = R t ∧ X t * R t = X t) :
    let K := fun t => rangeInverse (R t) (X t) Y
    Tendsto K (𝓝[≠] 0) (𝓝 Y) ∧
    ∀ᶠ t in 𝓝[≠] 0, R t*K t = K t ∧ X t*K t = 1 ∧ K t*X t = R t := by
  have s : R₀*Y = Y := by rw [←yx,Matrix.mul_assoc,xy,Matrix.mul_one]
  have y : Tendsto (fun _ : ℝ => Y) (𝓝[≠] 0) (𝓝 Y) := tendsto_const_nhds
  have a := matrix_limit x y
  have b := (matrix_limit y x).add (tendsto_const_nhds.sub r (a:=(1 : Matrix I I ℂ)))
  rw [xy] at a
  rw [yx,add_sub_cancel] at b
  have c := matrix_limit (matrix_limit r y) (inv_near_one a)
  rw [s,Matrix.mul_one] at c
  refine ⟨c,?_⟩
  filter_upwards [p,det_near_one a,det_near_one b] with t g u v
  exact moving_inverse _ _ _ g.1 g.2 u v
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.det_near_one
#print axioms XuGap.MagneticGrid.inv_near_one
#print axioms XuGap.MagneticGrid.moving_inverse
#print axioms XuGap.MagneticGrid.range_inverse_limit
