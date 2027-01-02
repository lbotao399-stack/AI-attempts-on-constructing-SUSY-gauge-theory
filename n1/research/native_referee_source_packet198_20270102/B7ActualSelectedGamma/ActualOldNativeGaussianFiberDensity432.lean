import ActualOldNativeGaussianFiberPrecision432
import ActualOldNativeGaussianFiberPartition432
import Mathlib.LinearAlgebra.Matrix.Block
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I C:Type}[Fintype I][DecidableEq I][Fintype C][DecidableEq C]
theorem actualRealQuadraticFiberSum (p:I→C)(Q:Matrix I I ℝ)
    (hcross:∀i j,p i≠p j→Q i j=0)(z:I→ℝ):
    originalRealQuadratic944 Q z=
      ∑c:C,originalRealQuadratic944 (Q.toSquareBlock p c)
        (fun i:{i:I // p i=c}=>z i.1):=by
  classical
  unfold originalRealQuadratic944
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial]
  let e: (Σc:C,{i:I // p i=c})≃I:=Equiv.sigmaFiberEquiv p
  rw [←e.sum_comp]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [←e.sum_comp,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single c]
  · rfl
  · intro d hd
    exact Finset.sum_eq_zero (fun j _=>by
      change Q i.1 j.1*z j.1=0
      rw [hcross _ _ (by simpa [i.2,j.2] using hd.symm),zero_mul])

/-- Full normalized complex density on same used numeric coordinates,
without any arbitrary independent normalized Gaussian factors. -/
theorem actualComplexDensityFiberProduct (p:I→C)(Cov:Matrix I I ℝ)
    (hCov:Cov.PosDef)(hcross:∀i j,p i≠p j→Cov i j=0)
    (b:ℂ)(hb:0<b.re)(z:I→ℝ):
    (Complex.exp (-b*(originalRealQuadratic944 Cov⁻¹ z:ℂ)/2)/
      originalComplexPartition944 Cov⁻¹ b)=
    ∏c:C,(Complex.exp (-b*(originalRealQuadratic944 ((Cov.toSquareBlock p c)⁻¹)
      (fun i:{i:I // p i=c}=>z i.1):ℂ)/2)/
      originalComplexPartition944 ((Cov.toSquareBlock p c)⁻¹) b):=by
  classical
  have hprec:=actualUsedPrecisionFibers p Cov hCov hcross
  have hcrossQ:∀i j,p i≠p j→(Cov⁻¹) i j=0:=by
    intro i j h
    rw [hprec i j,dif_neg h]
  have hblock:∀c,(Cov⁻¹).toSquareBlock p c=(Cov.toSquareBlock p c)⁻¹:=by
    intro c
    ext i j
    rcases i with ⟨i,hi⟩
    rcases j with ⟨j,hj⟩
    subst c
    change (Cov⁻¹) i j = ((Cov.toSquareBlock p (p i))⁻¹) ⟨i,rfl⟩ ⟨j,hj⟩
    rw [hprec i j,dif_pos hj.symm]
  rw [actualComplexPartitionFiberProduct p Cov⁻¹ hCov.inv hcrossQ b hb,
    actualRealQuadraticFiberSum p Cov⁻¹ hcrossQ z]
  simp_rw [hblock]
  push_cast
  rw [Finset.prod_div_distrib,←Complex.exp_sum]
  congr 2
  rw [Finset.mul_sum,Finset.sum_div]


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRealQuadraticFiberSum
#print axioms Step17Source.Occupied.HardTwo.actualComplexDensityFiberProduct
