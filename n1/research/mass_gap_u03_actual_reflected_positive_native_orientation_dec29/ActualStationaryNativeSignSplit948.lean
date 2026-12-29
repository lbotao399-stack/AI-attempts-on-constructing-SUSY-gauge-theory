import XuGap.ActualStationaryNativeSignTail948

/-! Exact signed split of actual weightedSignTail after second power;
coefficients are original native binomial coefficients, not fitted
formal Taylor coefficients. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace XuGap.ActualStationaryNativeSignSplit948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticWeightedSign
open XuGap.ActualStationaryNativeSignTail948
open XuGap.ActualStationaryWeightedGramProduct948
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem actual_binomial_two (E:Matrix I I ℂ) (hs:∀ i j,
    Summable (fun n:ℕ=>‖(signCoeff (n+1):ℂ)*(E^(n+1)) i j‖)):
    weightedSignTail E= (-1/2:ℂ)•E+(3/8:ℂ)•E^2+tail E 3 := by
  ext i j
  let f:ℕ→ℂ:=fun k=>(signCoeff (k+1):ℂ)*(E^(k+1)) i j
  have hf:Summable f:=(hs i j).of_norm
  have hf2:Summable (fun k=>f (k+1)):=(summable_nat_add_iff 1).mpr hf
  have hsplit:(∑' k:ℕ,f k)=f 0+f 1+(∑' k:ℕ,f (k+2)):=by
    rw [hf.tsum_eq_zero_add,hf2.tsum_eq_zero_add]
    ring
  have h1:signCoeff 1= -1/2:=by norm_num [signCoeff]
  have h2:signCoeff 2=3/8:=by norm_num [signCoeff,Nat.choose]
  change (∑' k:ℕ,f k)=_
  rw [hsplit]
  have hF0:f 0=(-1/2:ℂ)*E i j:=by simp [f,h1]
  have hF1:f 1=(3/8:ℂ)*(E^2) i j:=by norm_num [f,h2]
  rw [hF0,hF1]
  change (-1/2:ℂ)*E i j+(3/8:ℂ)*(E^2) i j+tail E 3 i j=_
  simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

end XuGap.ActualStationaryNativeSignSplit948
end
#print axioms XuGap.ActualStationaryNativeSignSplit948.actual_binomial_two
