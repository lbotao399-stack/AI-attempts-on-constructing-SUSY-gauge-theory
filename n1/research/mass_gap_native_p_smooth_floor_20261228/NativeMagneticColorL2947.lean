import XuGap.NativeGridChargedGram947
namespace XuGap.NativeMagneticColorL2947
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix
open XuGap.MagneticSpin947 XuGap.MagneticLandauNormIdentity947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947

abbrev RowL2 := Lp Spin 2 (magMeasure.prod magMeasure)
abbrev ColorL2 := PiLp 2 (fun _:Fin 3=>RowL2)
abbrev ReadL2 := EuclideanSpace ℂ (Fin 2)

def colorRow (p n z:RowL2):ColorL2 := !₂[p,n,((Real.sqrt 2:ℝ):ℂ) • z]

theorem rowL2_norm_sq (f:HaarRect→Spin) (hf:MemLp f 2 (magMeasure.prod magMeasure)):
    ‖hf.toLp f‖^2=∫ x,‖f x‖^2∂(magMeasure.prod magMeasure):=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem colorRow_norm_sq (p n z:RowL2):
    ‖colorRow p n z‖^2=‖p‖^2+‖n‖^2+2*‖z‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [colorRow,Fin.sum_univ_three,norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.sqrt_nonneg,Real.sq_sqrt]
  rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]

def groundPlusL2 : RowL2 := positiveSpinVector 1 2 (by norm_num) (by norm_num) (0,0)
def groundMinusL2 : RowL2 := negativeSpinVector 1 2 (by norm_num) (by norm_num) (0,0)

theorem groundPlusL2_norm : ‖groundPlusL2‖=1:=by
  exact (positiveSpinFrame_orthonormal 1 2 (by norm_num) (by norm_num)).norm_eq_one (0,0)

theorem groundMinusL2_norm : ‖groundMinusL2‖=1:=by
  exact (negativeSpinFrame_orthonormal 1 2 (by norm_num) (by norm_num)).norm_eq_one (0,0)

def actualRead (u:ColorL2):ReadL2 := !₂[⟪groundPlusL2,u 0⟫_ℂ,⟪groundMinusL2,u 1⟫_ℂ]

theorem actualRead_bound (u:ColorL2):‖actualRead u‖≤‖u‖:=by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [actualRead,Fin.sum_univ_two,Fin.sum_univ_three]
  have h0:=norm_inner_le_norm (𝕜:=ℂ) groundPlusL2 (u 0)
  have h1:=norm_inner_le_norm (𝕜:=ℂ) groundMinusL2 (u 1)
  rw [groundPlusL2_norm,one_mul] at h0
  rw [groundMinusL2_norm,one_mul] at h1
  have hh0:=pow_le_pow_left₀ (norm_nonneg ⟪groundPlusL2,u 0⟫_ℂ) h0 2
  have hh1:=pow_le_pow_left₀ (norm_nonneg ⟪groundMinusL2,u 1⟫_ℂ) h1 2
  change ‖⟪groundPlusL2,u 0⟫_ℂ‖^2+‖⟪groundMinusL2,u 1⟫_ℂ‖^2 ≤ ‖u 0‖^2+‖u 1‖^2+‖u 2‖^2
  linarith [sq_nonneg ‖u 2‖]

def readLinear : ColorL2→ₗ[ℂ]ReadL2 where
  toFun := actualRead
  map_add' := by
    intro u v
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [actualRead,inner_add_right]
  map_smul' := by
    intro c u
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [actualRead,inner_smul_right]

def actualReadCLM : ColorL2→L[ℝ]ReadL2 :=
  ((readLinear.mkContinuous 1 (fun x=>by simpa only [one_mul] using actualRead_bound x))).restrictScalars ℝ

theorem actualReadCLM_apply (u:ColorL2):actualReadCLM u=actualRead u:=rfl

theorem actualReadCLM_norm : ‖actualReadCLM‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  rw [actualReadCLM_apply,one_mul]
  exact actualRead_bound u

end
end XuGap.NativeMagneticColorL2947
#print axioms XuGap.NativeMagneticColorL2947.rowL2_norm_sq
#print axioms XuGap.NativeMagneticColorL2947.colorRow_norm_sq
#print axioms XuGap.NativeMagneticColorL2947.groundPlusL2_norm
#print axioms XuGap.NativeMagneticColorL2947.groundMinusL2_norm
#print axioms XuGap.NativeMagneticColorL2947.actualRead_bound
#print axioms XuGap.NativeMagneticColorL2947.actualReadCLM_apply
#print axioms XuGap.NativeMagneticColorL2947.actualReadCLM_norm
