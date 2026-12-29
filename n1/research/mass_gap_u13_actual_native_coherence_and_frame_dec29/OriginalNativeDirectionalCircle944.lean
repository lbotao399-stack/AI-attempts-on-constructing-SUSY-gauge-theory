import XuGap.OriginalNativeDirectionalTilt944

namespace XuGap
noncomputable section
open Matrix
open scoped ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental)
set_option maxHeartbeats 1500000

def originalNativeDiagonal944 (z:ℂ):Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![z,conj z]

theorem originalNativeDiagonalSU944 (z:ℂ) (hz:Complex.normSq z=1):
    originalNativeDiagonal944 z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  have hmul:z*conj z=1:=by rw [Complex.mul_conj,hz,Complex.ofReal_one]
  have hrev:conj z*z=1:=by rw [mul_comm,hmul]
  refine ⟨?_,?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    unfold originalNativeDiagonal944
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,Matrix.diagonal_apply,
        Matrix.one_apply,hmul,hrev,Complex.star_def]
  · unfold originalNativeDiagonal944
    rw [Matrix.det_diagonal,Fin.prod_univ_two]
    exact hmul

def originalNativeCircle944 (z:ℂ) (hz:Complex.normSq z=1):SU2:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ (originalNativeDiagonalSU944 z hz)).choose

theorem originalNativeCircleRead944 (z:ℂ) (hz:Complex.normSq z=1):
    fundamental (originalNativeCircle944 z hz)=originalNativeDiagonal944 z:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ (originalNativeDiagonalSU944 z hz)).choose_spec

def originalNativeDirection944:SU2:=
  originalNativeCircle944 (-Complex.I) (by simp)

def originalNativeTiltZ944 (y t:ℝ):ℂ:=((y:ℂ)-(t:ℂ)*Complex.I)/(Real.sqrt (y^2+t^2):ℂ)

theorem originalNativeTiltZUnit944 (y t:ℝ) (hy:0<y):Complex.normSq (originalNativeTiltZ944 y t)=1:=by
  unfold originalNativeTiltZ944
  rw [Complex.normSq_div,Complex.normSq_ofReal]
  have ha:0<y^2+t^2:=by positivity
  have e:Real.sqrt (y^2+t^2)*Real.sqrt (y^2+t^2)=y^2+t^2:=by
    rw [←pow_two,Real.sq_sqrt ha.le]
  rw [e]
  have hnum:Complex.normSq ((y:ℂ)-(t:ℂ)*Complex.I)=y^2+t^2:=by
    rw [sub_eq_add_neg,←neg_mul,←Complex.ofReal_neg,Complex.normSq_add_mul_I]
    ring
  rw [hnum,div_self ha.ne']

def originalNativeTiltCircle944 (y t:ℝ) (hy:0<y):SU2:=
  originalNativeCircle944 (originalNativeTiltZ944 y t) (originalNativeTiltZUnit944 y t hy)

theorem originalNativeTiltCircleRead944 (y t:ℝ) (hy:0<y):
    ((Real.sqrt (y^2+t^2)):ℂ)•fundamental (originalNativeTiltCircle944 y t hy)=
      (y:ℂ)•(1:Matrix (Fin 2) (Fin 2) ℂ)+(t:ℂ)•fundamental originalNativeDirection944:=by
  have hs:Real.sqrt (y^2+t^2)≠0:=(Real.sqrt_pos.2 (by positivity)).ne'
  have hsc:((Real.sqrt (y^2+t^2)):ℂ)≠0:=Complex.ofReal_ne_zero.mpr hs
  unfold originalNativeTiltCircle944 originalNativeDirection944
  rw [originalNativeCircleRead944,originalNativeCircleRead944]
  unfold originalNativeDiagonal944 originalNativeTiltZ944
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_apply,Matrix.one_apply,
      smul_eq_mul,map_div₀,map_sub,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
  all_goals field_simp [hsc] <;> ring

theorem originalNativeDirectionMgf944 (y t:ℝ) (hy:0<y):
    (∫ u:SU2,Real.exp (t*originalNativeCos944 (originalNativeDirection944*u))*
      originalNativeBondDensity944 y 1 u ∂XuGap.ActualFiniteSU2OverlapU01.gaugeHaar)≤
      Real.exp (t^2/(2*y)):=
  originalNativeDirectionalMgf944 y t hy _ _ (originalNativeTiltCircleRead944 y t hy)

#print axioms originalNativeDiagonalSU944
#print axioms originalNativeCircleRead944
#print axioms originalNativeTiltZUnit944
#print axioms originalNativeTiltCircleRead944
#print axioms originalNativeDirectionMgf944
end
end XuGap
