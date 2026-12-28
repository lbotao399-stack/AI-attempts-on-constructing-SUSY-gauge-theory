import XuGap.ActualPointOriginRow
import XuGap.SchwartzBlock

noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : JointSpectrum H)

theorem actualWindowWave_time_ibp (e : ℝ) (he : 0<e) (j k : ℕ)
    (D : H→L[ℂ] H) (f : SpaceTest) :
    let A:=S.read (actualWindowEnergyCap e j)
    let B:=S.read (actualWindowEnergyCap e k)
    let Y:=fun x:Momentum=>actualWindowWave S e j x*D*actualWindowWave S e k (-x)
    A*(∫ x,f x • Y x)-(∫ x,f x • Y x)*B =
      ∫ x,(Complex.I • SchwartzMap.pderivCLM ℂ (axis 0) f) x • Y x := by
  let A:=S.read (actualWindowEnergyCap e j)
  let B:=S.read (actualWindowEnergyCap e k)
  let Y:=fun x:Momentum=>actualWindowWave S e j x*D*actualWindowWave S e k (-x)
  have hc : Continuous Y :=
    ((actualWindowWave_cont S e he.le j).mul continuous_const).mul
      ((actualWindowWave_cont S e he.le k).comp continuous_neg)
  have hm (x:Momentum) : ‖Y x‖≤‖D‖ := by
    exact (norm_mul_le _ _).trans (by
      have ha:=actualWindowWave_contract S e j x
      have hb:=actualWindowWave_contract S e k (-x)
      exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
        hb (norm_nonneg _) (norm_nonneg _) |>.trans (by simp))
  have hEq (Z:H→L[ℂ] H) : timeAction 1 A B Z = Complex.I • (A*Z-Z*B) := by
    change (Complex.I * (↑(1:ℝ):ℂ)) • (A*Z-Z*B) = _
    simp
  have hd (x:Momentum) : HasLineDerivAt ℝ Y (timeAction 1 A B (Y x)) x (axis 0) := by
    have h:=((actualWindowWave_direction S e he j x).mul_const D).mul
      (actualWindowWave_direction_negative S e he k x)
    unfold HasLineDerivAt
    change HasDerivAt (fun t:ℝ=>actualWindowWave S e j (x+t • axis 0)*D*
      actualWindowWave S e k (-(x+t • axis 0))) _ 0
    simp only [zero_smul,add_zero] at h
    rw [hEq]
    convert h using 1
    unfold A B Y
    simp only [smul_mul_assoc,mul_smul_comm,mul_assoc,smul_sub,neg_smul]
    abel_nf
    simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]
  have h := schwartz_ibp volume f (timeAction 1 A B) hc hm hd
  rw [hEq] at h
  change Complex.I • (A*(∫ x,f x • Y x)-(∫ x,f x • Y x)*B) =
    -(∫ x, (SchwartzMap.pderivCLM ℂ (axis 0) f) x • Y x) at h
  have hh := congrArg (fun Z:H→L[ℂ] H => (-Complex.I) • Z) h
  dsimp only at hh
  simp only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,smul_neg,neg_smul] at hh
  change A*(∫ x,f x • Y x)-(∫ x,f x • Y x)*B =
    ∫ x,(Complex.I • SchwartzMap.pderivCLM ℂ (axis 0) f) x • Y x
  rw [hh,←integral_smul]
  congr 1
  funext x
  rw [SchwartzMap.smul_apply,smul_smul]
  rfl

#print axioms XuGap.actualWindowWave_time_ibp
end XuGap
