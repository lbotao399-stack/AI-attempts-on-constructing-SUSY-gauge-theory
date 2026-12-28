import XuGap.NativeMixedTagCovariance947
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace XuGap.NativeStationaryMixedLog947
open NativeMixedTagCovariance947
noncomputable section
variable {E T : Type*} [NormedCommRing E] [NormedAlgebra ℝ E] [Fintype T]

def log2 (w : T→ℝ) (a b : T→E) : E :=
  avg w b + (1/2:ℝ) • cov w a a

theorem avg_neg (w : T→ℝ) (a : T→E) :
    avg w (fun t=>-a t)=-avg w a := by
  simp [avg,Finset.sum_neg_distrib]

theorem avg_real_smul (w : T→ℝ) (c : ℝ) (a : T→E) :
    avg w (fun t=>c•a t)=c•avg w a := by
  unfold avg
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact smul_comm (w t) c (a t)

/-- The scalar or even-exterior coefficient of log(1+ε E a+
ε² E(b+a²/2)) at second order, without assuming conjugation. -/
theorem log2_exp (w : T→ℝ) (a b : T→E) :
    log2 w a b =
      avg w (fun t=>b t+(1/2:ℝ)•(a t*a t))-
        (1/2:ℝ)•(avg w a*avg w a) := by
  unfold log2 cov
  rw [avg_add,avg_real_smul,smul_sub]
  abel

theorem cov_neg_self (w : T→ℝ) (a : T→E) :
    cov w (fun t=>-a t) (fun t=>-a t)=cov w a a := by
  unfold cov
  rw [avg_neg w a]
  simp only [neg_mul_neg]

theorem cov_sub_self (w : T→ℝ) (a b : T→E) :
    cov w (fun t=>a t-b t) (fun t=>a t-b t)=
      cov w a a - (2:ℝ)•cov w a b + cov w b b := by
  unfold cov
  rw [avg_sub w a b]
  have h : (fun t=>(a t-b t)*(a t-b t)) =
      fun t=>a t*a t-(2:ℝ)•(a t*b t)+b t*b t := by
    funext t
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [h,avg_add,avg_sub,avg_real_smul]
  simp only [Algebra.smul_def,map_ofNat]
  ring

/-- Positive-log subtraction for the same unmasked fixed-tag
ideal coefficient law: W1−φ1 versus −φ1; common gauge/Haar
order-two coefficient G retained on both sides. -/
theorem mixed_log2 (w : T→ℝ) (W1 W2 φ1 G : T→E) :
    log2 w (fun t=>W1 t-φ1 t) (fun t=>W2 t+G t) -
      log2 w (fun t=>-φ1 t) G =
        avg w W2 - cov w W1 φ1 + (1/2:ℝ)•cov w W1 W1 := by
  unfold log2
  rw [avg_add,cov_sub_self,cov_neg_self]
  simp only [Algebra.smul_def,map_ofNat]
  have hh2 : (algebraMap ℝ E) (1/2:ℝ)*(2:E)=1 := by
    calc
      _=(algebraMap ℝ E) ((1/2:ℝ)*2) := by rw [map_mul,map_ofNat]
      _=1 := by norm_num
  ring_nf
  rw [mul_right_comm ((algebraMap ℝ E) (1/2:ℝ)) (cov w W1 φ1) (2:E),hh2,one_mul]

end
end XuGap.NativeStationaryMixedLog947

#print axioms XuGap.NativeStationaryMixedLog947.avg_neg
#print axioms XuGap.NativeStationaryMixedLog947.avg_real_smul
#print axioms XuGap.NativeStationaryMixedLog947.log2_exp
#print axioms XuGap.NativeStationaryMixedLog947.cov_neg_self
#print axioms XuGap.NativeStationaryMixedLog947.cov_sub_self
#print axioms XuGap.NativeStationaryMixedLog947.mixed_log2
