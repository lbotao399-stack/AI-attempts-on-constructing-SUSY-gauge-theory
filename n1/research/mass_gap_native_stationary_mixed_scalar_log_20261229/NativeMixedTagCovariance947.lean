import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace XuGap.NativeMixedTagCovariance947
noncomputable section
variable {E T U : Type*} [NormedCommRing E] [NormedAlgebra ℝ E]
variable [Fintype T] [Fintype U]

def avg (w : T→ℝ) (F : T→E) : E := ∑ t,w t•F t

def cov (w : T→ℝ) (A B : T→E) : E :=
  avg w (fun t=>A t*B t)-avg w A*avg w B

theorem avg_const (w : T→ℝ) (hw : ∑ t,w t=1) (c : E) :
    avg w (fun _=>c)=c := by
  rw [avg,← Finset.sum_smul,hw,one_smul]

theorem avg_add (w : T→ℝ) (A B : T→E) :
    avg w (fun t=>A t+B t)=avg w A+avg w B := by
  simp [avg,smul_add,Finset.sum_add_distrib]

theorem avg_sub (w : T→ℝ) (A B : T→E) :
    avg w (fun t=>A t-B t)=avg w A-avg w B := by
  simp [avg,smul_sub,Finset.sum_sub_distrib]

theorem avg_mul_left (w : T→ℝ) (c : E) (F : T→E) :
    avg w (fun t=>c*F t)=c*avg w F := by
  simp [avg,Finset.mul_sum,mul_smul_comm]

theorem avg_mul_right (w : T→ℝ) (c : E) (F : T→E) :
    avg w (fun t=>F t*c)=avg w F*c := by
  simp [avg,Finset.sum_mul,smul_mul_assoc]

theorem avg_norm_bound (w : T→ℝ) (hw0 : ∀t,0≤w t) (hw : ∑t,w t=1)
    (F : T→E) (D : ℝ) (hF : ∀t,‖F t‖≤D) : ‖avg w F‖≤D := by
  calc
    ‖avg w F‖ ≤ ∑ t,‖w t•F t‖ := norm_sum_le _ _
    _ = ∑ t,w t*‖F t‖ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw0 t)]
    _ ≤ ∑t,w t*D := Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (hF t) (hw0 t))
    _ = D := by rw [←Finset.sum_mul,hw,one_mul]

theorem centered_norm_bound (w : T→ℝ) (hw0 : ∀t,0≤w t) (hw : ∑t,w t=1)
    (F : T→E) (D : ℝ) (hF : ∀ s t,‖F s-F t‖≤D) (t : T) :
    ‖F t-avg w F‖≤D := by
  rw [←avg_const w hw (F t),←avg_sub]
  exact avg_norm_bound w hw0 hw _ D (hF t)

theorem cov_centered (w : T→ℝ) (hw : ∑t,w t=1) (A B : T→E) :
    cov w A B=avg w (fun t=>(A t-avg w A)*(B t-avg w B)) := by
  unfold cov
  have he : (fun t=>(A t-avg w A)*(B t-avg w B)) =
      fun t=>A t*B t-A t*avg w B-avg w A*B t+avg w A*avg w B := by
    funext t; ring
  rw [he,avg_add,avg_sub,avg_sub,avg_mul_right,avg_mul_left,avg_const w hw]
  ring

theorem cov_single_bound (w : T→ℝ) (hw0 : ∀t,0≤w t) (hw : ∑t,w t=1)
    (A B : T→E) (dA dB : ℝ) (ha0 : 0≤dA) (_hb0 : 0≤dB)
    (ha : ∀s t,‖A s-A t‖≤dA) (hb : ∀s t,‖B s-B t‖≤dB) :
    ‖cov w A B‖≤dA*dB := by
  rw [cov_centered w hw]
  apply avg_norm_bound w hw0 hw
  intro t
  exact (norm_mul_le _ _).trans (mul_le_mul
    (centered_norm_bound w hw0 hw A dA ha t)
    (centered_norm_bound w hw0 hw B dB hb t) (norm_nonneg _) ha0)

omit [Fintype T] in
theorem avg_variation (w : U→ℝ) (hw0 : ∀t,0≤w t) (hw : ∑t,w t=1)
    (F : T→U→E) (D : ℝ) (hF : ∀s t u,‖F s u-F t u‖≤D) (s t : T) :
    ‖avg w (F s)-avg w (F t)‖≤D := by
  rw [←avg_sub]
  exact avg_norm_bound w hw0 hw _ D (hF s t)

def avgProd (w : T→ℝ) (v : U→ℝ) (F : T→U→E) : E :=
  avg w (fun t=>avg v (F t))

def covProd (w : T→ℝ) (v : U→ℝ) (A B : T→U→E) : E :=
  avgProd w v (fun t u=>A t u*B t u)-avgProd w v A*avgProd w v B

/-- Exact bilinear law of total covariance for the independent product
reference tag law, before any physical reweight or indicator restoration. -/
theorem cov_product_tower (w : T→ℝ) (v : U→ℝ) (A B : T→U→E) :
    covProd w v A B=avg w (fun t=>cov v (A t) (B t))+
      cov w (fun t=>avg v (A t)) (fun t=>avg v (B t)) := by
  unfold covProd avgProd cov
  rw [avg_sub]
  ring

end
end XuGap.NativeMixedTagCovariance947

#print axioms XuGap.NativeMixedTagCovariance947.avg_const
#print axioms XuGap.NativeMixedTagCovariance947.avg_add
#print axioms XuGap.NativeMixedTagCovariance947.avg_sub
#print axioms XuGap.NativeMixedTagCovariance947.avg_mul_left
#print axioms XuGap.NativeMixedTagCovariance947.avg_mul_right
#print axioms XuGap.NativeMixedTagCovariance947.avg_norm_bound
#print axioms XuGap.NativeMixedTagCovariance947.centered_norm_bound
#print axioms XuGap.NativeMixedTagCovariance947.cov_centered
#print axioms XuGap.NativeMixedTagCovariance947.cov_single_bound
#print axioms XuGap.NativeMixedTagCovariance947.avg_variation
#print axioms XuGap.NativeMixedTagCovariance947.cov_product_tower
