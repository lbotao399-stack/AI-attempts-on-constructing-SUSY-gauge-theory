import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
/-! The literal finite Gaussian Wick moment used by original Mixed(4),
including all three actual pairings to the cubic. No conjugation and
no removal of the quadratic color trace by formal oddness. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedCubicMoment432
variable {I:Type*}[Fintype I]

def mean3 (m:I→ℝ)(C:Matrix I I ℝ)(i j k:I):ℝ:=
  m i*m j*m k + m i*C j k + m j*C i k + m k*C i j

def mean4 (m:I→ℝ)(C:Matrix I I ℝ)(i j k l:I):ℝ:=
  m i*m j*m k*m l +
  C i j*m k*m l + C i k*m j*m l + C i l*m j*m k +
  C j k*m i*m l + C j l*m i*m k + C k l*m i*m j +
  C i j*C k l + C i k*C j l + C i l*C j k

omit [Fintype I] in
theorem actual_cov_linear_cubic_wick (m:I→ℝ)(C:Matrix I I ℝ)(i j k l:I):
    mean4 m C i j k l-m i*mean3 m C j k l=
      C i j*(m k*m l+C k l)+C i k*(m j*m l+C j l)+C i l*(m j*m k+C j k):=by
  unfold mean4 mean3
  ring

def cubicGrad (T:I→I→I→ℝ)(F:I→I→ℝ)(j:I):ℝ:=
  ∑ k:I,∑ l:I,(T j k l+T k j l+T k l j)*F k l

theorem actual_recombine_cubic_gradient (T:I→I→I→ℝ)(C:Matrix I I ℝ)(F:I→I→ℝ)(i:I):
    (∑j:I,∑k:I,∑l:I,T j k l*(C i j*F k l+C i k*F j l+C i l*F j k))=
      ∑j:I,C i j*cubicGrad T F j:=by
  have h1:(∑j:I,∑k:I,∑l:I,T j k l*(C i j*F k l))=
      ∑j:I,C i j*(∑k:I,∑l:I,T j k l*F k l):=by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h2:(∑j:I,∑k:I,∑l:I,T j k l*(C i k*F j l))=
      ∑j:I,C i j*(∑k:I,∑l:I,T k j l*F k l):=by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h3:(∑j:I,∑k:I,∑l:I,T j k l*(C i l*F j k))=
      ∑j:I,C i j*(∑k:I,∑l:I,T k l j*F k l):=by
    calc
      _=∑j:I,∑l:I,∑k:I,T j k l*(C i l*F j k):=by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _=∑l:I,∑j:I,∑k:I,T j k l*(C i l*F j k):=by rw [Finset.sum_comm]
      _=_:=by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
  simp only [mul_add,Finset.sum_add_distrib]
  -- h1/h2/h3 relate exactly the three ordered placements to the gradient.
  rw [h1,h2,h3]
  unfold cubicGrad
  simp only [add_mul,mul_add,Finset.sum_add_distrib]

theorem actual_cov_cubic_gradient (T:I→I→I→ℝ)(m:I→ℝ)(C:Matrix I I ℝ)(i:I):
    (∑j:I,∑k:I,∑l:I,T j k l*(mean4 m C i j k l-m i*mean3 m C j k l))=
      ∑j:I,C i j*cubicGrad T (fun k l=>m k*m l+C k l) j:=by
  simp_rw [actual_cov_linear_cubic_wick]
  exact actual_recombine_cubic_gradient T C _ i

theorem cubicGrad_add (T:I→I→I→ℝ)(F H:I→I→ℝ)(j:I):
    cubicGrad T (fun k l=>F k l+H k l) j=cubicGrad T F j+cubicGrad T H j:=by
  simp [cubicGrad,mul_add,Finset.sum_add_distrib]

end XuGap.OriginalActualMixedCubicMoment432
#print axioms XuGap.OriginalActualMixedCubicMoment432.actual_cov_linear_cubic_wick
#print axioms XuGap.OriginalActualMixedCubicMoment432.actual_recombine_cubic_gradient
#print axioms XuGap.OriginalActualMixedCubicMoment432.actual_cov_cubic_gradient
#print axioms XuGap.OriginalActualMixedCubicMoment432.cubicGrad_add
