import ChargeLimit.MinorSums
import ChargeLimit.MinorVector

/-! Keep the constant subtraction. Its contribution to the bound
is six, and the total absolute coefficient in the quadratic part is six. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

def bilinearMatrix (u : Bool) :=
  chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))

lemma bilinear_norm (u : Bool) :
    (∑ α, ∑ β, ∑ _ : Fin 3, ‖bilinearMatrix u α β‖ * (1*1)) = 6 := by
  have e (α β : Fin 4) : bilinearMatrix u α β =
      !![0,(if u then 1 else 0 : ℂ),0,0;(if u then -1 else 0 : ℂ),0,0,0;
         0,0,0,(if u then 0 else -1 : ℂ);0,0,(if u then 0 else 1 : ℂ),0] α β := by
    fin_cases α <;> fin_cases β <;> cases u <;>
      simp [bilinearMatrix,chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,
        Matrix.one_apply] <;> norm_num
  simp only [e]
  cases u <;> simp [Fin.sum_univ_four] <;> norm_num

lemma quadratic_cover (x : Lattice N) (u : Bool) :
    Cover (plainBilinear x u) 6 := by
  rw [← bilinear_norm u]
  exact Cover.sum fun α => Cover.sum fun β => Cover.sum fun a =>
    ((gluino_cover (x,α,a)).mul (gluino_cover (x,β,a))).smul (bilinearMatrix u α β)

lemma constant_cover (N : ℕ+) : Cover (6 • (1 : Grassmann N)) 6 := by
  have h := (Cover.one (N:=N)).smul 6
  rw [show (6:ℂ) = ((6:ℕ):ℂ) from by norm_num,Nat.cast_smul_eq_nsmul] at h
  simpa using h

theorem bilinear_cover (x : Lattice N) (U : GaugeField (N*2)) (u : Bool) :
    Cover (latticeField x U (.bilinear u)) 12 := by
  rw [show (12:ℝ) = 6+6 by norm_num]
  exact (quadratic_cover x u).sub (constant_cover N)

end ChargeLimit.Minor
