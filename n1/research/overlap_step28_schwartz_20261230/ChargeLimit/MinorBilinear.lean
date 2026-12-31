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

lemma gluino_priced (ρ : ℝ) (p : Component N) : Cover (gluino p) ρ ρ := by
  simpa only [field_single,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using
    Cover.priced (ρ:=ρ) (N:=N) (EuclideanSpace.single p 1)

lemma quadratic_priced (ρ : ℝ) (x : Lattice N) (u : Bool) :
    Cover (plainBilinear x u) (6 * ρ^2) ρ := by
  rw [← bilinear_norm u]
  simp only [Finset.sum_mul,mul_one,sq]
  exact Cover.sum fun α => Cover.sum fun β => Cover.sum fun a =>
    ((gluino_priced ρ (x,α,a)).mul (gluino_priced ρ (x,β,a))).smul (bilinearMatrix u α β)

lemma quadratic_cover (x : Lattice N) (u : Bool) :
    Cover (plainBilinear x u) 6 := by
  simpa only [one_pow,mul_one] using quadratic_priced 1 x u

lemma constant_cover (N : ℕ+) {ρ : ℝ} : Cover (6 • (1 : Grassmann N)) 6 ρ := by
  have h := (Cover.one (N:=N) (ρ:=ρ)).smul 6
  rw [show (6:ℂ) = ((6:ℕ):ℂ) from by norm_num,Nat.cast_smul_eq_nsmul] at h
  simpa using h

theorem bilinear_priced (ρ : ℝ) (x : Lattice N) (U : GaugeField (N*2)) (u : Bool) :
    Cover (latticeField x U (.bilinear u)) (6 * ρ^2 + 6) ρ :=
  (quadratic_priced ρ x u).sub (constant_cover N)

theorem bilinear_cover (x : Lattice N) (U : GaugeField (N*2)) (u : Bool) :
    Cover (latticeField x U (.bilinear u)) 12 := by
  rw [show (12:ℝ) = 6+6 by norm_num]
  exact (quadratic_cover x u).sub (constant_cover N)

end ChargeLimit.Minor
