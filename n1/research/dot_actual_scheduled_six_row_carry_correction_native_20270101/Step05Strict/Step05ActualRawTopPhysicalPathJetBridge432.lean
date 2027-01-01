import Step05ActualRawTopDirectPhysicalTaylor432
import OriginalActualNativePathJetPrice851

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def rawTopIdentityConfig432:Config n:=fun _=>1

theorem rawTopExpCoeffNativeStepJet432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(s:Step)(k:ℕ):
    rawTopPhysicalExpCoeff432 (rawTopPhysicalSignedMatrix432 A x s) k=
      ((k.factorial:ℂ)⁻¹) • stepJet rawTopIdentityConfig432
        (rawTopPhysicalStoredMatrix432 A) x s k:=by
  cases s <;> simp [rawTopPhysicalExpCoeff432,rawTopPhysicalSignedMatrix432,
    stepJet,rawTopIdentityConfig432,fund_one]

theorem rawTopFactorialChoose432(k j:ℕ)(h:j≤k):
    ((j.factorial:ℂ)⁻¹)*(((k-j).factorial:ℂ)⁻¹)=
      ((k.factorial:ℂ)⁻¹)*(k.choose j:ℂ):=by
  have h1:((j.factorial:ℂ))≠0:=by exact_mod_cast Nat.factorial_ne_zero j
  have h2:(((k-j).factorial:ℂ))≠0:=by exact_mod_cast Nat.factorial_ne_zero (k-j)
  have h3:((k.factorial:ℂ))≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have h4:(k.choose j:ℂ)*(j.factorial:ℂ)*((k-j).factorial:ℂ)=k.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp
  linear_combination -h4

/-- New direct raw coefficient is the actual original native
derivative-order finite pathJet divided by its factorial ONCE.
The source holds on the same raw top identity reference and
the actual physical predecessor for reverse links. -/
theorem rawTopPathCoeffNativePathJet432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(k:ℕ):
    rawTopPhysicalPathCoeff432 A x p k=
      ((k.factorial:ℂ)⁻¹) • pathJet rawTopIdentityConfig432
        (rawTopPhysicalStoredMatrix432 A) x p k:=by
  induction p generalizing x k with
  | nil=>
    by_cases h:k=0 <;> simp [rawTopPhysicalPathCoeff432,pathJet,h]
  | cons s p ih=>
    simp only [rawTopPhysicalPathCoeff432,pathJet,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hle:j≤k:=by have :=Finset.mem_range.mp hj;omega
    rw [rawTopExpCoeffNativeStepJet432,ih,smul_mul_smul_comm,smul_smul]
    rw [rawTopFactorialChoose432 k j hle]

theorem rawTopPhysicalPathCoeffPrice432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(k:ℕ)(B:ℝ)(hB:0≤B)
    (hA:∀e,‖rawTopPhysicalStoredMatrix432 A e‖≤B):
    ‖rawTopPhysicalPathCoeff432 A x p k‖≤
      ((k.factorial:ℝ)⁻¹)*((p.length:ℝ)*B)^k:=by
  rw [rawTopPathCoeffNativePathJet432,norm_smul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (actualPathJetPrice _ _ _ _ _ _ hB hA) (by positivity)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPathCoeffNativePathJet432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalPathCoeffPrice432
