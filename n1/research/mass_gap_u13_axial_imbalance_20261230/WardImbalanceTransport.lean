import XuGap.WardImbalanceExponential

/-!
# Transport through the overlap and its centered complement
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.OriginalMeasure
namespace XuGap.WardImbalance

variable {I : Type} [Fintype I] [DecidableEq I]

open scoped Matrix.L2OpNorm
open NormedSpace

variable (G H A : Matrix I I ℂ)

theorem signed_transport (s : ℂ) (h : A * H = (s • G) * A) (z : ℂ) :
    exp ℂ (z • G) * A * exp ℂ (z • H) = exp ℂ ((z+z*s) • G) * A := by
  have he : SemiconjBy A (z • H) ((z*s) • G) := by
    change A * (z • H) = ((z*s) • G) * A
    rw [Algebra.mul_smul_comm,h,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,smul_smul]
  have hc : Commute (z • G) ((z*s) • G) := by
    change z • G * ((z*s) • G) = ((z*s) • G) * (z • G)
    simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
    congr 1
    ring
  rw [mul_assoc,intertwine_exp _ _ _ he,← mul_assoc,← Matrix.exp_add_of_commute _ _ _ hc,
    add_smul]

theorem kinetic_transport (h : G * A = -(A * H)) (z : ℂ) :
    exp ℂ ((z/2) • G) * A * exp ℂ ((z/2) • H) = A := by
  have he : A * H = ((-1:ℂ) • G) * A := by rw [neg_smul,one_smul,neg_mul,h,neg_neg]
  rw [signed_transport _ _ _ _ he,show z/2+z/2*(-1) = 0 by ring,zero_smul,exp_zero,one_mul]

theorem mass_transport (hg : G * G = 1) (h : A * H = G * A) (z : ℂ) :
    exp ℂ ((z/2) • G) * A * exp ℂ ((z/2) • H) =
      weighted G (Complex.exp z) (Complex.exp (-z)) * A := by
  have he : A * H = ((1:ℂ) • G) * A := by rw [one_smul,h]
  rw [signed_transport _ _ _ _ he,show z/2+z/2*1 = z by ring,two_sides G hg]

#print axioms XuGap.WardImbalance.signed_transport
#print axioms XuGap.WardImbalance.kinetic_transport
#print axioms XuGap.WardImbalance.mass_transport

end XuGap.WardImbalance
