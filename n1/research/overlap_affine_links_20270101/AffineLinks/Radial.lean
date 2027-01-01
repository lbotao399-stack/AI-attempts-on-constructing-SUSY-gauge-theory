import WilsonCompare.Distance
import WilsonCompare.Mix

/-! The determinant and the squared length of the real affine chord agree. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

theorem variance (A B C D : Mat2) (t : ℝ) :
    blend A B t * blend C D t =
      blend (A*C) (B*D) t - (t*(1-t)) • ((A-B)*(C-D)) := by
  simp only [blend,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul]
  module

theorem star_blend (A B : Mat2) (t : ℝ) :
    star (blend A B t) = blend (star A) (star B) t := by
  simp only [blend,star_add,star_smul,star_trivial]

variable (u v : SU2) (t : ℝ)

def gap := ‖fundamental u - fundamental v‖

theorem same_chord :
    star (fundamental u-fundamental v) * (fundamental u-fundamental v) =
      (gap u v)^2 • (1:Mat2) := by
  have k : fundamental u - fundamental v = fundamental u*(1-fundamental (u⁻¹*v)) := by
    rw [fund_mul,fund_inv,mul_sub,mul_one,← mul_assoc,fund_unitaryR,one_mul]
  rw [gap,fund_difference,fundamental_chord_sq,k,star_mul,mul_assoc,← mul_assoc
    (star (fundamental u)),fund_unitaryL,one_mul,fundamental_chord_matrix]
  exact Complex.coe_smul _ _

def segment := blend (fundamental u) (fundamental v) t
def loss := t*(1-t)*(gap u v)^2

theorem gram :
    star (segment u v t) * segment u v t = (1-loss u v t) • (1:Mat2) := by
  rw [segment,star_blend,variance,fund_unitaryL,fund_unitaryL,← star_sub,
    same_chord,smul_smul,blend,loss]
  module

end AffineLinks

#print axioms AffineLinks.variance
#print axioms AffineLinks.star_blend
#print axioms AffineLinks.same_chord
#print axioms AffineLinks.gram
