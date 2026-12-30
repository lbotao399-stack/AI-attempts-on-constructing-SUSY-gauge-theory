import XuGap.WardImbalanceTransport
import XuGap.WardDefectSpin

/-!
# The two chiral masses in the ordered physical problem
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

variable {n : ℕ} [NeZero n]

def source (n : ℕ) (a b : ℂ) : Op n := weighted chir a b

def pencil (U : Config n) (a b : ℂ) : Op n := overlap U + source n a b * (1-overlap U)

theorem diagonal (U : Config n) (m : ℝ) :
    pencil U m m = massive U m := by
  rw [pencil,source,weighted_same,Algebra.smul_mul_assoc,one_mul,massive]
  push_cast
  module

omit [NeZero n] in
theorem scale (m z : ℂ) : source n (m*Complex.exp z) (m*Complex.exp (-z)) =
    m • weighted (chir (n := n)) (Complex.exp z) (Complex.exp (-z)) := by
  unfold source weighted
  module

open XuGap.WardDefect
open scoped Matrix.L2OpNorm
open NormedSpace

variable (U : Config n) {β : ℝ} (hu : gaugeDensity β U ≠ 0)

include hu

theorem other_side :
    (1 - overlap U) * opposite U = chir * (1 - overlap U) := by
  have h := contact_pair U 0 hu
  rw [← neg_sub (overlap U) 1,neg_mul,mul_neg]
  rw [show massive U 0 = overlap U by simp [massive]] at h
  exact congrArg Neg.neg h

theorem shift (m : ℝ) (z : ℂ) :
    pencil U (m*Complex.exp z) (m*Complex.exp (-z)) =
      exp ℂ ((z/2) • chir) * massive U m * exp ℂ ((z/2) • opposite U) := by
  conv_rhs => rw [← diagonal,pencil,source,weighted_same,Algebra.smul_mul_assoc,one_mul]
  rw [pencil,mul_add,add_mul,kinetic_transport _ _ _ (reflection U hu),
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mass_transport _ _ _ chir_sq (other_side U hu),
    scale,Algebra.smul_mul_assoc]

#print axioms XuGap.WardImbalance.source
#print axioms XuGap.WardImbalance.pencil
#print axioms XuGap.WardImbalance.diagonal
#print axioms XuGap.WardImbalance.scale
#print axioms XuGap.WardImbalance.other_side
#print axioms XuGap.WardImbalance.shift

end XuGap.WardImbalance
