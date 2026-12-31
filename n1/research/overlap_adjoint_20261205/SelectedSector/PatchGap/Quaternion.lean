import PatchGap.Strict

/-! The original weighted SU(2) connector mean lies in the real quaternion subspace. Its norm squared is exactly the half trace and is the real determinant. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

def realQuaternion (M : Mat2) := M.adjugate = star M
def squared (M : Mat2) := scalar (M * star M)
def normRadius (M : Mat2) := Real.sqrt (squared M)
def normalize (M : Mat2) := (normRadius M)⁻¹ • M

theorem quaternion (g : SU2) : realQuaternion (fundamental g) :=
  HeldChart.adjoint g

theorem quaternion_sum {I : Type} [Fintype I] (w : I → ℝ) (M : I → Mat2)
    (h : ∀ i, realQuaternion (M i)) : realQuaternion (∑ i, w i • M i) := by
  change HeldChart.adj (∑ i, w i • M i) = _
  rw [map_sum,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul,star_trivial,← Complex.coe_smul, map_smul,Complex.coe_smul]
  exact congrArg (fun X => w i • X) (h i)

theorem squared_one : squared 1 = 1 := by rw [squared,star_one,mul_one,scalar_one]

theorem coord_real (c : Fin 3) (M : Mat2) : coord c (M*star M) = 0 := by
  have k := coord_star c (M*star M)
  rw [star_mul,star_star] at k
  linarith

theorem det_real {M : Mat2} (q : realQuaternion M) : M.det = (squared M : ℂ) := by
  have b : M * star M = M.det • (1:Mat2) := by
    rw [← q,Matrix.mul_adjugate]
  have u := congrArg star b
  rw [star_mul,star_star,b,star_smul,star_one] at u
  have f : M.det = star M.det := by
    simpa using congrArg (fun A : Mat2 => A 0 0) u
  have e := congrArg Complex.im f
  simp only [Complex.star_def,Complex.conj_im] at e
  have r : M.det = (M.det.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have a : squared M = M.det.re := by
    rw [squared,b,r,Complex.coe_smul,map_smul,scalar_one,smul_eq_mul,mul_one,Complex.ofReal_re]
  rw [a]
  exact r

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.realQuaternion
#print axioms XuGap.PatchGap.squared
#print axioms XuGap.PatchGap.normRadius
#print axioms XuGap.PatchGap.normalize
#print axioms XuGap.PatchGap.quaternion
#print axioms XuGap.PatchGap.quaternion_sum
#print axioms XuGap.PatchGap.squared_one
#print axioms XuGap.PatchGap.coord_real
#print axioms XuGap.PatchGap.det_real
