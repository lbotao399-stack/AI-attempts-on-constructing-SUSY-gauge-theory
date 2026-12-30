import TurnPrice

/-!
# The adjoint differential in the original three skew generators
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
def rootAdjoint (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ := fun i k =>
  colorCoeff (colorBasis k * colorBasis j - colorBasis j * colorBasis k) i

theorem rootAdjoint.entry (j i k : Fin 3) :
    (rootAdjoint j i k)^2 = if i ≠ k ∧ k ≠ j ∧ i ≠ j then 4 else 0 := by
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [rootAdjoint,colorBasis,colorCoeff,XuGap.ActualFiniteSU2OverlapU01.traceReal,
      Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl]

theorem rootAdjoint.trace (j : Fin 3) :
    Matrix.trace (rootAdjoint j * (rootAdjoint j)ᴴ) = 8 := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    star_trivial,← sq,rootAdjoint.entry]
  fin_cases j <;> simp (config := {decide := true}) [Fin.sum_univ_three] <;> norm_num

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootAdjoint.entry
#print axioms XuGap.MagneticGrid.Centered.rootAdjoint.trace

/-!
# The covariance times a rooted bond score is the original lifted gradient
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
variable {C H : Matrix ι ι ℝ} {T : Matrix (Fin 3) ι ℝ}
variable {Q : Matrix κ ι ℝ} {R : Matrix ι (Fin 3) ℝ} {E : Matrix κ (Fin 3) ℝ}
variable {A : Matrix (Fin 3) (Fin 3) ℝ} {α a e : ℝ}

def rootHessian (D : Matrix τ ι ℝ) (M : Matrix τ τ ℝ) (Q : Matrix κ ι ℝ) (α : ℝ) :=
  Dᴴ*M*D + α • (Qᴴ*Q)

theorem rootHessian.gradient {D : Matrix τ ι ℝ} (M : Matrix τ τ ℝ)
    (curl : D * R = 0) (pred : Q * R = E) :
    rootHessian D M Q α * R = α • (Qᴴ*E) := by
  rw [rootHessian,Matrix.add_mul,Matrix.mul_assoc, curl,Matrix.mul_zero,
    Matrix.smul_mul,Matrix.mul_assoc,pred,zero_add]

theorem rootHessian.response [DecidableEq ι] (h : C * H = 1) (p : 0 < α)
    (g : H * R = α • (Qᴴ * E)) : C * (Qᴴ*E) = α⁻¹ • R := by
  have z := congrArg (fun X => C*X) g
  dsimp only at z
  rw [← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_smul] at z
  exact (inv_smul_smul₀ p.ne' _).symm.trans (congrArg (α⁻¹ • ·) z).symm

def rootVariance (T : Matrix (Fin 3) ι ℝ) (C : Matrix ι ι ℝ) :=
  Matrix.trace (T*C*Tᴴ)

theorem rootVariance.nonneg (h : C.PosSemidef) (T : Matrix (Fin 3) ι ℝ) :
    0 ≤ rootVariance T C := by
  have e := h.mul_mul_conjTranspose_same T
  unfold rootVariance Matrix.trace
  apply Finset.sum_nonneg
  intro i _
  have d (X : Matrix (Fin 3) (Fin 3) ℝ) (s : X.PosSemidef) : 0 ≤ X i i := by
    simpa using s.2 (Pi.single i 1)
  exact d _ e

def rootCorrected (T : Matrix (Fin 3) ι ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Matrix κ (Fin 3) ℝ) (Q : Matrix κ ι ℝ) :=
  T - A*Eᴴ*Q

theorem rootCorrected.response (pred : Q*R = E) (reading : T*R = a • A)
    (v : Eᴴ*E = e • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    rootCorrected T A E Q * R = (a-e) • A := by
  rw [rootCorrected,Matrix.sub_mul,reading,Matrix.mul_assoc,pred,Matrix.mul_assoc,v,
    Matrix.mul_smul,Matrix.mul_one,sub_smul]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootHessian.gradient
#print axioms XuGap.MagneticGrid.Centered.rootHessian.response
#print axioms XuGap.MagneticGrid.Centered.rootVariance.nonneg
#print axioms XuGap.MagneticGrid.Centered.rootCorrected.response

/-!
# The exact variance paid by a linear correction of the coarse frame
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
variable {C H : Matrix ι ι ℝ} {T : Matrix (Fin 3) ι ℝ}
variable {Q : Matrix κ ι ℝ} {R : Matrix ι (Fin 3) ℝ} {E : Matrix κ (Fin 3) ℝ}
variable {A : Matrix (Fin 3) (Fin 3) ℝ} {α a e : ℝ}

theorem rootScore.cross (g : C * (Qᴴ*E) = α⁻¹ • R)
    (reading : T*R = a • A) :
    T * C * (A*Eᴴ*Q)ᴴ = (a/α) • (A*Aᴴ) := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc Qᴴ,← Matrix.mul_assoc,Matrix.mul_assoc T C,g,Matrix.mul_smul,
    reading,Matrix.smul_mul,Matrix.smul_mul,smul_smul,div_eq_mul_inv,mul_comm α⁻¹]

theorem rootScore.variance (p : C.PosSemidef) (g : C * (Qᴴ*E) = α⁻¹ • R)
    (pred : Q*R = E) (reading : T*R = a • A)
    (v : Eᴴ*E = e • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    rootVariance T C = rootVariance (rootCorrected T A E Q) C +
      (2*a-e)/α * Matrix.trace (A*Aᴴ) := by
  have w := rootScore.cross g reading
  have z := congrArg Matrix.conjTranspose w
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul,star_trivial,p.1.eq] at z
  rw [← Matrix.mul_assoc _ C] at z
  have u : (A*Eᴴ*Q)*R = e • A := by
    rw [Matrix.mul_assoc,pred,Matrix.mul_assoc,v,Matrix.mul_smul,Matrix.mul_one]
  have d := rootScore.cross g u
  unfold rootVariance rootCorrected
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,w,z,d]
  simp only [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  ring

theorem rootScore.lower (p : C.PosSemidef) (g : C * (Qᴴ*E) = α⁻¹ • R)
    (pred : Q*R = E) (j : Fin 3) (reading : T*R = a • rootAdjoint j)
    (v : Eᴴ*E = e • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    (2*a-e)/α * 8 ≤ rootVariance T C := by
  rw [rootScore.variance p g pred reading v,rootAdjoint.trace]
  exact le_add_of_nonneg_left (rootVariance.nonneg p _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootScore.cross
#print axioms XuGap.MagneticGrid.Centered.rootScore.variance
#print axioms XuGap.MagneticGrid.Centered.rootScore.lower
