import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Step14 lower-field calibration on the SAME physical raw source.
The finite Gram congruence uses one actual normalized bare law; no
equality of auxiliary maps or finite microscopic RP assumed. Bounds
use the positive Hermitian limiting low Gram supplied by Short. -/
noncomputable section
open Matrix Set Filter Topology
open scoped BigOperators
namespace Paper.Step14CommonFieldCalibration
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact finite comparison of two actual invertible renormalization
matrices on one raw field space, with shared raw moment matrix. -/
theorem common_raw_congruence (G Zf Zi If Ii : Matrix I I ℂ)
    (hf : If*Zf=1) (hi:Ii*Zi=1) :
    (Zi*If)*(Zf*G*Zfᴴ)*(Zi*If)ᴴ=Zi*G*Ziᴴ ∧
    (Zf*Ii)*(Zi*G*Ziᴴ)*(Zf*Ii)ᴴ=Zf*G*Zfᴴ := by
  have h1:(Zi*If)*Zf=Zi:=by rw [Matrix.mul_assoc,hf,Matrix.mul_one]
  have h2:(Zf*Ii)*Zi=Zf:=by rw [Matrix.mul_assoc,hi,Matrix.mul_one]
  constructor
  · calc
      _=((Zi*If)*Zf)*G*((Zi*If)*Zf)ᴴ:=by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _=_:=by rw [h1]
  · calc
      _=((Zf*Ii)*Zi)*G*((Zf*Ii)*Zi)ᴴ:=by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _=_:=by rw [h2]

theorem common_change_inverse (Zf Zi If Ii : Matrix I I ℂ)
    (hfl:If*Zf=1) (hfr:Zf*If=1) (hil:Ii*Zi=1) (hir:Zi*Ii=1) :
    (Zi*If)*(Zf*Ii)=1 ∧ (Zf*Ii)*(Zi*If)=1 := by
  constructor
  · rw [Matrix.mul_assoc,←Matrix.mul_assoc If Zf Ii,hfl,Matrix.one_mul,hir]
  · rw [Matrix.mul_assoc,←Matrix.mul_assoc Ii Zi If,hil,Matrix.one_mul,hfr]

def quad (G:Matrix I I ℂ) (v:I→ℂ) : ℂ :=
  ∑ k, (∑ j,v j*G j k)*star (v k)

omit [DecidableEq I] in
theorem congruence_diag (R G:Matrix I I ℂ) (i:I) :
    (R*G*Rᴴ) i i=quad G (fun j=>R i j) := by
  simp [quad,Matrix.mul_apply,Matrix.conjTranspose_apply]

omit [DecidableEq I] in
/-- Actual fixed low-field reflected Gram floor yields a uniform bound
on each row of the change-of-coordinate matrix. The positive floor
is a quantitative source input, not positivity of arbitrary finite
microscopic densities. -/
theorem low_gram_row_bound (R G G':Matrix I I ℂ) (c C:ℝ)
    (hcong:G'=R*G*Rᴴ) (hfloor:∀ v,c*(∑ j,Complex.normSq (v j))≤(quad G v).re)
    (hceil:∀ i,(G' i i).re≤C) (i:I) :
    c*(∑ j,Complex.normSq (R i j))≤C := by
  have h:=hfloor (fun j=>R i j)
  have hc:=hceil i
  rw [hcong,congruence_diag] at hc
  exact h.trans hc

omit [DecidableEq I] in
theorem low_gram_entry_bound (R G G':Matrix I I ℂ) (c C:ℝ)
    (hc:0<c)
    (hcong:G'=R*G*Rᴴ) (hfloor:∀ v,c*(∑ j,Complex.normSq (v j))≤(quad G v).re)
    (hceil:∀ i,(G' i i).re≤C) (i j:I) :
    Complex.normSq (R i j)≤C/c := by
  apply (le_div_iff₀ hc).2
  have hsum:Complex.normSq (R i j)≤∑ a,Complex.normSq (R i a):=
    Finset.single_le_sum (fun a _=>Complex.normSq_nonneg _) (Finset.mem_univ j)
  have hh := (mul_le_mul_of_nonneg_left hsum hc.le).trans
      (low_gram_row_bound R G G' c C hcong hfloor hceil i)
  simpa [mul_comm] using hh

/-- Every fixed ordered word uses the SAME finite field-matrix
renormalization. No new Z chosen per external word degree. -/
def tensorChange {k:ℕ} (R:Matrix I I ℂ) (M:(Fin k→I)→ℂ)
    (l:Fin k→I):ℂ :=
  ∑ a:Fin k→I,(∏ i,R (l i) (a i))*M a

omit [DecidableEq I] in
theorem tensorChange_tendsto {k:ℕ} (R:ℕ→Matrix I I ℂ) (Rlim:Matrix I I ℂ)
    (M:ℕ→(Fin k→I)→ℂ) (Mlim:(Fin k→I)→ℂ)
    (hR:∀ i j,Tendsto (fun n=>R n i j) atTop (𝓝 (Rlim i j)))
    (hM:∀ a,Tendsto (fun n=>M n a) atTop (𝓝 (Mlim a)))
    (l:Fin k→I) :
    Tendsto (fun n=>tensorChange (R n) (M n) l) atTop
      (𝓝 (tensorChange Rlim Mlim l)) := by
  unfold tensorChange
  apply tendsto_finsetSum
  intro a _
  exact (tendsto_finsetProd _ (fun i _=>hR (l i) (a i))).mul (hM a)

end Paper.Step14CommonFieldCalibration

#print axioms Paper.Step14CommonFieldCalibration.common_raw_congruence
#print axioms Paper.Step14CommonFieldCalibration.common_change_inverse
#print axioms Paper.Step14CommonFieldCalibration.low_gram_row_bound
#print axioms Paper.Step14CommonFieldCalibration.low_gram_entry_bound
#print axioms Paper.Step14CommonFieldCalibration.tensorChange_tendsto
