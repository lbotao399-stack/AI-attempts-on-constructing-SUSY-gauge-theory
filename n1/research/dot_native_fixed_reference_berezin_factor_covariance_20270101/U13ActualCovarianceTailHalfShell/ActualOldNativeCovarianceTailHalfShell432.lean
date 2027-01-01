import ActualOldNativeDetTailHalfWordShell432
/-! Genuine original covariance determinant tail, using the
fixed u=0 E=A symCov−I (distinct from shifted window-tail E_u).
Exact sign and 1/(2n), no signed cancellation; preserve all
ordered repeated scalar coordinates. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {E:Type}[Fintype E][DecidableEq E]
local notation "G"=>E×Fin 3
theorem actualOldNativeCovarianceTailCoefficientAbs432
    (A Aflat:Matrix G G ℝ)(O Oflat:NativeWindowRoster G)(i:G)(k:ℕ)(w:Fin k→G):
    |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)|
      ≤|actualWindowOrderedWord432 (A*actualSymCovariance A O-1) i i k w|:=by
  simp only [actualFirstPhysicalDeterminantNegativeLog432,actualFirstDeterminantNegativeLog432,abs_mul,abs_div,abs_neg,abs_pow,abs_one,one_pow]
  have hp:0≤(2*(k+1:ℕ):ℝ):=by positivity
  rw [abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg (by positivity : 0≤((k+1:ℕ):ℝ))]
  have h:1/(2*(k+1:ℕ):ℝ)≤1:=by
    apply (div_le_iff₀ (by positivity :0<(2*(k+1:ℕ):ℝ))).2
    push_cast
    nlinarith [show (0:ℝ)≤(k:ℝ) from Nat.cast_nonneg k]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (one_mul _)
theorem actualOldNativeCovarianceTailHalfShell432
    (A Aflat:Matrix G G ℝ)(O Oflat:NativeWindowRoster G)
    (d:G→G→ℝ)(σ Ecap S:ℝ)(hσ:0≤σ)(hE:0≤Ecap)(hS:0≤S)
    (hd:∀i j,0≤d i j)
    (hShell:∀i:G,∑j:G,Real.exp (-(σ/4)*d i j)≤S)
    (hEntry:∀i j,|(A*actualSymCovariance A O-1) i j|≤Ecap*Real.exp (-σ*d i j))
    (i:G)(k:ℕ):
    (∑w:Fin k→G,Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)| *
      Real.exp (σ/4*actualOldNativeDetWordDistance432 d i i k w))≤
        Real.sqrt Ecap*(Real.sqrt Ecap*S)^k:=by
  let T:=A*actualSymCovariance A O-1
  have hpoint (w:Fin k→G):
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)| *
        Real.exp (σ/4*actualOldNativeDetWordDistance432 d i i k w)≤
      (Real.sqrt Ecap)^(k+1)*Real.exp (-(σ/4)*actualOldNativeDetWordDistance432 d i i k w):=by
    let D:=actualOldNativeDetWordDistance432 d i i k w
    have h1:=actualOldNativeCovarianceTailCoefficientAbs432 A Aflat O Oflat i k w
    have h2:|actualWindowOrderedWord432 T i i k w|≤Ecap^(k+1)*Real.exp (-σ*D):=
      actualOldNativeDetOrderedWordAbsPrice432 d σ Ecap hE T hEntry i i k w
    have h3:=mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h1.trans h2)) (Real.exp_nonneg (σ/4*D))
    have he:Real.sqrt (Ecap^(k+1)*Real.exp (-σ*D))=(Real.sqrt Ecap)^(k+1)*Real.exp (-σ*D/2):=by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity),mul_pow]
      have hp:((Real.sqrt Ecap)^(k+1))^2=Ecap^(k+1):=by rw [pow_right_comm,Real.sq_sqrt hE]
      have hExp:(Real.exp (-σ*D/2))^2=Real.exp (-σ*D):=by rw [pow_two,←Real.exp_add];congr 1;ring
      rw [hp,hExp]
    rw [he] at h3
    refine h3.trans_eq ?_
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  calc
    _≤∑w:Fin k→G,(Real.sqrt Ecap)^(k+1)*Real.exp (-(σ/4)*actualOldNativeDetWordDistance432 d i i k w):=
      Finset.sum_le_sum (fun w _=>hpoint w)
    _=(Real.sqrt Ecap)^(k+1)*(∑w:Fin k→G,Real.exp (-(σ/4)*actualOldNativeDetWordDistance432 d i i k w)):=by rw [←Finset.mul_sum]
    _≤(Real.sqrt Ecap)^(k+1)*S^k:=mul_le_mul_of_nonneg_left
      (actualOldNativeDetWordShell432 d (σ/4) S (by positivity) hS hd hShell i i k) (by positivity)
    _=_:=by rw [pow_succ,mul_pow];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCovarianceTailCoefficientAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCovarianceTailHalfShell432
