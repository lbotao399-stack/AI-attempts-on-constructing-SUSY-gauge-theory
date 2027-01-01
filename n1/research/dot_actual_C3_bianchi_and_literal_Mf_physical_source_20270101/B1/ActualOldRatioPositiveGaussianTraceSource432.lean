import ActualOldRatioPositiveGaussianDiagonalTraceMoment432

/-! Exact actual covariance trace supplier for diagonal
ratio endpoint tilt on one selected physical Gaussian.
Spectral diagonal receipt for the same positive matrix
is retained; no ambient dimension bound is needed. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (B U:Matrix I I ℝ)(d λ:I→ℝ)(p s2:ℝ)
variable (hU:U.transpose*U=1)
variable (hEig:(2*p)•(B*Matrix.diagonal d*B)=U*Matrix.diagonal λ*U.transpose)
variable (hp:0≤p)(hd:∀i,0≤d i)
variable (hCov:∀i,(B*B) i i≤s2)

/-- Exact trace of the same actual PSD tilt, not a generic
per-site count. Cyclic trace yields true covariance diagonal
times actual endpoint weight. -/
theorem actualOldRatioPositiveGaussianTraceIdentity432:
    (∑i:I,λ i)=2*p*(∑i:I,d i*(B*B) i i):=by
  have h:=congrArg Matrix.trace hEig
  have h1:Matrix.trace (U*Matrix.diagonal λ*U.transpose)=∑i:I,λ i:=by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hU,Matrix.one_mul]
    exact Matrix.trace_diagonal _
  have h2:Matrix.trace(B*Matrix.diagonal d*B)=∑i:I,d i*(B*B) i i:=by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
    change Matrix.trace (Matrix.diagonal d*(B*B))=_
    unfold Matrix.trace
    simp [Matrix.diagonal_mul]
  rw [Matrix.trace_smul,h1,h2,smul_eq_mul] at h
  exact h.symm

theorem actualOldRatioPositiveGaussianTraceSource432:
    (∑i:I,λ i)≤2*p*s2*(∑i:I,d i):=by
  rw [actualOldRatioPositiveGaussianTraceIdentity432 B U d λ p hU hEig]
  have h:(∑i:I,d i*(B*B) i i)≤∑i:I,d i*s2:=
    Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hCov i) (hd i))
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    (by rw [←Finset.sum_mul];ring)

end
end Step17Source.Occupied.Marked
