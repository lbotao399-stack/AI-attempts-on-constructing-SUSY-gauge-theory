import ActualOldSharpNativeChargeContactMove432
import XuGap.ActualU2VacuumSign

/-! Full literal original raw fieldWord charge anti-linear
covariance, distinct from improper spacetime generator.
True native J=liftSpin spinJ, actual nonzero gauge support
only for majorana conjugation, whole weighted zeros handled.
No D inverse/Pf division. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualU2VacuumSign ActualU2SpinReality ActualOldOrderedWordMixed432
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldOrderedWordStar432(N k:ℕ)(A:Matrix (Fin N) (Fin N) ℂ)
    (f:Fin k→Fin N→ℂ):
    star (orderedWord N k A f)=orderedWord N k (A.map star) (fun j i=>star (f j i)):=by
  unfold orderedWord
  split
  · split <;> simp
  · split
    · simp only [star_div₀,star_sum,star_mul,star_prod,Matrix.map_apply,star_pow,
        Complex.conj_natCast,Complex.conj_intCast]
      norm_num
    · simp

def actualOldChargeAntiSourceRow432 {k:ℕ}(f:Fin k→Slot n→ℂ):
    Fin k→Slot n→ℂ:=fun j i=>
  sourceRightMul432 (fun j a=>star (f j ((slotOrder n).symm a)))
    (-(orderedMatrix (J (n:=n)))) j (slotOrder n i)

theorem actualOldSourceRightMulAssoc432 {N k:ℕ}
    (f:Fin k→Fin N→ℂ)(A B:Matrix (Fin N) (Fin N) ℂ):
    sourceRightMul432 (sourceRightMul432 f A) B=sourceRightMul432 f (A*B):=by
  funext j i
  unfold sourceRightMul432
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem actualOldSourceRightMulOne432 {N k:ℕ}(f:Fin k→Fin N→ℂ):
    sourceRightMul432 f 1=f:=by
  classical
  funext j i
  simp [sourceRightMul432,Matrix.one_apply,Finset.sum_ite_eq']

theorem actualOldFieldWordChargeAnti432(β:ℝ)(U:Config n)(h:gaugeDensity β U≠0)(m:ℝ)
    (k:ℕ)(f:Fin k→Slot n→ℂ):
    star (fieldWord U m k f)=fieldWord U m k (actualOldChargeAntiSourceRow432 f):=by
  unfold fieldWord
  rw [actualOldOrderedWordStar432,←ordered_conj,actual_majorana_conj β U h,
    ordered_mul,ordered_mul,ordered_transpose]
  let T:=orderedMatrix (J (n:=n))
  have hT:T*T=-(1:Matrix (Fin (slotCount n)) (Fin (slotCount n)) ℂ):=by
    dsimp [T]
    rw [←ordered_mul,J_square,ordered_neg,ordered_one]
  have hrow:(fun j i=>star (f j ((slotOrder n).symm i)))=
    sourceRightMul432 (fun j i=>actualOldChargeAntiSourceRow432 f j ((slotOrder n).symm i)) T:=by
    simp only [actualOldChargeAntiSourceRow432,Equiv.apply_symm_apply]
    change _=sourceRightMul432 (sourceRightMul432 _ (-T)) T
    rw [actualOldSourceRightMulAssoc432,neg_mul,hT,neg_neg,actualOldSourceRightMulOne432]
  rw [hrow,actualOrderedWordCongruence432,show T.det=1 from ordered_J_det,one_mul]

theorem actualOldGaugeWeightedWordChargeAnti432(β:ℝ)(U:Config n)(m:ℝ)(k:ℕ)(f:Fin k→Slot n→ℂ):
    star ((gaugeDensity β U:ℂ)*fieldWord U m k f)=
      (gaugeDensity β U:ℂ)*fieldWord U m k (actualOldChargeAntiSourceRow432 f):=by
  by_cases h:gaugeDensity β U=0
  · simp [h]
  · rw [star_mul,Complex.conj_ofReal,actualOldFieldWordChargeAnti432 β U h m]

end
end XuGap
