import Step05ActualOriginalPhysicalFineAnalytic432
import Step05ActualRawTopPhysicalChordSquareSeries432Rebound
import Step05ActualOriginalScalarTaylorLinear432
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Exact actual physical Wilson chord squared analytic germ and
vanishing constant/linear Taylor coefficients. The constant is
literal zero-field Wilson face. The linear derivative vanishes
at the actual nonnegative chord-square minimum, not by dropping
the first physical row. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopOriginalActualChordValue432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(q:HistTwo)(w:ℝ):ℝ:=
  chord (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A w) x
    (orderedFaceAxis q 0) (orderedFaceAxis q 1))^2

theorem rawTopOriginalActualChordMass432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(q:HistTwo):
    Summable (fun k=>‖rawTopPhysicalChordSquareCoeff432 A x (orderedFaceAxis q 0) (orderedFaceAxis q 1) k‖):=by
  let p:=rawTopPhysicalFaceRoute432 (orderedFaceAxis q 0) (orderedFaceAxis q 1)
  let P:=fun k=>rawTopPhysicalPathCoeff432 A x p k
  have hP:Summable (fun k=>‖P k‖):=by
    simpa [P] using rawTopPhysicalPathSeriesNorm432 A 1 x p
  have hCLM:Summable (fun k=>‖rawTopScalarPartCLM432 (P k)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>rawTopScalarPartCLM432.le_opNorm _) (hP.mul_left _)
  have hdelta:Summable (fun k:ℕ=>‖if k=0 then (2:ℝ) else 0‖):=by
    have he : (fun k:ℕ=>‖if k=0 then (2:ℝ) else 0‖)=(fun k=>if k=0 then (2:ℝ) else 0):=by
      funext k; split <;> norm_num
    rw [he]
    exact (hasSum_ite_eq 0 (2:ℝ)).summable
  have hnorm:=hdelta.add (hCLM.mul_left (2:ℝ))
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ hnorm
  intro k
  unfold rawTopPhysicalChordSquareCoeff432
  have he:(2:ℝ)*(if k=0 then 1 else 0)=if k=0 then 2 else 0:=by split <;> simp
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  simp [P,p,Real.norm_eq_abs,abs_mul]

theorem rawTopOriginalActualChordAnalytic432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(q:HistTwo):AnalyticAt ℝ (rawTopOriginalActualChordValue432 N A x q) 0:=by
  apply rawTopOriginalPhysicalScalarAnalytic432 _
    (rawTopPhysicalChordSquareCoeff432 A x (orderedFaceAxis q 0) (orderedFaceAxis q 1)) 1 (by norm_num)
  · simpa using rawTopOriginalActualChordMass432 N A x q
  · intro w _
    exact (rawTopPhysicalChordSquareHasSum432 A w x (orderedFaceAxis q 0) (orderedFaceAxis q 1)).tsum_eq.symm

theorem rawTopOriginalActualChordValueZero432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(q:HistTwo):rawTopOriginalActualChordValue432 N A x q 0=0:=by
  have h:=rawTopPhysicalChordSquareHasSum432 A 0 x (orderedFaceAxis q 0) (orderedFaceAxis q 1)
  have hz:rawTopPhysicalChordSquareCoeff432 A x (orderedFaceAxis q 0) (orderedFaceAxis q 1) 0=0:=by
    unfold rawTopPhysicalChordSquareCoeff432
    rw [rawTopPhysicalPathCoeffZero432]
    simp [rawTopScalarPartCLM432,rawTopScalarPartLinear432]
  have he:(fun k:ℕ=>(0:ℝ)^k*rawTopPhysicalChordSquareCoeff432 A x
      (orderedFaceAxis q 0) (orderedFaceAxis q 1) k)=(fun _=>0):=by
    funext k
    by_cases hk:k=0
    · subst k;simp [hz]
    · simp [hk]
  rw [he] at h
  exact h.unique (hasSum_zero)

theorem rawTopOriginalActualChordOrder432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(q:HistTwo):
    rawTopNormalizedTaylor432 (rawTopOriginalActualChordValue432 N A x q) 0=0∧
    rawTopNormalizedTaylor432 (rawTopOriginalActualChordValue432 N A x q) 1=0:=by
  have hz:=rawTopOriginalActualChordValueZero432 N A x q
  have hmin:IsLocalMin (rawTopOriginalActualChordValue432 N A x q) 0:=by
    apply Filter.Eventually.of_forall
    intro t
    rw [hz]
    exact sq_nonneg _
  constructor
  · simp [rawTopNormalizedTaylor432,iteratedDeriv_zero,hz]
  · simp [rawTopNormalizedTaylor432,iteratedDeriv_one,hmin.deriv_eq_zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalActualChordMass432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalActualChordAnalytic432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalActualChordValueZero432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalActualChordOrder432
