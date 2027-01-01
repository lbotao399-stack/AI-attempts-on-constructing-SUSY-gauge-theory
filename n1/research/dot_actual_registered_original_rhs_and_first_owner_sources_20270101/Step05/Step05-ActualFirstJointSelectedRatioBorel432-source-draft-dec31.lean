import ActualSelectedRatioOccurrence432
import Step05ActualFirstJointFrozenUsedMandatoryMeasurable432

/-! Actual original first selected ratio occurrence Borel on the
same true global fixed-mask Gram/window roster and moving frozen
row source j. The full actual covariance defect chain is NOT
replaced by the used inverse. Selected endpoint loc is the
same literal Used coordinate embedding. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Par G I:Type*}[MeasurableSpace Par][Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(source:Par→G→ℝ)
variable (hsrc:∀i,Measurable (fun p=>source p i))
variable (β:ℂ)(g:ℝ)(loc:I↪G)

theorem actualFirstRatioCoefficientBorel432 (q:RatioLabel G I):
    Measurable (fun p=>ratioCoefficient A O (source p) β g loc q):=by
  have hMean:∀i,Measurable (fun p=>actualFullMean A O (source p) i):=by
    intro i
    unfold actualFullMean
    simp only [Matrix.mulVec,Matrix.neg_apply,dotProduct]
    exact (Finset.measurable_sum _ (fun j _=>measurable_const.mul (hsrc j))).neg
  cases q with
  | linear i=>
    unfold ratioCoefficient
    have hres:Measurable (fun p=>(A *ᵥ actualFullMean A O (source p)+source p) (loc i)):=by
      simp only [Pi.add_apply,Matrix.mulVec,dotProduct]
      exact (Finset.measurable_sum _ (fun j _=>measurable_const.mul (hMean j))).add (hsrc (loc i))
    exact measurable_const.mul (Complex.measurable_ofReal.comp hres)
  | quadratic i j x l=>exact measurable_const

theorem actualFirstJointRatioExponentBorel432 (q:RatioLabel G I):
    Measurable (fun x:Par×(I→ℝ)=>ratioExponent A O (source x.1) β g loc x.2 q):=by
  have hC:Measurable (fun x:Par×(I→ℝ)=>ratioCoefficient A O (source x.1) β g loc q):=
    (actualFirstRatioCoefficientBorel432 A O source hsrc β g loc q).comp measurable_fst
  have he:Measurable (fun x:Par×(I→ℝ)=>((ratioEndpoints q).map (fun i=>(x.2 i:ℂ))).prod):=by
    generalize ratioEndpoints q=l
    induction l with
    | nil=>exact measurable_const
    | cons i l ih=>
      exact ((Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd))).mul ih
  exact hC.mul he

theorem actualFirstJointSelectedRatioBorel432 (q:RatioLabel G I):
    Measurable (fun x:Par×(I→ℝ)=>Complex.exp (ratioExponent A O (source x.1) β g loc x.2 q)-1):=
  (Complex.measurable_exp.comp (actualFirstJointRatioExponentBorel432 A O source hsrc β g loc q)).sub
    measurable_const

theorem actualFirstJointSelectedRatioPriceBorel432(q:RatioLabel G I):
    Measurable (fun p=>ratioPrice A O (source p) β g loc q):=
  Real.measurable_sqrt.comp (actualFirstRatioCoefficientBorel432 A O source hsrc β g loc q).norm

end
end Step17Source.Occupied.Marked
