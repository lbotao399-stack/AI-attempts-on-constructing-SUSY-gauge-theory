import ActualOldReverseFrozenHeldJointSource432
import B7ActualOldOneUsedRatio432

/-! Actual ratio joint Borel on held UF × Used. Copied
L, all-window geometry and full Gram fixed over UF at
actual fixed V/T/sector. Only true full selected source
through frozen f moves; linear actual residual uses
same full window mean, quadratic path fixed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualSelectedGramWindowBinding851 ActualSelectedWindowMean851
  ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z G I:Type*}[MeasurableSpace Z][Fintype G][DecidableEq G]
  [Fintype I][DecidableEq I]
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(Src:Z→G→ℝ)
variable (hS:∀i,Measurable (fun z=>Src z i))
variable (β:ℂ)(g:ℝ)(loc:I↪G)

theorem actualOldRatioFullMeanMeasurable432(i:G):
    Measurable (fun z=>actualFullMean A O (Src z) i):=by
  unfold actualFullMean
  simp only [Matrix.neg_mulVec,Pi.neg_apply,Matrix.mulVec,dotProduct]
  exact (Finset.measurable_sum _ (fun j _=>measurable_const.mul (hS j))).neg

theorem actualOldRatioCoefficientMeasurable432(q:RatioLabel G I):
    Measurable (fun z=>ratioCoefficient A O (Src z) β g loc q):=by
  cases q with
  | linear i=>
    unfold ratioCoefficient
    apply measurable_const.mul
    apply Complex.measurable_ofReal.comp
    simp only [Pi.add_apply]
    apply Measurable.add _ (hS _)
    unfold Matrix.mulVec dotProduct
    exact Finset.measurable_sum _ (fun j _=>
      measurable_const.mul (actualOldRatioFullMeanMeasurable432 A O Src hS j))
  | quadratic i j x l=>exact measurable_const

theorem actualOldRatioExponentJointMeasurable432(q:RatioLabel G I):
    Measurable (fun z:Z×(I→ℝ)=>ratioExponent A O (Src z.1) β g loc z.2 q):=by
  unfold ratioExponent
  apply ((actualOldRatioCoefficientMeasurable432 A O Src hS β g loc q).comp measurable_fst).mul
  cases q with
  | linear i=>
    simp only [ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)
  | quadratic i j x l=>
    simp only [ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact (Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      (Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))

theorem actualOldSelectedRatioMayerJointMeasurable432(q:RatioLabel G I):
    Measurable (fun z:Z×(I→ℝ)=>Complex.exp
      (ratioExponent A O (Src z.1) β g loc z.2 q)-1):=
  (Complex.measurable_exp.comp (actualOldRatioExponentJointMeasurable432 A O Src hS β g loc q)).sub
    measurable_const

/-- This applies to the actual selected source with fixed
copied L and actual moving frozen offsets. -/
variable {J R:Type*}[Fintype R]
variable (w:Windows J G)(rows:Z→Rows G R)
variable (hL:∀z z', (rows z).L=(rows z').L)
variable (hf:∀r,Measurable (fun z=>(rows z).f r))

theorem actualOldFrozenFullSelectedSourceMeasurable432(z0:Z)(i:G):
    Measurable (fun z=>fullSelectedSource w (rows z) i):=by
  unfold fullSelectedSource
  apply Finset.measurable_sum _
  intro r _
  have he:(fun z=>w.coeff (rows z) r i)=fun _ : Z=>w.coeff (rows z0) r i:=by
    funext z
    simp [Windows.coeff,hL z z0]
  rw [he]
  exact measurable_const.mul (hf r)

theorem actualOldFrozenRatioJointMeasurable432(z0:Z)(q:RatioLabel G I):
    Measurable (fun z:Z×(I→ℝ)=>Complex.exp (ratioExponent
      (fullSelectedGram w (rows z.1)) O (fullSelectedSource w (rows z.1))
      β g loc z.2 q)-1):=by
  have hGram:∀z,fullSelectedGram w (rows z)=fullSelectedGram w (rows z0):=by
    intro z
    ext i j
    simp [fullSelectedGram,Windows.coeff,hL z z0]
  simp_rw [hGram]
  exact actualOldSelectedRatioMayerJointMeasurable432 (fullSelectedGram w (rows z0)) O
    (fun z=>fullSelectedSource w (rows z))
    (actualOldFrozenFullSelectedSourceMeasurable432 w rows hL hf z0) β g loc q

end
end Step17Source.Occupied.Marked
