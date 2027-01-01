import ActualOrdinaryA0CenteredFiniteResidueBoundedStrip432
import ActualOrdinaryEllCoverGeomCore432
import ActualPhysicalScalarCoverAbs432

/-! Native actual fixed history A0 common centered-lift weighted
cover. Literal root recovered four-axis physical Fourier contour.
All physical modular residue positions share one positive strip
and scalar bound. Different gauge histories, bare/compound
and fermion corrector are not identified. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

def actualA0FixedLiftMass432(η:ℝ):ℝ:=
  ∑'z:LiftVector,Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))

theorem actualA0FixedLiftMassSummable432(η:ℝ)(hη:0<η):
    Summable (fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-η))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
  convert h using 1
  funext z
  rw [←Real.exp_nat_mul]
  congr 1
  ring

theorem actualA0FixedWeightedFourierOfDecay432
    (f:LiftVector→ℝ)(η C:ℝ)(hη:0<η)(hC:0≤C)
    (hF:∀z,|f z|≤C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    Summable (fun z:LiftVector=>Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*|f z|) ∧
    (∑'z:LiftVector,Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*|f z|)≤
      C*actualA0FixedLiftMass432 (η/2):=by
  let g:=fun z:LiftVector=>C*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))
  have hG:Summable g:=(actualA0FixedLiftMassSummable432 (η/2) (by positivity)).mul_left C
  have hle:∀z:LiftVector,Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*|f z|≤g z:=by
    intro z
    calc
      _≤Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*
          (C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=
        mul_le_mul_of_nonneg_left (hF z) (Real.exp_pos _).le
      _=g z:=by
        unfold g
        rw [←mul_assoc,mul_comm (Real.exp _ ) C,mul_assoc,←Real.exp_add]
        congr 1
        ring
  have hS:=Summable.of_nonneg_of_le (fun z=>by positivity) hle hG
  refine ⟨hS,(hS.tsum_le_tsum hle hG).trans_eq ?_⟩
  unfold g actualA0FixedLiftMass432
  rw [tsum_mul_left]

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section

def actualA0CenteredResidueScalarCoefficient432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:HistAlias step.L)(i j:Fin 4)
    (z:LiftVector):ℝ:=
  (actualPhysicalScalarComplexCoeff432
    (fun p=>actualA0ComplexCellSymbol432 S step (actualA0CenteredResidueLift432 step r)
      (fun k=>(p k:ℂ)) i j) z).re

def ActualA0CenteredResidueWeightedCover432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep):Prop:=
  ∃η C:ℝ,0<η∧0≤C∧∀r:HistAlias step.L,∀i j:Fin 4,
    (∀z:LiftVector,|actualA0CenteredResidueScalarCoefficient432 S step r i j z|≤
      C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    Summable (fun z:LiftVector=>Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*
      |actualA0CenteredResidueScalarCoefficient432 S step r i j z|)∧
    (∑'z:LiftVector,Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*
      |actualA0CenteredResidueScalarCoefficient432 S step r i j z|)≤
      C*actualA0FixedLiftMass432 (η/2)

theorem actualA0CenteredResidueWeightedCoverFromBoundedStrip432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:ActualA0CenteredResidueBoundedStrip432 S step):
    ActualA0CenteredResidueWeightedCover432 S step:=by
  obtain ⟨v,C,hv,hC,hB⟩:=h
  let η:=v/2
  have hη:0<η:=by dsimp [η];positivity
  have hηv:η<v:=by dsimp [η];linarith
  refine ⟨η,C,hη,hC,fun r i j=>?_⟩
  let f:=fun p:HistMomentum=>
    actualA0ComplexCellSymbol432 S step (actualA0CenteredResidueLift432 step r) p i j
  have hAnal:∀p∈actualHistoryComplexBox432 v,AnalyticAt ℂ f p:=by
    intro p hp
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ((hB r).1 p hp) i)) j
  have hDiff:DifferentiableOn ℂ f (actualHistoryComplexBox432 v):=
    fun p hp=>(hAnal p hp).differentiableAt.differentiableWithinAt
  have hSeam:ActualPhysicalScalarLocalSeam432 f v:=by
    intro p axis hp hq
    exact congrFun (congrFun ((hB r).2.1 p axis hp hq) i) j
  have hcap:∀p∈actualHistoryComplexBox432 v,‖f p‖≤C:=fun p hp=>(hB r).2.2 p hp i j
  have hDecay:∀z:LiftVector,|actualA0CenteredResidueScalarCoefficient432 S step r i j z|≤
      C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    intro z
    exact actualPhysicalScalarDecayFromBox432 f η v C hη hηv hC hDiff hSeam hcap z
  exact ⟨hDecay,actualA0FixedWeightedFourierOfDecay432 _ η C hη hC hDecay⟩

theorem actualFlagshipBareA0CenteredResidueWeightedCover432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0CenteredResidueWeightedCover432 (actualOrdinaryBareDiagonalHistory432 steps) step:=
  actualA0CenteredResidueWeightedCoverFromBoundedStrip432 _ step
    (actualFlagshipBareA0CenteredResidueBoundedStrip432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

theorem actualHardTwoA0CenteredResidueWeightedCover432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0CenteredResidueWeightedCover432 (actualDiagonalHistory steps) step:=
  actualA0CenteredResidueWeightedCoverFromBoundedStrip432 _ step
    (actualHardTwoA0CenteredResidueBoundedStrip432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

/-- Physical quotient coordinate used by the actual original offset
formula. This definition exposes exactly the centered modular digit;
a later original Paper kernel bridge must use its actual coefficient equality. -/
def actualA0NativeResidueScalarCoefficient432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)
    (i j:Fin 4)(z:LiftVector):ℝ:=
  actualA0CenteredResidueScalarCoefficient432 S step (actualA0PhysicalResidueDigit432 step x) i j z

theorem actualA0NativeAllPeriodsWeightedCover432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:ActualA0CenteredResidueWeightedCover432 S step):
    ∃η C:ℝ,0<η∧0≤C∧∀(n:ℕ)(x:Fin 4→ZMod n)(i j:Fin 4),
      (∀z:LiftVector,|actualA0NativeResidueScalarCoefficient432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
      Summable (fun z:LiftVector=>Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*
        |actualA0NativeResidueScalarCoefficient432 S step x i j z|)∧
      (∑'z:LiftVector,Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*
        |actualA0NativeResidueScalarCoefficient432 S step x i j z|)≤
        C*actualA0FixedLiftMass432 (η/2):=by
  obtain ⟨η,C,hη,hC,hB⟩:=h
  exact ⟨η,C,hη,hC,fun n x i j=>hB (actualA0PhysicalResidueDigit432 step x) i j⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0FixedWeightedFourierOfDecay432
#print axioms Step17Source.Occupied.Marked.actualA0CenteredResidueWeightedCoverFromBoundedStrip432
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0CenteredResidueWeightedCover432
#print axioms Step17Source.Occupied.Marked.actualHardTwoA0CenteredResidueWeightedCover432
#print axioms Step17Source.Occupied.Marked.actualA0NativeAllPeriodsWeightedCover432
