import XuGap.ActualCommonRNSpectralSelectedJointAE
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
/-- Complete selected Borel spectrum plus its literal common original
operator algebra receiver. The compact read is tied to the actual
original read and not just an abstract spectral law. -/
structure ActualRNClosureSpectrum {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H) (v:ℕ→K) (r:ℕ→ℕ→ℕ)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B)) where
  R:closure (range B)→K→L[ℂ]K
  cont:UniformContinuous R
  basis:∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (v i)=v (r n i)
  cost:∀ x y,dist (R x) (R y)≤dist x y
  mulClosed:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B)
  mulLaw:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),mulClosed x y⟩=R x*R y
  addClosed:∀ x y:closure (range B),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B)
  addLaw:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),addClosed x y⟩=R x+R y
  smulClosed:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B)
  smulLaw:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),smulClosed c x⟩=c•R x
  starClosed:∀ x:closure (range B),star (x:H→L[ℂ]H)∈closure (range B)
  starLaw:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),starClosed x⟩=star (R x)
  mass:∀ x:K,actualSelectedCompactMeasure S B R hMem addClosed addLaw smulClosed smulLaw mulClosed mulLaw starClosed starLaw x univ=ENNReal.ofReal (‖x‖^2)

variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 {S:JointSpectrum H} {B:ℕ→H→L[ℂ]H} {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 {hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B)}
 (D:ActualRNClosureSpectrum S B v r hMem)

def ActualRNClosureSpectrum.spectrum:JointSpectrum K:=
  actualSelectedJointSpectrum S B D.R hMem D.addClosed D.addLaw D.smulClosed D.smulLaw D.mulClosed D.mulLaw D.starClosed D.starLaw D.mass

theorem ActualRNClosureSpectrum.compact (f:C_c(FourMomentum,ℂ)):
    D.spectrum.read (⇑f)=D.R ⟨S.read (⇑f),actualCompactComplex_mem S B hMem D.addClosed D.smulClosed f⟩:=
  actualSelectedBorelOp_compact S B D.R hMem D.addClosed D.addLaw D.smulClosed D.smulLaw D.mulClosed D.mulLaw D.starClosed D.starLaw D.mass f
#print axioms XuGap.ActualRNClosureSpectrum.spectrum
#print axioms XuGap.ActualRNClosureSpectrum.compact
end XuGap
