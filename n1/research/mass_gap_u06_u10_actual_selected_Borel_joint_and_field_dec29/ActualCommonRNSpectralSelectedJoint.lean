import XuGap.ActualCommonRNSpectralSelectedBorelMeasure
import XuGap.ActualCommonRNSpectralSelectedBorelStar
import XuGap.ActualCommonRNSpectralRieszFuture
import XuGap.ActualCommonRNSpectralSelectedBorelLinear
import XuGap.ActualCommonRNSpectralCompactLpLinear
import XuGap.ActualCommonRNSpectralCompactComplexLinear
noncomputable section
open Set MeasureTheory Topology Filter
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hA:∀ x y:closure (range B), (x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y)
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hM:∀ x y:closure (range B), (x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y)
 (hS:∀ x:closure (range B), star (x:H→L[ℂ]H)∈closure (range B))
 (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x))






variable (hMass:∀ v:K,actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v univ=ENNReal.ofReal (‖v‖^2))




/-- The complete selected joint spectral calculus is CONSTRUCTED from
the original same central RN norm closure. No per-fiber JointSpectrum,
projection-valued Borel read or spectrum condition is assumed. -/
def actualSelectedJointSpectrum:JointSpectrum K where
  μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR
  finite v:=⟨by rw [hMass v];exact ENNReal.ofReal_lt_top⟩
  future:=actualSelectedCompactMeasure_future S B R hMem hA hAR hC hCR hM hMR hS hSR
  read:=actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
  one:=actualSelectedBorelOp_one S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
  zero:=actualSelectedBorelOp_zero S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
  scale c {f} hf:=actualSelectedBorelOp_scale S B R hMem hA hAR hC hCR hM hMR hS hSR hMass c f hf
  sub {f g} hf hg:=actualSelectedBorelOp_sub S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f g hf hg
  mul {f g} hf hg:=actualSelectedBorelOp_mul S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f g hf hg
  starLaw {f} hf:=actualSelectedBorelOp_starLaw S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf
  cost {f} hf C hc:=actualSelectedBorelOp_cost S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf C hc
  measure {f} hf v:=actualSelectedBorelOp_measure S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf
  square {f} hf v:=actualSelectedBorelOp_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf

#print axioms XuGap.actualSelectedJointSpectrum
end XuGap
