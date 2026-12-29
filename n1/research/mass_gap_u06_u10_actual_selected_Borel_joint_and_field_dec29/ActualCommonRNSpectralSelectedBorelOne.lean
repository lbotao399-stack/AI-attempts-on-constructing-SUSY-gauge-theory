import XuGap.ActualCommonRNSpectralSelectedBorelMul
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



theorem actualSelectedBorelOp_one:
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun _=>1)=1:=by
  let E:=actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
  have h1:BoundedSymbol (fun _=>(1:ℂ)):=⟨measurable_const,1,by simp⟩
  have hn (v:K):‖E (fun _=>1) v‖=‖v‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    unfold E
    rw [actualSelectedBorelOp_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ h1]
    simp only [norm_one,one_pow,integral_const,Measure.real,hMass,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_one]
  have hid:E (fun _=>1)*E (fun _=>1)=E (fun _=>1):=by
    unfold E
    rw [←actualSelectedBorelOp_mul S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ _ h1 h1]
    simp
  ext v
  change E (fun _=>1) v=v
  apply sub_eq_zero.mp
  have hz:‖E (fun _=>1) (E (fun _=>1) v-v)‖=0:=by
    rw [map_sub,←ContinuousLinearMap.mul_apply,hid,sub_self,norm_zero]
  rw [hn] at hz
  exact norm_eq_zero.mp hz
#print axioms XuGap.actualSelectedBorelOp_one
end XuGap
