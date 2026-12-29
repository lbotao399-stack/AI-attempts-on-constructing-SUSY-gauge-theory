import XuGap.ActualCommonRNSpectralSelectedBorelOne
import XuGap.ActualCommonRNSpectralSelectedBorelLinear
import XuGap.ActualCommonRNSpectralCompactLpLinear
import XuGap.ActualCommonRNSpectralCompactComplexLinear
noncomputable section
set_option maxHeartbeats 1000000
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




theorem actualSelectedBorelOp_measure (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    ⟪v,actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f v⟫_ℂ=
      ∫ q,f q ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v:=by
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  let L:=actualSelectedSpectralLp S B R hMem hA hAR hC hCR hM hMR hS hSR v
  have hi:=actualSelectedSpectralLp_isometry S B R hMem hA hAR hC hCR hM hMR hS hSR v
  let I:Lp ℂ 2 μ→ₗᵢ[ℂ]K:=
    ⟨L,fun a=>by simpa [dist_eq_norm] using hi.dist_eq a 0⟩
  have h1:BoundedSymbol (fun _=>(1:ℂ)):=⟨measurable_const,1,by simp⟩
  let m1:=actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ h1
  let mf:=actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf
  let a1:=m1.toLp (fun _=>1)
  let af:=mf.toLp f
  have hv:I a1=v:=by
    change actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ h1=v
    rw [←actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ h1,
      actualSelectedBorelOp_one S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,ContinuousLinearMap.one_apply]
  rw [actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf]
  change ⟪v,I af⟫_ℂ=_
  calc
    ⟪v,I af⟫_ℂ=⟪I a1,I af⟫_ℂ:=congrArg (fun x:K=>⟪x,I af⟫_ℂ) hv.symm
    _=⟪a1,af⟫_ℂ:=I.inner_map_map a1 af
    _=∫ q,f q ∂μ:=?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp m1,MemLp.coeFn_toLp mf] with q hq hqf
  change a1 q=1 at hq
  change af q=f q at hqf
  change ⟪a1 q,af q⟫_ℂ=f q
  rw [hq,hqf]
  simp
#print axioms XuGap.actualSelectedBorelOp_measure
end XuGap
