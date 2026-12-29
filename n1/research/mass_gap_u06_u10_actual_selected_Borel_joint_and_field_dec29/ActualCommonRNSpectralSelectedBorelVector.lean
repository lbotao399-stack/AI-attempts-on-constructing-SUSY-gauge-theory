import XuGap.ActualCommonRNSpectralSelectedLpLinear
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





/-- Canonical actual scalar L² embedding of each original RN vector,
defined from the unique norm-continuous extension of literal compact
physical reads. -/
def actualSelectedSpectralLp (v:K):
    Lp ℂ 2 (actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v)→ₗ[ℂ]K:=
  Classical.choose (actualSelectedSpectralLp_linear S B R hMem hA hAR hC hCR hM hMR hS hSR v)

include hMR hSR in
theorem actualSelectedSpectralLp_isometry (v:K):
    Isometry (actualSelectedSpectralLp S B R hMem hA hAR hC hCR hM hMR hS hSR v):=
  (Classical.choose_spec (actualSelectedSpectralLp_linear S B R hMem hA hAR hC hCR hM hMR hS hSR v)).1

variable (hMass:∀ v:K,actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v univ=ENNReal.ofReal (‖v‖^2))

include hMass in
theorem actualSelectedBoundedMemLp (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    MemLp f 2 (actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v):=by
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI:IsFiniteMeasure μ:=⟨by rw [show μ univ=ENNReal.ofReal (‖v‖^2) from hMass v]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C,hC0⟩:=hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable C (Eventually.of_forall hC0)

/-- Actual bounded Borel read at a vector in the selected same Gram
carrier. This uses the constructed finite measure and its canonical L²
embedding, not an assumed selected Borel spectral operator. -/
def actualSelectedBorelVector (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):K:=
  actualSelectedSpectralLp S B R hMem hA hAR hC hCR hM hMR hS hSR v
    ((actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf).toLp f)

include hMR hSR in
theorem actualSelectedBorelVector_square (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    ‖actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf‖^2=
      ∫ q,‖f q‖^2 ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v:=by
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  let m:=actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf
  let a:=m.toLp f
  let L:=actualSelectedSpectralLp S B R hMem hA hAR hC hCR hM hMR hS hSR v
  have hi:=actualSelectedSpectralLp_isometry S B R hMem hA hAR hC hCR hM hMR hS hSR v
  have hn:‖L a‖=‖a‖:=by simpa [dist_eq_norm] using hi.dist_eq a 0
  change ‖L a‖^2=_
  rw [hn]
  have h:=congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) a a)
  rw [←integral_re (L2.integrable_inner _ _),inner_self_eq_norm_sq] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp m] with q hq
  change RCLike.re ⟪a q,a q⟫_ℂ=‖f q‖^2
  rw [inner_self_eq_norm_sq]
  change a q=f q at hq
  rw [hq]

#print axioms XuGap.actualSelectedSpectralLp_isometry
#print axioms XuGap.actualSelectedBoundedMemLp
#print axioms XuGap.actualSelectedBorelVector_square
end XuGap
