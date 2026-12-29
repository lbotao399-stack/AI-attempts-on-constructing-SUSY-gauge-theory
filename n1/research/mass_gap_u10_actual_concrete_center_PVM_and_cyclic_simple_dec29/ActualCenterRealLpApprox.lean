import XuGap.ActualCenterContinuousMeasure
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [μ.Regular] [IsFiniteMeasure μ]
def actualCenterIndicator (A:Set X):X→ℝ:=A.indicator (fun _=>1)
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
theorem actualCenterIndicator_memLp (A:Set X) (hA:MeasurableSet A):
    MemLp (actualCenterIndicator A) 2 μ:=(memLp_const (1:ℝ)).indicator hA
def actualCenterClip (r:ℝ):ℝ:=max 0 (min 1 r)
theorem actualCenterClip_nonneg (r:ℝ):0≤actualCenterClip r:=le_max_left _ _
theorem actualCenterClip_le_one (r:ℝ):actualCenterClip r≤1:=max_le (by norm_num) (min_le_left _ _)
theorem actualCenterClip_error (r v:ℝ) (hv0:0≤v) (hv1:v≤1):
    |actualCenterClip r-v|≤|r-v|:=by
  unfold actualCenterClip
  rcases le_or_gt r 0 with hr|hr
  · have h1:r≤1:=hr.trans (by norm_num)
    rw [min_eq_right h1,max_eq_left hr,zero_sub,abs_neg,abs_of_nonneg hv0,abs_of_nonpos (sub_nonpos.mpr (hr.trans hv0))]
    linarith
  · rcases le_or_gt r 1 with h1|h1
    · rw [min_eq_right h1,max_eq_right hr.le]
    · rw [min_eq_left h1.le,max_eq_right (by norm_num:0≤(1:ℝ)),
        abs_of_nonneg (sub_nonneg.mpr hv1),abs_of_nonneg (sub_nonneg.mpr (hv1.trans h1.le))]
      linarith
def actualCenterClippedField (f:C_c(X,ℝ)):C_c(X,ℝ):=
  ⟨⟨fun x=>actualCenterClip (f x),continuous_const.max (continuous_const.min f.continuous)⟩,
    HasCompactSupport.of_compactSpace _⟩
theorem actualCenterIndicator_approx (A:Set X) (hA:MeasurableSet A) (ε:ℝ≥0∞) (hε:ε≠0):
    ∃ f:C_c(X,ℝ), (∀ x,0≤f x∧f x≤1)∧
      eLpNorm (fun x=>f x-actualCenterIndicator A x) 2 μ≤ε:=by
  have hL:=actualCenterIndicator_memLp μ A hA
  obtain ⟨f,hSupport,hDist,hCont,hMem⟩:=
    hL.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num:(2:ENNReal)≠⊤) hε
  let g:C_c(X,ℝ):=⟨⟨f,hCont⟩,hSupport⟩
  refine ⟨actualCenterClippedField g,fun x=>⟨actualCenterClip_nonneg _,actualCenterClip_le_one _⟩,?_⟩
  apply (eLpNorm_mono_ae (Eventually.of_forall (fun x=>?_))).trans hDist
  have h0:0≤actualCenterIndicator A x:=by by_cases hx:x∈A <;> simp [actualCenterIndicator,hx]
  have h1:actualCenterIndicator A x≤1:=by by_cases hx:x∈A <;> simp [actualCenterIndicator,hx]
  change |actualCenterClip (f x)-actualCenterIndicator A x|≤|actualCenterIndicator A x-f x|
  rw [abs_sub_comm (actualCenterIndicator A x) (f x)]
  exact actualCenterClip_error (f x) (actualCenterIndicator A x) h0 h1
#print axioms XuGap.actualCenterClip_error
#print axioms XuGap.actualCenterIndicator_approx
end XuGap
