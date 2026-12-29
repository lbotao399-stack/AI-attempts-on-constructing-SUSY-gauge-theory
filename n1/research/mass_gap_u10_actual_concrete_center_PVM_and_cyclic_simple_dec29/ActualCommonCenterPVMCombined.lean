import XuGap.ActualClosedAbelianCStar
import XuGap.ActualCenterGelfandReadGeneric
import Mathlib.MeasureTheory.Measure.Regular
import XuGap.ActualCenterContinuousMeasure
import XuGap.ActualCenterRealLpApprox
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import XuGap.ActualCommonGraphWeakLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import XuGap.ActualCommonRNSpectralLpExtension
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import XuGap.ActualCommonRNScalarGround
import Mathlib.Analysis.CStarAlgebra.Spectrum
import XuGap.ActualCommonCenterStarAlgebra

set_option maxHeartbeats 1000000

/- BEGIN original source: ActualClosedAbelianGelfandRead -/
noncomputable section
open Set
namespace XuGap
variable {A:Type} [CStarAlgebra A] (Z:StarSubalgebra ℂ A)
 (hClosed:IsClosed (Z:Set A)) (hComm:∀ x y:Z,x*y=y*x)
def actualClosedAbelianGelfandRead :=
  letI:CommCStarAlgebra Z:=actualClosedAbelianCStar Z hClosed hComm
  actualCenterGelfandReadGeneric (@gelfandStarTransform Z (actualClosedAbelianCStar Z hClosed hComm)) Z.subtype
#print axioms XuGap.actualClosedAbelianGelfandRead
end XuGap
end
/- END original source: ActualClosedAbelianGelfandRead -/

/- BEGIN original source: ActualCenterRegularAdd -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace XuGap
variable {X:Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
 (μ ν:Measure X) [Measure.Regular μ] [Measure.Regular ν] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
omit [BorelSpace X] in
theorem actualCenterRegularAdd : (μ+ν).Regular := by
  refine { toIsFiniteMeasureOnCompacts := inferInstance, toOuterRegular := ?_, innerRegular := ?_ }
  · refine ⟨?_⟩
    intro A hA r hr
    rw [Measure.add_apply] at hr
    obtain ⟨δ,hδ0,hδ⟩:=ENNReal.lt_iff_exists_add_pos_lt.1 hr
    let e:NNReal:=δ/2
    have he:0 < e:=by dsimp [e];positivity
    have hEE:(e:ℝ≥0∞)+(e:ℝ≥0∞)=(δ:ℝ≥0∞):=by
      rw [←ENNReal.coe_add]
      congr 1
      apply Subtype.ext
      change ((δ:ℝ)/2+(δ:ℝ)/2)=(δ:ℝ)
      ring
    obtain ⟨U,hUA,hU,hμU⟩:=Measure.OuterRegular.outerRegular (μ:=μ) hA (μ A+e)
      (ENNReal.lt_add_right (measure_ne_top μ A) (by exact_mod_cast he.ne'))
    obtain ⟨V,hVA,hV,hνV⟩:=Measure.OuterRegular.outerRegular (μ:=ν) hA (ν A+e)
      (ENNReal.lt_add_right (measure_ne_top ν A) (by exact_mod_cast he.ne'))
    refine ⟨U∩V,subset_inter hUA hVA,hU.inter hV,?_⟩
    rw [Measure.add_apply]
    calc
      μ (U∩V)+ν (U∩V)≤μ U+ν V:=add_le_add (measure_mono inter_subset_left) (measure_mono inter_subset_right)
      _≤(μ A+e)+(ν A+e):=add_le_add hμU.le hνV.le
      _=μ A+ν A+δ:=by rw [←hEE]; simp only [add_assoc,add_left_comm,add_comm]
      _<r:=hδ
  · intro U hU r hr
    rw [Measure.add_apply] at hr
    obtain ⟨δ,hδ0,hδ⟩:=ENNReal.lt_iff_exists_add_pos_lt.1 hr
    let e:NNReal:=δ/2
    have he:0 < e:=by dsimp [e];positivity
    have hEE:(e:ℝ≥0∞)+(e:ℝ≥0∞)=(δ:ℝ≥0∞):=by
      rw [←ENNReal.coe_add]
      congr 1
      apply Subtype.ext
      change ((δ:ℝ)/2+(δ:ℝ)/2)=(δ:ℝ)
      ring
    obtain ⟨K,hKU,hK,hμK⟩:=(Measure.Regular.innerRegular (μ:=μ)).exists_subset_lt_add (ε:=(e:ENNReal)) isCompact_empty hU (measure_ne_top μ U) (by exact_mod_cast he.ne')
    obtain ⟨L,hLU,hL,hνL⟩:=(Measure.Regular.innerRegular (μ:=ν)).exists_subset_lt_add (ε:=(e:ENNReal)) isCompact_empty hU (measure_ne_top ν U) (by exact_mod_cast he.ne')
    refine ⟨K∪L,union_subset hKU hLU,hK.union hL,?_⟩
    rw [Measure.add_apply]
    apply (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1
    calc
      r+(δ:ℝ≥0∞) < μ U+ν U:=hδ
      _≤(μ K+e)+(ν L+e):=add_le_add hμK.le hνL.le
      _≤(μ (K∪L)+e)+(ν (K∪L)+e):=add_le_add
        (add_le_add_right (measure_mono subset_union_left) _) (add_le_add_right (measure_mono subset_union_right) _)
      _=μ (K∪L)+ν (K∪L)+δ:=by rw [←hEE]; simp only [add_assoc,add_left_comm,add_comm]
#print axioms XuGap.actualCenterRegularAdd
end XuGap
end
/- END original source: ActualCenterRegularAdd -/

/- BEGIN original source: ActualCenterCommonApprox -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (w:ℕ→H)
def actualCenterPrefixMeasure : ℕ→Measure X
  | 0=>actualCenterScalarMeasure T (w 0)
  | (n+1)=>actualCenterPrefixMeasure n + actualCenterScalarMeasure T (w (n+1))
theorem actualCenterPrefixMeasure_finite (n:ℕ):IsFiniteMeasure (actualCenterPrefixMeasure T w n):=by
  induction n with
  | zero=>
    dsimp only [actualCenterPrefixMeasure]
    letI:(actualCenterScalarMeasure T (w 0)).Regular:=by
      dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    infer_instance
  | succ n ih=>
    letI:IsFiniteMeasure (actualCenterPrefixMeasure T w n):=ih
    letI:(actualCenterScalarMeasure T (w (n+1))).Regular:=by
      dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure (actualCenterScalarMeasure T (w (n+1))):=inferInstance
    dsimp only [actualCenterPrefixMeasure];infer_instance
theorem actualCenterPrefixMeasure_regular (n:ℕ):(actualCenterPrefixMeasure T w n).Regular:=by
  induction n with
  | zero=>dsimp [actualCenterPrefixMeasure,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  | succ n ih=>
    letI: (actualCenterPrefixMeasure T w n).Regular:=ih
    letI:(actualCenterScalarMeasure T (w (n+1))).Regular:=by
      dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure (actualCenterPrefixMeasure T w n):=actualCenterPrefixMeasure_finite T w n
    letI:IsFiniteMeasure (actualCenterScalarMeasure T (w (n+1))):=inferInstance
    dsimp only [actualCenterPrefixMeasure]
    exact actualCenterRegularAdd _ _
theorem actualCenterPrefixMeasure_le (n i:ℕ) (hi:i≤n):
    actualCenterScalarMeasure T (w i)≤actualCenterPrefixMeasure T w n:=by
  induction n with
  | zero=>have he:i=0:=Nat.eq_zero_of_le_zero hi;subst i;exact le_rfl
  | succ n ih=>
    by_cases h:i=n+1
    · subst i
      exact Measure.le_add_left le_rfl
    · exact (ih (by omega)).trans (Measure.le_add_right le_rfl)
theorem actualCenterCommonApprox (A:Set X) (hA:MeasurableSet A):
    ∃ f:ℕ→(C_c(X,ℝ)), (∀ n x,0≤f n x∧f n x≤1)∧
      ∀ i,Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2
        (actualCenterScalarMeasure T (w i))) atTop (𝓝 0):=by
  have h(n:ℕ):∃ f:C_c(X,ℝ),(∀ x,0≤f x∧f x≤1)∧
      eLpNorm (fun x=>f x-actualCenterIndicator A x) 2 (actualCenterPrefixMeasure T w n)≤ENNReal.ofReal (1/(1+(n:ℝ))) :=by
    letI:=actualCenterPrefixMeasure_regular T w n
    letI:=actualCenterPrefixMeasure_finite T w n
    exact actualCenterIndicator_approx (actualCenterPrefixMeasure T w n) A hA _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  choose f hF hE using h
  refine ⟨f,hF,fun i=>?_⟩
  have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/(1+(n:ℝ)))) atTop (𝓝 0):=by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def,ENNReal.ofReal_zero,add_comm] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _=>bot_le
  · filter_upwards [eventually_ge_atTop i] with n hn
    exact (eLpNorm_mono_measure _ (actualCenterPrefixMeasure_le T w n i hn)).trans (hE n)
#print axioms XuGap.actualCenterPrefixMeasure_regular
#print axioms XuGap.actualCenterPrefixMeasure_finite
#print axioms XuGap.actualCenterPrefixMeasure_le
#print axioms XuGap.actualCenterCommonApprox
end XuGap
end
/- END original source: ActualCenterCommonApprox -/

/- BEGIN original source: ActualCenterStrongLimit -/
noncomputable section
open Set Filter Topology
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (A:ℕ→H→L[ℂ]H) (hA:∀ n,‖A n‖≤1)
 (w:ℕ→H) (hw:DenseRange w)
omit [CompleteSpace H] in
include hA hw in
theorem actualCenterStrongCauchy (hW:∀ i,CauchySeq (fun n=>A n (w i))) (v:H):
    CauchySeq (fun n=>A n v):=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i,hi⟩:=Metric.denseRange_iff.1 hw v (ε/4) (by positivity)
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.1 (hW i) (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn=>?_⟩
  have h1 (j:ℕ):dist (A j v) (A j (w i))≤dist v (w i):=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    simpa only [one_mul] using (A j).le_of_opNorm_le (hA j) (v-w i)
  have hh:=dist_triangle (A m v) (A m (w i)) (A n v)
  have hh':=dist_triangle (A m (w i)) (A n (w i)) (A n v)
  have h2:=h1 n
  rw [dist_comm (A n v) (A n (w i))] at h2
  linarith only [hh,hh',h1 m,h2,hN m hm n hn,hi]
include hA hw in
theorem actualCenterStrongLimit_exists (hW:∀ i,CauchySeq (fun n=>A n (w i))):
    ∃ B:H→L[ℂ]H,‖B‖≤1∧∀ v:H,Tendsto (fun n=>A n v) atTop (𝓝 (B v)):=by
  have hC:∀ v:H,CauchySeq (fun n=>A n v):=actualCenterStrongCauchy A hA w hw hW
  choose u hu using fun v=>cauchySeq_tendsto_of_complete (hC v)
  let L:H→ₗ[ℂ]H:={
    toFun:=u
    map_add':=fun v w=>tendsto_nhds_unique (hu (v+w)) (by simpa only [map_add] using (hu v).add (hu w))
    map_smul':=fun z v=>tendsto_nhds_unique (hu (z•v)) (by simpa only [map_smul] using (hu v).const_smul z) }
  have hc (v:H):‖L v‖≤1*‖v‖:=by
    apply le_of_tendsto (hu v).norm
    exact Eventually.of_forall fun n=>(A n).le_of_opNorm_le (hA n) _
  let B:=L.mkContinuous 1 hc
  refine ⟨B,?_,hu⟩
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
#print axioms XuGap.actualCenterStrongCauchy
#print axioms XuGap.actualCenterStrongLimit_exists
end XuGap
end
/- END original source: ActualCenterStrongLimit -/

/- BEGIN original source: ActualCenterRealReadNorm -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H))
theorem actualCenterRealReadSquare (v:H) (f:C_c(X,ℝ)):
    ‖T (actualCenterRealContinuous f) v‖^2=∫ q,(f q)^2 ∂actualCenterScalarMeasure T v:=by
  have hh:=actualCenterScalarMeasure_read T v (f*f)
  change (∫ q,f q*f q ∂actualCenterScalarMeasure T v)=_ at hh
  simp_rw [←pow_two] at hh
  rw [hh,actualCenterRealContinuous_mul,map_mul,ContinuousLinearMap.mul_apply]
  have hs:star (T (actualCenterRealContinuous f))=T (actualCenterRealContinuous f):=by rw [←map_star,actualCenterRealContinuous_star]
  rw [ContinuousLinearMap.star_eq_adjoint] at hs
  rw [←hs,ContinuousLinearMap.adjoint_inner_right,hs]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
variable (μ:Measure X) [Measure.Regular μ]
omit [CompactSpace X] [T2Space X] in
theorem actualCenterRealMemLp (f:C_c(X,ℝ)):MemLp (⇑f) 2 μ:=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
def actualCenterRealToLp (f:C_c(X,ℝ)):Lp ℝ 2 μ:=
  (actualCenterRealMemLp μ f).toLp (⇑f)
omit [CompactSpace X] [T2Space X] in
theorem actualCenterRealToLp_sub (f g:C_c(X,ℝ)):
    actualCenterRealToLp μ (f-g)=actualCenterRealToLp μ f-actualCenterRealToLp μ g:=
  MemLp.toLp_sub (actualCenterRealMemLp μ f) (actualCenterRealMemLp μ g)
omit [CompactSpace X] [T2Space X] in
theorem actualCenterRealToLp_square (f:C_c(X,ℝ)):
    ‖actualCenterRealToLp μ f‖^2=∫ q,(f q)^2 ∂μ:=by
  let g:=actualCenterRealToLp μ f
  have h:=congrArg RCLike.re (L2.inner_def (𝕜:=ℝ) g g)
  rw [←integral_re (L2.integrable_inner _ _),inner_self_eq_norm_sq] at h
  change ‖g‖^2=∫ q,(f q)^2 ∂μ
  rw [h]
  apply integral_congr_ae
  have hg:=MemLp.coeFn_toLp (actualCenterRealMemLp μ f)
  filter_upwards [hg] with q hq
  change RCLike.re ⟪g q,g q⟫_ℝ=(f q)^2
  rw [inner_self_eq_norm_sq]
  change g q=f q at hq
  rw [hq,Real.norm_eq_abs,sq_abs]
theorem actualCenterRealReadNorm (v:H) (f:C_c(X,ℝ)):
    ‖T (actualCenterRealContinuous f) v‖=
      (eLpNorm (⇑f) 2 (actualCenterScalarMeasure T v)).toReal:=by
  let ν:=actualCenterScalarMeasure T v
  letI:Measure.Regular ν:=by dsimp [ν,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  have h:‖actualCenterRealToLp ν f‖=(eLpNorm (⇑f) 2 ν).toReal:=by
    unfold actualCenterRealToLp
    rw [Lp.norm_toLp]
  rw [←h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actualCenterRealReadSquare T,actualCenterRealToLp_square ν]
#print axioms XuGap.actualCenterRealReadSquare
#print axioms XuGap.actualCenterRealToLp_square
#print axioms XuGap.actualCenterRealReadNorm
end XuGap
end
/- END original source: ActualCenterRealReadNorm -/

/- BEGIN original source: ActualCenterReadCauchy -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H))
variable (v:H)
local notation "μ" => actualCenterScalarMeasure T v
theorem actualCenterRealReadDist (f g:C_c(X,ℝ)):
    dist (T (actualCenterRealContinuous f) v) (T (actualCenterRealContinuous g) v)=
      (eLpNorm (fun q=>f q-g q) 2 μ).toReal :=by
  rw [dist_eq_norm,←ContinuousLinearMap.sub_apply,←map_sub]
  have he:actualCenterRealContinuous (f-g)=actualCenterRealContinuous f-actualCenterRealContinuous g:=by
    ext x
    simp [actualCenterRealContinuous]
  rw [←he,actualCenterRealReadNorm]
  rfl
theorem actualCenterApproxLp (A:Set X) (hA:MeasurableSet A) (f:ℕ→(C_c(X,ℝ)))
    (hlim:Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ) atTop (𝓝 0)):
    letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure μ:=inferInstance
    Tendsto (fun n=>actualCenterRealToLp μ (f n)) atTop
      (𝓝 ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))) :=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  rw [tendsto_iff_dist_tendsto_zero]
  have hD(n:ℕ):dist (actualCenterRealToLp μ (f n)) ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))=
    (eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ).toReal:=by
    have hh:edist (actualCenterRealToLp μ (f n)) ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))=
      eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ:=by simp only [actualCenterRealToLp,Lp.edist_toLp_toLp];rfl
    rw [edist_dist] at hh
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal hh
  have ht:=(ENNReal.tendsto_toReal (a:=0) (by simp)).comp hlim
  simpa only [Function.comp_def,ENNReal.toReal_zero,hD] using ht
theorem actualCenterReadCauchy (A:Set X) (hA:MeasurableSet A) (f:ℕ→(C_c(X,ℝ)))
    (hlim:Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ) atTop (𝓝 0)):
    CauchySeq (fun n=>T (actualCenterRealContinuous (f n)) v):=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  have hL:=actualCenterApproxLp T v A hA f hlim
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.1 hL.cauchySeq ε hε
  refine ⟨N,fun m hm n hn=>?_⟩
  have he:dist (actualCenterRealToLp μ (f m)) (actualCenterRealToLp μ (f n))=
      (eLpNorm (fun q=>f m q-f n q) 2 μ).toReal:=by
    have hh:edist (actualCenterRealToLp μ (f m)) (actualCenterRealToLp μ (f n))=
      eLpNorm (fun q=>f m q-f n q) 2 μ:=by
      simp only [actualCenterRealToLp,Lp.edist_toLp_toLp]
      rfl
    rw [edist_dist] at hh
    have h:=congrArg ENNReal.toReal hh
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using h
  rw [actualCenterRealReadDist T v,←he]
  exact hN m hm n hn
#print axioms XuGap.actualCenterRealReadDist
#print axioms XuGap.actualCenterApproxLp
#print axioms XuGap.actualCenterReadCauchy
end XuGap
end
/- END original source: ActualCenterReadCauchy -/

/- BEGIN original source: ActualCenterProjectionLimit -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H))
 (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
structure ActualCenterProjectionData (A:Set X) where
  proj:H→L[ℂ]H
  contraction:‖proj‖≤1
  approx:ℕ→(C_c(X,ℝ))
  bounded:∀ n x,0≤approx n x ∧ approx n x≤1
  L2read:∀ i,Tendsto (fun n=>eLpNorm (fun x=>approx n x-actualCenterIndicator A x) 2
     (actualCenterScalarMeasure T (w i))) atTop (𝓝 0)
  strong:∀ v:H,Tendsto (fun n=>T (actualCenterRealContinuous (approx n)) v) atTop (𝓝 (proj v))
include hT hw in
theorem actualCenterProjectionData_exists (A:Set X) (hA:MeasurableSet A):
    Nonempty (ActualCenterProjectionData T w A):=by
  obtain ⟨f,hF,hLim⟩:=actualCenterCommonApprox T w A hA
  let B:=fun n=>T (actualCenterRealContinuous (f n))
  have hB(n:ℕ):‖B n‖≤1:=by
    apply (hT _).trans
    apply (ContinuousMap.norm_le _ (by norm_num:0≤(1:ℝ))).2
    intro x
    change ‖((f n x:ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hF n x).1]
    exact (hF n x).2
  have hC(i:ℕ):CauchySeq (fun n=>B n (w i)):=
    actualCenterReadCauchy T (w i) A hA f (hLim i)
  obtain ⟨P,hP,hS⟩:=actualCenterStrongLimit_exists B hB w hw hC
  exact ⟨⟨P,hP,f,hF,hLim,hS⟩⟩
include hT hw in
def actualCenterProjectionData (A:Set X) (hA:MeasurableSet A):ActualCenterProjectionData T w A:=
  Classical.choice (actualCenterProjectionData_exists T hT w hw A hA)
include hT hw in
def actualCenterProjection (A:Set X):H→L[ℂ]H:=by
  classical
  exact if hA:MeasurableSet A then (actualCenterProjectionData T hT w hw A hA).proj else 0
include hT hw in
theorem actualCenterProjection_read (A:Set X) (hA:MeasurableSet A):
    actualCenterProjection T hT w hw A=(actualCenterProjectionData T hT w hw A hA).proj:=by
  classical
  simp [actualCenterProjection,hA]
#print axioms XuGap.actualCenterProjectionData_exists
#print axioms XuGap.actualCenterProjection_read
end XuGap
end
/- END original source: ActualCenterProjectionLimit -/

/- BEGIN original source: ActualCenterProjectionCentral -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H X ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hGraph:∀ f:C(X,ℂ),GraphComm S.resolution.dense (F.fields univ) (T f))
include hGraph in
theorem actualCenterProjection_graph (A:Set X) (hA:MeasurableSet A):
    GraphComm S.resolution.dense (F.fields univ) (actualCenterProjection T hT w hw A):=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  apply actualCommonGraph_weakLimit (l:=atTop) (fun n=>T (actualCenterRealContinuous (P.approx n))) P.proj ?_ (fun n=>hGraph _)
  intro u v
  exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp (P.strong v)
theorem actualCenterProjection_adjoint (A:Set X) (hA:MeasurableSet A):
    ContinuousLinearMap.adjoint (actualCenterProjection T hT w hw A)=actualCenterProjection T hT w hw A:=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  have hSelf (n:ℕ):ContinuousLinearMap.adjoint (T (actualCenterRealContinuous (P.approx n)))=
    T (actualCenterRealContinuous (P.approx n)):=by
    rw [←ContinuousLinearMap.star_eq_adjoint,←map_star,actualCenterRealContinuous_star]
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1: Tendsto (fun n=>⟪u,T (actualCenterRealContinuous (P.approx n)) v⟫_ℂ) atTop (𝓝 ⟪u,P.proj v⟫_ℂ):=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp (P.strong v)
  have h2: Tendsto (fun n=>⟪T (actualCenterRealContinuous (P.approx n)) u,v⟫_ℂ) atTop (𝓝 ⟪P.proj u,v⟫_ℂ):=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp (P.strong u)
  apply tendsto_nhds_unique h1
  refine h2.congr fun n=>?_
  calc
    ⟪T (actualCenterRealContinuous (P.approx n)) u,v⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint (T (actualCenterRealContinuous (P.approx n))) u,v⟫_ℂ := by rw [hSelf n]
    _ = _ := ContinuousLinearMap.adjoint_inner_left _ _ _
#print axioms XuGap.actualCenterProjection_graph
#print axioms XuGap.actualCenterProjection_adjoint
end XuGap
end
/- END original source: ActualCenterProjectionCentral -/

/- BEGIN original source: ActualCenterProjectionUnit -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
include hw in
theorem actualCenterDenseOp_eq (U V:H→L[ℂ]H) (h:∀ i,U (w i)=V (w i)):U=V:=by
  ext v
  exact hw.induction_on v (isClosed_eq U.continuous V.continuous) h
theorem actualCenterProjection_unitConst (A:Set X) (hA:MeasurableSet A)
    (g:C_c(X,ℝ)) (hg:∀ x,g x=actualCenterIndicator A x):
    actualCenterProjection T hT w hw A=T (actualCenterRealContinuous g):=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  apply actualCenterDenseOp_eq w hw
  intro i
  have hh:Tendsto (fun n=>dist (T (actualCenterRealContinuous (P.approx n)) (w i))
      (T (actualCenterRealContinuous g) (w i))) atTop (𝓝 0):=by
    simp_rw [actualCenterRealReadDist T (w i),hg]
    exact (ENNReal.tendsto_toReal (a:=0) (by simp)).comp (P.L2read i)
  exact tendsto_nhds_unique (P.strong (w i)) (tendsto_iff_dist_tendsto_zero.2 hh)
theorem actualCenterProjection_zero:
    actualCenterProjection T hT w hw ∅=0:=by
  rw [actualCenterProjection_unitConst T hT w hw ∅ MeasurableSet.empty 0 (fun x=>by simp [actualCenterIndicator])]
  have he:actualCenterRealContinuous (0:C_c(X,ℝ))=0:=by ext x;simp [actualCenterRealContinuous]
  rw [he,map_zero]
theorem actualCenterProjection_one:
    actualCenterProjection T hT w hw univ=1:=by
  let g:C_c(X,ℝ):=⟨1,HasCompactSupport.of_compactSpace _⟩
  have hg:∀ x,g x=actualCenterIndicator univ x:=by intro x;simp [g,actualCenterIndicator]
  rw [actualCenterProjection_unitConst T hT w hw univ MeasurableSet.univ g hg]
  have he:actualCenterRealContinuous g=1:=by ext x;rfl
  rw [he,map_one]
#print axioms XuGap.actualCenterDenseOp_eq
#print axioms XuGap.actualCenterProjection_unitConst
#print axioms XuGap.actualCenterProjection_zero
#print axioms XuGap.actualCenterProjection_one
end XuGap
end
/- END original source: ActualCenterProjectionUnit -/

/- BEGIN original source: ActualCenterProjectionUnique -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
theorem actualCenterRealLpDist (v:H) (f g:C_c(X,ℝ)):
    let μ:=actualCenterScalarMeasure T v
    letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    dist (actualCenterRealToLp μ f) (actualCenterRealToLp μ g)=
      dist (T (actualCenterRealContinuous f) v) (T (actualCenterRealContinuous g) v):=by
  dsimp only
  let μ:=actualCenterScalarMeasure T v
  letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  have he:edist (actualCenterRealToLp μ f) (actualCenterRealToLp μ g)=
      eLpNorm (fun q=>f q-g q) 2 μ:=by
    simp only [actualCenterRealToLp,Lp.edist_toLp_toLp]
    rfl
  rw [edist_dist] at he
  have hh:=congrArg ENNReal.toReal he
  rw [actualCenterRealReadDist T v]
  simpa only [ENNReal.toReal_ofReal dist_nonneg] using hh
theorem actualCenterProjection_unique (A:Set X) (hA:MeasurableSet A)
    (f:ℕ→(C_c(X,ℝ)))
    (hL:∀ i,Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2
      (actualCenterScalarMeasure T (w i))) atTop (𝓝 0))
    (B:H→L[ℂ]H) (hB:∀ v,Tendsto (fun n=>T (actualCenterRealContinuous (f n)) v) atTop (𝓝 (B v))):
    B=actualCenterProjection T hT w hw A:=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  apply actualCenterDenseOp_eq w hw
  intro i
  let μ:=actualCenterScalarMeasure T (w i)
  letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  have h1:=actualCenterApproxLp T (w i) A hA f (hL i)
  have h2:=actualCenterApproxLp T (w i) A hA P.approx (P.L2read i)
  have h0:=h1.dist h2
  rw [dist_self] at h0
  simp_rw [actualCenterRealLpDist T (w i)] at h0
  have hb:dist (B (w i)) (P.proj (w i))=0:=
    tendsto_nhds_unique ((hB (w i)).dist (P.strong (w i))) h0
  exact dist_eq_zero.mp hb
#print axioms XuGap.actualCenterRealLpDist
#print axioms XuGap.actualCenterProjection_unique
end XuGap
end
/- END original source: ActualCenterProjectionUnique -/

/- BEGIN original source: ActualCenterProjectionMass -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal InnerProductSpace
namespace XuGap
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [Measure.Regular μ] [IsFiniteMeasure μ]
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem actualCenterIndicatorLpNorm (A:Set X) (hA:MeasurableSet A):
    ‖(actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)‖^2=(μ A).toReal:=by
  let g: Lp ℝ 2 μ:=(actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)
  have hh:=congrArg RCLike.re (L2.inner_def (𝕜:=ℝ) g g)
  rw [←integral_re (L2.integrable_inner _ _),inner_self_eq_norm_sq] at hh
  change ‖g‖^2=_
  rw [hh]
  have hEq:(∫ q,RCLike.re ⟪g q,g q⟫_ℝ ∂μ)=(∫ q,actualCenterIndicator A q ∂μ):=by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (actualCenterIndicator_memLp μ A hA)] with q hq
    rw [inner_self_eq_norm_sq,show g q=actualCenterIndicator A q from hq]
    by_cases h:q∈A <;> simp [actualCenterIndicator,h]
  rw [hEq]
  simp [actualCenterIndicator,integral_indicator hA,integral_const,measureReal_def]
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
theorem actualCenterProjection_mass (A:Set X) (hA:MeasurableSet A) (i:ℕ):
    ‖actualCenterProjection T hT w hw A (w i)‖^2=(actualCenterScalarMeasure T (w i) A).toReal:=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  let ν:=actualCenterScalarMeasure T (w i)
  letI:Measure.Regular ν:=by dsimp [ν,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure ν:=inferInstance
  have hL:=actualCenterApproxLp T (w i) A hA P.approx (P.L2read i)
  have hnorm (n:ℕ):‖T (actualCenterRealContinuous (P.approx n)) (w i)‖=‖actualCenterRealToLp ν (P.approx n)‖:=by
    rw [actualCenterRealReadNorm]
    exact (Lp.norm_toLp _ _).symm
  have h1:= (P.strong (w i)).norm.pow 2
  have h2:=hL.norm.pow 2
  rw [actualCenterIndicatorLpNorm ν A hA] at h2
  simp_rw [hnorm] at h1
  exact tendsto_nhds_unique h1 h2
#print axioms XuGap.actualCenterIndicatorLpNorm
#print axioms XuGap.actualCenterProjection_mass
end XuGap
end
/- END original source: ActualCenterProjectionMass -/

/- BEGIN original source: ActualCenterProjectionMeet -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterIndicator_inter (A B:Set X) (x:X):
    actualCenterIndicator (A∩B) x=actualCenterIndicator A x*actualCenterIndicator B x:=by
  by_cases ha:x∈A <;> by_cases hb:x∈B <;> simp [actualCenterIndicator,ha,hb]
omit [CompleteSpace H] in
theorem actualCenterStrongProd (a b:ℕ→H→L[ℂ]H) (A B:H→L[ℂ]H)
    (ha:∀ n,‖a n‖≤1) (hA:∀ v,Tendsto (fun n=>a n v) atTop (𝓝 (A v)))
    (hB:∀ v,Tendsto (fun n=>b n v) atTop (𝓝 (B v))) (v:H):
    Tendsto (fun n=>(a n*b n) v) atTop (𝓝 ((A*B) v)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1: Tendsto (fun n=>‖b n v-B v‖) atTop (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.1 (hB v)
  have h2:Tendsto (fun n=>‖a n (B v)-A (B v)‖) atTop (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.1 (hA (B v))
  have hh:=h1.add h2
  simp only [add_zero] at hh
  apply squeeze_zero (fun _=>norm_nonneg _) _ hh
  intro n
  change ‖a n (b n v)-A (B v)‖≤‖b n v-B v‖+‖a n (B v)-A (B v)‖
  calc
    _ = ‖a n (b n v-B v)+(a n (B v)-A (B v))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (by simpa only [one_mul] using (a n).le_of_opNorm_le (ha n) (b n v-B v)) _)
theorem actualCenterProjection_meet (A B:Set X) (hA:MeasurableSet A) (hB:MeasurableSet B):
    actualCenterProjection T hT w hw A*actualCenterProjection T hT w hw B=
      actualCenterProjection T hT w hw (A∩B):=by
  rw [actualCenterProjection_read T hT w hw A hA,actualCenterProjection_read T hT w hw B hB]
  let P:=actualCenterProjectionData T hT w hw A hA
  let Q:=actualCenterProjectionData T hT w hw B hB
  apply actualCenterProjection_unique T hT w hw (A∩B) (hA.inter hB) (fun n=>P.approx n*Q.approx n)
  · intro i
    let μ:=actualCenterScalarMeasure T (w i)
    have h1:=P.L2read i
    have h2:=Q.L2read i
    have hL:=h2.add h1
    simp only [zero_add] at hL
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    · exact Eventually.of_forall fun _=>bot_le
    · refine Eventually.of_forall fun n=>?_
      let a:=fun x=>P.approx n x*(Q.approx n x-actualCenterIndicator B x)
      let b:=fun x=>(P.approx n x-actualCenterIndicator A x)*actualCenterIndicator B x
      have he:(fun x=>(P.approx n*Q.approx n) x-actualCenterIndicator (A∩B) x)=(a+b):=by
        funext x
        change P.approx n x*Q.approx n x-actualCenterIndicator (A∩B) x=a x+b x
        rw [actualCenterIndicator_inter]
        dsimp [a,b]
        ring
      rw [he]
      have ha: AEStronglyMeasurable a μ:=by
        exact ((P.approx n).continuous.aestronglyMeasurable).mul
          (((Q.approx n).continuous.aestronglyMeasurable).sub ((measurable_const.indicator hB).aestronglyMeasurable))
      have hb: AEStronglyMeasurable b μ:=by
        exact (((P.approx n).continuous.aestronglyMeasurable).sub ((measurable_const.indicator hA).aestronglyMeasurable)).mul
          ((measurable_const.indicator hB).aestronglyMeasurable)
      refine (eLpNorm_add_le ha hb (by norm_num)).trans (add_le_add ?_ ?_)
      · apply eLpNorm_mono_ae
        exact Eventually.of_forall fun x=>by
          dsimp [a]
          rw [abs_mul,abs_of_nonneg (P.bounded n x).1]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (P.bounded n x).2 (abs_nonneg _)
      · apply eLpNorm_mono_ae
        exact Eventually.of_forall fun x=>by
          dsimp [b]
          rw [abs_mul]
          have hh:|actualCenterIndicator B x|≤1:=by by_cases hx:x∈B <;> simp [actualCenterIndicator,hx]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  · intro v
    simp only [actualCenterRealContinuous_mul,map_mul]
    apply actualCenterStrongProd _ _ P.proj Q.proj ?_ P.strong Q.strong v
    intro n
    apply (hT _).trans
    apply (ContinuousMap.norm_le _ (by norm_num:0≤(1:ℝ))).2
    intro x
    change ‖((P.approx n x:ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.bounded n x).1]
    exact (P.bounded n x).2
#print axioms XuGap.actualCenterIndicator_inter
#print axioms XuGap.actualCenterStrongProd
#print axioms XuGap.actualCenterProjection_meet
end XuGap
end
/- END original source: ActualCenterProjectionMeet -/

/- BEGIN original source: ActualCenterProjectionAdd -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterIndicator_union_disjoint (A B:Set X) (h:Disjoint A B) (x:X):
    actualCenterIndicator (A∪B) x=actualCenterIndicator A x+actualCenterIndicator B x:=by
  by_cases ha:x∈A <;> by_cases hb:x∈B <;> simp [actualCenterIndicator,ha,hb]
  exact (Set.disjoint_left.1 h ha hb).elim
theorem actualCenterProjection_add_disjoint (A B:Set X) (hA:MeasurableSet A) (hB:MeasurableSet B) (hd:Disjoint A B):
    actualCenterProjection T hT w hw A+actualCenterProjection T hT w hw B=
      actualCenterProjection T hT w hw (A∪B):=by
  rw [actualCenterProjection_read T hT w hw A hA,actualCenterProjection_read T hT w hw B hB]
  let P:=actualCenterProjectionData T hT w hw A hA
  let Q:=actualCenterProjectionData T hT w hw B hB
  apply actualCenterProjection_unique T hT w hw (A∪B) (hA.union hB) (fun n=>P.approx n+Q.approx n)
  · intro i
    let μ:=actualCenterScalarMeasure T (w i)
    have h1:=P.L2read i
    have h2:=Q.L2read i
    have hL:=h1.add h2
    simp only [zero_add] at hL
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    · exact Eventually.of_forall fun _=>bot_le
    · refine Eventually.of_forall fun n=>?_
      have he:(fun x=>(P.approx n+Q.approx n) x-actualCenterIndicator (A∪B) x)=
          (fun x=>P.approx n x-actualCenterIndicator A x)+(fun x=>Q.approx n x-actualCenterIndicator B x):=by
        funext x
        change P.approx n x+Q.approx n x-actualCenterIndicator (A∪B) x=
          P.approx n x-actualCenterIndicator A x+(Q.approx n x-actualCenterIndicator B x)
        rw [actualCenterIndicator_union_disjoint A B hd x]
        ring
      rw [he]
      exact eLpNorm_add_le
        ((P.approx n).continuous.aestronglyMeasurable.sub ((measurable_const.indicator hA).aestronglyMeasurable))
        ((Q.approx n).continuous.aestronglyMeasurable.sub ((measurable_const.indicator hB).aestronglyMeasurable)) (by norm_num)
  · intro v
    simpa only [actualCenterRealContinuous_add,map_add,ContinuousLinearMap.add_apply] using
      (P.strong v).add (Q.strong v)
#print axioms XuGap.actualCenterIndicator_union_disjoint
#print axioms XuGap.actualCenterProjection_add_disjoint
end XuGap
end
/- END original source: ActualCenterProjectionAdd -/

/- BEGIN original source: ActualCenterStrongDense -/
noncomputable section
open Set Filter Topology
namespace XuGap
variable {H I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (l:Filter I) (A:I→H→L[ℂ]H) (B:H→L[ℂ]H)
 (hA:∀ n,‖A n‖≤1) (hB:‖B‖≤1)
 (w:ℕ→H) (hw:DenseRange w)
omit [CompleteSpace H] in
include hA hB hw in
theorem actualCenterStrongFromDense (hW:∀ i,Tendsto (fun n=>A n (w i)) l (𝓝 (B (w i)))) (v:H):
    Tendsto (fun n=>A n v) l (𝓝 (B v)):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i,hi⟩:=Metric.denseRange_iff.1 hw v (ε/4) (by positivity)
  have hh:=Metric.tendsto_nhds.1 (hW i) (ε/2) (by positivity)
  filter_upwards [hh] with n hn
  have h1:dist (A n v) (A n (w i))≤dist v (w i):=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    simpa only [one_mul] using (A n).le_of_opNorm_le (hA n) (v-w i)
  have h2:dist (B (w i)) (B v)≤dist v (w i):=by
    rw [dist_comm (B (w i)) (B v),dist_eq_norm,dist_eq_norm,←map_sub]
    simpa only [one_mul] using B.le_of_opNorm_le hB (v-w i)
  have h3:=dist_triangle (A n v) (A n (w i)) (B v)
  have h4:=dist_triangle (A n (w i)) (B (w i)) (B v)
  linarith only [h1,h2,h3,h4,hi,hn]
#print axioms XuGap.actualCenterStrongFromDense
end XuGap
end
/- END original source: ActualCenterStrongDense -/

/- BEGIN original source: ActualCenterProjectionFiniteUnion -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 (A:ℕ→Set X) (hA:∀ n,MeasurableSet (A n))
 (hD:Pairwise (fun n m=>Disjoint (A n) (A m)))
def actualCenterFiniteUnion (t:Finset ℕ):Set X:=⋃ i∈t,A i
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
include hA in
theorem actualCenterFiniteUnion_measurable (t:Finset ℕ):MeasurableSet (actualCenterFiniteUnion A t):=
  MeasurableSet.biUnion t.finite_toSet.countable (fun i _=>hA i)
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterFiniteUnion_insert (n:ℕ) (t:Finset ℕ):
    actualCenterFiniteUnion A (insert n t)=A n∪actualCenterFiniteUnion A t:=by
  ext x
  simp [actualCenterFiniteUnion,Finset.mem_insert]
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterFiniteUnion_subset (t:Finset ℕ):actualCenterFiniteUnion A t⊆⋃ n,A n:=by
  intro x hx
  obtain ⟨n,hn,hx⟩:=by simpa [actualCenterFiniteUnion] using hx
  exact mem_iUnion.2 ⟨n,hx⟩
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
include hD in
theorem actualCenterFiniteUnion_disjoint (n:ℕ) (t:Finset ℕ) (hn:n∉t):
    Disjoint (A n) (actualCenterFiniteUnion A t):=by
  apply Set.disjoint_left.2
  intro x hx hy
  obtain ⟨m,hm,hx'⟩:=by simpa [actualCenterFiniteUnion] using hy
  have hne:n≠m:=by intro he;subst m;exact hn hm
  exact Set.disjoint_left.1 (hD hne) hx hx'
include hA hD in
theorem actualCenterProjection_finiteSum (t:Finset ℕ):
    (∑ i∈t,actualCenterProjection T hT w hw (A i))=
      actualCenterProjection T hT w hw (actualCenterFiniteUnion A t):=by
  classical
  induction t using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    have he:actualCenterFiniteUnion A ∅=∅:=by ext x;simp [actualCenterFiniteUnion]
    rw [he,actualCenterProjection_zero]
  | insert n t hn ih=>
    rw [Finset.sum_insert hn,ih,actualCenterFiniteUnion_insert]
    exact actualCenterProjection_add_disjoint T hT w hw (A n) (actualCenterFiniteUnion A t)
      (hA n) (actualCenterFiniteUnion_measurable A hA t) (actualCenterFiniteUnion_disjoint A hD n t hn)
#print axioms XuGap.actualCenterProjection_finiteSum
end XuGap
end
/- END original source: ActualCenterProjectionFiniteUnion -/

/- BEGIN original source: ActualCenterProjectionUnion -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 (A:ℕ→Set X) (hA:∀ n,MeasurableSet (A n))
 (hD:Pairwise (fun n m=>Disjoint (A n) (A m)))
theorem actualCenterProjection_contraction (U:Set X) (hU:MeasurableSet U):
    ‖actualCenterProjection T hT w hw U‖≤1:=by
  rw [actualCenterProjection_read T hT w hw U hU]
  exact (actualCenterProjectionData T hT w hw U hU).contraction
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
include hA in
theorem actualCenterUnionTail_measurable (t:Finset ℕ):
    MeasurableSet ((⋃ n,A n) \ actualCenterFiniteUnion A t):=
  (MeasurableSet.iUnion hA).diff (actualCenterFiniteUnion_measurable A hA t)
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
include hA in
theorem actualCenterUnionTail_limit (μ:Measure X) [IsFiniteMeasure μ]:
    Tendsto (fun t:Finset ℕ=>μ ((⋃ n,A n) \ actualCenterFiniteUnion A t)) atTop (𝓝 0):=by
  let D:=fun t:Finset ℕ=>(⋃ n,A n) \ actualCenterFiniteUnion A t
  have hanti:Antitone D:=by
    intro s t hst
    exact Set.diff_subset_diff_right (by
      intro x hx
      obtain ⟨n,hn,h⟩:=by simpa [actualCenterFiniteUnion] using hx
      exact Set.mem_iUnion.2 ⟨n,Set.mem_iUnion.2 ⟨hst hn,h⟩⟩)
  have he:(⋂ t,D t)=∅:=by
    ext x
    simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false]
    intro h
    obtain ⟨n,hn⟩:=Set.mem_iUnion.1 ((h ∅).1)
    exact (h {n}).2 (by simp [actualCenterFiniteUnion,hn])
  have hh :=
    tendsto_measure_iInter_atTop (μ:=μ)
      (fun t=>(actualCenterUnionTail_measurable A hA t).nullMeasurableSet) hanti
      ⟨∅,measure_ne_top μ _⟩
  rw [he] at hh
  simpa only [Function.comp_def,MeasureTheory.measure_empty] using hh
include hA hD in
theorem actualCenterProjection_union (v:H):
    HasSum (fun i=>actualCenterProjection T hT w hw (A i) v)
      (actualCenterProjection T hT w hw (⋃ n,A n) v):=by
  let P:=actualCenterProjection T hT w hw
  let U:=⋃ n,A n
  let D:=fun t:Finset ℕ=>U \ actualCenterFiniteUnion A t
  have hU:MeasurableSet U:=MeasurableSet.iUnion hA
  have hEq(t:Finset ℕ):P U-P (actualCenterFiniteUnion A t)=P (D t):=by
    have hsub:=actualCenterFiniteUnion_subset A t
    have hu:actualCenterFiniteUnion A t∪D t=U:=Set.union_diff_cancel hsub
    have hd:Disjoint (actualCenterFiniteUnion A t) (D t):=Set.disjoint_sdiff_right
    have hh:=actualCenterProjection_add_disjoint T hT w hw (actualCenterFiniteUnion A t) (D t)
      (actualCenterFiniteUnion_measurable A hA t) (actualCenterUnionTail_measurable A hA t) hd
    rw [hu] at hh
    change P (actualCenterFiniteUnion A t)+P (D t)=P U at hh
    rw [←hh,add_sub_cancel_left]
  have hW(i:ℕ):Tendsto (fun t:Finset ℕ=>P (actualCenterFiniteUnion A t) (w i)) atTop (𝓝 (P U (w i))):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let μ:=actualCenterScalarMeasure T (w i)
    letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure μ:=inferInstance
    have hlim:=actualCenterUnionTail_limit A hA μ
    have hr:= (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hlim
    have hnorm(t:Finset ℕ):‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖^2=(μ (D t)).toReal:=by
      rw [←norm_sub_rev,←ContinuousLinearMap.sub_apply,hEq]
      exact actualCenterProjection_mass T hT w hw (D t) (actualCenterUnionTail_measurable A hA t) i
    have hh:Tendsto (fun t:Finset ℕ=>‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖^2) atTop (𝓝 0):=by
      simpa only [Function.comp_def,ENNReal.toReal_zero,hnorm] using hr
    have he:=Real.continuous_sqrt.continuousAt.tendsto.comp hh
    have hs(t:Finset ℕ):Real.sqrt (‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖^2)=
      ‖P (actualCenterFiniteUnion A t) (w i)-P U (w i)‖:=Real.sqrt_sq (norm_nonneg _)
    simpa only [Function.comp_def,Real.sqrt_zero,hs] using he
  have hStrong:=actualCenterStrongFromDense atTop (fun t:Finset ℕ=>P (actualCenterFiniteUnion A t)) (P U)
    (fun t=>actualCenterProjection_contraction T hT w hw _ (actualCenterFiniteUnion_measurable A hA t))
    (actualCenterProjection_contraction T hT w hw U hU) w hw hW v
  change Tendsto (fun t:Finset ℕ=>∑ i∈t,P (A i) v) atTop (𝓝 (P U v))
  have hEqS (t:Finset ℕ): (∑ i∈t,P (A i) v)=P (actualCenterFiniteUnion A t) v:=by
    rw [←ContinuousLinearMap.sum_apply]
    change ((∑ i∈t,actualCenterProjection T hT w hw (A i)) v)=_
    rw [actualCenterProjection_finiteSum T hT w hw A hA hD]
  simp_rw [hEqS]
  exact hStrong
#print axioms XuGap.actualCenterUnionTail_limit
#print axioms XuGap.actualCenterProjection_union
end XuGap
end
/- END original source: ActualCenterProjectionUnion -/

/- BEGIN original source: ActualCenterRealLpDense -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [Measure.Regular μ]

theorem actualCenterRealToLp_denseRange : DenseRange (actualCenterRealToLp μ):=by
  rw [Metric.denseRange_iff]
  intro g ε hε
  obtain ⟨f,hSupport,hDist,hCont,hMem⟩:=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num: (2:ENNReal)≠⊤)
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith:0<ε/2))
  let c:C_c(X,ℝ):=⟨⟨f,hCont⟩,hSupport⟩
  refine ⟨c,?_⟩
  have he:edist g (actualCenterRealToLp μ c)≤ENNReal.ofReal (ε/2):=by
    unfold actualCenterRealToLp
    rw [←Lp.toLp_coeFn g (Lp.memLp g),Lp.edist_toLp_toLp]
    exact hDist
  have hh:edist g (actualCenterRealToLp μ c)<ENNReal.ofReal ε:=
    he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith:0<ε)).2 (by linarith))
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hε] at hh
  simpa [dist_comm] using hh
#print axioms XuGap.actualCenterRealToLp_denseRange
end XuGap
end
/- END original source: ActualCenterRealLpDense -/

/- BEGIN original source: ActualCenterRealLpMap -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (v:H)
local notation "μ" => actualCenterScalarMeasure T v
theorem actualCenterRealLpMap_exists:
    letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    ∃ L:Lp ℝ 2 μ→H,Isometry L∧∀ f:C_c(X,ℝ),L (actualCenterRealToLp μ f)=T (actualCenterRealContinuous f) v:=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  apply actualDenseIsometricExtension (actualCenterRealToLp μ) (actualCenterRealToLp_denseRange μ)
  intro f g
  exact (actualCenterRealLpDist T v f g).symm
#print axioms XuGap.actualCenterRealLpMap_exists
end XuGap
end
/- END original source: ActualCenterRealLpMap -/

/- BEGIN original source: ActualCenterRealLpMapLinear -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (v:H)
local notation "μ" => actualCenterScalarMeasure T v
theorem actualCenterRealLpMap_linear:
    letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    ∃ L:Lp ℝ 2 μ→ₗ[ℝ]H,Isometry L∧∀ f:C_c(X,ℝ),L (actualCenterRealToLp μ f)=T (actualCenterRealContinuous f) v:=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  obtain ⟨L,hL,hRead⟩:=actualCenterRealLpMap_exists T v
  let J:=actualCenterRealToLp μ
  have hD:DenseRange J:=actualCenterRealToLp_denseRange μ
  have hc:=hL.continuous
  have hAdd:∀ x y,L (x+y)=L x+L y:=by
    intro x y
    refine hD.induction_on x ?_ ?_
    · exact isClosed_eq (hc.comp (continuous_id.add continuous_const)) (hc.add continuous_const)
    · intro a
      refine hD.induction_on y ?_ ?_
      · exact isClosed_eq (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc)
      · intro b
        have he:J (a+b)=J a+J b:=MemLp.toLp_add (actualCenterRealMemLp μ a) (actualCenterRealMemLp μ b)
        rw [←he,hRead,hRead,hRead,actualCenterRealContinuous_add,map_add,ContinuousLinearMap.add_apply]
  have hSmul:∀ (z:ℝ) x,L (z•x)=z•L x:=by
    intro z x
    refine hD.induction_on x ?_ ?_
    · exact isClosed_eq (hc.comp (continuous_const.smul continuous_id)) (continuous_const.smul hc)
    · intro a
      have he:J (z•a)=z•J a:=MemLp.toLp_const_smul z (actualCenterRealMemLp μ a)
      rw [←he,hRead,hRead,actualCenterRealContinuous_smul,map_smul,ContinuousLinearMap.smul_apply,
        RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      rfl
  exact ⟨⟨⟨L,hAdd⟩,hSmul⟩,hL,hRead⟩
#print axioms XuGap.actualCenterRealLpMap_linear
end XuGap
end
/- END original source: ActualCenterRealLpMapLinear -/

/- BEGIN original source: ActualCenterSimpleDensity -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w) (v:H) (i0:ℕ) (hi0:w i0=v)
local notation "μ" => actualCenterScalarMeasure T v
def actualCenterSimpleSpan:Submodule ℂ H:=
  Submodule.span ℂ (range (fun A:{A:Set X // MeasurableSet A}=>actualCenterProjection T hT w hw A v))
include hi0 in
theorem actualCenterRealSimpleDensity (f:C_c(X,ℝ)):
    T (actualCenterRealContinuous f) v ∈ (actualCenterSimpleSpan T hT w hw v).topologicalClosure:=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  obtain ⟨L,hiso,hRead⟩:=actualCenterRealLpMap_linear T v
  let C:=(actualCenterSimpleSpan T hT w hw v).topologicalClosure
  have hProj (A:Set X) (hA:MeasurableSet A):
      L ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))=
      actualCenterProjection T hT w hw A v:=by
    let P:=actualCenterProjectionData T hT w hw A hA
    have hL2:=P.L2read i0
    rw [hi0] at hL2
    have ht:=actualCenterApproxLp T v A hA P.approx hL2
    have hL:=hiso.continuous.continuousAt.tendsto.comp ht
    have hp:=P.strong v
    simp_rw [Function.comp_def,hRead] at hL
    rw [actualCenterProjection_read T hT w hw A hA]
    exact tendsto_nhds_unique hL hp
  have hAll(g:Lp ℝ 2 μ):L g∈C:=by
    refine Lp.induction (by norm_num:(2:ENNReal)≠∞) (fun g:Lp ℝ 2 μ=>L g∈C) ?_ ?_ ?_ g
    · intro c A hA hμA
      have he: (Lp.simpleFunc.indicatorConst 2 hA hμA.ne c:Lp ℝ 2 μ)=
          c•(actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A):=by
        rw [Lp.simpleFunc.coe_indicatorConst]
        apply Lp.ext
        filter_upwards [(indicatorConstLp_coeFn (p:=2) (hs:=hA) (hμs:=hμA.ne) (c:=c)),
          Lp.coeFn_smul c ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)),
          MemLp.coeFn_toLp (actualCenterIndicator_memLp μ A hA)] with x h1 h2 h3
        rw [h1,h2]
        change A.indicator (fun _=>c) x=c•((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)) x
        rw [h3]
        by_cases hx:x∈A <;> simp [actualCenterIndicator,hx]
      rw [he,map_smul,hProj A hA,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      apply C.smul_mem
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨A,hA⟩,rfl⟩)
    · intro a b ha hb _ h1 h2
      rw [map_add]
      exact C.add_mem h1 h2
    · exact (actualCenterSimpleSpan T hT w hw v).isClosed_topologicalClosure.preimage hiso.continuous
  rw [←hRead f]
  exact hAll _
#print axioms XuGap.actualCenterRealSimpleDensity
end XuGap
end
/- END original source: ActualCenterSimpleDensity -/

/- BEGIN original source: ActualCenterComplexSimpleDensity -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w) (v:H) (i0:ℕ) (hi0:w i0=v)
include hi0 in
theorem actualCenterComplexSimpleDensity (f:C(X,ℂ)):
    T f v∈(actualCenterSimpleSpan T hT w hw v).topologicalClosure:=by
  let r:C_c(X,ℝ):=⟨⟨fun x=>(f x).re,Complex.continuous_re.comp f.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  let s:C_c(X,ℝ):=⟨⟨fun x=>(f x).im,Complex.continuous_im.comp f.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  have he:f=actualCenterRealContinuous r+Complex.I•actualCenterRealContinuous s:=by
    ext x
    change f x=((f x).re:ℂ)+Complex.I*((f x).im:ℂ)
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (f x)).symm
  rw [he,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  have hr:=actualCenterRealSimpleDensity T hT w hw v i0 hi0 r
  have hs:=actualCenterRealSimpleDensity T hT w hw v i0 hi0 s
  exact Submodule.add_mem _ hr (Submodule.smul_mem _ _ hs)
#print axioms XuGap.actualCenterComplexSimpleDensity
end XuGap
end
/- END original source: ActualCenterComplexSimpleDensity -/

/- BEGIN original source: ActualCenterProjectionPVM -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hGraph:∀ f:C(X,ℂ),GraphComm S.resolution.dense (F.fields univ) (T f))
local notation "p" => actualCenterProjection T hT w hw
include hGraph in
/-- Actual spectral projection construction from a literal center
continuous read. Every required PVM law arises from the same original
strong/measure construction. -/
theorem actualCenterProjectionPVM:ActualCentralPVM (F:=F) p where
  zero:=actualCenterProjection_zero T hT w hw
  one:=actualCenterProjection_one T hT w hw
  adjoint:=actualCenterProjection_adjoint T hT w hw
  meet:=fun A B hA hB=>actualCenterProjection_meet T hT w hw A B hA hB
  union:=fun A hA hD u=>actualCenterProjection_union T hT w hw A hA hD u
  graph:=actualCenterProjection_graph T hT w hw F hGraph
variable (honto:∀ Z:H→L[ℂ]H,GraphComm S.resolution.dense (F.fields univ) Z→
  ∃ f:C(X,ℂ),T f=Z)
 (i0:ℕ) (hi0:w i0=F.vacuum)
include honto hi0 in
theorem actualCenterProjection_cyclicSimple:ActualCentralPVMCyclicSimple (F:=F) p:=by
  intro Z hZ
  obtain ⟨f,hf⟩:=honto Z hZ
  have h:=actualCenterComplexSimpleDensity T hT w hw (F.vacuum:H) i0 hi0 f
  rw [hf] at h
  have he:actualCenterSimpleSpan T hT w hw (F.vacuum:H)=
      LinearMap.range (actualRNGroundEval (F:=F) p):=by
    unfold actualCenterSimpleSpan actualRNGroundEval
    rw [Finsupp.range_linearCombination]
  rw [he] at h
  exact h
#print axioms XuGap.actualCenterProjectionPVM
#print axioms XuGap.actualCenterProjection_cyclicSimple
end XuGap
end
/- END original source: ActualCenterProjectionPVM -/

/- BEGIN original source: ActualCenterPVMFromClosedAbelian -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (Z:StarSubalgebra ℂ (H→L[ℂ]H)) (hClosed:IsClosed (Z:Set (H→L[ℂ]H)))
 (hComm:∀ x y:Z,x*y=y*x)
 (hZ:∀ z:H→L[ℂ]H,z∈Z↔GraphComm S.resolution.dense (F.fields univ) z)
 (w:ℕ→H) (hw:DenseRange w) (h0: w 0=F.vacuum)
include hZ hClosed hComm hw h0 in
/-- A closed concrete original graph center, with proven commutativity
and same dense physical H roster, constructs a literal central PVM and
its simple-function cyclic source. No independent center spectrum or
PVM assumption. Instantiating Z with the actual original GraphComm
closed star algebra yields the original U10 center. -/
theorem actualCenterPVMFromClosedAbelian :
    ∃ X:Type,∃ m:MeasurableSpace X, letI:=m
      ∃ p:Set X→H→L[ℂ]H,ActualCentralPVM (F:=F) p∧ActualCentralPVMCyclicSimple (F:=F) p:=by
  letI:CommCStarAlgebra Z:=actualClosedAbelianCStar Z hClosed hComm
  let G:=@gelfandStarTransform Z (actualClosedAbelianCStar Z hClosed hComm)
  let X:=WeakDual.characterSpace ℂ Z
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  let T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H):=actualCenterGelfandReadGeneric G Z.subtype
  have hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖:=fun f=>NonUnitalStarAlgHom.norm_apply_le T f
  have hGraph(f:C(X,ℂ)):GraphComm S.resolution.dense (F.fields univ) (T f):=
    (hZ _).1 (G.symm f).property
  have honto:∀ z:H→L[ℂ]H,GraphComm S.resolution.dense (F.fields univ) z→∃ f:C(X,ℂ),T f=z:=by
    intro z hz
    let y:Z:=⟨z,(hZ z).2 hz⟩
    refine ⟨G y,?_⟩
    change ((G.symm (G y):Z):(H→L[ℂ]H))=z
    rw [G.symm_apply_apply]
  refine ⟨X,inferInstance,actualCenterProjection T hT w hw,?_ ,?_⟩
  · exact actualCenterProjectionPVM T hT w hw F hGraph
  · exact actualCenterProjection_cyclicSimple T hT w hw F honto 0 h0
#print axioms XuGap.actualCenterPVMFromClosedAbelian
end XuGap
end
/- END original source: ActualCenterPVMFromClosedAbelian -/

/- BEGIN original source: ActualCommonCenterPVMExists -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (w:ℕ→H) (hw:DenseRange w) (h0:w 0=F.vacuum)
include hDense hGround hTrans hw h0 in
/-- Actual original W* center gives actual central PVM and cyclic simple
multipliers on the SAME original Ω, from the literal GraphComm itself.
This closes the central spectral existence source (conditional on
named original physical continuum source, not on a postulated PVM). -/
theorem actualCommonCenterPVM_exists :
    ∃ X:Type,∃ m:MeasurableSpace X,letI:=m
      ∃ p:Set X→H→L[ℂ]H,ActualCentralPVM (F:=F) p∧ActualCentralPVMCyclicSimple (F:=F) p:=
  actualCenterPVMFromClosedAbelian F (actualCommonCenterStarAlgebra F)
    (actualCommonCenterStarAlgebra_closed F)
    (actualCommonCenterStarAlgebra_mulComm F hDense hGround hTrans) (fun _=>Iff.rfl)
    w hw h0
#print axioms XuGap.actualCommonCenterPVM_exists
end XuGap
end
/- END original source: ActualCommonCenterPVMExists -/

