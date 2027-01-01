import ActualOldNativeActiveLinkCompletion432
import ActualOldNativeHaarGaussianPartitionFactor432
import ActualOldNativeGaussianIntegralNormalize432
/-! Exact active bare-Haar relative chart of the ORIGINAL physical
held field, with actual affine mean and one g=1/sqrt(y). Rewrite
against the original unscaled full active covariance Gaussian,
retaining the positive hemisphere indicator and exact Haar ratio.
No support extension, missing-mass estimate or interacting-law
normalization asserted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix MeasureTheory Set XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option maxHeartbeats 5000000
variable (N M:ℕ+)(L:ℕ)
local instance b1ActHaarGaussN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ActHaarGaussM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1ActHaarGaussMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M L sites r tree
local instance b1ActHaarGaussEq : DecidableEq Iact:=Classical.decEq _
local instance b1HaarGaussPropDec (p:Prop):Decidable p:=Classical.propDecidable p
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M L sites r tree
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "ratio"=>XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerHaarSincRatio432
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
theorem actualOldNativeActiveHeldHaarGaussianIntegral432
    (Ubar UF:Config N.val)(A:Rows (Link N.val×Fin 3) R)(hC:((Win).cov A).PosDef)
    (F:Config N.val→E)(hF:StronglyMeasurable F)(y:ℝ)(hy:0<y):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let C:=(Win).cov A
    let Q:=C⁻¹
    let n:=(actualOldNativeActiveLinks432 N M L sites r tree).card
    let q:Jact→SU2:=fun e=>Ubar e.val
    let w:=fun z:Iact→ℝ=>curryAct ((Win).mean A+g•z)
    let Uheld:=actualHeldNativeField Win A g Ubar UF (actualFrozenLink sites L r tree)
    (∫ U,F (actualOldNativeActiveLinkCompletion432 N M L sites r tree Ubar UF U) ∂
      ((Measure.pi fun _:Jact=>XuGap.ActualSU2HaarU01.haar).restrict
        (actualOldNativeRelativeProductHemisphere432 q)))=
    (actualOldNativeHaarGaussianConstant432 y^n*Real.sqrt C.det) •
      (∫ z,Real.exp (originalRealQuadratic944 Q z/2) •
        (if w z∈Set.univ.pi (fun _:Jact=>lieOpenBall) then
          (∏ e:Jact,ratio (actualOldNativePauliRadius432 (w z e))) • F (Uheld z)
         else 0) ∂originalGaussianMeasure944 Q):=by
  classical
  let g:ℝ:=(Real.sqrt y)⁻¹
  let C:=(Win).cov A
  let Q:=C⁻¹
  let n:=(actualOldNativeActiveLinks432 N M L sites r tree).card
  let q:Jact→SU2:=fun e=>Ubar e.val
  let w:=fun z:Iact→ℝ=>curryAct ((Win).mean A+g•z)
  let Uheld:=actualHeldNativeField Win A g Ubar UF (actualFrozenLink sites L r tree)
  let cap:Set (Jact→Fin 3→ℝ):=Set.univ.pi (fun _:Jact=>lieOpenBall)
  let j0:=actualOldNativePauliDensity432 0
  let Fc:=fun U:Jact→SU2=>F (actualOldNativeActiveLinkCompletion432 N M L sites r tree Ubar UF U)
  let f:=fun z:Iact→ℝ=>if w z∈cap then
    (∏e:Jact,ratio (actualOldNativePauliRadius432 (w z e))) • F (Uheld z) else 0
  have hg:0<g:=by dsimp [g];positivity
  have hj0:0<j0:=by dsimp [j0];rw [actualOldNativePauliDensityAtZero432];positivity
  have hcard:Fintype.card Jact=n:=by exact Fintype.card_coe _
  have hcol:Fintype.card Iact=3*n:=actualOldNativePhysicalActiveColorCount432 N M L sites r tree
  have hden:∀v:Fin 3→ℝ,actualOldNativePauliDensity432 v=j0*ratio (actualOldNativePauliRadius432 v):=by
    intro v
    rw [actualOldNativeOwnerHaarRatioExact432 v]
    change actualOldNativePauliDensity432 v=j0*(actualOldNativePauliDensity432 v/j0)
    field_simp
  have hprod(zz:Jact→Fin 3→ℝ): (∏e:Jact,actualOldNativePauliDensity432 (zz e))=
      j0^n * ∏e:Jact,ratio (actualOldNativePauliRadius432 (zz e)):=by
    simp_rw [hden,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hcard]
  have h:=actualOldNativeActiveHaarAffineIntegral432 N M L sites r tree q Fc
      (hF.comp_measurable (actualOldNativeActiveLinkCompletionMeasurable432 N M L sites r tree Ubar UF)) g hg ((Win).mean A)
  have hf:∀z:Iact→ℝ,
      cap.indicator (fun ww=>(∏e:Jact,actualOldNativePauliDensity432 (ww e)) •
        Fc (actualOldNativeRelativeProductExp432 q ww)) (w z)=j0^n • f z:=by
    intro z
    by_cases hz:w z∈cap
    · rw [Set.indicator_of_mem hz,hprod]
      change (j0^n*∏e:Jact,ratio (actualOldNativePauliRadius432 (w z e))) •
        F (actualOldNativeActiveLinkCompletion432 N M L sites r tree Ubar UF
          (actualOldNativeRelativeProductExp432 q (w z)))=_
      rw [actualOldNativeActiveLinkCompletionHeld432 N M L sites r tree Ubar UF A g z]
      simp [f,hz,smul_smul,Uheld]
    · rw [Set.indicator_of_notMem hz]
      simp [f,hz]
  change (∫ U,Fc U ∂((Measure.pi fun _:Jact=>XuGap.ActualSU2HaarU01.haar).restrict
      (actualOldNativeRelativeProductHemisphere432 q)))=
    (actualOldNativeHaarGaussianConstant432 y^n*Real.sqrt C.det) •
      (∫ z,Real.exp (originalRealQuadratic944 Q z/2) • f z ∂originalGaussianMeasure944 Q)
  rw [h]
  change g^(3*n) • (∫ z,cap.indicator (fun ww=>
       (∏e:Jact,actualOldNativePauliDensity432 (ww e)) • Fc (actualOldNativeRelativeProductExp432 q ww)) (w z))=_
  simp_rw [hf,integral_smul,smul_smul]
  rw [actualOldNativeGaussianIntegrandReweight432 Q hC.inv f,smul_smul]
  have hp:=actualOldNativeHaarGaussianPartitionFactor432 C hC n hcol y hy
  have hcoef:g^(3*n)*j0^n*originalGaussianPartition944 Q=
      actualOldNativeHaarGaussianConstant432 y^n*Real.sqrt C.det:=by
    rw [pow_mul,←mul_pow]
    exact hp
  rw [hcoef]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveHeldHaarGaussianIntegral432
