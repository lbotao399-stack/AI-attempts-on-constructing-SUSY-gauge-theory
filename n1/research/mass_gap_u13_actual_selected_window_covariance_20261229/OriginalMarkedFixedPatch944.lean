import XuGap.OriginalMarkedGaussianProbability944
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Fixed coarse patch of the original selected real comparison law:
a standardized cube of fixed dimension and bounded center has a
uniform nonzero lower mass under the same actual Gaussian.
This is not a lower bound under the interacting marked sector. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 600000
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def originalFixedPatch944 (m:ι→ℝ) (r:ℝ):Set (ι→ℝ) :=
  Set.univ.pi (fun i=>Set.Icc (m i-r) (m i+r))

omit [DecidableEq ι] in
theorem originalFixedPatchVolume944 (m:ι→ℝ) {r:ℝ} :
    volume (originalFixedPatch944 m r)=(ENNReal.ofReal (2*r))^Fintype.card ι := by
  unfold originalFixedPatch944
  rw [volume_pi,Measure.pi_pi]
  simp only [Real.volume_Icc]
  simp_rw [show ∀ i,(m i+r)-(m i-r)=2*r from fun _=>by ring]
  simp

theorem originalFixedPatchPartitionCap944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef)
    {k:ℝ} (hk:0<k) (hlo:∀ z, k*∑ i,(z i)^2≤originalRealQuadratic944 Q z) :
    originalGaussianPartition944 Q≤(Real.sqrt (Real.pi/(k/2)))^Fintype.card ι := by
  unfold originalGaussianPartition944
  have he:(fun z:ι→ℝ=>Real.exp (-(k*(∑ i,(z i)^2))/2))=
      fun z=>Real.exp (∑ i,-(k/2)*(z i)^2):=by
    funext z
    congr 1
    rw [←Finset.mul_sum]
    ring
  have hdiag:Integrable (fun z:ι→ℝ=>Real.exp (∑ i,-(k/2)*(z i)^2)):=by
    have hpos:∀ i:ι,0<k/2:=fun _=>by positivity
    by_contra h
    have hh:=integral_undef h
    rw [originalGaussianSeparated944 (fun _=>(k/2:ℝ))] at hh
    exact (Finset.prod_pos fun i _=>Real.sqrt_pos.2 (by positivity)).ne' hh
  have h:=integral_mono (originalGaussianIntegrable944 Q hQ) (he.symm ▸ hdiag)
    (fun z=>Real.exp_le_exp.mpr (by linarith [hlo z]))
  rw [he,originalGaussianSeparated944 (fun _=>(k/2:ℝ))] at h
  simpa using h

theorem originalFixedPatchMass944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef)
    {k K r M:ℝ} (hk:0<k) (hK:0≤K) (hr:0<r) (hM:0≤M)
    (hlo:∀ z, k*∑ i,(z i)^2≤originalRealQuadratic944 Q z)
    (hhi:∀ z, originalRealQuadratic944 Q z≤K*∑ i,(z i)^2)
    (m:ι→ℝ) (hm:∀ i, |m i|≤M) :
    (ENNReal.ofReal (Real.sqrt (Real.pi/(k/2))^Fintype.card ι))⁻¹ *
      (ENNReal.ofReal (Real.exp (-(K*(Fintype.card ι:ℝ)*(M+r)^2)/2)) *
        (ENNReal.ofReal (2*r))^Fintype.card ι)
        ≤ originalGaussianMeasure944 Q (originalFixedPatch944 m r) := by
  let A:=originalFixedPatch944 m r
  have hA:MeasurableSet A:=MeasurableSet.pi (Set.countable_univ) (fun _ _=>measurableSet_Icc)
  have hz:∀ z∈A, ∀ i, |z i|≤M+r:=by
    intro z hz i
    have hi:=hz i (Set.mem_univ i)
    have hmi:=abs_le.mp (hm i)
    exact abs_le.mpr ⟨by linarith [hi.1,hmi.1],by linarith [hi.2,hmi.2]⟩
  have hbound:∀ z∈A, originalRealQuadratic944 Q z≤K*(Fintype.card ι:ℝ)*(M+r)^2:=by
    intro z hza
    refine (hhi z).trans ?_
    calc
      _ ≤ K*(∑ _i:ι,(M+r)^2):=mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _=>by
          have b:=hz z hza i
          rw [←sq_abs]
          nlinarith [abs_nonneg (z i)]) hK
      _ = _ := by simp [mul_assoc]
  have hpoint:∀ z∈A, ENNReal.ofReal (Real.exp (-(K*(Fintype.card ι:ℝ)*(M+r)^2)/2))≤
    originalGaussianDensity944 Q z:=by
    intro z hza
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hbound z hza]))
  have hInt:=setLIntegral_mono_ae' (μ:=volume) hA (ae_of_all volume (fun z=>fun hza=>hpoint z hza))
  change _≤originalGaussianMeasure944 Q A
  unfold originalGaussianMeasure944
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ hA]
  have hvol:volume A=(ENNReal.ofReal (2*r))^Fintype.card ι:=originalFixedPatchVolume944 m
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,hvol] at hInt
  have hcap:=originalFixedPatchPartitionCap944 Q hQ hk hlo
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hcap)) hInt

#print axioms originalFixedPatchVolume944
#print axioms originalFixedPatchPartitionCap944
#print axioms originalFixedPatchMass944
end
end XuGap
