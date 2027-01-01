import ActualOldNativeSameWindowResolventL1432
import Mathlib.MeasureTheory.Group.Integral
/-! Finite-window local determinant magnitude: exact integrated
resolvent price with common positive stage floor. No continuum claim. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set Filter Topology
open scoped BigOperators
variable {I:Type}[Fintype I][DecidableEq I]

theorem actualOldNativeShiftedInverseSquareL1432 (m:ℝ)(hm:0<m):
    IntegrableOn (fun u:ℝ=>1/(m+u)^2) (Ioi 0) ∧
    (∫u:ℝ in Ioi 0,1/(m+u)^2)=1/m:=by
  let f:=fun x:ℝ=>x^(-2:ℝ)
  have hF:IntegrableOn f (Ioi m):=integrableOn_Ioi_rpow_of_lt (by norm_num) hm
  have hInd:Integrable ((Ioi m).indicator f):= (integrable_indicator_iff measurableSet_Ioi).2 hF
  have hShift:Integrable (fun u:ℝ=>((Ioi m).indicator f) (u+m)):=by
    exact ((measurePreserving_add_right (volume:Measure ℝ) m).integrable_comp_emb (MeasurableEquiv.addRight m).measurableEmbedding).2 hInd
  have hf: (fun u:ℝ=>((Ioi m).indicator f) (u+m)) =
      (Ioi 0).indicator (fun u:ℝ=>1/(m+u)^2):=by
    funext u
    by_cases hu:0<u
    · have hp:0<m+u:=add_pos hm hu
      have hu':u+m∈Ioi m:=by simp; linarith
      rw [indicator_of_mem hu',indicator_of_mem (show u∈Ioi (0:ℝ) from hu)]
      unfold f
      rw [add_comm u m,show (-2:ℝ)=-((2:ℕ):ℝ) by norm_num,Real.rpow_neg hp.le,Real.rpow_natCast]
      rw [one_div]
    · have hu':u+m∉Ioi m:=by simp; linarith
      rw [indicator_of_notMem hu',indicator_of_notMem (show u∉Ioi (0:ℝ) from hu)]
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).1 (hf ▸ hShift),?_⟩
  rw [← integral_indicator measurableSet_Ioi,← hf,integral_add_right_eq_self,integral_indicator measurableSet_Ioi]
  have hInt:=integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hm
  change (∫x in Ioi m,f x)=_
  rw [show (∫x in Ioi m,f x) = -m^((-2:ℝ)+1)/((-2:ℝ)+1) from hInt]
  norm_num [show (-2:ℝ)+1= -1 by ring,Real.rpow_neg hm.le,Real.rpow_one]

theorem actualOldNativeSameWindowResolventIntegralPrice432
    (A B:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hB:(B-m•(1:Matrix I I ℝ)).PosSemidef)(i j:I):
    |∫u:ℝ in Ioi 0,((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j|
      ≤(∑k:I,∑l:I,|(B-A) k l|)/m:=by
  classical
  let f:=fun u:ℝ=>((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j
  let C:=∑k:I,∑l:I,|(B-A) k l|
  have hf:=actualOldNativeSameWindowResolventDiffL1432 A B m hm hA hB i j
  obtain ⟨hd,hint⟩:=actualOldNativeShiftedInverseSquareL1432 m hm
  have hdC:=hd.const_mul C
  calc
    |∫u in Ioi (0:ℝ), f u| ≤ ∫u in Ioi (0:ℝ),|f u|:=by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm f (μ:=volume.restrict (Ioi (0:ℝ))))
    _≤∫u in Ioi (0:ℝ),C*(1/(m+u)^2):=by
      apply integral_mono_ae hf.norm hdC
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [show C*(1/(m+u)^2)=C/(m+u)^2 by ring]
      exact actualOldNativeShiftedResolventDiffEntry432 A B m u hm (le_of_lt hu) hA hB i j
    _=C/m:=by rw [integral_const_mul,hint]; ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeShiftedInverseSquareL1432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameWindowResolventIntegralPrice432
