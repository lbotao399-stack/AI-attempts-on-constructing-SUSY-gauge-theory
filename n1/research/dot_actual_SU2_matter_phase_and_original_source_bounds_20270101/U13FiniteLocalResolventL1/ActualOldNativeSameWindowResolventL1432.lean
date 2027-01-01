import ActualOldNativeSameWindowResolventEntry432
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.Matrix

/-! Local resolvent diagonal L1 at one fixed positive floor.
Compact u interval is genuine continuous inverse (positive
matrix, det≠0); tail uses exact finite entry price O(u^-2).
No uniform positive floor across an interacting continuum limit. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set Filter Topology
open scoped BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeShiftedInverseContinuousOn432(A:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)(i j:I):
    ContinuousOn (fun u:ℝ=>((A+u•(1:Matrix I I ℝ))⁻¹) i j) (Ici 0):=by
  intro u hu
  have hfloor:=actualOldNativeShiftedFloor432 A m u hA
  have hp:0<m+u:=by linarith [show 0≤u from hu]
  have hP:=actualOldNativePositiveFloorPosDef432 (A+u•(1:Matrix I I ℝ)) (m+u) hp hfloor
  have hdet:((A+u•(1:Matrix I I ℝ)).det)≠0:=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  let F:=fun t:ℝ=>A+t•(1:Matrix I I ℝ)
  have hInv:ContinuousAt (Inv.inv : Matrix I I ℝ→Matrix I I ℝ) (F u):=
    continuousAt_matrix_inv _ (by simpa [F,Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
  have hC:Continuous F:=continuous_const.add (continuous_id.smul continuous_const)
  have hCu:ContinuousAt F u:=hC.continuousAt
  have hi:ContinuousAt ((Inv.inv : Matrix I I ℝ→Matrix I I ℝ) ∘ F) u:=hInv.comp hCu
  let E:=fun C:Matrix I I ℝ=>C i j
  have hE:Continuous E:=continuous_id.matrix_elem _ _
  exact ((hE.continuousAt (x:=((Inv.inv : Matrix I I ℝ→Matrix I I ℝ) ∘ F) u)).comp hi).continuousWithinAt

theorem actualOldNativeSameWindowResolventDiffL1432(A B:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)(hB:(B-m•(1:Matrix I I ℝ)).PosSemidef)(i j:I):
    IntegrableOn (fun u:ℝ=>((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j) (Ioi 0):=by
  classical
  let f:=fun u:ℝ=>((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j
  let C:=∑k:I,∑l:I,|(B-A) k l|
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))
  have hf:ContinuousOn f (Ici 0):=
    (actualOldNativeShiftedInverseContinuousOn432 A m hm hA i j).sub
      (actualOldNativeShiftedInverseContinuousOn432 B m hm hB i j)
  have hcompact:IntegrableOn f (Icc (0:ℝ) 1):=
    (hf.mono Icc_subset_Ici_self).integrableOn_Icc
  have hdom:IntegrableOn (fun u:ℝ=>C*u^(-2:ℝ)) (Ioi 1):=
    (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (c:=1) (by norm_num) zero_lt_one).const_mul C
  have htail:IntegrableOn f (Ioi (1:ℝ)):=by
    have hsub:Ioi (1:ℝ)⊆Ici 0:=fun x hx=>Set.mem_Ici.mpr (le_of_lt (zero_lt_one.trans (show 1<x from hx)))
    have hfTail:ContinuousOn f (Ioi (1:ℝ)):=hf.mono hsub
    have hMeas:AEStronglyMeasurable f (volume.restrict (Ioi (1:ℝ))):=hfTail.aestronglyMeasurable measurableSet_Ioi
    apply hdom.mono' hMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp:0<u:=zero_lt_one.trans hu
    rw [Real.norm_eq_abs]
    calc
      |f u|≤C/(m+u)^2:=actualOldNativeShiftedResolventDiffEntry432 A B m u hm hp.le hA hB i j
      _≤C/u^2:=div_le_div_of_nonneg_left hC (by positivity) (by nlinarith [mul_nonneg hm.le hp.le])
      _=C*u^(-2:ℝ):=by
        rw [show (-2:ℝ)=-(2:ℝ) by ring,Real.rpow_neg hp.le]
        norm_num [Real.rpow_natCast,div_eq_mul_inv]
  exact (hcompact.union htail).mono_set (fun u hu=>by
    by_cases h:u≤1
    · exact Or.inl ⟨le_of_lt hu,h⟩
    · exact Or.inr (lt_of_not_ge h))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeShiftedInverseContinuousOn432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameWindowResolventDiffL1432
