import ActualOldNativeDetShiftedNeumann432
import ActualOldNativeDetNormEntry432
import ActualOldNativeSameWindowResolventPrice432
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Exact shifted ordered-resolvent signed power integral.
Norm price KR KE/(M0+u)^2 retains the second inverse power.
No assumption of cancellation or exchange before L1 domination. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {I:Type}[Fintype I][DecidableEq I][Nonempty I]
theorem actualOldNativeDetShiftedSignedIntegral432
    (A:Matrix I I ℝ)(R:ℝ→Matrix I I ℝ)(M0 KR KE:ℝ)
    (hM:0<M0)(hR:0≤KR)(hE:0≤KE)(hSmall:KE/M0<1)
    (hU:∀u:ℝ,0≤u→IsUnit ((A+u•(1:Matrix I I ℝ)).det))
    (hRn:∀u:ℝ,0≤u→‖R u‖≤KR/(M0+u))
    (hEn:∀u:ℝ,0≤u→‖(A+u•(1:Matrix I I ℝ))*R u-1‖≤KE/(M0+u))
    (i j:I)
    (hCont:∀k:ℕ,ContinuousOn (fun u:ℝ=>(R u*((A+u•(1:Matrix I I ℝ))*R u-1)^(k+1)) i j) (Ici 0)):
    (∑'k:ℕ,∫u in Ioi (0:ℝ),(-1:ℝ)^(k+1)*(R u*((A+u•(1:Matrix I I ℝ))*R u-1)^(k+1)) i j)=
      ∫u in Ioi (0:ℝ),((A+u•(1:Matrix I I ℝ))⁻¹-R u) i j:=by
  let E:=fun u:ℝ=>(A+u•(1:Matrix I I ℝ))*R u-1
  let f:=fun (k:ℕ)(u:ℝ)=>(-1:ℝ)^(k+1)*(R u*(E u)^(k+1)) i j
  let C:=fun k:ℕ=>KR*KE*(KE/M0)^k
  obtain ⟨hInt,hIexact⟩:=actualOldNativeShiftedInverseSquareL1432 M0 hM
  have hPoint(k:ℕ)(u:ℝ)(hu:0≤u):‖f k u‖≤C k*(1/(M0+u)^2):=by
    have hp:0<M0+u:=by linarith
    have hb:KE/(M0+u)≤KE/M0:=div_le_div_of_nonneg_left hE hM (by linarith)
    have hbk:(KE/(M0+u))^k≤(KE/M0)^k:=pow_le_pow_left₀ (by positivity) hb k
    change ‖(-1:ℝ)^(k+1)*(R u*(E u)^(k+1)) i j‖≤_
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_eq_abs]
    calc
      _≤‖R u*(E u)^(k+1)‖:=actualOldNativeDetNormEntry432 _ i j
      _≤(KR/(M0+u))*(KE/(M0+u))^(k+1):=
        (norm_mul_le _ _).trans (mul_le_mul (hRn u hu)
          ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hEn u hu) _))
          (norm_nonneg _) (by positivity))
      _=(KR*KE*(KE/(M0+u))^k)*(1/(M0+u)^2):=by rw [pow_succ];field_simp [hp.ne'] <;> ring
      _≤_:=by dsimp [C];gcongr
  have hIntf(k:ℕ):IntegrableOn (f k) (Ioi 0):=by
    have hfc:ContinuousOn (f k) (Ici 0):=continuousOn_const.mul (hCont k)
    apply (hInt.const_mul (C k)).mono' ((hfc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hPoint k u hu.le
  have hBound(k:ℕ):(∫u in Ioi (0:ℝ),‖f k u‖)≤C k/M0:=by
    calc
      _≤∫u in Ioi (0:ℝ),C k*(1/(M0+u)^2):=by
        apply integral_mono_ae (hIntf k).norm (hInt.const_mul (C k))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hPoint k u hu.le
      _=_:=by rw [integral_const_mul,hIexact];ring
  have hg:Summable (fun k:ℕ=>C k/M0):=by
    have h:= (summable_geometric_of_lt_one (div_nonneg hE hM.le) hSmall).mul_left (KR*KE/M0)
    have hEq:(fun k:ℕ=>C k/M0)=(fun k:ℕ=>(KR*KE/M0)*(KE/M0)^k):=by
      funext k
      dsimp [C]
      ring
    rw [hEq]
    exact h
  have hSum:Summable (fun k:ℕ=>∫u in Ioi (0:ℝ),‖f k u‖):=
    Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _) hBound hg
  have hExact (u:ℝ)(hu:0≤u):
      (∑'k:ℕ,f k u)=((A+u•(1:Matrix I I ℝ))⁻¹-R u) i j:=by
    have hSmallu:‖E u‖<1:=(hEn u hu).trans_lt
      ((div_le_div_of_nonneg_left hE hM (by linarith)).trans_lt hSmall)
    have hh:=actualOldNativeDetShiftedNeumann432 (A+u•(1:Matrix I I ℝ)) (R u) (hU u hu) hSmallu
    let ev:Matrix I I ℝ→ₗ[ℝ]ℝ:={
      toFun:=fun X=>X i j
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
    have hEv:=hh.mapL ev.toContinuousLinearMap
    simpa [ev,f,E,Matrix.smul_apply,smul_eq_mul] using hEv.tsum_eq
  have hSwap:=hasSum_integral_of_summable_integral_norm hIntf hSum
  refine hSwap.tsum_eq.trans ?_
  apply setIntegral_congr_ae measurableSet_Ioi
  exact Filter.Eventually.of_forall (fun u hu=>hExact u hu.le)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetShiftedSignedIntegral432
