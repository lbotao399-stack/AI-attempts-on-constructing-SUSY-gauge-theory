import FlowAverage

/-! Exact finite shifted integral and strong one-sided derivative of
E(t) on the averaged vectors of the same reconstructed OS Hilbert.
No operator-norm differentiability is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace Interval ComplexConjugate
open Filter Set MeasureTheory Paper.CanonicalOS
namespace Step19Prep.Generator
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

theorem weightedOrbit_shift (x : S.H) {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    F.E s.toNNReal (weightedOrbit F x t)=Real.exp s • weightedOrbit F x (t+s) := by
  simp only [weightedOrbit,eOrbit]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) (Real.exp (-t)),map_smul]
  rw [Real.toNNReal_add ht hs,add_comm t.toNNReal s.toNNReal,F.time_add,
    ContinuousLinearMap.comp_apply,smul_smul,←Real.exp_add]
  rw [←RCLike.real_smul_eq_coe_smul (K:=ℂ) (Real.exp (-t))]
  congr 1
  congr 1
  ring

/-- Strong orbit shift on the finite average. The substitution is only
on [0,1] and nonnegative translate, so all time operators are the actual
ones. -/
theorem time_average_shift (x : S.H) {s : ℝ} (hs : 0≤s) :
    eOrbit F (average F x) s =
      Real.exp s • ∫ r in s..(s+1),weightedOrbit F x r := by
  rw [eOrbit,average_apply,←(F.E s.toNNReal).intervalIntegral_comp_comm
    (weightedOrbit_integrable F x _ _)]
  rw [intervalIntegral.integral_congr (g:=fun t=>Real.exp s • weightedOrbit F x (t+s))]
  · rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_add_right]
    simp [add_comm]
  · intro t ht
    exact weightedOrbit_shift F x hs (by simpa using (show t ∈ Set.uIcc (0:ℝ) 1 from ht) |>.1)

private theorem primitive_hasDerivAt (x : S.H) (a t : ℝ) :
    HasDerivAt (fun u=>∫ r in a..u,weightedOrbit F x r) (weightedOrbit F x t) t :=
  intervalIntegral.integral_hasDerivAt_right (weightedOrbit_integrable F x a t)
    (weightedOrbit_continuous F x).aestronglyMeasurable.stronglyMeasurableAtFilter
    (weightedOrbit_continuous F x).continuousAt

private theorem shiftIntegral_eq (x : S.H) (s : ℝ) :
    (∫ r in s..(s+1),weightedOrbit F x r) =
      (∫ r in (0:ℝ)..(s+1),weightedOrbit F x r)-
      (∫ r in (0:ℝ)..s,weightedOrbit F x r) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (weightedOrbit_integrable F x 0 s) (weightedOrbit_integrable F x s (s+1))
  rw [←h,add_sub_cancel_left]

/-- Finite integral difference derivative (a genuine derivative on ℝ
of the extended continuous integrand). -/
theorem shiftIntegral_hasDerivAt (x : S.H) :
    HasDerivAt (fun s=>∫ r in s..(s+1),weightedOrbit F x r)
      (weightedOrbit F x 1-weightedOrbit F x 0) 0 := by
  have h1' : HasDerivAt (fun u=>∫ r in (0:ℝ)..u,weightedOrbit F x r)
      (weightedOrbit F x 1) (id (0:ℝ)+1) := by simpa using primitive_hasDerivAt F x 0 1
  have h1 := h1'.scomp 0 ((hasDerivAt_id (0:ℝ)).add_const 1)
  have h2 := primitive_hasDerivAt F x 0 0
  have h := h1.sub h2
  simp only [Function.comp_def,id_eq,one_smul] at h
  change HasDerivAt (fun s=>(∫ r in (0:ℝ)..s+1,weightedOrbit F x r)-
    (∫ r in (0:ℝ)..s,weightedOrbit F x r)) _ 0 at h
  simp_rw [← shiftIntegral_eq F x] at h
  exact h

@[simp] theorem weightedOrbit_at_zero (x : S.H) : weightedOrbit F x 0=x := by
  simp [weightedOrbit]

@[simp] theorem weightedOrbit_at_one (x : S.H) :
    weightedOrbit F x 1=Real.exp (-1) • F.E 1 x := by
  simp [weightedOrbit,eOrbit]

/-- The exact strong right derivative at zero: the generator is NEGATIVE
of this derivative. A x − B x is not confused with B x − A x. -/
theorem average_hasDerivWithinAt (x : S.H) :
    HasDerivWithinAt (eOrbit F (average F x)) (average F x-edge F x) (Ici 0) 0 := by
  have he := (Real.hasDerivAt_exp 0).smul (shiftIntegral_hasDerivAt F x)
  simp only [Real.exp_zero,one_smul,zero_add,weightedOrbit_at_one,weightedOrbit_at_zero,
    edge_apply] at he ⊢
  have hD : HasDerivAt (fun t=>Real.exp t • ∫ r in t..(t+1),weightedOrbit F x r)
      (average F x-(x-Real.exp (-1) • F.E 1 x)) 0 := by
    rw [average_apply]
    convert he using 1 <;> abel
  exact hD.hasDerivWithinAt.congr (fun t ht=>time_average_shift F x ht)
    (time_average_shift F x (le_refl (0:ℝ)))

/-- A vector orbit identically zero makes the one-sided derivative zero;
the actual edge B has a bounded inverse. Thus the average has no
kernel. No spectral theorem is used. -/
theorem edge_injective : Function.Injective (edge F) := by
  obtain ⟨u,hu⟩ := edge_isUnit F
  intro x y h
  rw [←hu] at h
  have he (z : S.H) : (↑u⁻¹ : S.H→L[ℂ] S.H) ((u:S.H→L[ℂ] S.H) z)=z := by
    have hz := congrArg (fun A : S.H→L[ℂ] S.H=>A z) (u.inv_mul)
    simpa only [mul_apply_eq_comp,ContinuousLinearMap.comp_apply,one_apply_eq_self] using hz
  rw [←he x,←he y,h]

theorem edge_surjective : Function.Surjective (edge F) := by
  obtain ⟨u,hu⟩ := edge_isUnit F
  intro z
  refine ⟨(↑u⁻¹ : S.H→L[ℂ] S.H) z,?_⟩
  rw [←hu]
  have hz := congrArg (fun A : S.H→L[ℂ] S.H=>A z) (u.mul_inv)
  simpa only [mul_apply_eq_comp,ContinuousLinearMap.comp_apply,one_apply_eq_self] using hz

theorem average_injective : Function.Injective (average F) := by
  have hzero (x : S.H) (hx : average F x=0) : x=0 := by
    have hd := average_hasDerivWithinAt F x
    rw [hx,zero_sub] at hd
    have he : eOrbit F (0:S.H)=fun _=>0 := funext fun t=>by simp [eOrbit]
    rw [he] at hd
    have hU : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0 := uniqueDiffWithinAt_Ici (0:ℝ)
    have hz := (hd.derivWithin hU).symm.trans
      ((hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:S.H)).derivWithin hU)
    have hBx : edge F x=0 := neg_eq_zero.mp hz
    exact edge_injective F (by rw [hBx,map_zero])
  intro x y h
  exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub,h,sub_self]))

end Step19Prep.Generator
