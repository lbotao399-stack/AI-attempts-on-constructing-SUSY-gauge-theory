import XuGap.MagneticLandauGap947
namespace XuGap.MagneticLandauAdjointDecay947
open MeasureTheory
open XuGap.MagneticLandauGap947
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The exact adjoint floor extends directly to smooth unwrapped Fourier
profiles with integrable moment and its actual derivative. No compact
support or fictitious boundary condition remains. -/
theorem adjoint_decay_floor (a:ℝ) (f f':ℝ→F)
    (hf:∀ x, HasDerivAt f (f' x) x)
    (hL:Integrable (fun x => ‖oscillator a f f' x‖^2))
    (hF:Integrable (fun x => ‖f x‖^2))
    (hM:Integrable (fun x => x*‖f x‖^2))
    (hMd:Integrable (momentDerivative f f')) :
    2*a*(∫ x, ‖f x‖^2) ≤ ∫ x, ‖oscillatorAdjoint a f f' x‖^2 := by
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (moment_hasDerivAt f f' hf) hMd hM
  simp_rw [oscillator_point_energy]
  have hh := integral_sub (hL.add (hF.const_mul (2*a))) (hMd.const_mul (2*a))
  simp only [Pi.add_apply] at hh
  rw [hh,integral_add hL (hF.const_mul (2*a)),integral_const_mul,integral_const_mul,hz,mul_zero,sub_zero]
  have h : 0 ≤ ∫ x, ‖oscillator a f f' x‖^2 := integral_nonneg (fun x => sq_nonneg _)
  linarith


/-- A smooth profile with the actual oscillator graph moments (f, f',
x*f in L²) automatically pays all integration-by-parts terms. This is
the class furnished by a smooth magnetic torus Fourier profile after
integer residue gluing. -/
theorem adjoint_graph_moments_floor (a:ℝ) (f f':ℝ→F)
    (hf:∀ x, HasDerivAt f (f' x) x) (hfc':Continuous f')
    (hF:Integrable (fun x => ‖f x‖^2))
    (hF':Integrable (fun x => ‖f' x‖^2))
    (hXF:Integrable (fun x => x^2*‖f x‖^2)) :
    2*a*(∫ x, ‖f x‖^2) ≤ ∫ x, ‖oscillatorAdjoint a f f' x‖^2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  refine adjoint_decay_floor a f f' hf ?_ hF ?_ ?_
  · have hb : Integrable (fun x => 2*‖f' x‖^2 + (2*a^2)*(x^2*‖f x‖^2)) :=
      (hF'.const_mul 2).add (hXF.const_mul (2*a^2))
    refine hb.mono' (((hfc'.add ((continuous_const.mul continuous_id).smul hfc)).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hn := norm_add_le (f' x) ((a*x) • f x)
    rw [norm_smul,Real.norm_eq_abs,abs_mul] at hn
    have h1 : ‖oscillator a f f' x‖^2 ≤ (‖f' x‖+ |a| * |x| * ‖f x‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 : (‖f' x‖+ |a| * |x| * ‖f x‖)^2 ≤
        2*‖f' x‖^2+2*(|a| * |x| * ‖f x‖)^2 := by nlinarith [sq_nonneg (‖f' x‖- |a| * |x| * ‖f x‖)]
    calc
      _ ≤ _ := h1.trans h2
      _ = _ := by rw [mul_pow,mul_pow,sq_abs,sq_abs]; ring_nf
  · refine (hF.add hXF).mono' ((continuous_id.mul (hfc.norm.pow 2)).aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖f x‖)]
    have hx : |x|≤1+x^2 := by nlinarith [sq_abs x,sq_nonneg (|x|-1)]
    calc
      _ ≤ (1+x^2)*‖f x‖^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = _ := by simp only [Pi.add_apply]; ring_nf
  · have hb := (hF.add hF').add hXF
    have hc : Continuous (momentDerivative f f') := by unfold momentDerivative; fun_prop
    refine hb.mono' hc.aestronglyMeasurable ?_
    filter_upwards [] with x
    unfold momentDerivative
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |‖f x‖^2|+ |x*(2*@inner ℝ F _ (f x) (f' x))| := abs_add_le _ _
      _ = ‖f x‖^2+ |x| * 2*|@inner ℝ F _ (f x) (f' x)| := by
        rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
        ring_nf
      _ ≤ ‖f x‖^2+ |x| * 2*(‖f x‖*‖f' x‖) := by
        gcongr
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (f x) (f' x)
      _ ≤ _ := by
        simp only [Pi.add_apply]
        have hh : (|x| * ‖f x‖)^2=x^2*‖f x‖^2 := by rw [mul_pow,sq_abs]
        nlinarith [sq_nonneg (|x| * ‖f x‖-‖f' x‖)]

end XuGap.MagneticLandauAdjointDecay947
#print axioms XuGap.MagneticLandauAdjointDecay947.adjoint_decay_floor

#print axioms XuGap.MagneticLandauAdjointDecay947.adjoint_graph_moments_floor
