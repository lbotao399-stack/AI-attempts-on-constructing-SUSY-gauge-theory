import Paper.PairGauge
import Paper.HoppingTrace

/-! # Two lower bounds for the physical bilinear pair

The measured inverse bound holds at any period. The volume-normalized
bound 12/97 holds at every matter period at least three. Both include
coincident points and apply to the smooth and sharp laws separately. -/

namespace Paper.PairFlip
open Matrix MeasureTheory Filter Paper.Occupied
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+}

section
variable (w : GaugeField (N*2) → ℝ) (hw : Measurable w)
    (b : ∃ C, ∀ U, ‖w U‖ ≤ C)
    (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U))
include hw b r

/-- The fine gauge integral may use either cutoff. No upper bound on
the inverse of the massless matrix is assumed. -/
theorem integrated_lower (p : ∀ U, 0 ≤ w U) {m : ℝ} (h : 0 < m) (q : m^2 ≤ 1) :
    let f := fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
    let D := fun U => Paper.massive (opposite N) (fermionLinks U) m
    (∫ U, w U * (f U * ((trace (star (D U) * D U)⁻¹).re - 12*N.val^4))
        ∂gaugeMeasure (N*2)) ≤
      (1-m^2)*∑ x, ∑ y, ∫ U, w U *
        (reading (opposite N) (fermionLinks U) (positions x y) U).re ∂gaugeMeasure (N*2) := by
  intro f D
  let F := fun x y U => w U *
    (reading (opposite N) (fermionLinks U) (positions x y) U).re
  obtain ⟨t,j⟩ := integral_rows w hw b r
  have l := integral_mono (trace_integrable w hw b r h) (t.const_mul (1-m^2)) (by
    intro U
    change w U * _ ≤ _ * ∑ x, ∑ y, F x y U
    by_cases z : w U = 0
    · simp [F,z]
    have e := mul_le_mul_of_nonneg_left
      (undivided_lower (opposite N) (fermionLinks U) (r U z) q) (p U)
    unfold F
    simp only [← Finset.mul_sum]
    rw [mul_left_comm (1-m^2)]
    exact e)
  rw [integral_const_mul,j] at l
  exact l
end

/-- The target susceptibility dominates the measured trace.
The mass m changes only the operator being measured. -/
theorem smooth_lower (N : ℕ+) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {m : ℝ} (h : 0 < m) (q : m^2 ≤ 1) :
    let D := fun U => Paper.massive (opposite N) (fermionLinks U) m
    (∫ U, vacuumDensity β c U * ((trace (star (D U)*D U)⁻¹).re - 12*N.val^4)
        ∂gaugeMeasure (N*2)) /
      (∫ U, vacuumDensity β c U ∂gaugeMeasure (N*2)) ≤
    (1-m^2)*∑ x : Lattice N, ∑ y, (expectation β c (fun U =>
      latticeField x U (.bilinear true) * latticeField y U (.bilinear false))).re := by
  intro D
  let w := wilsonFamily N β hc
  obtain ⟨C,u⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuous.continuousOn
  have a := integrated_lower w.density w.continuous.measurable
    ⟨C,fun U => u U (Set.mem_univ _)⟩ w.regular w.nonneg h q
  have b := div_le_div_of_nonneg_right a (vacuum_mass N β hc).2.le
  rw [mul_div_assoc,Finset.sum_div] at b
  simp_rw [Finset.sum_div] at b
  simp_rw [pair_value _ _ β hc]
  simp only [vacuumDensity,mul_assoc]
  exact b

/-- The same lower bound with the sharp plaquette cutoff. The
plaquette action F is any continuous real function on the fine grid. -/
theorem sharp_lower (N : ℕ+) (F : GaugeField (N*2) → ℝ) (a : Continuous F)
    {t m : ℝ} (p : 0 < t) (u : t ≤ 1/1000) (h : 0 < m) (q : m^2 ≤ 1) :
    let w := (hardSet (N*2) t).indicator (fun U => Real.exp (-F U))
    let f := fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
    let D := fun U => Paper.massive (opposite N) (fermionLinks U) m
    let Z := ∫ U, w U*f U ∂gaugeMeasure (N*2)
    0 < Z ∧ (∫ U, w U*f U * ((trace (star (D U)*D U)⁻¹).re - 12*N.val^4)
        ∂gaugeMeasure (N*2)) / Z ≤
      (1-m^2)*∑ x, ∑ y, (∫ U, w U *
        (reading (opposite N) (fermionLinks U) (positions x y) U).re ∂gaugeMeasure (N*2)) / Z := by
  intro w f D Z
  obtain ⟨hw,b,n,r,pos⟩ := sharp_weight N F a p u
  have l := div_le_div_of_nonneg_right (integrated_lower w hw b r n h q) pos.le
  rw [mul_div_assoc,Finset.sum_div] at l
  simp_rw [Finset.sum_div] at l
  refine ⟨pos,?_⟩
  simp only [mul_assoc]
  exact l

/-- The physical numerator has the stated lower bound even on the
zero set of the determinant. No choice of inverse is made there. -/
theorem pair_lower (hn : 3 ≤ N.val) (cut : Lattice N) (V : GaugeField N)
    (r : Regular V) :
    (12/97)*N.val^4*(gluinoIntegral cut V 0 0).re ≤
      ∑ x, ∑ y, (reading cut V (positions x y) (trivialField (N*2))).re := by
  by_cases z : (overlap cut V).det = 0
  · have v := gluino_sq cut V r 0
    rw [massless,z] at v
    rw [show gluinoIntegral cut V 0 0 = 0 from eq_zero_of_pow_eq_zero v,Complex.zero_re,mul_zero]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      (Complex.le_def.mp (weight cut V r _ (separate x y) _)).1
  have t := congrArg Complex.re (pair_sum cut V r z)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at t
  rw [t,mul_comm]
  exact mul_le_mul_of_nonneg_left (propagator_lower hn cut V r z)
    (Complex.le_def.mp (gluino_nonneg cut V r)).1

/-- Integrate against any allowed weight, including the restriction
of either gauge law to an arbitrary measurable event. -/
theorem uniform_lower (hn : 3 ≤ N.val) (w : GaugeField (N*2) → ℝ) (hw : Measurable w)
    (b : ∃ C, ∀ U, ‖w U‖ ≤ C) (r : ∀ U, w U ≠ 0 → Regular (fermionLinks U))
    (p : ∀ U, 0 ≤ w U) :
    let f := fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
    (12/97)*N.val^4*(∫ U, w U*f U ∂gaugeMeasure (N*2)) ≤
      ∑ x, ∑ y, ∫ U, w U *
        (reading (opposite N) (fermionLinks U) (positions x y) U).re ∂gaugeMeasure (N*2) := by
  intro f
  let F := fun x y U => w U *
    (reading (opposite N) (fermionLinks U) (positions x y) U).re
  obtain ⟨t,j⟩ := integral_rows w hw b r
  have i : Integrable (fun U => w U*f U) (gaugeMeasure (N*2)) := by
    apply (masked_vacuum_integrable w hw b r).re.congr
    exact ae_of_all _ fun U => by simp [f]
  have l := integral_mono (i.const_mul ((12/97)*N.val^4)) t (by
    intro U
    change _*(w U*f U) ≤ ∑ x, ∑ y, F x y U
    by_cases z : w U = 0
    · simp [F,z]
    unfold F
    simp only [← Finset.mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pair_lower hn (opposite N) (fermionLinks U) (r U z)) (p U))
  rw [integral_const_mul,j] at l
  exact l

/-- All cutoffs allowed by the target and all real inverse couplings.
The bilinears include the contact subtraction and coincidence. -/
theorem susceptibility (hn : 3 ≤ N.val) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    12/97 ≤ (∑ x : Lattice N, ∑ y, (expectation β c (fun U =>
      latticeField x U (.bilinear true) * latticeField y U (.bilinear false))).re) /
      (N.val:ℝ)^4 := by
  let w := wilsonFamily N β hc
  obtain ⟨C,u⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuous.continuousOn
  have z : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  simp_rw [pair_value _ _ β hc]
  rw [le_div_iff₀ (pow_pos z 4)]
  simp_rw [← Finset.sum_div]
  rw [le_div_iff₀ (vacuum_mass N β hc).2]
  exact uniform_lower hn w.density w.continuous.measurable ⟨C,fun U => u U (Set.mem_univ _)⟩
    w.regular w.nonneg

/-- The identical finite bound holds for a general continuous gauge
action multiplied by the sharp cutoff of positive radius. -/
theorem sharp_susceptibility (hn : 3 ≤ N.val) (F : GaugeField (N*2) → ℝ) (a : Continuous F)
    {t : ℝ} (p : 0 < t) (u : t ≤ 1/1000) :
    let w := (hardSet (N*2) t).indicator (fun U => Real.exp (-F U))
    let f := fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
    let Z := ∫ U, w U*f U ∂gaugeMeasure (N*2)
    0 < Z ∧ 12/97 ≤
      (∑ x, ∑ y, (∫ U, w U *
        (reading (opposite N) (fermionLinks U) (positions x y) U).re ∂gaugeMeasure (N*2)) / Z) /
        (N.val:ℝ)^4 := by
  intro w f Z
  obtain ⟨hw,b,n,r,pos⟩ := sharp_weight N F a p u
  have z : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  refine ⟨pos,?_⟩
  rw [le_div_iff₀ (pow_pos z 4)]
  simp_rw [← Finset.sum_div]
  rw [le_div_iff₀ pos]
  exact uniform_lower hn w hw b r n

end
end Paper.PairFlip
