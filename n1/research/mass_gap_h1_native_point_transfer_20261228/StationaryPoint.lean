import XuGap.CenterBand
import XuGap.CenterDistance
import XuGap.ChartDirection
import XuGap.WeightVacuum

/-! A centered even point annihilated by all translations has zero compression. Locality and cyclicity enter through the exclusion of a constant transfer. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)
theorem fixed_shift {v : V} (hd : ∀ i j, F.deriv i j v = 0) {E : ℝ} (he : 0 ≤ E)
    (x : Momentum) : J.fullShift E x (C.full v E) = C.full v E := by
  have dz : F.vector x v = 0 := by simp [PointMultiplet.vector,hd,pauliRead]
  have hz (t : ℝ) : HasDerivAt (fun r : ℝ => J.transport (r • x) (C.full v E)) 0 t := by
    simpa only [dz,map_zero,Pi.zero_apply] using C.point_axis he x v t
  have eq := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) 1 0
  rw [one_smul,zero_smul,J.transport_zero] at eq
  have k := C.full_zero v he
  rw [J.fullShift_apply he,J.transport_zero] at k
  rw [J.fullShift_apply he,k,eq]

theorem centered_stationary {v : V} (hv : C.HasParity false v)
    (hd : ∀ i j, F.deriv i j v = 0) (hz : C.point v Z.fields.vacuum Z.fields.vacuum = 0)
    {E : ℝ} (he : 0 ≤ E) : C.full v E = 0 := by
  by_cases hi : Z.fields.parity (C.label false v) = false
  · rw [C.even_entry hv.1] at hz
    obtain ⟨a⟩ := hv.centered hi hz he
    apply a.no_constant centerTest.test (τ := fun _ => 1) (fun _ => one_pos)
      (δ := fun _ => 0) tendsto_const_nhds
    intro j x
    simp only [shellRead,fixed_shift C hd he,integral_smul_const,center_integral,
      one_smul,sub_self,norm_zero,le_refl]
  · simp [hv.unmatched hi]

#print axioms XuGap.NativeSchwartz.fixed_shift
#print axioms XuGap.NativeSchwartz.centered_stationary
end XuGap.NativeSchwartz
