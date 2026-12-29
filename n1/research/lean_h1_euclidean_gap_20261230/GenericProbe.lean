import DenseDecay
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# A generic probe sees the bottom of the positive spectrum

One countable intersection suffices even for a nonseparable Hilbert space.
The dense set depends on the spectral resolution.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem dense_off_kernel {T : H →L[ℂ] H} (hT : T ≠ 0) :
    Dense {v | T v ≠ 0} := by
  obtain ⟨w,hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra! zero
    exact hT (by ext v; exact zero v)
  intro v
  by_cases h : T v = 0
  · have ht : Tendsto (fun t : ℝ => v + (t : ℂ) • w) (𝓝[>] 0) (𝓝 v) := by
      have hc : Continuous (fun t : ℝ => v + (t : ℂ) • w) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [map_add, h, zero_add, map_smul]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) hw
  · exact subset_closure h

variable (S : JointSpectrum H)

def JointSpectrum.bottomProbes : Set H :=
  ⋂ q : ℚ, {v | S.cut q v = S.cut 0 v → S.cut q = S.cut 0}

theorem JointSpectrum.bottom_dense [CompleteSpace H] : Dense S.bottomProbes := by
  have form (q : ℚ) (h : S.cut q ≠ S.cut 0) :
      {v | S.cut q v = S.cut 0 v → S.cut q = S.cut 0} =
        {v | (S.cut q - S.cut 0) v ≠ 0} := by
    ext v
    simp [h,sub_eq_zero]
  apply dense_iInter_of_isOpen
  · intro q
    by_cases h : S.cut q = S.cut 0
    · simp [h]
    rw [form q h]
    exact isOpen_ne_fun (S.cut q - S.cut 0).continuous continuous_const
  · intro q
    by_cases h : S.cut q = S.cut 0
    · simp [h]
    rw [form q h]
    exact dense_off_kernel (sub_ne_zero.mpr h)

#print axioms XuGap.dense_off_kernel
#print axioms XuGap.JointSpectrum.bottomProbes
#print axioms XuGap.JointSpectrum.bottom_dense
end XuGap
