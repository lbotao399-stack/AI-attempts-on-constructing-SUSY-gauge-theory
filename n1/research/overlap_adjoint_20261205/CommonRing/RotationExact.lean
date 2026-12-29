import CommonRing.HaarProjection

/-! Take the radial finite part before projecting the common coefficient. Closure is tested separately at each physical rotation. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (act : G →* Module.End ℂ E) (hint : ∀ x, Integrable (fun g => act g x) μ)
    {F Y I : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup Y] [Module ℂ Y]
    (N : Submodule ℂ E) (neutral : ∀ x, (∀ g, act g x = x) → x ∈ N)
    (b : Y →ₗ[ℂ] N) (q : E →ₗ[ℂ] F)
    (exactness : LinearMap.range b = LinearMap.ker (q.comp N.subtype))
    (test : I → F →ₗ[ℂ] ℂ) (detect : ∀ x, (∀ i, test i x = 0) → x = 0)

include neutral exactness detect in
theorem rotated_primitive (D : ℝ → E)
    (closed : ∀ g i, Tendsto (fun t => test i (q (act g (D t)))) atTop (𝓝 0))
    (c : FinitePart) :
    ∃ y : Y, ∀ l : E →ₗ[ℂ] ℂ,
      c.value (fun t => l (commonRotationMean μ act hint (D t))) = l (b y) := by
  obtain ⟨x,hx⟩ := common_finite_part c D
  let T := commonRotationMean μ act hint
  let u : N := ⟨T x,neutral (T x) (common_rotation_fixed μ act hint x)⟩
  have ht (l : E →ₗ[ℂ] ℂ) :
      c.value (fun t => l (T (D t))) = l u := hx (l.comp T)
  have hz : q u = 0 := by
    apply detect
    intro i
    exact (ht ((test i).comp q)).symm.trans
      (common_rotation_value μ act hint c D ((test i).comp q) (fun g => closed g i))
  have hu : u ∈ LinearMap.range b := by
    rw [exactness,LinearMap.mem_ker]
    exact hz
  obtain ⟨y,hy⟩ := hu
  exact ⟨y,fun l => by rw [hy]; exact ht l⟩

include hint neutral exactness detect in
theorem rotated_periodic_value (D : ℝ → E)
    (closed : ∀ g i, Tendsto (fun t => test i (q (act g (D t)))) atTop (𝓝 0))
    (m : E →ₗ[ℂ] ℂ) (ward : ∀ y, m (b y) = 0)
    {ξ ξP : ℂ} (U : G → ℝ → E)
    (moved : ∀ g, Tendsto (fun t => m (U g t) - m (act g (D t))) atTop (𝓝 0))
    (periodic : ∀ g, Tendsto (fun t => ξP - ξ - m (U g t)) atTop (𝓝 0)) :
    ξP = ξ := by
  have h (g : G) : Tendsto (fun t => m (act g (D t))) atTop (𝓝 (ξP - ξ)) := by
    have hU : Tendsto (fun t => m (U g t)) atTop (𝓝 (ξP-ξ)) := by
      simpa only [sub_sub_cancel,sub_zero] using
        (tendsto_const_nhds (x := ξP-ξ)).sub (periodic g)
    simpa only [sub_sub_cancel,sub_zero] using hU.sub (moved g)
  obtain ⟨c⟩ := FinitePart.exists_extension
  obtain ⟨y,hy⟩ := rotated_primitive μ act hint N neutral b q exactness test detect D closed c
  exact sub_eq_zero.mp ((common_rotation_value μ act hint c D m h).symm.trans
    ((hy m).trans (ward y)))

#print axioms XuGap.NativeSchwartz.rotated_primitive
#print axioms XuGap.NativeSchwartz.rotated_periodic_value
end XuGap.NativeSchwartz
