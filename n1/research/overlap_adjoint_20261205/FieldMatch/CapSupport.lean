import MatrixGap

/-!
# The angular law has full support on every open upper cap
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

open Metric
open scoped ENNReal

def upper_cap : Set Momentum := {w | ‖w‖ = 1 ∧ 0 < w 0}

theorem direction_ball {w : Momentum} (h : ‖w‖ = 1) {r : ℝ} (hr : 0 < r) :
    0 < direction_law (ball w r) := by
  let v := (2:ℝ)⁻¹ • w
  have n : ‖v‖ = (2:ℝ)⁻¹ := by simp [v,norm_smul,h]
  have hv : v ∈ ball (0:Momentum) 1 := by rw [mem_ball,dist_zero_right,n]; norm_num
  have eq : radial v = w := by
    rw [radial,n,inv_inv]
    exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) w
  have hc : ContinuousAt radial v :=
    (continuousAt_id.norm.inv₀ (by change ‖v‖ ≠ 0; rw [n]; norm_num)).smul continuousAt_id
  have m : radial ⁻¹' ball w r ∈ 𝓝 v :=
    hc.preimage_mem_nhds (eq.symm ▸ ball_mem_nhds w hr)
  rw [direction_law,Measure.map_apply radial_measurable measurableSet_ball,Measure.smul_apply,
    Measure.restrict_apply (radial_measurable measurableSet_ball),smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)
    (Measure.measure_pos_of_mem_nhds volume (inter_mem m (isOpen_ball.mem_nhds hv))).ne'

theorem upper_frequent {w : Momentum} (hw : w ∈ upper_cap)
    {p : Momentum → Prop} (h : ∀ᵐ u ∂direction_law, u ∈ upper_cap → p u) :
    ∃ᶠ u in 𝓝[upper_cap] w, p u := by
  intro hn
  obtain ⟨s,hs,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  have ht : {x : Momentum | 0 < x 0} ∈ 𝓝 w :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous).mem_nhds hw.2
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ht)
  have bad : ∀ᵐ u ∂direction_law, u ∉ ball w r := by
    filter_upwards [h,direction_support] with u hu a
    intro m
    have c : u ∈ upper_cap := ⟨a.1,(inc m).2⟩
    exact sub ⟨(inc m).1,c⟩ (hu c)
  exact (direction_ball hw.1 hr).ne' (by simpa only [not_not,setOf_mem_eq] using ae_iff.mp bad)

theorem upper_closed {E : Type} [TopologicalSpace E] {f : Momentum → E}
    {s : Set E} (cl : IsClosed s) (cont : ContinuousOn f upper_cap)
    (h : ∀ᵐ u ∂direction_law, u ∈ upper_cap → f u ∈ s) :
    ∀ w ∈ upper_cap, f w ∈ s := by
  intro w hw
  by_contra hn
  exact upper_frequent hw h ((cont w hw).tendsto.eventually
    (cl.isOpen_compl.mem_nhds hn))

#print axioms XuGap.EnergyUnits.direction_ball
#print axioms XuGap.EnergyUnits.upper_frequent
#print axioms XuGap.EnergyUnits.upper_closed

end EnergyUnits
end XuGap
