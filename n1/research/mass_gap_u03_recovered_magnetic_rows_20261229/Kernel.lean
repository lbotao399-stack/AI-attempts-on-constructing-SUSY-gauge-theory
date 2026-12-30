import BareChain

/-! A local lower envelope for the last auxiliary transition propagates every undivided column. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2 Link fundamental linkMeasure)
variable {n m : ℕ} {A V : Config n}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {w : Bond m n} {G : Set (Config n)} {b : ℝ}
def lowerOn (w : Bond m n) (G : Set (Config n)) (b : ℝ) : Prop :=
  ∀ U, ∀ V ∈ G, b ≤ w.read U V

theorem kernel_floor (p : lowerOn w G b) {f : Config m → ℝ}
    (h : Measurable f) (i : Integrable f (linkMeasure m)) (a : ∀ U, 0 ≤ f U) :
    ∀ᵐ V ∂linkMeasure n, V ∈ G → (∫ U, f U ∂linkMeasure m) * b ≤ w.out f V := by
  filter_upwards [(joint_integrable w h i).prod_left_ae] with V t
  intro v
  rw [← integral_mul_const]
  exact integral_mono (i.mul_const b) t (fun U => mul_le_mul_of_nonneg_left (p U V v) (a U))

variable {S : MagneticScales}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

theorem last_floor {L : Micro S} (T : Chain L.side m)
    {w : Bond m S.n} {G : Set (Config S.n)} (p : lowerOn w G b) (Y : Column L) :
    ∀ᵐ V ∂linkMeasure S.n, V ∈ G →
      Y.compensated * b ≤ atTerminal (T.step w) Y V := by
  obtain ⟨h,i,e⟩ := chain_integral T _ (density_meas Y) (density_integrable Y)
  have t := kernel_floor p h i (chain_positive T _ (density_nonneg Y))
  filter_upwards [t] with V u
  intro v
  have a := u v
  rw [e] at a
  unfold atTerminal Column.compensated Column.integral
  rw [Chain.out,mul_assoc]
  exact mul_le_mul_of_nonneg_left a (Real.exp_pos _).le

#print axioms XuGap.MagneticGrid.Recovered.lowerOn
#print axioms XuGap.MagneticGrid.Recovered.kernel_floor
#print axioms XuGap.MagneticGrid.Recovered.last_floor

end XuGap.MagneticGrid.Recovered
end
