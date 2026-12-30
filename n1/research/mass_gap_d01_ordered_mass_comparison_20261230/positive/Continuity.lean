import PositiveMass.Box
import OrderedMass.Cutoff

/-! Uniform continuity in the mass at one fixed lattice. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open Polynomial
open OrderedMass

theorem Box.uniform {V : Type} [AddCommGroup V] [Module ℂ V] {s : Set V}
    (hs : Box s) (L : ℝ → V →ₗ[ℂ] ℂ)
    (h : ∀ v, ContinuousAt (fun m => L m v) 0) (hη : 0 < η) :
    ∀ᶠ m in 𝓝 (0 : ℝ), ∀ v ∈ s, ‖L m v - L 0 v‖ ≤ η := by
  obtain ⟨ι,hι,x,hx⟩ := hs
  have hc : ContinuousAt (fun m => ∑ j, ‖L m (x j) - L 0 (x j)‖) 0 :=
    tendsto_finset_sum _ fun j _ => ((h (x j)).sub continuousAt_const).norm
  have ht : Tendsto (fun m => ∑ j, ‖L m (x j) - L 0 (x j)‖) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self, norm_zero, Finset.sum_const_zero] using hc
  filter_upwards [ht.eventually (ge_mem_nhds hη)] with m hm v hv
  exact (hx (L m - L 0) v hv).trans hm

variable [NeZero n]

def value (n : ℕ) [NeZero n] (β m : ℝ) : (Config n → Obs n) →ₗ[ℂ] ℂ :=
  ((partition n β 1).eval (m : ℂ))⁻¹ •
    (Polynomial.aeval (m : ℂ)).toLinearMap.comp (polynomialMap n β 1)

theorem value_apply (β m : ℝ) (v : Config n → Obs n) :
    value n β m v = (polynomialMap n β 1 v).eval (m : ℂ) / (partition n β 1).eval (m : ℂ) := by
  rw [div_eq_inv_mul]
  rfl

theorem value_expect (β m : ℝ) {v : Config n → Obs n} (hv : v ∈ Good n) :
    value n β m v = expect β m v := by
  rw [value_apply, polynomialMap_good β 1 hv, reading_real, partition_real, mul_one]
  simp only [integral, mul_one]
  rfl

theorem value_continuous (tr : Trajectory) (i N : ℕ)
    (v : Config (tr.size i N) → Obs (tr.size i N)) :
    ContinuousAt (fun m => value (tr.size i N) (tr.β i N) m v) 0 := by
  simp only [value_apply]
  refine ((Polynomial.continuous _).comp Complex.continuous_ofReal).continuousAt.div
    ((Polynomial.continuous _).comp Complex.continuous_ofReal).continuousAt ?_
  simp only [Function.comp_apply, Complex.ofReal_zero, partition_zero]
  exact vacuum_reference tr i N

#print axioms PositiveMass.Box.uniform
#print axioms PositiveMass.value
#print axioms PositiveMass.value_apply
#print axioms PositiveMass.value_expect
#print axioms PositiveMass.value_continuous

end PositiveMass
end
