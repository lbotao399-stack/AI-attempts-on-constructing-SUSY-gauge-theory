import LocalBounds.RestoredMatrix
import LocalBounds.Gram
/-! Density of each shifted Hamiltonian power on the actual
smooth domain. Test perpendicular vectors on each energy cut. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

def Compose.graphPower (s : Sector D) (n : ℕ) : D →ₗ[ℂ] H :=
  D.subtype.comp ((1+s.energy)^n)

theorem Compose.power_step {r : ℝ} (u : D)
    (h : r * ‖u‖ ^ 2 ≤ (⟪u,s.energy u⟫_ℂ).re) :
    (1+r) * ‖u‖ ≤ ‖u + s.energy u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  have t := (Complex.re_le_norm _).trans (norm_inner_le_norm u (u + s.energy u))
  rw [inner_add_right,Complex.add_re,show (⟪u,u⟫_ℂ).re = ‖u‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) u] at t
  nlinarith only [t,h]

theorem Compose.power_lower (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (n : ℕ) (u : D) : ‖u‖ ≤ ‖graphPower s n u‖ := by
  change ‖u‖ ≤ ‖((1+s.energy)^n) u‖
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply]
    refine ih.trans ?_
    simpa only [add_zero,one_mul] using
      power_step (s:=s) (r:=0) (((1+s.energy)^n) u) (by rw [zero_mul]; exact pos _)

theorem Compose.power_injective (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (n : ℕ) : Function.Injective (graphPower s n) := by
  intro u v h
  have a := power_lower pos n (u-v)
  rw [map_sub,h,sub_self,norm_zero] at a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp a)

theorem Compose.power_dense (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (n : ℕ) : DenseRange (graphPower s n) := by
  let R := LinearMap.range (graphPower s n)
  have total : R.topologicalClosure = ⊤ := by
    refine closed_total R.isClosed_topologicalClosure (graphPower s n)
      (fun u => R.le_topologicalClosure ⟨u,rfl⟩) ?_
    intro x hx
    refine tendsto_nhds_unique (s.exhaust x) (tendsto_const_nhds.congr fun k => ?_)
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have eq : energyBand s n k x = 0 := by
      apply ext_inner_left ℂ
      intro y
      rw [← energy_band_pair s hk,inner_zero_right,(energy_band_core s hk n y).1]
      exact hx (s.cut.core hk y)
    have h := power_lower pos n (s.cut.core hk x)
    change ‖s.P k x‖ ≤ ‖(((1+s.energy)^n) (s.cut.core hk x) : H)‖ at h
    rw [← (energy_band_core s hk n x).1,eq,norm_zero] at h
    exact (norm_le_zero_iff.mp h).symm
  intro x
  change x ∈ R.topologicalClosure
  rw [total]
  trivial

#print axioms XuGap.Compose.power_step
#print axioms XuGap.Compose.power_lower
#print axioms XuGap.Compose.power_injective
#print axioms XuGap.Compose.power_dense
end XuGap
