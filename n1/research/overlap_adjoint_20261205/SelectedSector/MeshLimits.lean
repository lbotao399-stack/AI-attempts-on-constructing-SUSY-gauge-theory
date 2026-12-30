import SelectedSector.PhysicalMesh

/-! The plateau exponent is allowed to change. The onset condition
uses the attained height on that very plateau. No positive uniform
lower bound on the exponents is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {K : Type*} {c : Filter K} {m : K → Mesh}

theorem Mesh.limit_spacing (h : Tendsto (fun t => (m t).oldDepth) c atTop) :
    Tendsto (fun t => (m t).spacing) c (𝓝 0) := by
  have ht := (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp h
  have hs : Tendsto (fun t => (m t).steps) c atTop := by
    apply tendsto_atTop_mono _ ht
    intro t
    have hn := (m t).n₀_min
    exact (Nat.pow_le_pow_left (m t).old_min _).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (tendsto_natCast_atTop_atTop.comp hs).inv_tendsto_atTop

theorem Mesh.limit_v (h : Tendsto (fun t => ((m t).N:ℝ)^(m t).θ) c atTop) :
    Tendsto (fun t => (m t).v) c atTop := by
  have hs : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b^2)] with x hx
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).ge.trans (Real.sqrt_le_sqrt hx))
  exact tendsto_nat_ceil_atTop.comp (hs.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp h)))

theorem Mesh.limit_rho (h : Tendsto (fun t => ((m t).N:ℝ)^(m t).θ) c atTop) :
    Tendsto (fun t => (m t).rho) c (𝓝 0) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp (limit_v h)
  apply Tendsto.inv_tendsto_atTop
  apply tendsto_atTop_mono _ ht
  intro t
  exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast (m t).ratio) _

#print axioms XuGap.SelectedSector.Mesh.limit_spacing
#print axioms XuGap.SelectedSector.Mesh.limit_v
#print axioms XuGap.SelectedSector.Mesh.limit_rho
end XuGap.SelectedSector
