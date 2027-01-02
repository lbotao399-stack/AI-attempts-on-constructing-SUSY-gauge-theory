import SelectedSector.PlateauMesh

/-! Every fixed logarithmic power is affordable on any fixed
plateau. There is no uniform lower bound on θ across plateaus. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


def Mesh.logCost (M : Mesh) (r : ℕ) : ℝ :=
  M.rho * Real.log (1 / M.spacing)^r

theorem Mesh.logCost_pos (M : Mesh) (r : ℕ) : 0 < M.logCost r :=
  mul_pos M.physical.2.2.1 (pow_pos M.log_pos _)

variable (P : Plateaus)

theorem Plateaus.decay (j b s r : ℕ) :
    Tendsto (fun n => (P.cut j b s n).logCost r) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := P.log_bound j b s
  have ht : Tendsto (fun n : ℕ => s+n) atTop atTop := by
    simpa only [Nat.add_comm s] using tendsto_add_atTop_nat s
  have h := ((residual_power_limit (P.θ j) (P.lower j) r).comp ht).mul_const (C^r)
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun n => ((P.cut j b s n).logCost_pos r).le) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_apply,Mesh.logCost]
  have hpow := pow_le_pow_left₀ (P.cut j b s n).log_pos.le (hC n hn) r
  rw [mul_pow] at hpow
  rw [mul_assoc,mul_comm (((s+n:ℕ):ℝ)^r)]
  exact mul_le_mul (P.cut j b s n).rho_bound hpow (pow_nonneg (P.cut j b s n).log_pos.le _)
    (Real.exp_pos _).le

theorem Plateaus.affordable (j b s : ℕ) :
    ∀ᶠ n in atTop, (j:ℝ) ≤ ((s+n:ℕ):ℝ)^(P.θ j) ∧
      ∀ r ∈ Finset.range (j+1), (P.cut j b s n).logCost r < 1 / ((j:ℝ)+1) := by
  have ht : Tendsto (fun n : ℕ => s+n) atTop atTop := by
    simpa only [Nat.add_comm s] using tendsto_add_atTop_nat s
  refine Eventually.and (((tendsto_rpow_atTop (P.lower j)).comp
    (tendsto_natCast_atTop_atTop.comp ht)).eventually (eventually_ge_atTop _)) ?_
  rw [eventually_all_finset]
  intro r _
  exact (P.decay j b s r).eventually (gt_mem_nhds (by positivity))

#print axioms XuGap.SelectedSector.Mesh.logCost
#print axioms XuGap.SelectedSector.Mesh.logCost_pos
#print axioms XuGap.SelectedSector.Plateaus.decay
#print axioms XuGap.SelectedSector.Plateaus.affordable
end XuGap.SelectedSector
