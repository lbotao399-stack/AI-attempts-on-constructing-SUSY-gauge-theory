import XuGap.LevelMean
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Rapidly decreasing trial energies

The ratio of successive energies tends to zero, so every fixed
relative mass interval eventually misses its neighbors. The
absolute energy scale is immaterial and no rate is required from
the spectral measures in different sectors.
-/
noncomputable section
open Real Filter Topology
namespace XuGap

def trialEnergy (j : ℕ) := ((Nat.factorial (j+1) : ℕ) : ℝ)⁻¹

theorem trialEnergy_pos (j : ℕ) : 0 < trialEnergy j :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem trialEnergy_anti : Antitone trialEnergy := by
  intro i j h
  have hp : (0:ℝ) < Nat.factorial (i+1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simpa only [trialEnergy,one_div] using one_div_le_one_div_of_le hp (Nat.cast_le.mpr
    (Nat.factorial_le (Nat.succ_le_succ h)))

theorem trialEnergy_step (j : ℕ) :
    trialEnergy (j+1) * ((j:ℝ)+2) = trialEnergy j := by
  unfold trialEnergy
  rw [Nat.factorial_succ (j+1),Nat.cast_mul,show ((↑(j+1+1:ℕ)) : ℝ) = j+2 by push_cast; ring,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

theorem trialEnergy_limit : Tendsto trialEnergy atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (Nat.factorial (j+1) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro j
    exact Nat.cast_le.mpr ((Nat.le_succ j).trans (Nat.self_le_factorial (j+1)))
  exact tendsto_inv_atTop_zero.comp h

theorem trialEnergy_separate {n j k : ℕ} (hj : n^2 ≤ j) (hk : j < k) :
    trialEnergy k * (n:ℝ)^2 < trialEnergy j := by
  have hn : (n:ℝ)^2 ≤ j := by exact_mod_cast hj
  calc
    _ ≤ trialEnergy (j+1)*(n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (trialEnergy_anti hk) (sq_nonneg _)
    _ < trialEnergy (j+1)*((j:ℝ)+2) :=
      mul_lt_mul_of_pos_left (by linarith) (trialEnergy_pos _)
    _ = _ := trialEnergy_step j

theorem levelMean_bounded {Λ : Type*} {f : Λ → ℕ → ℝ} {C : ℝ}
    (hf : ∀ l k, 0 ≤ f l k)
    (h : ∀ᶠ n : ℕ in atTop, ∀ l, (∑ k ∈ Finset.range (n+1), f l (n+k)) ≤ C) :
    MeanSmall f := by
  refine ⟨hf,fun l => ?_⟩
  have ha : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro j
    exact le_add_of_nonneg_right zero_le_one
  have hb : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun n => levelMean_nonneg n (hf (l n))) ?_
  filter_upwards [h] with n hn
  exact div_le_div_of_nonneg_right (hn (l n)) (by positivity)

#print axioms XuGap.trialEnergy_pos
#print axioms XuGap.trialEnergy_anti
#print axioms XuGap.trialEnergy_step
#print axioms XuGap.trialEnergy_limit
#print axioms XuGap.trialEnergy_separate
#print axioms XuGap.levelMean_bounded
end XuGap
