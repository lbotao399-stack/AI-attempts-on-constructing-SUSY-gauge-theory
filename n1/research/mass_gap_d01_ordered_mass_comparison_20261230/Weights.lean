import LatticeGap.Checks.Dim
import LatticeGap.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Canonical powers at the original lattice spacing, with independent period and cutoff. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap Filter Topology
variable {tr : Trajectory} {i j n : ℕ} {ε σ : ℝ} {γ : List (Fin 4)} {l : List Factor}

abbrev Correction := ℕ → ℕ → Label →ₗ[ℂ] (List (Fin 4) →₀ Raw)

def cost (tr : Trajectory) (n : ℕ) (γ : List (Fin 4)) (l : List Factor) (ε : ℝ) (N : ℕ) : ℝ :=
  tr.a N ^ (-ε - ((n : ℝ) - 2 * γ.length - wordWeight l) / 2)

theorem cost_pos (N : ℕ) : 0 < cost tr n γ l ε N :=
  Real.rpow_pos_of_pos (tr.a_pos N) _

theorem cost_mono (N : ℕ) (hN : tr.a N ≤ 1) (he : σ ≤ ε) :
    cost tr n γ l σ N ≤ cost tr n γ l ε N := by
  apply Real.rpow_le_rpow_of_exponent_ge (tr.a_pos N) hN
  linarith

theorem cost_split (N : ℕ) :
    cost tr n γ l (ε/2) N = tr.a N ^ (ε/2) * cost tr n γ l ε N := by
  unfold cost
  rw [← Real.rpow_add (tr.a_pos N)]
  congr 1
  ring

theorem absorb (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ N in atTop, c * cost tr n γ l (ε/2) N ≤ cost tr n γ l ε N := by
  have he : 0 < ε/2 := by positivity
  have h : Tendsto (fun N => c * tr.a N ^ (ε/2)) atTop (𝓝 0) := by
    have t := (Real.continuousAt_rpow_const 0 (ε/2) (Or.inr he.le)).tendsto.comp tr.a_lim
    simpa [Function.comp_def, Real.zero_rpow he.ne'] using t.const_mul c
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with N hN
  rw [cost_split, ← mul_assoc]
  exact mul_le_of_le_one_left (cost_pos _).le (le_of_lt hN)

def tolerance (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

theorem tolerance_pos (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity

theorem tolerance_le (hi : j ≤ i) : tolerance i ≤ tolerance j :=
  one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem tolerance_small (hε : 0 < ε) : ∃ i, tolerance i ≤ ε := by
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt hε
  exact ⟨i,hi.le⟩

#print axioms OrderedMass.Correction
#print axioms OrderedMass.cost
#print axioms OrderedMass.cost_pos
#print axioms OrderedMass.cost_mono
#print axioms OrderedMass.cost_split
#print axioms OrderedMass.absorb
#print axioms OrderedMass.tolerance
#print axioms OrderedMass.tolerance_pos
#print axioms OrderedMass.tolerance_le
#print axioms OrderedMass.tolerance_small

end OrderedMass
end
