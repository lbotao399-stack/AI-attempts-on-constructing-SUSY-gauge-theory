import ChargeLimit.JointLaw.Cap

/-! A Euclidean Gaussian in the three actual Pauli readings costs at most one group Gaussian, uniformly in its center. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}

def gate (g : SU2) := min 1 (max 0 (2 - 4 * chord g))

lemma gate_cont : Continuous gate :=
  continuous_const.min (continuous_const.max (continuous_const.sub
    (continuous_const.mul Gibbs.continuous_chord)))

lemma gate_nn (g : SU2) : 0 ≤ gate g := le_min zero_le_one (le_max_left _ _)

lemma gate_one (hg : chord g ≤ 1/1000) : gate g = 1 :=
  min_eq_left (le_trans (by linarith) (le_max_right _ _))

lemma gate_zero (hg : g ∉ cap) : gate g = 0 := by
  have h : 1/2 < chord g := lt_of_not_ge hg
  rw [gate,max_eq_left (by linarith),min_eq_right zero_le_one]

def bump (β t : ℝ) (v : Fin 3 → ℝ) (g : SU2) :=
  gate g * Real.exp (3*t - 4*width β t * loss v g)

lemma bump_cont (β t : ℝ) (v : Fin 3 → ℝ) : Continuous (bump β t v) :=
  gate_cont.mul (continuous_const.sub (continuous_const.mul (loss_cont _))).rexp

lemma bump_nn (β t : ℝ) (v : Fin 3 → ℝ) (g : SU2) : 0 ≤ bump β t v g :=
  mul_nonneg (gate_nn _) (Real.exp_pos _).le

lemma bump_mass (hb : 0 < β) (t : ℝ) (v : Fin 3 → ℝ) :
    (∫ g, bump β t v g ∂haar) ≤ Real.exp t ^ 3 * Gibbs.gaussian (width β t / 2) := by
  obtain ⟨z,_,hz⟩ := closest v
  rw [← Plaquettes.spike_mass β t z]
  refine integral_mono
    ((bump_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Plaquettes.spike_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun g => ?_)
  by_cases hg : g ∈ cap
  · refine le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (min_le_left _ _)) ?_
    refine Real.exp_le_exp.mpr ?_
    have hp : 0 ≤ width β t := by unfold width; positivity
    linarith only [mul_le_mul_of_nonneg_left (hz g hg) hp]
  rw [bump,gate_zero hg,zero_mul]
  exact Plaquettes.spike_nn _ _ _ _

end ChargeLimit.JointLaw
