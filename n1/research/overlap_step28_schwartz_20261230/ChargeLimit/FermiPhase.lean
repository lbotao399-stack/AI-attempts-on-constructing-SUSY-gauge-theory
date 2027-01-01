import ChargeLimit.FermiIndex

/-! Distinct antiperiodic frequencies on the principal branch, independently of the location of the cut. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

def momentum (k : Lattice N) := angle N (fun i => label (k i))
def frequency (k : Lattice N) := phase (momentum k)

lemma anti (k : Lattice N) : Anti N (frequency k) := Dispersion.antiperiodic _ _

lemma circle (k : Lattice N) : Unitary (frequency k) := Dispersion.phase_unitary _

lemma momentum_eq (k : Lattice N) (i : Fin 4) :
    momentum k i = ((N.val:ℝ)⁻¹ * Real.pi) * level (k i) := by
  simp only [momentum,angle,Dispersion.level,level,Pi.smul_apply,smul_eq_mul]
  ring

lemma zone (k : Lattice N) (i : Fin 4) :
    -Real.pi < momentum k i ∧ momentum k i ≤ Real.pi := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have hp : 0 < (N.val:ℝ)⁻¹ * Real.pi := by positivity
  have he : (N.val:ℝ)⁻¹ * Real.pi * N.val = Real.pi := by field_simp
  obtain ⟨hl,hu⟩ := level_range (k i)
  rw [momentum_eq]
  constructor
  · have h := mul_lt_mul_of_pos_left hl hp
    rwa [mul_neg,he] at h
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq he

lemma frequency_injective (N : ℕ+) : Function.Injective (frequency (N:=N)) := by
  intro k l h
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  funext i
  have he (k : Lattice N) :
      -Real.pi < ((momentum k i:ℂ)*Complex.I).im ∧ ((momentum k i:ℂ)*Complex.I).im ≤ Real.pi :=
    by simpa using zone k i
  have hz := Complex.exp_inj_of_neg_pi_lt_of_le_pi (he k).1 (he k).2 (he l).1 (he l).2 (congrFun h i)
  have hm : momentum k i = momentum l i := by simpa using congrArg Complex.im hz
  rw [momentum_eq,momentum_eq] at hm
  exact level_injective (mul_left_cancel₀ (by positivity) hm)

end ChargeLimit.Propagator
