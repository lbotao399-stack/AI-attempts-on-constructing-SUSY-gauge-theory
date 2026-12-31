import ChargeLimit.TimeRate
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Spatial tests of a separated, time-odd current. A single
local cutoff and arbitrary dilates of one window. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Profile := Space → ℝ
abbrev Current := ℝ → Space → ℝ
variable {χ ζ : Profile} {j : Current}

/-- The radius one-half may touch the constant region. -/
structure Local (ζ : Profile) : Prop where
  cont : Continuous ζ
  one : ∀ z, ‖z‖ ≤ 1/2 → ζ z = 1
  zero : ∀ z, 1 ≤ ‖z‖ → ζ z = 0
  range : ∀ z, ζ z ∈ Icc (0:ℝ) 1

structure Window (χ : Profile) (B : ℝ) : Prop where
  cont : Continuous χ
  compact : HasCompactSupport χ
  cost : 0 ≤ B
  quad : ∀ z, |χ z - 1| ≤ B * ‖z‖^2

def scale (χ : Profile) (R : ℝ) (z : Space) := χ (R⁻¹ • z)

def read (χ : Profile) (j : Current) (t : ℝ) := ∫ z, χ z * j t z

def panel (χ : Profile) (j : Current) (R : ℝ) := read (scale χ R) j

def away (ζ χ : Profile) (R : ℝ) (z : Space) := (1-ζ z) * scale χ R z

def mass (χ : Profile) := ∫ z, |χ z|

lemma volume_scale (f : Profile) (hR : 0 < R) :
    (∫ z, f z) = R^3 * ∫ z, f (R • z) := by
  have hn : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [Measure.integral_comp_smul_of_nonneg _ f R (hR:=hR.le),hn,smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero 3 hR.ne')]

lemma scale_mass (χ : Profile) (hR : 0 < R) :
    mass (scale χ R) = R^3 * mass χ := by
  unfold mass
  rw [volume_scale _ hR]
  simp [scale,inv_smul_smul₀ hR.ne']

lemma Local.compact (a : Local ζ) : HasCompactSupport ζ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) 1) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hz (a.zero z h.le)

lemma Window.scaled (a : Window χ B) (hR : 0 < R) :
    Continuous (scale χ R) ∧ HasCompactSupport (scale χ R) :=
  ⟨a.cont.comp (show Continuous (fun z : Space => R⁻¹ • z) by fun_prop),a.compact.comp_smul (inv_ne_zero hR.ne')⟩

lemma Window.difference (a : Window χ B) (hR : 0 < R) (z : Space) :
    |scale χ R z - 1| ≤ B * ‖z‖^2 / R^2 := by
  have he := a.quad (R⁻¹ • z)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_pow,inv_pow] at he
  exact he.trans_eq (by ring)

end ChargeLimit.VacuumSign
