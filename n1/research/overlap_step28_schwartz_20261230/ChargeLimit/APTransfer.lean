import ChargeLimit.APSpin

/-! A periodic external momentum preserves the antiperiodic mesh at zone crossings. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker

def mesh (N : ℕ+) := 2 * Real.pi / N.val

lemma mesh_pos (N : ℕ+) : 0 < mesh N := by
  unfold mesh
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  positivity

def phaseOf (t : ℝ) := Complex.exp (t * Complex.I)
def rootOf (N : ℕ+) := phaseOf (mesh N)

lemma phase_add (s t : ℝ) : phaseOf (s+t) = phaseOf s * phaseOf t := by
  simp only [phaseOf,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma integer (N : ℕ+) (a : ℤ) (ha : (a : ZMod N.val) = 0) :
    phaseOf (mesh N * (a:ℝ)) = 1 := by
  obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  rw [phaseOf,mesh]
  have hn : (N.val:ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  field_simp

lemma raise (p : Lattice N) (i j : Fin 4) :
    frequency (p + unitStep i) j =
      frequency p j * (if j = i then rootOf N else 1) := by
  by_cases he : j = i
  · subst j
    let a := Propagator.label ((p + unitStep i : Lattice N) i) - Propagator.label (p i) - 1
    have ha : (a : ZMod N.val) = 0 := by simp [a,Propagator.label_mod,unitStep]
    have h : momentum (p + unitStep i) i =
        momentum p i + mesh N + mesh N * (a:ℝ) := by
      simp only [Propagator.momentum_eq,Propagator.level,mesh,a,Int.cast_sub,Int.cast_one]
      ring
    change phaseOf _ = phaseOf _ * _
    rw [h,phase_add,integer N a ha,mul_one,phase_add,if_pos rfl,rootOf]
  simp [frequency,Dispersion.phase,Propagator.momentum_eq,unitStep,he]

end ChargeLimit.Screening
