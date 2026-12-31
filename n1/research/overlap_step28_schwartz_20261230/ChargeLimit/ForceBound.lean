import ChargeLimit.ForceAtom

/-! Both weak-field gain and the square-root cutoff reserve for the
complex-coupling bracket. No lower bound on the cutoff is used. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {c : SU2 → ℝ} {f : ℝ → SU2} {z : ℂ}

variable (K : Collar c)

lemma chord_nonneg (g : SU2) : 0 ≤ chord g := norm_nonneg _

lemma linear_cost (h : Orbit a f) (z : ℂ) :
    ‖z / 2 * (slope f:ℂ)‖ ≤ ‖z‖ * chord (f 0) := by
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  calc
    _ ≤ ‖z‖ / 2 * (2 * chord (f 0)) :=
      mul_le_mul_of_nonneg_left h.sinusoid.1 (by positivity)
    _ = _ := by ring

include K

lemma collar_weak (h : Orbit a f) :
    |dc c f| ≤ 2 * K.C * chord (f 0) := by
  rw [dc,(K.ds h 0).deriv,Collar.speed,Orbit.start,abs_mul]
  exact (mul_le_mul (K.first _) h.sinusoid.1 (abs_nonneg _) K.pos.le).trans (by ring_nf; exact le_rfl)

lemma basic (h : Orbit a f) (z : ℂ) :
    ‖bracket z c f‖ ≤ ‖z‖ * chord (f 0) * c (f 0) + |dc c f| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (K.valid.nonneg _),
    Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (linear_cost h z) (K.valid.nonneg _)) le_rfl

theorem weak (h : Orbit a f) (z : ℂ) :
    ‖bracket z c f‖ ≤ (‖z‖ + 2) * K.C * chord (f 0) := by
  refine (basic K h z).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (K.value (f 0))
    (mul_nonneg (norm_nonneg z) (chord_nonneg (f 0)))
  exact (add_le_add h1 (collar_weak K h)).trans (by ring_nf; exact le_rfl)

theorem reserve (h : Orbit a f) (z : ℂ) :
    ‖bracket z c f‖ ^ 2 ≤
      2 * ((‖z‖ * chord (f 0))^2 + 12) * K.C * c (f 0) := by
  have k := K.retained h
  rw [← show dc c f = K.speed f 0 from (K.ds h 0).deriv] at k
  have hc := K.valid.nonneg (f 0)
  have hv : c (f 0)^2 ≤ K.C * c (f 0) := by rw [sq]; exact mul_le_mul_of_nonneg_right (K.value _) hc
  have ha := mul_le_mul_of_nonneg_left hv (sq_nonneg (‖z‖ * chord (f 0)))
  have hb := pow_le_pow_left₀ (norm_nonneg _) (basic K h z) 2
  have he := sq_nonneg (‖z‖ * chord (f 0) * c (f 0) - |dc c f|)
  rw [← sq_abs (dc c f)] at k
  linarith only [ha,hb,he,k]

end ChargeLimit.Force
