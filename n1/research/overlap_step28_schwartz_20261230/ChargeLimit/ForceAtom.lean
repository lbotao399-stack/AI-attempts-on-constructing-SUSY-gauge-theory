import ChargeLimit.ForceCurve

/-! Literal and shifted Wilson factors at complex coupling. Derivatives
are along real group directions. The complete exponential stays on the hit face. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {c : SU2 → ℝ} {f : ℝ → SU2} {z : ℂ}

def exponential (z : ℂ) (g : SU2) := Complex.exp (z/2 * (tr g:ℂ))
def atom (z : ℂ) (c : SU2 → ℝ) (g : SU2) := exponential z g * (c g:ℂ)
def dc (c : SU2 → ℝ) (f : ℝ → SU2) := _root_.deriv (fun t => c (f t)) 0
def bracket (z : ℂ) (c : SU2 → ℝ) (f : ℝ → SU2) :=
  z / 2 * (slope f:ℂ) * c (f 0) + dc c f
def strike (z : ℂ) (c : SU2 → ℝ) (f : ℝ → SU2) :=
  exponential z (f 0) * bracket z c f

lemma factor (z : ℂ) (g : SU2) :
    exponential z g = Complex.exp z * Complex.exp (-z * (energy g:ℂ)) := by
  rw [exponential,← Complex.exp_add,energy]
  push_cast
  ring_nf

lemma cost (z : ℂ) (g : SU2) :
    ‖exponential z g‖ = Real.exp z.re * Real.exp (-z.re * energy g) := by
  rw [factor,norm_mul,Complex.norm_exp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]

lemma atom_real (β : ℝ) (g : SU2) :
    atom β c g = ((Real.exp (β/2 * tr g) * c g:ℝ) : ℂ) := by
  rw [atom,exponential,Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  rfl

lemma d_energy (h : Orbit a f) :
    HasDerivAt (fun t => energy (f t)) (-slope f/2) 0 := by
  have k := ((h.dt 0).div_const 2).const_sub 1
  simpa only [Orbit.start,neg_div] using! k

theorem atom_deriv (hc : IsCutoff c) (h : Orbit a f) (z : ℂ) :
    HasDerivAt (fun t => atom z c (f t)) (strike z c f) 0 := by
  obtain ⟨K⟩ := collar hc
  have q : HasDerivAt (fun t => (c (f t):ℂ)) (dc c f:ℂ) 0 :=
    (K.ds h 0).differentiableAt.hasDerivAt.ofReal_comp
  have b := ((h.dt 0).ofReal_comp.const_mul (z/2)).cexp
  apply (b.mul q).congr_deriv
  simp only [Orbit.start,strike,exponential,bracket]
  ring

theorem no_extension (hc : IsCutoff c) (h : Orbit a f) (hz : c (f 0) = 0) (z : ℂ) :
    strike z c f = 0 := by
  obtain ⟨K⟩ := collar hc
  have q := K.retained h
  rw [hz,mul_zero] at q
  have k : dc c f = 0 := (K.ds h 0).deriv.trans (by nlinarith)
  simp [strike,bracket,hz,k]

end ChargeLimit.Force
