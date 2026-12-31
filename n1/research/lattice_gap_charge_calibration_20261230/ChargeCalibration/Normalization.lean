import ChargeCalibration.Relative

namespace ChargeCalibration

/-- Mesh, current multiplier, spin factor and curvature factor at one q.
The charge coefficient is denoted by a, the physical mesh by r. -/
structure Frame where
  r : ℝ
  Λ : ℝ
  h : ℝ
  S : ℝ
  hr : 0 < r
  hΛ : 0 < Λ
  hh : 0 < h
  hS : 0 < S

noncomputable def gain (p : Frame) := p.Λ ^ 2 / (p.r * p.S ^ 2 * p.h ^ 2)

/-- The two current-flux derivatives and the single derivative on the
right have been stripped of their factors of inverse mesh. -/
structure Ward (p : Frame) (v : Readings) (w : Direction) (a : ℝ) : Prop where
  conservation : (↑(p.Λ / p.r) : ℂ) * (w.σ * v.S + w.τ * v.T) = 0
  action : (↑((p.Λ / p.r)^2) : ℂ) * flux w v = (↑(a / p.r) : ℂ) * v.Z

/-- Physical two-point, derivative and four-point normalizers, respectively.
The derivative row uses two bilinears, with no curvature letters. -/
noncomputable def rescale (p : Frame) (v : Readings) : Readings :=
  let A := (↑(p.S ^ 2 * p.h ^ 2) : ℂ)
  let B := (↑(p.h ^ 4) : ℂ)
  let C := (↑(p.S ^ 2 * p.h ^ 6) : ℂ)
  ⟨A * v.S, A * v.T, B * v.Z, C * v.SS, C * v.ST, C * v.TS, C * v.TT⟩

variable {p : Frame} {v : Readings} {w : Direction} {a : ℝ}

theorem gain_pos (p : Frame) : 0 < gain p := by
  have := p.hr
  have := p.hΛ
  have := p.hh
  have := p.hS
  unfold gain
  positivity

theorem flux_rescaled (p : Frame) (v : Readings) (w : Direction) :
    flux w (rescale p v) = (↑(p.S ^ 2 * p.h ^ 6) : ℂ) * flux w v := by
  unfold flux
  simp only [rescale]
  ring

theorem normalized_conservation (h : Ward p v w a) (b : Free) :
    Conserved w (relative b (rescale p v)) := by
  have he := (mul_eq_zero.mp h.conservation).resolve_left
    (Complex.ofReal_ne_zero.mpr (div_pos p.hΛ p.hr).ne')
  unfold Conserved
  simp only [relative, rescale]
  rw [show ∀ A : ℂ, w.σ * (A * v.S / b.T) + w.τ * (A * v.T / b.T) =
    A * (w.σ * v.S + w.τ * v.T) / b.T from fun _ => by ring, he, mul_zero, zero_div]

theorem scaled_flux (h : Ward p v w a) : FluxIdentity w (rescale p v) a (gain p) := by
  have hr := p.hr
  have hs := p.hS
  have hh := p.hh
  have hscale : gain p * (p.S ^ 2 * p.h ^ 6) =
      p.r * p.h ^ 4 * (p.Λ / p.r)^2 := by
    unfold gain
    field_simp
    ring
  have hrhs : a * p.h ^ 4 = p.r * p.h ^ 4 * (a / p.r) := by
    field_simp
    ring
  unfold FluxIdentity
  rw [flux_rescaled]
  change (a : ℂ) * ((↑(p.h^4) : ℂ) * v.Z) = _
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    hscale, hrhs, Complex.ofReal_mul, Complex.ofReal_mul (p.r * p.h ^ 4),
    mul_assoc, mul_assoc, h.action]

end ChargeCalibration

#print axioms ChargeCalibration.gain_pos
#print axioms ChargeCalibration.flux_rescaled
#print axioms ChargeCalibration.normalized_conservation
#print axioms ChargeCalibration.scaled_flux
