import TargetShortDistance.Scales

/-! The charged two-dimensional plane at a logarithmic scale and its inverse row. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev Plane := Matrix (Fin 2) (Fin 2) ℂ
abbrev Row := Fin 2 → ℂ

def slope : ℝ := 3 / Real.pi^2

theorem slope_pos : 0 < slope := by unfold slope; positivity

def logSize (s : Scales) (n : ℕ) : ℝ := Real.log ((s.r n)⁻¹)

/-- Neither a determinant bound at all scales nor diagonal mixing is assumed. -/
structure Running (s : Scales) where
  β : ℕ → ℝ
  C : ℕ → Plane
  endC : Plane
  asymptotic : Tendsto (fun n => β n / logSize s n) atTop (𝓝 slope)
  converges : Tendsto C atTop (𝓝 endC)
  invertible : endC.det ≠ 0

variable {s : Scales} (a : Running s)

def Running.coeff (n : ℕ) (i : Fin 2) : ℂ :=
  (((a.β n / logSize s n)⁻¹ : ℝ) : ℂ) * (a.C n)⁻¹ 0 i

def Running.limitRow (i : Fin 2) : ℂ := ((slope⁻¹ : ℝ) : ℂ) * a.endC⁻¹ 0 i

def Running.factor (n : ℕ) : ℝ := (s.r n)⁻¹ * a.β n

def logFactor (s : Scales) (n : ℕ) : ℝ := (s.r n)⁻¹ * logSize s n

theorem Running.good : ∀ᶠ n in atTop, a.β n ≠ 0 ∧ (a.C n).det ≠ 0 := by
  have e : Tendsto (fun n => (a.C n).det) atTop (𝓝 a.endC.det) :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp a.converges)
  filter_upwards [a.asymptotic.eventually_ne slope_pos.ne',e.eventually_ne a.invertible] with n h hn
  exact ⟨fun h' => h (by rw [h',zero_div]),hn⟩

theorem Running.limit (i : Fin 2) :
    Tendsto (fun n => a.coeff n i) atTop (𝓝 (a.limitRow i)) := by
  have h : ContinuousAt Ring.inverse a.endC.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ a.invertible
  have k : Tendsto (fun n => (a.C n)⁻¹) atTop (𝓝 a.endC⁻¹) :=
    (continuousAt_matrix_inv _ h).tendsto.comp a.converges
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (a.asymptotic.inv₀ slope_pos.ne')).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp k 0) i)

theorem Running.nonzero : a.limitRow ≠ 0 := by
  intro z
  have q (i : Fin 2) : a.endC⁻¹ 0 i = 0 := by
    have e := congrFun z i
    change ((slope⁻¹ : ℝ) : ℂ) * _ = 0 at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero slope_pos.ne'))
  have u := congrArg (fun X : Plane => X 0 0)
    (Matrix.nonsing_inv_mul a.endC (isUnit_iff_ne_zero.mpr a.invertible))
  simp [Matrix.mul_apply,q] at u

theorem log_square (s : Scales) (n : ℕ) :
    logFactor s n ^ 2 = (s.r n)⁻¹ ^ 2 * Real.log (s.r n)^2 := by
  rw [logFactor,logSize,Real.log_inv,mul_pow,neg_sq]

end
end TargetReconstruction.ShortTest
