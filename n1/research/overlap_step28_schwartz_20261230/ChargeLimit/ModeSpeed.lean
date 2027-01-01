import ChargeLimit.ModePhase

/-! Differentiation at the continuum corner in any real momentum direction. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def line (p : Momentum) (t : ℝ) := phase (t • p)

lemma mass_zero (p : Momentum) : mass (line p 0) = -1 := by
  simp [mass,line,defect,real_phase]

lemma sine_zero (p : Momentum) (i : Fin 4) : sine (line p 0) i = 0 := by
  simp [line,sine_phase]

lemma energy_zero (p : Momentum) : energy (line p 0) = 1 := by
  simp [energy,mass_zero,sine_zero]

lemma radius_zero (p : Momentum) : radius (line p 0) = 1 := by
  simp [radius,energy_zero]

lemma mass_deriv (p : Momentum) : HasDerivAt (fun t => mass (line p t)) 0 0 := by
  have he (i : Fin 4) : HasDerivAt (fun t => decrement (line p t) i) 0 0 := by
    simpa [line,real_phase] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (p i)).cos.const_sub 1)
  simpa [mass,defect] using!
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => he i)).const_add (-1)

lemma sine_deriv (p : Momentum) (i : Fin 4) :
    HasDerivAt (fun t => sine (line p t) i) (p i) 0 := by
  simpa [line,sine_phase] using! ((hasDerivAt_id' (0:ℝ)).mul_const (p i)).sin

theorem radius_deriv (p : Momentum) :
    HasDerivAt (fun t => radius (line p t)) 0 0 := by
  have he : HasDerivAt (fun t => energy (line p t)) 0 0 := by
    have h (i : Fin 4) : HasDerivAt (fun t => sine (line p t) i ^ 2) 0 0 := by
      simpa [sine_zero] using! (sine_deriv p i).pow 2
    simpa [energy] using! ((mass_deriv p).pow 2).add
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i))
  simpa [radius] using! he.sqrt (by simp [energy_zero])

theorem vector_deriv (p : Momentum) (i : Fin 4) :
    HasDerivAt (fun t => vector (line p t) i) (p i) 0 := by
  simpa [vector,radius_zero] using!
    (sine_deriv p i).div (radius_deriv p) (by simp [radius_zero])

theorem scalar_deriv (p : Momentum) :
    HasDerivAt (fun t => scalar (line p t)) 0 0 := by
  simpa [scalar] using!
    ((mass_deriv p).div (radius_deriv p) (by simp [radius_zero])).const_add 1

end ChargeLimit.Dispersion
