import Recon.Stmt.Smooth

/-! # Node `Directions` of `Stmt/Smooth.lean`: four independent directions close to the time axis -/

noncomputable section
open scoped Topology
open Filter Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.FieldNodes

namespace Recon.Smooth

/-- `cos δ e₀ + sin δ e_a`, and `e₀` for `a = 0`. -/
def tilt (δ : ℝ) (a : Fin 4) : E4 := if a = 0 then e0 else Real.cos δ • e0 + Real.sin δ • EuclideanSpace.single a 1

theorem tilt_apply (δ : ℝ) (a ν : Fin 4) : tilt δ a ν = if a = 0 then (if ν = 0 then 1 else 0) else if ν = 0 then Real.cos δ else if ν = a then Real.sin δ else 0 := by
  unfold tilt
  by_cases h : a = 0
  · simp [h, e0]
  · by_cases hν : ν = 0
    · subst hν; simp [h, e0, Ne.symm h]
    · by_cases hν' : ν = a <;> simp [h, hν, hν', e0]

theorem directions : Directions := by
  intro ε hε
  have c : Tendsto (fun δ => ∑ a, ‖tilt δ a - e0‖) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun δ => ∑ a, ‖tilt δ a - e0‖ := by
      refine continuous_finset_sum _ fun a _ => ?_
      unfold tilt; split_ifs <;> fun_prop
    have h0 : ∑ a, ‖tilt 0 a - e0‖ = 0 := Finset.sum_eq_zero fun a _ => by unfold tilt; split_ifs <;> simp
    simpa [h0] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2, h3⟩ := ((c.eventually_lt_const hε).and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have hs : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h2 h3).ne'
  refine ⟨tilt δ, ?_, fun a => ⟨?_, (Finset.single_le_sum (f := fun a => ‖tilt δ a - e0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans_lt h1⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have co : ∀ ν, ∑ a, g a * tilt δ a ν = 0 := fun ν => by
      have := congrArg (fun x : E4 => x ν) hg
      simpa using this
    have e1 := co 1
    have e2 := co 2
    have e3 := co 3
    have e0' := co 0
    simp [Fin.sum_univ_four, tilt_apply, hs] at e0' e1 e2 e3
    intro a; fin_cases a <;> simp_all
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs]
    by_cases h : a = 0
    · simp [tilt_apply, h]
    · have := Real.cos_sq_add_sin_sq δ
      fin_cases a <;> simp_all [tilt_apply, Fin.sum_univ_four]

example : Directions := directions

end Recon.Smooth
