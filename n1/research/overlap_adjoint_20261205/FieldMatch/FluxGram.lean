import FluxSmooth

/-!
# Single flux vectors and their pairings against the original four momenta
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

structure FluxReadings (g : Generators m) (e : Grading s) (v : W →ₗ[ℂ] D) where
  Q : Fin 2 → W →ₗ[ℂ] H
  bar : Fin 2 → W →ₗ[ℂ] H
  pair : ∀ i, fluxPair v (Q i) (bar i)
  odd : ∀ i u w, ⟪Q i u,e.Γ (v w)⟫_ℂ + ⟪e.Γ (v u),bar i w⟫_ℂ = 0
  translate : ∀ μ i u w, ⟪Q i u,((g.π μ).act (v w):H)⟫_ℂ =
    ⟪((g.π μ).act (v u):H),bar i w⟫_ℂ
  same : ∀ i j u w, ⟪bar i u,Q j w⟫_ℂ + ⟪bar j u,Q i w⟫_ℂ = 0
  mixed : ∀ i j u w, ⟪bar i u,bar j w⟫_ℂ + ⟪Q j u,Q i w⟫_ℂ =
    ⟪v u,(2 : ℂ) • bispinor (fun k => (g.π k).act) i j (v w)⟫_ℂ

variable (R : FluxReadings g e v)

theorem flux_clock (i : Fin 2) : fluxTime s v (R.Q i) (R.bar i) := by
  intro u w
  have a := R.translate 0 i u w
  rw [g.time] at a
  exact a

theorem flux_diagonal (i : Fin 2) (u : W) :
    ‖R.Q i u‖^2 + ‖R.bar i u‖^2 =
    2 * (⟪v u,bispinor (fun k => (g.π k).act) i i (v u)⟫_ℂ).re := by
  have a := congrArg Complex.re (R.mixed i i u u)
  have k (x : H) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [inner_smul_right,Complex.add_re,k,k] at a
  rw [add_comm,a]
  simp

theorem flux_trace (u : W) :
    (∑ i, (‖R.Q i u‖^2 + ‖R.bar i u‖^2)) = 4 * (⟪v u,s.energy (v u)⟫_ℂ).re := by
  rw [Fin.sum_univ_two,flux_diagonal,flux_diagonal]
  simp only [bispinor, if_true, show (1 : Fin 2) ≠ 0 by decide,if_false,g.time,
    LinearMap.add_apply,LinearMap.sub_apply,inner_add_right,inner_sub_right,
    Complex.add_re,Complex.sub_re]
  change 2 * ((⟪v u,s.energy (v u)⟫_ℂ).re + _) +
    2 * ((⟪v u,s.energy (v u)⟫_ℂ).re - _) = _
  ring

theorem flux_norm (i : Fin 2) : fluxBound s v (R.Q i) ∧ fluxBound s v (R.bar i) := by
  have k (u : W) : ‖R.Q i u‖^2 + ‖R.bar i u‖^2 ≤ 4 * (⟪v u,s.energy (v u)⟫_ℂ).re := by
    rw [← flux_trace R]
    exact Finset.single_le_sum (f := fun j => ‖R.Q j u‖^2 + ‖R.bar j u‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  exact ⟨fun u => (le_add_of_nonneg_right (sq_nonneg _)).trans (k u),
    fun u => (le_add_of_nonneg_left (sq_nonneg _)).trans (k u)⟩

#print axioms XuGap.EnergyUnits.flux_clock
#print axioms XuGap.EnergyUnits.flux_diagonal
#print axioms XuGap.EnergyUnits.flux_trace
#print axioms XuGap.EnergyUnits.flux_norm

end EnergyUnits
end XuGap
