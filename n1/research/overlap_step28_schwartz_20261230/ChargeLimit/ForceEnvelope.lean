import ChargeLimit.ForceFull

/-! Record the exact Wilson action in the modulus, including the additive
constant in Paper.wilsonWeight. Omitting a cutoff omits no energy. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

def action (U : GaugeField (N*2)) := ∑ q ∈ faces N, energy (loop q U)

def boltzmann (z : ℂ) (U : GaugeField (N*2)) :=
  Real.exp (z.re * ((faces N).card - action U))

lemma exposure (z : ℂ) (U : GaugeField (N*2)) :
    ∏ q ∈ faces N, ‖exponential z (loop q U)‖ = boltzmann z U := by
  simp only [cost,← Real.exp_add,← Real.exp_sum,boltzmann,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,action]
  congr 1
  ring

theorem density_norm (hc : IsCutoff c) (z : ℂ) (U : GaugeField (N*2)) :
    ‖density z c U‖ = boltzmann z U * ∏ q ∈ faces N, c (loop q U) := by
  simp only [density,atom,norm_prod,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (hc.nonneg _),Finset.prod_mul_distrib,exposure]

theorem spare_norm (hc : IsCutoff c) (hp : p ∈ faces N) (z : ℂ) (U : GaugeField (N*2)) :
    ‖spare z c U p‖ = boltzmann z U * ∏ q ∈ (faces N).erase p, c (loop q U) := by
  simp only [spare,atom,norm_prod,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (hc.nonneg _),Finset.prod_mul_distrib]
  rw [mul_right_comm,Finset.prod_erase_mul _ _ hp,exposure]

lemma envelope_eq (hc : IsCutoff c) (e : Edge (N*2)) (z : ℂ) (U : GaugeField (N*2)) :
    envelope e z c U =
      boltzmann z U * ∑ p ∈ incident e, ∏ q ∈ (faces N).erase p, c (loop q U) := by
  rw [envelope,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => spare_norm hc (on_face hp) z U

theorem majorant (hc : IsCutoff c) (z : ℂ) (U : GaugeField (N*2)) :
    ‖density z c U‖ = wilsonWeight z.re c U := by
  have h := density_norm hc (z.re:ℂ) U
  rw [physical,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ wilsonWeight z.re c U from (wilsonFamily N z.re hc).nonneg U)] at h
  rw [density_norm hc,h]
  rfl

end ChargeLimit.Force
