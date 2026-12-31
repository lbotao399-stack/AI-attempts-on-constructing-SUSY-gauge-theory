import ChargeLimit.EquationRule

/-! The clover gluino shift, with no change of external fields.
Integration by parts already holds at each fixed gauge field. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open LatticeWard (Readable pair expect_scale expect_sum expect_sub readable readable_sum)
variable {β : ℝ} {c : SU2 → ℝ} {O A B R S : Mark N}

def shift (β : ℝ) (x : Lattice N) (α s : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) : ℂ :=
  -(β/2) * ∑ i, ∑ j, Clover.strength U x i j a * (gamma i * gamma j * chargeConj) α s

lemma smooth_shift (β : ℝ) (x : Lattice N) (α s : Fin 4) (a : Fin 3) :
    Smooth (shift β x α s a) :=
  (Smooth.sum _ (fun i => Smooth.sum _ fun j =>
    (Clover.curvature_smooth (fineSite x) i j a).map
      (LinearMap.mulRight ℂ ((gamma i * gamma j * chargeConj) α s)))).map
        (LinearMap.mulLeft ℂ (-(β/2)))

def spinVar (β : ℝ) (x : Lattice N) (α : Fin 4) (O : Mark N) : Mark N := fun U =>
  ∑ s, ∑ a, shift β x α s a U • Paper.deriv (x,s,a) (O U)

def spinRow (β : ℝ) (x : Lattice N) (α : Fin 4) : Mark N := fun U =>
  ∑ s, ∑ a, -(shift β x α s a U • slopeForm (pairForm (opposite N) U) (x,s,a))

theorem fixed_shift (cut : Lattice N) (w : Weight N) (O : Mark N) (p : Component N)
    (f : GaugeField (N*2) → ℂ) :
    integrand cut w (fun U => f U • Paper.deriv p (O U)) =
    integrand cut w (fun U => O U * -(f U • slopeForm (pairForm cut U) p)) := by
  funext U
  have h := gluino_identity (O:=O) cut w p f U
  simp only [integrand,mul_add,map_add] at h
  simp only [integrand,mul_neg,map_neg]
  exact eq_neg_of_add_eq_zero_left h

theorem shift_rule (β : ℝ) (hc : IsCutoff c) (h : Smooth O)
    (x : Lattice N) (α : Fin 4) : Rule β c O (spinVar β x α O) (spinRow β x α) := by
  refine Rule.sum fun s => Rule.sum fun a => ?_
  have hi := ((smooth_shift β x α s a).smul (h.map (Paper.deriv (x,s,a)))).tame
  have he := fixed_shift (opposite N) (wilsonFamily N β hc) O (x,s,a) (shift β x α s a)
  have k := integrand_integrable (opposite N) (wilsonFamily N β hc) hi
  refine ⟨k,Eq.mp (congrArg (fun f => Integrable f (gaugeMeasure (N*2))) he) k,?_⟩
  exact congrArg (fun F => (∫ U, F U ∂gaugeMeasure (N*2)) / latticeIntegral (N:=N) β c
    (fun _ => 1)) he

end ChargeLimit.Equation
