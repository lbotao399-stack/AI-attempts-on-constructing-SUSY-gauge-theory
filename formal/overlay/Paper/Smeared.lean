import Paper.ReadWeights

/-! # The full insertion in the target correlation

Keep the sum over the sites inside one ordered Grassmann polynomial.
There is a single change of measure for all multiplicities and all
renormalization matrices. No bound on an individual summand is used. -/

namespace Paper
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+} {k : ℕ}

/-- The insertion in latticeCorrelation before taking the expectation. -/
def smearedFields (N : ℕ+) (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (f : (Fin k → Space) → ℂ) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ x : Fin k → Lattice N, ((a:ℂ)^(4*k) * f (fun j => position a (x j))) •
    (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod

variable (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
  (f : (Fin k → Space) → ℂ)

theorem smeared_smooth : Smooth (smearedFields N a Z l f) :=
  Smooth.sum _ fun x => (fields_smooth Z l x).map
    (((a:ℂ)^(4*k) * f (fun j => position a (x j))) • LinearMap.id)

theorem smeared_read (U W : GaugeField (N*2)) (e : Readings.read U = Readings.read W) :
    smearedFields N a Z l f U = smearedFields N a Z l f W := by
  simp only [smearedFields,Readings.same_field e]

/-- Any smearing, including the empty word. Finite sums can be passed
through integration because the ordered words are all integrable. -/
theorem smeared_expectation {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ) :
    expectation β c (smearedFields N a Z l f) =
      latticeCorrelation (N:=N) a β c Z l f := by
  let w (x : Fin k → Lattice N) := (a:ℂ)^(4*k) * f (fun j => position a (x j))
  let G (x : Fin k → Lattice N) (U : GaugeField (N*2)) :=
    (wilsonWeight β c U : ℂ) * berezin
      (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) *
       (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod)
  have h : latticeIntegral β c (smearedFields N a Z l f) =
      ∫ U, ∑ x, w x * G x U ∂gaugeMeasure (N*2) := by
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [smearedFields,Finset.mul_sum,map_sum,mul_smul_comm,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ (w x) _
  have g (x) : Integrable (fun U => w x * G x U) (gaugeMeasure (N*2)) :=
    (fields_integrable β hc Z l x).const_mul (w x)
  rw [expectation,h,integral_finsetSum _ (fun x _ => g x),Finset.sum_div]
  simp_rw [integral_const_mul,mul_div_assoc]
  rfl

namespace Readings
open Occupied

/-- The scalar mixed insertion is formed after smearing, with the exact
factor and order of the target. It is divided only by the integrated vacuum. -/
theorem smeared_error {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {t : ℝ} (p : 0 < t) (F : GaugeField (N*2) → ℝ) (g : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U) :
    let O := smearedFields N a Z l f
    let R := fun U => projected β c t F (read U)
    let D := expectation β c (fun U => (R U : ℂ) • (1 : Grassmann N))
    let X := expectation β c (fun U => (R U : ℂ) • O U)
    let A := latticeCorrelation (N:=N) a β c Z l f
    let v := (hardSet (N*2) t).indicator (fun U => Real.exp (-F U))
    let B := fun U => gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U))
    let Y := (∫ U, (v U : ℂ) * berezin (B U * O U) ∂gaugeMeasure (N*2)) /
      (∫ U, (v U : ℂ) * berezin (B U) ∂gaugeMeasure (N*2))
    0 < D ∧ Y = X / D ∧ Y - A = (X - A * D) / D ∧
      ‖Y - A‖ = ‖X - A * D‖ / ‖D‖ := by
  intro O R D X A v B Y
  have d : 0 < D := projected_vacuum hc β p F g s
  have h : Y = X / D := by
    have u := (projected_word hc β p F g s (smeared_smooth a Z l f).tame
      (smeared_read a Z l f)).2
    have w := (projected_word hc β p F g s (tame_const (1 : Grassmann N)) (fun _ _ _ => rfl)).2
    unfold X D R O
    rw [u,w]
    exact (relative_quotient hc β F s O).symm
  have e : Y - A = (X - A * D) / D := by rw [h,div_sub' d.ne',mul_comm D]
  exact ⟨d,h,e,by rw [e,norm_div]⟩

end Readings
end
end Paper
