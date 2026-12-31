import ChargeLimit.Renormalization

/-! Every operation below uses the original normalized expectation.
Pulling out a complex constant is valid for the actual signed integral,
even under Lean's total conventions at a zero denominator. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.Coordinates
open Finite Ordered
variable {k : ℕ} {N : ℕ+}

lemma expectation_smul (β : ℝ) (c : SU2 → ℝ) (z : ℂ)
    (X : GaugeField (N*2) → Grassmann N) :
    expectation β c (fun U => z • X U) = z * expectation β c X := by
  have he : latticeIntegral β c (fun U => z • X U) = z * latticeIntegral β c X := by
    rw [latticeIntegral,latticeIntegral,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [mul_smul_comm,map_smul,smul_eq_mul]
    exact mul_left_comm _ _ _
  rw [expectation,expectation,he,mul_div_assoc]

theorem correlation_contract (Z : Matrix Paper.Field Paper.Field ℂ)
    (l : Fin k → Paper.Field) (a β : ℝ) (c : SU2 → ℝ) (f : Points k → ℂ) :
    latticeCorrelation (N:=N) a β c (expand (contract Z)) l f =
      coeff l * latticeCorrelation (N:=N) a β c Z (primary l) f := by
  rw [latticeCorrelation,latticeCorrelation,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : letters (expand (contract Z)) l x =
      fun U => coeff l • letters Z (primary l) x U := by
    funext U
    exact scalar_prod (fun i => mixed_contract Z (x i) U (l i))
  change _ * expectation β c (letters (expand (contract Z)) l x) =
    _ * (_ * expectation β c (letters Z (primary l) x))
  rw [he,expectation_smul,mul_left_comm]

theorem correlation_expand (W : ArrayZ) (l : Fin k → Paper.Field)
    (a β : ℝ) (c : SU2 → ℝ) (f : Points k → ℂ) :
    latticeCorrelation (N:=N) a β c (expand W) l f =
      coeff l * latticeCorrelation (N:=N) a β c (expand W) (primary l) f := by
  simpa only [contract_expand] using correlation_contract (N:=N) (expand W) l a β c f

def labels (v : Fin k → Label) : Fin k → Paper.Field := fun i => (v i).val

lemma primary_labels (v : Fin k → Label) : primary (labels v) = labels v := by
  funext i
  simp [primary,labels]

lemma coeff_labels (v : Fin k → Label) : coeff (labels v) = 1 := by
  simp [coeff,labels]

theorem independent_exact (Z : Matrix Paper.Field Paper.Field ℂ)
    (v : Fin k → Label) (a β : ℝ) (c : SU2 → ℝ) (f : Points k → ℂ) :
    latticeCorrelation (N:=N) a β c (expand (contract Z)) (labels v) f =
      latticeCorrelation (N:=N) a β c Z (labels v) f := by
  rw [correlation_contract,coeff_labels,primary_labels,one_mul]

end ChargeLimit.Coordinates
