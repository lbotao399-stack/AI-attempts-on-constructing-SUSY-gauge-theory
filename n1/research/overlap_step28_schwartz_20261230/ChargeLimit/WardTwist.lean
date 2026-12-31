import ChargeLimit.WardChain

/-! Euclidean coefficients include both the rotation of the
last direction and the time factors of the lattice fields. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}

def time (μ : Fin 4) : ℂ := if μ = 3 then I else 1

def wickRows (C : Coefficients) : Coefficients :=
  fun μ α b => (time μ / timeFactor b) * C μ α b

def factorAt (c : ℝ) (μ : Fin 4) (z : ℂ) : ℂ :=
  if μ = 3 then 1 else chart c z

lemma time_ne (b : Paper.Field) : timeFactor b ≠ 0 := by
  cases b <;> simp only [timeFactor]
  · exact one_ne_zero
  apply mul_ne_zero <;> split <;> simp

lemma factor_append (l : Fin k → Paper.Field) (b : Paper.Field) :
    factor (append l b) = factor l * timeFactor b := by
  simp only [factor,Fin.prod_univ_castSucc,earlier,final]

lemma node_axis (u : Input k) (m n : ℕ) (μ : Fin 4) :
    chart (u.scale m) (node n) * time μ * (jacAxis (u.slope m n) μ:ℂ) =
      factorAt (u.scale m) μ (node n) := by
  by_cases h : μ = 3
  · have hn : (u.slope m n:ℂ) ≠ 0 := by exact_mod_cast u.slope_ne m n
    rw [time,if_pos h,jacAxis,if_pos h,factorAt,if_pos h,chart_node]
    change (u.slope m n:ℂ)*I*I*((-((u.slope m n)⁻¹) : ℝ):ℂ) = 1
    rw [mul_assoc _ I I,I_mul_I,ofReal_neg,ofReal_inv]
    field_simp
  simp [h,time,jacAxis,factorAt]

lemma factor_end {c : ℝ} (hc : 0 < c) (μ : Fin 4) :
    factorAt c μ (endpoint c) = 1 := by
  simp [factorAt,chart_endpoint hc]

end ChargeLimit.LatticeWard
