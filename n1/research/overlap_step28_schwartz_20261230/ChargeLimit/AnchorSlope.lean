import ChargeLimit.AnchorPort

/-! The slope is a two-field scalar. It fixes every current direction solving the selected divergence equation whenever the second column is visible. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

def flux (z y : ℂ) := Ward.equation z y 0 p.d.1 p.d.2.1 (.div p.d.2.2) (ket [])

def slope (m : Word → ℂ) := -gram (entry m) (p.flux 0 1) (p.flux 1 0) /
  gram (entry m) (p.flux 0 1) (p.flux 0 1)

lemma flux_grade (z y : ℂ) : p.flux z y ∈ Screen.grade 1 := by
  have h : Screen.Raises 1 (Ward.equation z y 0 p.d.1 p.d.2.1 (.div p.d.2.2)) :=
    Screen.raises_sum fun μ => Screen.current z y μ p.d.2.2 (partialTest p.d.2.1 μ)
  exact h.empty

lemma slope_congr (h : Screen.Coincide m m') : p.slope m = p.slope m' := by
  have he (z y : ℂ) : gram (entry m) (p.flux 0 1) (p.flux z y) =
      gram (entry m') (p.flux 0 1) (p.flux z y) := by
    refine Finsupp.sum_congr fun a ha => Finsupp.sum_congr fun b hb => ?_
    exact congrArg _ (Screen.same_pair h a b (by
      rw [Screen.length (p.flux_grade 0 1) ha,Screen.length (p.flux_grade z y) hb]
      exact .inl rfl))
  rw [slope,slope,he,he]

lemma flux_eval (z y : ℂ) : evaluation V (p.flux z y) =
    (divCurrent T z y p.d.2.2 p.d.2.1 (vacuum V) : T.H) := by
  have hv : vec V [] = vacuum V := rfl
  rw [← domainEval_val,flux,Ward.equation_eval,domainEval_ket,hv]
  rfl

lemma slope_eq : p.slope (vacuumNumber V) =
    -⟪(p.frame V).dT,(p.frame V).dS⟫_ℂ / ⟪(p.frame V).dT,(p.frame V).dT⟫_ℂ := by
  simp only [slope,← Realization.pairing,p.flux_eval V]
  rfl

lemma parallel (hd : (p.frame V).dT ≠ 0) (hz : (p.frame V).div x = 0) :
    x 1 = x 0 * p.slope (vacuumNumber V) := by
  rw [p.slope_eq,← mul_div_assoc,eq_div_iff (mt inner_self_eq_zero.mp hd)]
  have he := congrArg (fun a => ⟪(p.frame V).dT,a⟫_ℂ) hz
  simp only [Frame.div,inner_add_right,inner_smul_right,inner_zero_right] at he
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)

end Port

end ChargeLimit.Stability
