import ProtectedIntegral.Radial

/-! A single compact derivative bound through the requested order. The small physical velocity pays the rescaling in every positive order. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open FrozenLog (square square_scale)
open InteriorJets (fixed fixed_smooth)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {c d t D B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {f : E → Fin 3 → ℝ} {F : E → ℂ}

def Uniform (N : ℕ) (c B : ℝ) :=
  1 ≤ B ∧ ∀ k ≤ N, ∀ v : Fin 3 → ℝ, ‖iteratedFDeriv ℝ k (fixed c (2*c)) v‖ ≤ B

theorem uniform (N : ℕ) (hc : 0 < c) : ∃ B, Uniform N c B :=
  InteriorJets.finite_orders (gap hc) (Fin 3) N

def charge (N : ℕ) (D B : ℝ) := D*(1+(N.factorial:ℝ)*B)

theorem charge_nn (N : ℕ) (hd : 0 ≤ D) (hb : 1 ≤ B) : 0 ≤ charge N D B := by
  have h := zero_le_one.trans hb
  unfold charge
  positivity

theorem price (ht : 0 < t) (hd : 0 ≤ D) (b : Uniform N c B)
    (s : HeldChart.speed N u t D f) :
    priced N u (charge N D B) 1 (fun y => cutoff c t (f y)) := by
  have hb := zero_le_one.trans b.1
  have e := FrozenLog.compose (FrozenLog.unscale ht s) le_rfl hd
    (InteriorJets.fixed_smooth (a:=c) (b:=2*c)) hb (fun i hi => b.2 i hi _)
  refine (KernelJets.toComplex u e).shrink (unit _ _ _) hd ?_ ?_
  · exact le_mul_of_one_le_right hd (le_add_of_nonneg_right (by positivity))
  rw [charge,mul_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.Uniform
#print axioms XuGap.ProtectedIntegral.uniform
#print axioms XuGap.ProtectedIntegral.charge
#print axioms XuGap.ProtectedIntegral.charge_nn
#print axioms XuGap.ProtectedIntegral.price
