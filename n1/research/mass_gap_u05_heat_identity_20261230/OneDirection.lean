import ThermalWords.GridResidual

/-! Only the possible positive part of the integrated response needs control, separately for each quadratic form. The heat diagonal may grow. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}
variable {I : Type} [Fintype I] {M H R : I → I → ℂ} {a : ℝ}

def upperTest (R : I → I → ℂ) (c : I → ℂ) (r : ℝ) :=
  ∃ t : ℝ, 0 ≤ t ∧ ‖quadratic c R + t‖ ≤ r

theorem subtract_form (H R : I → I → ℂ) (a : ℝ) (c : I → ℂ) :
    quadratic c (fun x y => (a:ℂ)*(H x y - R x y)) =
      (a:ℂ)*(quadratic c H - quadratic c R) := by
  unfold quadratic
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,mul_sub]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem close_above (h : Gram H) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (q : ∀ i j, ‖M i j - (a:ℂ)*(H i j - R i j)‖ ≤ r)
    (c : I → ℂ) (v : upperTest R c r) : CloseForm M c ((price c+2)*r) := by
  obtain ⟨t,ht,he⟩ := h c
  obtain ⟨s,hs,hb⟩ := v
  refine ⟨a*(t+s),mul_nonneg ha (add_nonneg ht hs),?_⟩
  have f := form_cost (M:=M) (T:=fun i j => (a:ℂ)*(H i j - R i j)) c q
  rw [subtract_form,he] at f
  rw [add_mul,Complex.ofReal_mul,Complex.ofReal_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((a:ℂ)*((t:ℂ)-quadratic c R)) _).trans
    (add_le_add f ?_)
  rw [← mul_sub,show ((t:ℂ)-quadratic c R) - (t+s:ℂ) = -(quadratic c R + s) by ring,
    norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul ha' hb (norm_nonneg _) (by norm_num)

#print axioms ThermalWords.upperTest
#print axioms ThermalWords.subtract_form
#print axioms ThermalWords.close_above

end ThermalWords
end
