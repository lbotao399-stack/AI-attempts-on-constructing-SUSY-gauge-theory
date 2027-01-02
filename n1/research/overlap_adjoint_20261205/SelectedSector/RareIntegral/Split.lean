import RareIntegral.Exit

/-! Split inside the exponential, then telescope the companion in the prescribed order. The failed test and the direct form both retain their raw value. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (Form amplitude)
open scoped ContDiff
open Classical
variable {k N : ℕ} {R D A B L : ℝ} {z w : ℂ} {v : Fin k → Fin 3 → ℝ}

abbrev Choice (k : ℕ) := Option (Option (Fin k))

def principal (R : ℝ) (z w : ℂ) (v : Fin k → Fin 3 → ℝ) :=
  ProtectedIntegral.apply .exponent z (w * (interior R v:ℂ))

def companion (R : ℝ) (z w : ℂ) (v : Fin k → Fin 3 → ℝ) :=
  ProtectedIntegral.apply .exponent z w - principal R z w v

def branch (m : Form) (ok : Prop) (R : ℝ) (z w : ℂ) (v : Fin k → Fin 3 → ℝ) (b : Choice k) :=
  if ok ∧ m = .exponent then
    match b with
    | none => 0
    | some none => principal R z w v
    | some (some i) => companion R z w v * (piece R v i:ℂ)
  else
    match b with
    | none => ProtectedIntegral.apply m z w
    | some _ => 0

theorem plateau (h : interior R v = 1) : companion R z w v = 0 := by
  rw [companion,principal,h,Complex.ofReal_one,mul_one,sub_self]

theorem smaller (hr : 0 < R) (hv : ∀ i, FrozenLog.square (v i) ≤ (4*R)^2) :
    companion R z w v = 0 :=
  plateau (Finset.prod_eq_one fun i _ => inner_one hr (hv i))

theorem recover (hr : 0 < R) :
    ∑ i, companion R z w v * (piece R v i:ℂ) = companion R z w v := by
  rw [← Finset.mul_sum,← Complex.ofReal_sum,piece,Guarded.telescope]
  by_cases h : ∏ i, rare R (v i) = 0
  · rw [h,sub_zero,Complex.ofReal_one,mul_one]
  have e : interior R v = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have ne : rare R (v i) ≠ 0 := fun q => h (Finset.prod_eq_zero hi q)
    exact (reserve hr (subset_tsupport _ ne)).self_of_nhds
  rw [plateau e,zero_mul]

theorem total (hr : 0 < R) (m : Form) (ok : Prop) :
    ∑ b, branch m ok R z w v b = ProtectedIntegral.apply m z w := by
  rw [Fintype.sum_option,Fintype.sum_option]
  by_cases h : ok ∧ m = .exponent
  · simp only [branch,if_pos h]
    rw [recover hr,companion,h.2]
    ring
  simp [branch,h]

theorem vanishing (m : Form) (ok : Prop) (b : Choice k) (h : z = 0 ∨ w = 0) :
    branch m ok R z w v b = 0 := by
  cases m <;> rcases b with _|(_|i) <;> rcases h with h|h <;>
    simp [branch,principal,companion,ProtectedIntegral.apply,h]

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.Choice
#print axioms XuGap.RareIntegral.principal
#print axioms XuGap.RareIntegral.companion
#print axioms XuGap.RareIntegral.branch
#print axioms XuGap.RareIntegral.plateau
#print axioms XuGap.RareIntegral.smaller
#print axioms XuGap.RareIntegral.recover
#print axioms XuGap.RareIntegral.total
#print axioms XuGap.RareIntegral.vanishing
