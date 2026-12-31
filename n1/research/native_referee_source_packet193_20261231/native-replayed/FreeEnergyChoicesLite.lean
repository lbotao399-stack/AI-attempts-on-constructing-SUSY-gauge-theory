import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The actual finite-particle energy estimate behind the free reflected
operator bound. It uses weighted sums over distinct annihilation choices,
not the false massless assertion N≤H. Works for any nonnegative energies,
including zero, and any particle rank. -/
namespace FreeEnergyChoicesLite
open scoped BigOperators
noncomputable section

def chosen (m n:ℕ) : Finset (Fin m→Fin n) := by
  classical
  exact Finset.univ.filter Function.Injective

def total (ω:Fin n→ℝ):ℝ:=∑ j,ω j

theorem weight_sum_le {m n:ℕ} (ω:Fin n→ℝ) (hω:∀ j,0≤ω j) :
    ∑ f∈chosen m n,∏ i,ω (f i) ≤ total ω^m := by
  classical
  calc
    _≤∑ f:Fin m→Fin n,∏ i,ω (f i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro f _ _
      exact Finset.prod_nonneg fun i _=>hω _
    _=∏ i:Fin m,∑ j,ω j := (Fintype.prod_sum (fun (_:Fin m) j=>ω j)).symm
    _=_:=by simp [total]

theorem chosen_energy_le {m n:ℕ} (ω:Fin n→ℝ) (hω:∀ j,0≤ω j)
    (f:Fin m→Fin n) (hf:f∈chosen m n) :
    ∑ i,ω (f i)≤total ω := by
  classical
  have hi:Function.Injective f:=by simpa [chosen] using hf
  rw [←Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _=>hω j

/-- The exponential weights of annihilated particles are paid from the
total energy only once. -/
theorem weighted_selected_sum {m n:ℕ} (ω:Fin n→ℝ) (hω:∀ j,0≤ω j)
    (β:ℝ) (hβ:0≤β) :
    ∑ f∈chosen m n,(∏ i,ω (f i))*Real.exp (β*(∑ i,ω (f i))) ≤
      (total ω)^m*Real.exp (β*total ω) := by
  calc
    _≤∑ f∈chosen m n, (∏ i,ω (f i))*Real.exp (β*total ω) := by
      refine Finset.sum_le_sum fun f hf=>?_
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _=>hω _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (chosen_energy_le ω hω f hf) hβ)
    _=(∑ f∈chosen m n,∏ i,ω (f i))*Real.exp (β*total ω) := by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (weight_sum_le ω hω) (Real.exp_pos _).le

/-- Two heat factors, even in a massless particle space, leave a
particle-rank-independent bound m! / β^m. -/
theorem heat_energy_bound {m n:ℕ} (ω:Fin n→ℝ) (hω:∀ j,0≤ω j)
    (β:ℝ) (hβ:0<β) :
    Real.exp (-2*β*total ω) *
      (∑ f∈chosen m n,(∏ i,ω (f i))*Real.exp (β*(∑ i,ω (f i)))) ≤
      (m.factorial:ℝ)/β^m := by
  have hH:0≤total ω:=Finset.sum_nonneg (fun j _=>hω j)
  have le1:=mul_le_mul_of_nonneg_left (weighted_selected_sum (m:=m) ω hω β hβ.le)
    (Real.exp_pos (-2*β*total ω)).le
  have eq : Real.exp (-2*β*total ω)*((total ω)^m*Real.exp (β*total ω)) =
      (total ω)^m*Real.exp (-β*total ω) := by
    calc
      _=(total ω)^m*(Real.exp (-2*β*total ω)*Real.exp (β*total ω)) := by ring
      _=_:=by rw [←Real.exp_add]; congr 2; ring
  rw [eq] at le1
  have hs := Real.pow_div_factorial_le_exp (β*total ω) (mul_nonneg hβ.le hH) m
  have hf:0<(m.factorial:ℝ):=by positivity
  have ht : (β*total ω)^m≤Real.exp (β*total ω)*(m.factorial:ℝ) := (div_le_iff₀ hf).1 hs
  have hv:=mul_le_mul_of_nonneg_right ht (Real.exp_pos (-β*total ω)).le
  rw [show Real.exp (β*total ω)*(m.factorial:ℝ)*Real.exp (-β*total ω)=(m.factorial:ℝ) by
    calc
      _=(m.factorial:ℝ)*(Real.exp (β*total ω)*Real.exp (-β*total ω)) := by ring
      _=_:=by rw [←Real.exp_add,show β*total ω + -β*total ω=0 by ring,Real.exp_zero,mul_one]] at hv
  apply le1.trans
  apply (le_div_iff₀ (pow_pos hβ _)).2
  rw [mul_pow] at hv
  convert hv using 1 <;> ring

#print axioms FreeEnergyChoicesLite.weight_sum_le
#print axioms FreeEnergyChoicesLite.chosen_energy_le
#print axioms FreeEnergyChoicesLite.weighted_selected_sum
#print axioms FreeEnergyChoicesLite.heat_energy_bound
end
end FreeEnergyChoicesLite
