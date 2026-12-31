import SectorGap.BlockDimension
import SectorGap.WeightRoster
import SectorGap.QuarticCost

/-!
# The coefficient bound for the complete correction

A row of weight w contributing to an output of weight v incurs
exactly the power (v-w)/2. It cancels the difference between the
prescribed input and output exponents. The remaining matrix is finite
at each fixed weight and independent of the period and spacing.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
open SectorGap.LocalOrder.Quartic (exponent)
namespace SectorGap.LocalOrder.Wick

def entry (l u : List Factor) : ℂ := coeffL l (clean (build u))

theorem entry_cost {a : ℝ} (ha : 0 < a) (l u : List Factor) :
    ‖coeffL l (convertAt a (word u))‖ =
      a ^ (((wordWeight l : ℝ) - wordWeight u) / 2) * ‖entry l u‖ := by
  rw [convert_apply,scaleBy_coeff ha,scaleBy_word ha,map_smul,correct_word,map_smul,map_smul,
    smul_eq_mul, norm_mul,norm_mul,← mul_assoc]
  simp only [unit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ha _),
    ← Real.rpow_add ha,one_mul,neg_one_mul,← add_div,sub_eq_add_neg,entry]

theorem price {a : ℝ} (ha : 0 < a) (n : ℕ) (γ : List (Fin 4))
    (l u : List Factor) (ε : ℝ) :
    a ^ exponent ε n γ u * a ^ (((wordWeight l : ℝ) - wordWeight u) / 2) =
      a ^ exponent ε n γ l := by
  rw [← Real.rpow_add ha]
  congr 1
  unfold exponent
  ring

variable {tr : Trajectory} (R : Renormalization tr)

theorem converted_bound (n : ℕ) (V : Label) (hv : V ∈ Label.dim n)
    (γ : List (Fin 4)) (l : List Factor) (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, ∀ i N, ‖coeffL l (convertAt (tr.a N) (R.ren i N V γ))‖ ≤
      D * tr.a N ^ exponent ε n γ l := by
  choose C h using fun u => R.ren_bound n V hv γ u ε he
  refine ⟨∑ u ∈ roster (n - 2*γ.length), C u * ‖entry l u‖,fun i N => ?_⟩
  have e := expand_raw (P := R.ren i N V γ) (k := n - 2*γ.length) (R.ren_dim i N n V hv γ).1
  rw [e,map_sum,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [map_smul,map_smul,smul_eq_mul,norm_mul,entry_cost (tr.a_pos N)]
  refine (mul_le_mul_of_nonneg_right (h u i N)
    (mul_nonneg (Real.rpow_nonneg (tr.a_pos N).le _) (norm_nonneg _))).trans ?_
  rw [← price (tr.a_pos N) n γ l u ε]
  unfold exponent
  exact le_of_eq (by ring)

def transform : Renormalization tr where
  ren i N := (Finsupp.mapRange.linearMap (convertAt (tr.a N))).comp (R.ren i N)
  ren_dim i N n V h γ := convert_dim (tr.a_pos N) (R.ren_dim i N n V h γ)
  ren_bound n V h γ l ε he := converted_bound R n V h γ l ε he

theorem coefficients (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (transform R).ren i N V γ = convertAt (tr.a N) (R.ren i N V γ) := rfl

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.entry_cost
#print axioms SectorGap.LocalOrder.Wick.price
#print axioms SectorGap.LocalOrder.Wick.converted_bound
#print axioms SectorGap.LocalOrder.Wick.coefficients
