import MassLift.Assemble
import Mathlib.Analysis.PSeries

/-! A summable product weight on the four-dimensional family of translated cuts. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open MassLift
def factor (z : ℤ) := 1 / (1+|(z:ℝ)|)^2

def loadAt (i : Fin 4 → ℤ) := ∏ j, (1+|(i j:ℝ)|)^2

theorem factor_pos (z : ℤ) : 0 < factor z := by unfold factor;positivity

theorem load_pos (i : Fin 4 → ℤ) : 0 < loadAt i :=
  Finset.prod_pos fun _ _ => by positivity

theorem factor_sum : Summable factor := by
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  refine Summable.of_nonneg_of_le (fun j => (factor_pos j).le) ?_
    (((hasSum_ite_eq (0:ℤ) (1:ℝ)).summable).add h)
  intro n
  by_cases z : n = 0
  · simp [z,factor]
  simp only [if_neg z,zero_add,factor]
  have e : (n:ℝ) ≠ 0 := by exact_mod_cast z
  exact one_div_le_one_div_of_le (sq_pos_of_ne_zero e)
    (by nlinarith [sq_abs (n:ℝ),abs_nonneg (n:ℝ)])

def factorTotal : ℝ := ∑' z, factor z

theorem factorTotal_pos : 0 < factorTotal :=
  (factor_pos 0).trans_le (factor_sum.le_tsum 0 (fun j _ => (factor_pos j).le))

theorem line_sum (M : ℕ) :
    (∑ n ∈ Finset.range (2*M), factor (n-M)) ≤ factorTotal := by
  have inj : Function.Injective (fun n : ℕ => (n:ℤ)-M) := fun a b e => by
    change (a:ℤ)-M = (b:ℤ)-M at e
    omega
  rw [← Finset.sum_image inj.injOn]
  exact factor_sum.sum_le_tsum _ fun j _ => (factor_pos j).le

theorem all_tiles (M : ℕ) : (∑ n ∈ tiles M, 1 / loadAt (offset M n)) ≤ factorTotal^4 := by
  let u := fun (_ : Fin 4) (n : ℕ) => factor (n-M)
  have e (n : Fin 4 → ℕ) : 1 / loadAt (offset M n) = ∏ j, u j (n j) := by
    simp only [u,factor,offset,loadAt,one_div,Finset.prod_inv_distrib]
  simp_rw [e]
  unfold tiles
  rw [← Finset.prod_univ_sum _ u]
  exact (Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun n _ => (factor_pos _).le)
    (fun _ _ => line_sum M)).trans_eq (by simp)

#print axioms StripBound.factor
#print axioms StripBound.loadAt
#print axioms StripBound.factor_pos
#print axioms StripBound.load_pos
#print axioms StripBound.factor_sum
#print axioms StripBound.factorTotal
#print axioms StripBound.factorTotal_pos
#print axioms StripBound.line_sum
#print axioms StripBound.all_tiles

end StripBound
end
