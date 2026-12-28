import XuGap.OrbitPower
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Fixed-test powers for a finite tuple of observations

Neither the exponent nor the range of radii has to be specified in common.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open TopologicalSpace
open scoped Uniformity
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    {n : ℕ}

theorem powerSet_mono (L : ℝ → E →L[ℂ] ℂ) {a b : ℕ} (h : a ≤ b) :
    powerSet L a ⊆ powerSet L b := by
  intro x hx t ht
  have hab : (a:ℝ) ≤ b := by exact_mod_cast h
  have hd : ((b:ℝ)+1)⁻¹ ≤ ((a:ℝ)+1)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  refine (hx t (hab.trans ht)).trans ?_
  exact mul_le_mul hab (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hd) ((Nat.cast_nonneg _).trans ht))) (Real.exp_pos _).le (Nat.cast_nonneg _)

variable (L : Fin n → ℝ → E →L[ℂ] ℂ)

def tupleReading (t : ℝ) : (Fin n → E) →L[ℂ] ℂ :=
  ∑ i, (L i t).comp (ContinuousLinearMap.proj i)

theorem tupleReading_apply (t : ℝ) (y : Fin n → E) :
    tupleReading L t y = ∑ i, L i t (y i) := by
  rw [tupleReading,ContinuousLinearMap.sum_apply]
  rfl

theorem TestPowers.tuple (h : ∀ i, TestPowers (L i)) : TestPowers (tupleReading L) := by
  intro y
  have h' (i : Fin n) : ∃ j, y i ∈ powerSet (L i) j :=
    mem_iUnion.mp (show y i ∈ ⋃ j, powerSet (L i) j by rw [powerSet_cover _ (h i)]; trivial)
  choose a ha using h'
  let b := Finset.univ.sup a
  refine ⟨n*(b:ℝ),((b:ℝ)+1)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (b:ℝ)] with t ht
  rw [tupleReading_apply]
  have hs (i : Fin n) : y i ∈ powerSet (L i) b :=
    powerSet_mono _ (Finset.le_sup (f := a) (Finset.mem_univ i)) (ha i)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hs i t ht)).trans_eq ?_)
  simp [mul_assoc]

#print axioms XuGap.powerSet_mono
#print axioms XuGap.tupleReading_apply
#print axioms XuGap.TestPowers.tuple

end XuGap
