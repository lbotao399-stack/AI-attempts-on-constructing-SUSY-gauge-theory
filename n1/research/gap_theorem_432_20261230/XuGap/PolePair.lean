import XuGap.SpinRay

/-!
# Two opposite poles valid at every nonzero transfer

Four choices of axis suffice. The fourth rules out the simultaneous
equalities of all three absolute spatial components with the time
component. No inverse of the invariant mass enters.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def poleRegion (z : ℂ) : Set Momentum :=
  {k | ⟪k,spinRay (spinLine z)⟫_ℝ ≠ 0 ∧ ⟪k,spinRay (spinOther z)⟫_ℝ ≠ 0}

theorem pole_open (z : ℂ) : IsOpen (poleRegion z) :=
  (isOpen_ne_fun (by fun_prop : Continuous fun k => ⟪k,spinRay (spinLine z)⟫_ℝ)
    continuous_const).inter
    (isOpen_ne_fun (by fun_prop : Continuous fun k => ⟪k,spinRay (spinOther z)⟫_ℝ)
      continuous_const)

theorem pole_exists {k : Momentum} (hk : k ≠ 0) :
    ∃ z : ℂ, k ∈ poleRegion z := by
  by_contra hn
  have h (z : ℂ) : ⟪k,nullChart z⟫_ℝ = 0 ∨ ⟪k,spinRay (spinOther z)⟫_ℝ = 0 := by
    by_contra! e
    exact hn ⟨z,by simpa only [poleRegion,Set.mem_setOf_eq,spinRay_line] using e⟩
  simp_rw [nullChart_pair,spinRay_other,Complex.normSq_apply] at h
  have A := h 0
  have B := h 1
  have C := h Complex.I
  have D := h 2
  norm_num at A B C D
  have h0 : k 0 = 0 := by
    rcases A with a|a <;> rcases B with b|b <;> rcases D with d|d <;> linarith
  apply hk
  ext i
  rw [PiLp.zero_apply]
  fin_cases i
  · exact h0
  · change k 1 = 0
    rcases B with b|b <;> linarith
  · change k 2 = 0
    rcases C with c|c <;> linarith
  · change k 3 = 0
    rcases A with a|a <;> linarith

def circleSpin (z a : ℂ) := spinLine z + a • spinOther z

theorem circleSpin_zero (z : ℂ) : circleSpin z 0 = spinLine z := by
  simp [circleSpin]

theorem spinRay_poles (z : ℂ) (k : Momentum) :
    ⟪k,spinRay (spinLine z)⟫_ℝ + ⟪k,spinRay (spinOther z)⟫_ℝ =
      2*(1+Complex.normSq z)*k 0 := by
  rw [spinRay_line,nullChart_pair,spinRay_other]
  ring

theorem spinRay_sum (z a : ℂ) (k : Momentum) :
    ⟪k,spinRay (circleSpin z a)⟫_ℝ + ⟪k,spinRay (circleSpin z (-a))⟫_ℝ =
    2*⟪k,spinRay (spinLine z)⟫_ℝ + 2*Complex.normSq a*⟪k,spinRay (spinOther z)⟫_ℝ := by
  apply Complex.ofReal_injective
  push_cast
  simp only [spinRay_pair,Complex.normSq_eq_conj_mul_self,spinSymbol,circleSpin,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply, starRingEnd_apply,
    star_add,star_mul,star_neg]
  ring

end XuGap
