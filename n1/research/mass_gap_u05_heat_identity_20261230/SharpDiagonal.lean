import ThermalWords.MeanGram

/-! A single phase rotation bounds every entry by the arithmetic mean of its diagonal entries. -/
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

theorem opposite_phase (w : ℂ) :
    ∃ z : ℂ, z * w = - (‖w‖ : ℂ) ∧ conj z * z = 1 := by
  by_cases h : w = 0
  · exact ⟨1,by simp [h]⟩
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  refine ⟨- (conj w / (‖w‖ : ℂ)),?_,?_⟩
  · rw [neg_mul,div_mul_eq_mul_div,Complex.conj_mul']
    field_simp
    exact sq _
  · rw [map_neg,neg_mul_neg,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal,
      div_mul_div_comm,Complex.mul_conj',sq,div_self (mul_ne_zero hn hn)]

theorem sharp_diagonal {I : Type} [Fintype I] {M : I → I → ℂ} (h : Gram M)
    (b : ∀ i, (M i i).re ≤ B) (x y : I) : ‖M x y‖ ≤ B := by
  obtain ⟨z,hz,h1⟩ := opposite_phase (M x y)
  have c := h.cost x y z
  have e : M y x = conj (M x y) := (gram_hermitian h y x).symm
  rw [h1,one_mul,e,← map_mul,hz,map_neg,Complex.conj_ofReal] at c
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re] at c
  linarith [b x,b y]

#print axioms ThermalWords.opposite_phase
#print axioms ThermalWords.sharp_diagonal

end ThermalWords
end
