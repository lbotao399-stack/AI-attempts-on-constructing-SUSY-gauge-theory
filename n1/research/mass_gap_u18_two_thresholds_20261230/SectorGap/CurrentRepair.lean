import ChargeCalibration.Gain

/-!
# Nonzero finite-cutoff Ward errors

Work with the seven rescaled readings. The two defects are one
linear and one sesquilinear contraction of the readings. Orthogonal
correction of these two disjoint groups of entries leaves the Z row
unchanged. No division by either component of the current is needed.
-/

noncomputable section
open ChargeCalibration
open scoped ComplexConjugate
namespace SectorGap.FiniteCell

def balance (w : Direction) (v : Readings) := w.σ * v.S + w.τ * v.T
def defect (p : Frame) (w : Direction) (v : Readings) (a : ℝ) :=
  flux w v - (a:ℂ) * v.Z / (gain p:ℂ)

def correct (w : Direction) (v : Readings) (d e : ℂ) : Readings :=
  ⟨v.S - conj w.σ * d,v.T - conj w.τ * d,v.Z,
    v.SS - w.σ * conj w.σ * e,v.ST - w.σ * conj w.τ * e,
    v.TS - w.τ * conj w.σ * e,v.TT - w.τ * conj w.τ * e⟩

variable (w : Direction) (v : Readings)

theorem unit : conj w.σ * w.σ + conj w.τ * w.τ = 1 := by
  rw [Complex.conj_mul',Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_add,w.unit,Complex.ofReal_one]

theorem conserve (e : ℂ) : Conserved w (correct w v (balance w v) e) := by
  simp only [Conserved,correct,balance]
  linear_combination -(w.σ * v.S + w.τ * v.T) * unit w

theorem flux_correct (d e : ℂ) :
    flux w (correct w v d e) = flux w v - e := by
  simp only [flux,correct]
  linear_combination -e * (conj w.σ * w.σ + conj w.τ * w.τ + 1) * unit w

theorem action (p : Frame) (a : ℝ) :
    FluxIdentity w (correct w v (balance w v) (defect p w v a)) a (gain p) := by
  rw [FluxIdentity,flux_correct,defect,sub_sub_cancel,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (gain_pos p).ne')]
  rfl

theorem bounded (d e : ℂ) :
    Compared (correct w v d e) v (max ‖d‖ ‖e‖) := by
  have s : ‖w.σ‖ ≤ 1 := by nlinarith [w.unit,sq_nonneg ‖w.τ‖]
  have t : ‖w.τ‖ ≤ 1 := by nlinarith [w.unit,sq_nonneg ‖w.σ‖]
  have l (x y : ℂ) (b : ‖y‖ ≤ 1) : ‖x - conj y * d - x‖ ≤ max ‖d‖ ‖e‖ := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (le_max_left _ _)
  have r (x y z : ℂ) (a : ‖y‖ ≤ 1) (b : ‖z‖ ≤ 1) :
      ‖x - y * conj z * e - x‖ ≤ max ‖d‖ ‖e‖ := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)).trans (le_max_right _ _)
  refine ⟨l _ _ s,l _ _ t,?_,r _ _ _ s s,r _ _ _ s t,r _ _ _ t s,r _ _ _ t t⟩
  simp only [correct,sub_self,norm_zero]
  exact (norm_nonneg _).trans (le_max_left _ _)

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.unit
#print axioms SectorGap.FiniteCell.conserve
#print axioms SectorGap.FiniteCell.flux_correct
#print axioms SectorGap.FiniteCell.action
#print axioms SectorGap.FiniteCell.bounded
