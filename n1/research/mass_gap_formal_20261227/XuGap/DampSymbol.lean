import XuGap.RestoreKernel
import XuGap.SpectralCells

/-!
# Applying inverse energy weights uniformly on the physical Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}

def dampSymbol (m : ℕ) (p : FourMomentum) : ℂ :=
  ↑((1 + max p.1 0) ^ m : ℝ)⁻¹

theorem dampSymbol_cost (p : FourMomentum) (m : ℕ) (h : b ≤ p.1) (hb : 0 ≤ b) :
    ‖dampSymbol m p‖ ≤ ((1+b)^m)⁻¹ := by
  rw [dampSymbol,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (h.trans (le_max_left _ _))) _)

theorem dampSymbol_unit (p : FourMomentum) (m : ℕ) : ‖dampSymbol m p‖ ≤ 1 := by
  rw [dampSymbol,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (le_max_right _ _)))

theorem dampSymbol_bounded (m : ℕ) : BoundedSymbol (dampSymbol m) := by
  refine ⟨?_,1,fun p => dampSymbol_unit p m⟩
  unfold dampSymbol
  fun_prop

def JointSpectrum.damp (m : ℕ) := S.read (dampSymbol m)

theorem JointSpectrum.damp_zero : S.damp 0 = 1 := by
  have h : dampSymbol 0 = fun _ => 1 := by funext; simp [dampSymbol]
  rw [damp,h,S.one]

theorem JointSpectrum.damp_add (m n : ℕ) :
    S.damp (m+n) = S.damp m * S.damp n := by
  rw [damp,damp,damp,← S.mul (dampSymbol_bounded m) (dampSymbol_bounded n)]
  congr 1
  funext p
  simp only [dampSymbol,pow_add,mul_inv,Complex.ofReal_mul]

theorem JointSpectrum.damp_cost (m : ℕ) : ‖S.damp m‖ ≤ 1 :=
  S.cost (dampSymbol_bounded m) _ (fun p => dampSymbol_unit p m)

theorem JointSpectrum.damp_cut (m : ℕ) (c : ℝ) :
    Commute (S.damp m) (S.cut c) := S.cut_comm (dampSymbol_bounded m) c

#print axioms XuGap.dampSymbol_cost
#print axioms XuGap.dampSymbol_unit
#print axioms XuGap.dampSymbol_bounded
#print axioms XuGap.JointSpectrum.damp_zero
#print axioms XuGap.JointSpectrum.damp_add
#print axioms XuGap.JointSpectrum.damp_cost
#print axioms XuGap.JointSpectrum.damp_cut

end XuGap
