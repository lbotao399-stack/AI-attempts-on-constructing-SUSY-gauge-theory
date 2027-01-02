import WindowJets.Exponential
import OriginalActualResolventExponential851
import OriginalActualSelectedCovarianceDerived851

/-! Apply the optimized spectral and path split to the very same signed entry of any principal compression, uniformly in the nonnegative shift. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}

def exponent (ρ m M P : ℝ) := splitRate ρ (1+P/M) ((M-m)/M)
def prefactor (ρ m M P : ℝ) := splitConstant ρ (1+P/M) ((M-m)/M)

structure Spectral (d : G → G → ℝ) (ρ m M P : ℝ) : Prop where
  geometry : Geometry d
  positive : 0 < ρ
  gap : 0 < m
  high : m < M
  size : 0 ≤ P

omit [Fintype G] [DecidableEq G] in
theorem Spectral.constants (s : Spectral d ρ m M P) :
    0 < exponent ρ m M P ∧ 0 ≤ prefactor ρ m M P := by
  have a := s.gap.trans s.high
  have b : 1 ≤ 1+P/M := le_add_of_nonneg_right (div_nonneg s.size a.le)
  have c : 0 < (M-m)/M := div_pos (sub_pos.mpr s.high) a
  have l : (M-m)/M < 1 := (div_lt_iff₀ a).mpr (by linarith [s.gap])
  refine ⟨actualSplitRatePositive ρ _ _ s.positive b c l,?_⟩
  have h := Real.log_nonneg b
  have u := s.positive
  have v := zero_lt_one.trans_le b
  have w := sub_pos.mpr l
  unfold prefactor splitConstant splitAlpha
  positivity

variable (s : Spectral d ρ m M P)
    (lower : (A-m•(1 : Matrix G G ℝ)).PosSemidef)
    (upper : (M•(1 : Matrix G G ℝ)-A).PosSemidef)
    (row : ∀ i, ∑ j, weightAbs d ρ A i j ≤ P)

include s lower upper row in
theorem spectral (e : I ↪ G) {v : ℝ} (hv : 0 ≤ v) (i j : I) :
    ‖((actualWindow A e + v • (1 : Matrix I I ℝ))⁻¹) i j‖ ≤
      decay d (exponent ρ m M P) ((M+v)⁻¹*prefactor ρ m M P) (e i) (e j) := by
  letI : Nonempty I := ⟨i⟩
  have f := actualPrincipalBounds A e _ _ lower upper
  have g := s.geometry
  rw [Real.norm_eq_abs]
  exact actualResolventUniformExp _ m M v s.gap s.high hv f.1 f.2 (fun a b => d (e a) (e b))
    ρ P s.positive s.size (fun _ => g.diag _) (fun _ _ => g.nn _ _)
    (fun _ _ _ => g.tri _ _ _) (fun a =>
      (restrict_sum e (weightAbs d ρ A (e a)) (weightAbsNonneg _ _ _ _)).trans (row _)) i j

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.exponent
#print axioms XuGap.WindowJets.prefactor
#print axioms XuGap.WindowJets.Spectral
#print axioms XuGap.WindowJets.Spectral.constants
#print axioms XuGap.WindowJets.spectral
