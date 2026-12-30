import RegularProduct
import RegularPairing

/-!
# The Fourier identity for a weak field paired with any compact amplitude
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
variable {p : EuclideanSpace ℝ (Fin 4)}

def weakCover (ε : ℝ) (u : Vec → Fiber) : Prop :=
  ∀ f : Vec → Fiber, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ x, ⟪u x,continuumDirac ε f x⟫_ℂ) = 0

theorem symbol_test (p : EuclideanSpace ℝ (Fin 4))
    (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun x => diracSymbol p (f x)) ∧
    HasCompactSupport (fun x => diracSymbol p (f x)) := by
  constructor
  · unfold diracSymbol
    exact ContDiff.sum fun i _ => regular_scale contDiff_const (smooth_spin_test i a b).1
  exact b.comp_left (g:=diracSymbol p) (by simp [diracSymbol])

theorem cover_symbol (hu : LocallyIntegrable u) (t : weakCover ε u)
    (p : EuclideanSpace ℝ (Fin 4)) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    coverRead u (continuumDirac ε f) p + (-2 * Real.pi * Complex.I) *
      coverRead u (fun x => diracSymbol p (f x)) p = 0 := by
  have v := t _ (regular_scale (regular_wave p) a) (b.smul_left (f:=diracWave p))
  obtain ⟨c,k⟩ := symbol_test p a b
  have m := wave_integrable hu p (regular_dirac ε a).continuous (dirac_compact ε a b)
  have n := wave_integrable hu p c.continuous k
  simp only [wave_dirac ε p a,inner_add_right,inner_smul_right] at v
  rw [integral_add m (n.const_mul _),integral_const_mul] at v
  exact v

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.symbol_test
#print axioms XuGap.MagneticGrid.cover_symbol
