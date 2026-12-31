import SeaMeasured.Gram

/-! One ordered centered source is enough for a real crossed entry of equal chirality. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable {n : ℕ} [NeZero n] {U : Config n} {β t σ : ℝ} (a : Active β U t)
include a

theorem mixed_adjoint {x y : Vec n} (p : Weyl x σ) (q : Weyl y σ) :
    ⟪x,act (star (center U t)) y⟫_ℂ = ⟪x,act (center U t) y⟫_ℂ := by
  have move (v : Vec n) : ⟪x,act chir v⟫_ℂ = ⟪act chir x,v⟫_ℂ := by
    rw [← adj_left,actual_chir_star]
  rw [center_chir a,apply_mul,apply_mul,move,p.2,q.2,map_smul,inner_smul_left,
    inner_smul_right,← mul_assoc]
  have e : (σ:ℂ)*(σ:ℂ) = 1 := by exact_mod_cast (by simpa [pow_two] using p.1 : σ*σ=1)
  simp [e]

theorem mixed_square {x y : Vec n} (p : Weyl x σ) (q : Weyl y σ) :
    ⟪x,act (center U t) y⟫_ℂ =
    (t:ℂ) * ⟪act (star (center U t)) x,act (star (center U t)) y⟫_ℂ := by
  have e := congrArg (fun A : Op n => ⟪x,act A y⟫_ℂ) (positive_square a)
  have add (A B : Op n) : act (A+B) y = act A y + act B y := by
    simp only [act,map_add,LinearMap.add_apply]
  dsimp only at e
  rw [add,inner_add_right,mixed_adjoint a p q,apply_smul,inner_smul_right,
    apply_mul,← adj_left (center U t) x (act _ y),← two_mul,mul_assoc] at e
  exact mul_left_cancel₀ two_ne_zero e

theorem mixed_line {f h : Row n} (p : Weyl (dual f) σ) (q : Weyl (dual h) σ) :
    (σ:ℂ) * line (center U t) f (spinRow h) =
    (t:ℂ) * ⟪act (star (center U t)) (dual f),act (star (center U t)) (dual h)⟫_ℂ := by
  rw [line_inner,right_spin,q.2,map_smul,inner_smul_right,← mul_assoc,← pow_two,
    show (σ:ℂ)^2 = 1 by exact_mod_cast p.1,one_mul]
  exact mixed_square a p q

#print axioms XuGap.SeaMeasured.mixed_adjoint
#print axioms XuGap.SeaMeasured.mixed_square
#print axioms XuGap.SeaMeasured.mixed_line

end XuGap.SeaMeasured
