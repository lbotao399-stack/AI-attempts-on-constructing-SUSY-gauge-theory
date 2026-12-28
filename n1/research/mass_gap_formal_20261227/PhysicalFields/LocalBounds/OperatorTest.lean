import LocalBounds.RayDerivative
import LocalBounds.SiteOrbit

/-!
# The transfer test as a bounded map on the ambient operator space

This version takes one already compressed whole word as input. Thus
the Banach space of angular or ray limits can be exactly B(H), and no
uniform norm on the algebra of unbounded fields is required.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

def Compose.operatorOrbit (m : Motion s) : Orbit (Op H) (Op H) :=
  blocks m.tr (fun _ => LinearMap.id)

def Compose.operatorTest (m : Motion s) (e : ℝ) (f : CompactTransfer) : Op H →L[ℂ] Op H :=
  let g := inverseKernel f.test
  ((operatorOrbit m).read e f).mkContinuous (∫ x, ‖g x‖) (by
    intro X
    change ‖offsetRead ((operatorOrbit m).raw e X) 0 f‖ ≤ _
    unfold offsetRead
    have hi : Integrable (fun x => ‖g x‖ * ‖X‖) volume := g.integrable.norm.mul_const _
    refine (norm_integral_le_of_norm_le hi ?_).trans_eq (integral_mul_const _ _)
    filter_upwards with x
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((m.tr e).bound X _) (norm_nonneg _))

theorem Compose.tested_block (m : Motion s) (e : ℝ) (f : CompactTransfer) (X : Op H) :
    operatorTest m e f X = (operatorOrbit m).read e f X := rfl

theorem Compose.word_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (W : E →ₗ[ℂ] Ops D)
    (weak : ∀ v w : D, Continuous fun x => ⟪(v:H),((W x).act w:H)⟫_ℂ)
    (he : 0 < e) (f : CompactTransfer) (z : E) :
    testedWord m W weak e f z = operatorTest m e f (s.compress he.le (W z)) := by
  change operatorTest m e f (wordBlock s W e z) = _
  rw [wordBlock,dif_pos he]
  rfl

theorem Compose.tested_bracket (m : Motion s) (e : ℝ) (f : CompactTransfer)
    (R : Op H) (comm : ∀ x, Commute ((m.tr e).L x) R ∧ Commute ((m.tr e).R x) R) (X : Op H) :
    operatorTest m e f (R * X - X * R) =
      R * operatorTest m e f X - operatorTest m e f X * R := by
  let B := onBrackets (fun _ : Unit => R) (fun _ => 1)
  have b (Y : Op H) : B Y = R * Y - Y * R := by
    change ∑ _i : Unit, (1:ℂ) • (R * Y - Y * R) = _
    simp
  have eq (x : Spacetime) : (m.tr e).orbit (R * X - X * R) x = B ((m.tr e).orbit X x) := by
    rw [b,Translations.orbit,Translations.orbit,mul_sub,sub_mul]
    obtain ⟨hl,hr⟩ := comm x
    rw [← mul_assoc _ R X,hl.eq,mul_assoc R, mul_assoc R]
    simp only [mul_assoc,hr.eq]
  rw [tested_block,tested_block,← b ((operatorOrbit m).read e f X),← post_read B (operatorOrbit m)]
  change offsetRead _ _ _ = offsetRead _ _ _
  unfold offsetRead
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun y => inverseKernel f.test x • y) (eq _)

theorem Compose.tested_partial (g : Generators m) (he : 0 < e)
    (z : Z) (f : CompactTransfer) (X : Op H) :
    partialSum g he.le (rayWeights z) (operatorTest m e f X) =
      operatorTest m e (diff f (bar z) z) X :=
  read_derivative g he (fun _ => LinearMap.id) z f X

#print axioms XuGap.Compose.tested_block
#print axioms XuGap.Compose.word_test
#print axioms XuGap.Compose.tested_bracket
#print axioms XuGap.Compose.tested_partial
end XuGap
