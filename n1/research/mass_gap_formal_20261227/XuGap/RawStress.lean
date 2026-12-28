import XuGap.PhysicalLower
import XuGap.CartesianSlots

/-!
# Both Weyl phase conventions give the same real coefficient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable (U : SpinStress V) {κ : ℝ} {l : ℂ}

def realStarCoeff (κ : ℝ) := -(3 / (4 * κ))

theorem starCoeff_pos_phase (κ : ℝ) :
    hookCoeff κ Complex.I = (realStarCoeff κ : ℂ) := by
  have h : 4 * Complex.I * (κ:ℂ) * Complex.I = -(4 * (κ:ℂ)) := by
    rw [mul_right_comm (4:ℂ) Complex.I, mul_assoc,Complex.I_mul_I]
    ring
  simp [hookCoeff,h,realStarCoeff,div_neg_eq_neg_div]

theorem starCoeff_normalize (κ : ℝ) (hl : l = Complex.I ∨ l = -Complex.I)
    (A : Tensor3 V) :
    hookCoeff κ l • hookStar l A =
      (realStarCoeff κ:ℂ) • hookStar Complex.I A := by
  rcases hl with rfl | rfl
  · rw [starCoeff_pos_phase]
  have h : hookCoeff κ (-Complex.I) = -hookCoeff κ Complex.I := by
    simp [hookCoeff,div_neg_eq_neg_div]
  have e : hookStar (-Complex.I) A = -hookStar Complex.I A := by
    funext a b c
    simp only [hookStar,neg_smul,Pi.neg_apply]
  rw [h,e,neg_smul,smul_neg,neg_neg,starCoeff_pos_phase]

theorem PointMultiplet.raw_split (F : PointMultiplet Z.fields.susy V τ) (κ : ℝ)
    (hl : l = Complex.I ∨ l = -Complex.I) :
    F.rawTensor U κ l = F.rightHook.stress U +
      (realStarCoeff κ:ℂ) • hookStar Complex.I (hookExterior F.rightHook.axial) := by
  rw [← starCoeff_normalize κ hl]
  rfl

theorem PointMultiplet.raw_cartesian (F : PointMultiplet Z.fields.susy V τ) (κ : ℝ)
    (hl : l = Complex.I ∨ l = -Complex.I) (i j k : HookIdx) :
    cartesian (F.rawTensor U κ l) i j k =
      F.axisEnd i (readTwo U j k) + (realStarCoeff κ:ℂ) • F.axisEnd k (F.lowerStar i j) := by
  change cartesianLinear i j k _ = _
  rw [F.raw_split U κ hl,map_add,map_smul]
  exact congrArg₂ (· + ·) (F.stress_lower U i j k)
    (congrArg ((realStarCoeff κ:ℂ) • ·) (F.star_lower i j k))

#print axioms XuGap.starCoeff_pos_phase
#print axioms XuGap.starCoeff_normalize
#print axioms XuGap.PointMultiplet.raw_split
#print axioms XuGap.PointMultiplet.raw_cartesian

end XuGap
