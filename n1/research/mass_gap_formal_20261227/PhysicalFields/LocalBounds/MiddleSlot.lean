import LocalBounds.DiagonalTurn
import LocalBounds.SlotHigh
/-! Recover the half-weight and oddness of a middle component
from covariance only on the pure powers of the original field. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {n k : ℕ} {L : slotArray n →ₗ[ℂ] V}

def Compose.rapiditySlots (n : ℕ) (t : ℝ) : slotArray n →ₗ[ℂ] slotArray n where
  toFun x i := (Real.exp (t/2) : ℂ)^(n-i.2.val) * (Real.exp (-(t/2)) : ℂ)^i.2.val * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' r x := by funext i; simp; ring

def Compose.middleDotted (k : ℕ) : slotArray (2*k+3) :=
  Pi.single (0,⟨k+1,by omega⟩) 1

theorem Compose.diagonal_dotted (t : ℝ) (z : Z) :
    dottedImage (diagonalRapidity t) z =
      ((Real.exp (t/2) : ℂ) * z.1,(Real.exp (-(t/2)) : ℂ) * z.2) := by
  simp [diagonalRapidity,dottedImage,pullSpinor,spinTranspose,spinorProduct,Complex.star_def,
    -Complex.ofReal_exp]

theorem Compose.rapidity_tensor (h : slotTensor A L) (t : ℝ) (x : slotArray n) :
    A (diagonalRapidity t) (L x) = L (rapiditySlots n t x) := by
  have eq := slot_power_span n Set.univ isOpen_univ Set.univ_nonempty
    (((A (diagonalRapidity t)).toLinearMap.comp L) - L.comp (rapiditySlots n t))
    ⊥
  simp only [Submodule.mem_bot,LinearMap.sub_apply,LinearMap.comp_apply,sub_eq_zero,
    LinearEquiv.coe_coe] at eq
  refine eq ?_ x
  intro c _
  rw [h,diagonal_dotted]
  congr 1
  funext i
  simp only [slotPower,rapiditySlots,LinearMap.coe_mk,AddHom.coe_mk,mul_pow]
  ring

theorem Compose.odd_tensor (h : slotTensor A L) (hn : Odd n) (x : slotArray n) :
    A spinCenter (L x) = -L x := by
  have eq := slot_power_span n Set.univ isOpen_univ Set.univ_nonempty
    (((A spinCenter).toLinearMap.comp L) + L) ⊥
  simp only [Submodule.mem_bot,LinearMap.add_apply,LinearMap.comp_apply,add_eq_zero_iff_eq_neg,
    LinearEquiv.coe_coe] at eq
  exact eq (fun _ _ => slot_power_central h hn _) x

theorem Compose.rapidity_middle (k : ℕ) (t : ℝ) :
    rapiditySlots (2*k+3) t (middleDotted k) =
      (Real.exp (t/2) : ℂ) • middleDotted k := by
  funext i
  by_cases e : i = (0,⟨k+1,by omega⟩)
  · subst i
    have h : (Real.exp (t/2) : ℂ) * (Real.exp (-(t/2)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
    simp only [rapiditySlots,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
    rw [show 2*k+3-(k+1) = k+1+1 by omega,pow_succ',mul_assoc _ (_ ^ _) (_ ^ _),
      ← mul_pow,h,one_pow,mul_one]
  simp [rapiditySlots,middleDotted,Pi.single_apply,e]

theorem Compose.middle_weight {J : slotArray (2*k+3) →ₗ[ℂ] V}
    (h : slotTensor A J) (t : ℝ) :
    A (diagonalRapidity t) (J (middleDotted k)) = (Real.exp (t/2):ℂ) • J (middleDotted k) := by
  rw [rapidity_tensor h,rapidity_middle,map_smul]

#print axioms XuGap.Compose.diagonal_dotted
#print axioms XuGap.Compose.rapidity_tensor
#print axioms XuGap.Compose.odd_tensor
#print axioms XuGap.Compose.rapidity_middle
#print axioms XuGap.Compose.middle_weight
end XuGap
