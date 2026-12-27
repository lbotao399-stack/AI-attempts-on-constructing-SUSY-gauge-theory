import XuGap.HookSplit

/-!
# Lorentzian Hodge star in the two Weyl slots and Xu's relative coefficient
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def hookCoeff (κ : ℝ) (l : ℂ) := 3 / (4 * Complex.I * κ * l)

theorem hookCoeff_real (κ : ℝ) {l : ℂ} (hl : l = Complex.I ∨ l = -Complex.I) :
    conj (hookCoeff κ l) = hookCoeff κ l := by
  rcases hl with rfl | rfl <;> simp [hookCoeff,map_ofNat]

theorem hookCoeff_scale {κ : ℝ} (hk : κ ≠ 0) {l : ℂ}
    (hl : l = Complex.I ∨ l = -Complex.I) :
    2 * Complex.I * κ * hookCoeff κ l * l = 3/2 := by
  have h : l ≠ 0 := hl.elim (fun e => e.symm ▸ Complex.I_ne_zero)
    (fun e => e.symm ▸ neg_ne_zero.mpr Complex.I_ne_zero)
  have k := Complex.ofReal_ne_zero.mpr hk
  unfold hookCoeff
  field_simp
  ring

theorem hookCoeff_both {κ : ℝ} (hk : κ ≠ 0) {l : ℂ}
    (hl : l = Complex.I ∨ l = -Complex.I) :
    2 * κ * hookCoeff κ l * l = -(3/2) * Complex.I ∧
    2 * κ * hookCoeff κ l * (-l) = -(3/2) * (-Complex.I) := by
  have h := hookCoeff_scale hk hl
  constructor
  · apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination h + (3/2:ℂ) * Complex.I_mul_I
  · apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -h - (3/2:ℂ) * Complex.I_mul_I

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- On the skew pair the dotted swap is +1 on the symmetric dotted
component and -1 on the symmetric undotted component. -/
def hookStar (l : ℂ) (B : Tensor3 Y) : Tensor3 Y :=
  fun x y z => l • B (x.1,y.2) (y.1,x.2) z

def hookExterior (U : Tensor3 Y) : Tensor3 Y :=
  fun x y z => U z x y - U z y x

/-- The input T is the first derivative of stress, U the ordered
second derivative of the axial vector. -/
def hookRaw (T U : Tensor3 Y) (c l : ℂ) : Tensor3 Y :=
  fun x y z => T x y z + c • hookStar l (hookExterior U) x y z

theorem hookStar_square (B : Tensor3 Y) {l : ℂ}
    (hl : l = Complex.I ∨ l = -Complex.I) : hookStar l (hookStar l B) = -B := by
  funext x y z
  rcases hl with rfl | rfl <;> simp [hookStar,smul_smul]

theorem hookRaw_flip (T U : Tensor3 Y) (c l : ℂ) :
    hookFlip (hookRaw T U c l) = hookRaw (hookFlip T) (hookFlip U) c (-l) := by
  funext x y z
  simp only [hookFlip,hookRaw,hookExterior,hookStar,Prod.swap_prod_mk,Prod.fst_swap,Prod.snd_swap]
  module

theorem hookStar_part (U : Tensor3 Y) (l : ℂ) (b : Fin 2) :
    hookPart (hookStar l (hookExterior U)) b = l • hookPart (hookExterior U) b := by
  funext i j k
  simp only [hookPart,hookStar,hookExterior,Pi.smul_apply]
  module

theorem hookRaw_part (T U : Tensor3 Y) (c l : ℂ) (b : Fin 2) :
    hookPart (hookRaw T U c l) b =
      hookPart T b + (c*l) • hookPart (hookExterior U) b := by
  funext i j k
  simp only [hookPart,hookRaw,hookStar,hookExterior,Pi.smul_apply,Pi.add_apply]
  module

#print axioms XuGap.hookCoeff_real
#print axioms XuGap.hookCoeff_scale
#print axioms XuGap.hookCoeff_both
#print axioms XuGap.hookStar_square
#print axioms XuGap.hookRaw_flip
#print axioms XuGap.hookStar_part
#print axioms XuGap.hookRaw_part

end XuGap
