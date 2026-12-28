import LocalBounds.ComplexLab
import LocalBounds.FieldBoost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Rotation through two pi in a Euclidean boost plane is the
central spin involution. Both dotted and undotted entries acquire
the same minus sign. This statement concerns local tensor orbits. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

def Compose.imagAngle (t : ℝ) : ℂ := Complex.I * t

theorem Compose.angle_half :
    Complex.exp (imagAngle (2*Real.pi) * (1/2 : ℂ)) = -1 := by
  rw [show imagAngle (2*Real.pi) * (1/2 : ℂ) = Real.pi * Complex.I by
    simp only [imagAngle,Complex.ofReal_mul,Complex.ofReal_ofNat]; ring,
    Complex.exp_pi_mul_I]

theorem Compose.angle_entry (i : entryIndex) :
    Complex.exp (imagAngle (2*Real.pi) * slotGrade i) * slotEntry 1 i =
      slotEntry spinCenter i := by
  have e : Complex.exp (imagAngle (2*Real.pi) * slotGrade i) = -1 := by
    unfold slotGrade
    split
    · simpa using angle_half
    · rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg]
      simpa using congrArg Inv.inv angle_half
  rw [e,neg_one_mul]
  rcases i with ⟨p,k,l⟩
  cases p <;> simp [slotEntry,spinCenter]

theorem Compose.angle_product (w : List entryIndex) :
    Complex.exp (imagAngle (2*Real.pi) * ((w.map slotGrade).sum:ℝ)) * entryProduct 1 w =
      entryProduct spinCenter w := by
  induction w with
  | nil => simp [entryProduct]
  | cons i w ih =>
    rw [show entryProduct 1 (i::w) = slotEntry 1 i * entryProduct 1 w from rfl,
      show entryProduct spinCenter (i::w) =
        slotEntry spinCenter i * entryProduct spinCenter w from rfl,
      List.map_cons,List.sum_cons,Complex.ofReal_add,mul_add,Complex.exp_add,
      mul_mul_mul_comm,angle_entry,ih]

theorem Compose.complex_lab_center (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (x : V) : complexLab poly hz (imagAngle (2*Real.pi)) x = A spinCenter x := by
  let r := (spinTurn z (axis_companion hz)).val
  let y := (A r).symm x
  obtain ⟨n,w,a,e⟩ := poly y
  let F (u : ℂ) := ∑ i, Complex.exp (u * (((w i).map slotGrade).sum:ℝ)) •
    (entryProduct 1 (w i) • a i)
  have en : entireFields F := entire_sum Finset.univ
    (fun i u => Complex.exp (u * (((w i).map slotGrade).sum:ℝ)) •
      (entryProduct 1 (w i) • a i))
    (fun i => entire_mul (entire_exponent _) (entire_const _))
  have hd (t : ℝ) : complexLab poly hz t x = A r (F t) := by
    rw [complex_lab_real]
    have d : labBoost z t * r = r * diagonalRapidity t := diagonal_turn hz t
    have ex : A r y = x := LinearEquiv.apply_symm_apply _ _
    conv_lhs => rw [← ex,← LinearEquiv.mul_apply,← map_mul,d,map_mul,LinearEquiv.mul_apply,e]
    apply congrArg (A r)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [product_diagonal,mul_smul,Complex.ofReal_exp,Complex.ofReal_mul]
  have period : F (imagAngle (2*Real.pi)) = A spinCenter y := by
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul,angle_product]
  rw [entire_unique (complex_lab_entire poly hz x) (entire_map (A r).toLinearMap en)
    hd,LinearEquiv.coe_coe,period,← LinearEquiv.mul_apply,← map_mul,center_commute,
    map_mul,LinearEquiv.mul_apply]
  exact congrArg (A spinCenter) (LinearEquiv.apply_symm_apply _ _)

#print axioms XuGap.Compose.angle_half
#print axioms XuGap.Compose.angle_entry
#print axioms XuGap.Compose.angle_product
#print axioms XuGap.Compose.complex_lab_center
end XuGap
