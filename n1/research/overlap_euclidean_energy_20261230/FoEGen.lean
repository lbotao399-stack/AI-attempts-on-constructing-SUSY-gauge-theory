import FoEClaim
import ConeMean
import GoT.Lib.Lorentz

/-!
# Recover the Lorentz pairing from the directional derivative of the translation orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

open SUSYCone GoT.Lorentz

theorem time_gen (v : T.U.smooth) :
    (⟪(v : T.H),(T.U.gen axis v : T.H)⟫_ℂ).im = mean T v 0 := by
  rw [mean_apply]
  simp [PoincareRep.P,axis,inner_smul_right]

theorem space_gen (v : T.U.smooth) (i : Fin 3) :
    (⟪(v : T.H),(T.U.gen (EuclideanSpace.single i.succ 1) v : T.H)⟫_ℂ).im =
      -mean T v i.succ := by
  rw [mean_apply]
  simp [PoincareRep.P,inner_smul_right]

theorem decompose (x : E4) :
    x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_four,EuclideanSpace.single_apply]

theorem pairing (v : T.U.smooth) (x : E4) :
    (⟪(v : T.H),(T.U.gen x v : T.H)⟫_ℂ).im = mdot x (mean T v) := by
  let L := fderiv ℝ (fun y => T.U.trans y v) 0
  have d : L x = ∑ i, x i • L (EuclideanSpace.single i 1) :=
    (congrArg L (decompose x)).trans (by rw [map_sum];simp)
  have h : (⟪(v : T.H),L (EuclideanSpace.single 0 1)⟫_ℂ).im = mean T v 0 := time_gen v
  have k (i : Fin 3) :
      (⟪(v : T.H),L (EuclideanSpace.single i.succ 1)⟫_ℂ).im = -mean T v i.succ :=
    space_gen v i
  change (⟪(v : T.H),L x⟫_ℂ).im = _
  rw [d,inner_sum,Complex.im_sum,Fin.sum_univ_succ,mdot]
  simp only [← Complex.coe_smul,inner_smul_right,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,h,k,
    mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

#print axioms EuclideanEnergy.time_gen
#print axioms EuclideanEnergy.space_gen
#print axioms EuclideanEnergy.decompose
#print axioms EuclideanEnergy.pairing
end EuclideanEnergy
