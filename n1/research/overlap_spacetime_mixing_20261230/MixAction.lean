import MixBoost
import MixPauli
import MixExpand
import GoT.Lib.Lorentz

/-!
# Exact displacement, including the plane of the quadratic correction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

open Complex Matrix

theorem mat_herm (j : Fin 3) (t : ℝ) : (mat j t)ᴴ = mat j t := by
  have e : (pauli j.succ)ᴴ = pauli j.succ := by
    fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [pauli]
  simp [mat,conjTranspose_smul,e]

theorem boost_action (j : Fin 3) (t : ℝ) (x : E4) :
    lorentz (boost j t) x - x =
      (2 * root t * t) • mix j x + (2 * t^2) • plane j x := by
  rw [sub_eq_iff_eq_add', ← add_assoc]
  apply Lorentz.mink_inj
  rw [mink_lorentz,linear_mink]
  have b : (boost j t).1 = mat j t := rfl
  have e : (root t : ℂ) ^ 2 = 1+(t:ℂ)^2 := by exact_mod_cast root_sq t
  rw [b,mat_herm,mat,expand _ _ _ _ e,anticommutator,quadratic,
    smul_smul,smul_smul]
  push_cast
  rw [mul_comm _ (2 : ℂ),mul_assoc,mul_comm ((t:ℂ)^2)]

#print axioms SpacetimeMixing.mat_herm
#print axioms SpacetimeMixing.boost_action
end SpacetimeMixing
