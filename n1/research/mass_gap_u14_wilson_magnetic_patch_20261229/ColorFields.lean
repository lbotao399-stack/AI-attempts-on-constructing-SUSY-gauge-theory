import WilsonPatch.ColorBlock

/-!
# Isometric action on the original fields and their quaternionic partner
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module Matrix
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config SU2 adjColor liftSpin
  chir polarity signCoeff slack advance spinJ gammaSpin)
open XuGap.ActualU1BlockShiftU01 (blockShift blockShift_mul blockShift_star
  blockShift_unitaryL blockShift_unitaryR)
open XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n m k : ℕ} {P Q : Submodule ℂ (Fields n)}


theorem color_real (g : Sites n) :
    XuGap.ActualNativeQuaternionicMatrix.jReal (spinAct n) (colorBlock g) := by
  have e : (colorBlock g).map star = colorBlock g := by
    ext i j
    by_cases a : j.1 = i.1 <;> by_cases b : i.2.1 = j.2.1 <;>
      simp [colorBlock,blockShift,fiberColor,adMatrix,Matrix.kronecker,
        Matrix.kroneckerMap,Matrix.one_apply,a,b]
  rw [XuGap.ActualNativeQuaternionicMatrix.jReal,e]
  exact color_spin g spinJ

theorem fields_identity (u : Fields n) : onFields 1 u = u := by
  apply (flatten n).injective
  rw [flatten_onFields,one_mulVec]

theorem color_inner (g : Sites n) (u v : Fields n) :
    ⟪onFields (colorBlock g) u, onFields (colorBlock g) v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [onFields_star,onFields_mul]
  change ⟪u,onFields (star (colorBlock g)*colorBlock g) v⟫_ℂ = _
  rw [color_left,fields_identity]

def recolor (g : Sites n) : Fields n →ₗᵢ[ℂ] Fields n where
  toLinearMap := onFields (colorBlock g)
  norm_map' u := by
    have a := color_inner g u u
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at a
    have b : ‖onFields (colorBlock g) u‖ ^ 2 = ‖u‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow,Complex.ofReal_pow]
      exact a
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b

theorem color_partner (g : Sites n) (u : Fields n) :
    recolor g (gridJ physicalJ u) = gridJ physicalJ (recolor g u) :=
  commutes_on_fields (color_real g) u

theorem color_apply (g : Sites n) (u : Fields n) (x : Site n) (a : Fin 3) (i : Fin 4) :
    recolor g u x a i = ∑ b, adMatrix (g x) a b * u x b i := by
  change (colorBlock g *ᵥ flatten n u) (x,i,a) = _
  simp [colorBlock,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
    mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,flatten,Slot]

#print axioms XuGap.MagneticGrid.WilsonPatch.color_real
#print axioms XuGap.MagneticGrid.WilsonPatch.fields_identity
#print axioms XuGap.MagneticGrid.WilsonPatch.color_inner
#print axioms XuGap.MagneticGrid.WilsonPatch.recolor
#print axioms XuGap.MagneticGrid.WilsonPatch.color_partner
#print axioms XuGap.MagneticGrid.WilsonPatch.color_apply

end XuGap.MagneticGrid.WilsonPatch
