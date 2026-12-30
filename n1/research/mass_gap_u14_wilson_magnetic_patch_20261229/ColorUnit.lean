import WilsonPatch.ColorFields

/-!
# Color sums for the two ordered creators at one marked site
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


theorem color_unit (g : Sites n) (x : Site n) (b : Fin 3) (s : Fin 4) :
    recolor g (fieldUnit (x,b) s) = ∑ a, adMatrix (g x) a b • fieldUnit (x,a) s := by
  apply (flatten n).injective
  simp only [fieldUnit,map_sum,map_smul,LinearEquiv.apply_symm_apply]
  change colorBlock g *ᵥ flatten n ((flatten n).symm (Pi.single (x,s,b) 1)) = _
  rw [LinearEquiv.apply_symm_apply,mulVec_single]
  funext i
  rcases i with ⟨y,t,c⟩
  by_cases e : y = x
  · subst y
    by_cases k : t = s
    · subst t
      simp [colorBlock,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
        Matrix.one_apply,Pi.single_apply,Finset.sum_apply,Pi.smul_apply,ite_mul,mul_ite]
    simp [colorBlock,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
      Matrix.one_apply,Pi.single_apply,Finset.sum_apply,k,Ne.symm k]
  simp [colorBlock,blockShift,Pi.single_apply,Finset.sum_apply,e,Ne.symm e]

theorem sum_insertions {α : Type} [Fintype α] (v : α → Fields n) (w : State n) :
    insertField (∑ a, v a) w = ∑ a, insertField (v a) w := by
  let L : Fields n →ₗ[ℂ] State n :=
    { toFun := fun u => insertField u w
      map_add' := fun u v => insert_add u v w
      map_smul' := fun c u => insert_scale c u w }
  exact map_sum L v univ

theorem color_orthogonal (u : SU2) (a b : Fin 3) :
    ∑ d, adMatrix u a d * adMatrix u b d = if a=b then 1 else 0 := by
  have e := congrFun (congrFun (adjoint_unitaryR u) a) b
  simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    adMatrix,Complex.star_def,Complex.conj_ofReal,Matrix.one_apply] using e

#print axioms XuGap.MagneticGrid.WilsonPatch.color_unit
#print axioms XuGap.MagneticGrid.WilsonPatch.sum_insertions
#print axioms XuGap.MagneticGrid.WilsonPatch.color_orthogonal

end XuGap.MagneticGrid.WilsonPatch
