import Intertwine
import MixedFourier

/-! Reading a single color Fourier column in the full original spin lattice. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def column (a : Slot) (F : UNI (Site N)) (k : Site N) : Matrix (Model N) SpinIdx ℂ :=
  Matrix.of fun r j => if r.2.2 = a then F.val r.1 k * (1 : Op SpinIdx) r.2.1 j else 0

theorem column_spin (a : Slot) (F : UNI (Site N)) (k : Site N) (G : Op SpinIdx) :
    spin N Slot G * column a F k = column a F k * G := by
  ext ⟨x,i,c⟩ j
  rw [spin,rowBlock,Matrix.mul_apply]
  by_cases h : c = a
  · subst c
    simp [Fintype.sum_prod_type,column,Matrix.one_apply,ite_mul,mul_ite, mul_comm]
  simp [Fintype.sum_prod_type,column,Matrix.one_apply,ite_mul,mul_ite,h]

/-- Signs include all four original spin cuts. -/
def acts (U : Bkg N) (a : Slot) (s : Axis → Bool) : Prop :=
  ∀ (x : Site N) (i : Axis) (c : Slot),
    seam (anticut N) x i * (rotateMatter axes (U (x,i))).val c a =
    if c = a then mix s x i else 0

theorem column_shift (U : Bkg N) (a : Slot) (s : Axis → Bool) (h : acts U a s)
    (F : UNI (Site N)) (p : Mom) (k : Site N)
    (hf : ∀ x i, mix s x i * F.val (x+step i) k = F.val x k * phase (p i)) (i : Axis) :
    (rotated axes U).T i * column a F k = column a F k * (atom p).T i := by
  change shift (rotateMatter axes) U (anticut N) i * column a F k =
    column a F k * (phase (p i) • (1 : Op SpinIdx))
  ext ⟨x,b,c⟩ j
  rw [shift,rowBlock,Matrix.mul_smul,Matrix.mul_one]
  simp [hop,color,Fintype.sum_prod_type,column,Matrix.one_apply,ite_mul,mul_ite]
  by_cases e : b = j
  · subst j
    simp only [ite_true]
    rw [h]
    by_cases d : c = a
    · rw [if_pos d,if_pos d,mul_comm (phase _)]
      exact hf x i
    simp [d]
  simp [e]

theorem read_column (a : Slot) (F : UNI (Site N)) (k : Site N)
    (v : Model N → ℂ) (j : SpinIdx) :
    (column a F k)ᴴ.mulVec v j = (star F.val *ᵥ (fun x => v (x,j,a))) k := by
  simp [Matrix.mulVec,dotProduct,Model,Tx,Fintype.sum_prod_type,column,Matrix.star_apply,
    Matrix.one_apply,ite_mul,mul_ite,apply_ite star]

theorem complete_color (a : Slot) (F : UNI (Site N)) (v : Model N → ℂ)
    (h : ∀ k, (column a F k)ᴴ *ᵥ v = 0) (x : Site N) (j : SpinIdx) : v (x,j,a) = 0 := by
  let f : Site N → ℂ := fun y => v (y,j,a)
  have r : star F.val *ᵥ f = 0 := by
    funext k
    exact (read_column a F k v j).symm.trans (congrFun (h k) j)
  have t := congrArg (fun w => F.val *ᵥ w) r
  change F.val *ᵥ star F.val *ᵥ f = F.val *ᵥ (0 : Site N → ℂ) at t
  rw [Matrix.mulVec_mulVec,F.property.2,Matrix.one_mulVec,Matrix.mulVec_zero] at t
  exact congrFun t x

#print axioms column_spin
#print axioms column_shift
#print axioms read_column
#print axioms complete_color
end Actual1655.EvenFlux
