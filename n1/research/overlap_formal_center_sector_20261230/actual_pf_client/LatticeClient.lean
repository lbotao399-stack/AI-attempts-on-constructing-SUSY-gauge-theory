import Wilson
import YM.CF.Lattice.Anti

/-! Feed the original AP lattice matrices through the actual Fock client.
An arbitrary site numbering is supported, without permuting the spin/color
order within a site. The rows are evaluated on the same named slots. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.SU.Pair YM.CF.Lat YM.CF.Fock
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
open Majorana1655
attribute [local instance] opCStarAlgebra

namespace Actual1655
namespace Physical
variable {N : Side} {v : ℕ}

def siteOf (i : Slots v) : Fin v := ⟨i.val / 12, by omega⟩
def index (e : Site N ≃ Fin v) : Slots v ≃ Model N where
  toFun i := (e.symm (siteOf i),spinOf i,0,colorOf i)
  invFun u := ⟨12 * (e u.1).val + 3 * u.2.1.val + u.2.2.2.val, by omega⟩
  left_inv i := by
    simp only [e.apply_symm_apply,siteOf,spinOf,colorOf,Fin.ext_iff]
    omega
  right_inv := by
    rintro ⟨x,s,o,a⟩
    have ho : (0 : Fin 1) = o := Subsingleton.elim _ _
    simp only [Prod.mk.injEq,ho,true_and]
    refine ⟨?_,Fin.ext ?_, Fin.ext ?_⟩
    · apply e.symm_apply_eq.mpr
      apply Fin.ext
      simp only [siteOf]
      omega
    · simp only [spinOf]; omega
    · simp only [colorOf]; omega

def pull (e : Site N ≃ Fin v) (A : Op (Model N)) : Op (Slots v) :=
  A.submatrix (index e) (index e)

def pullRows (e : Site N ≃ Fin v) (rows : List (Model N → ℂ)) : List (Slots v → ℂ) :=
  rows.map (fun row => row ∘ index e)

theorem pull_skew (e : Site N ≃ Fin v) {A : Op (Model N)} (h : Aᵀ = -A) :
    (pull e A)ᵀ = -pull e A := by
  ext i j
  exact Matrix.ext_iff.mpr h (index e i) (index e j)

theorem charge_form (U : Bkg N) :
    actualCharge U =
      -jump (Equiv.refl (Site N)) (fun x => (spinJ * grading) ⊗ₖ fullM (auxField N x)) := by
  change -(Cfield (auxField N) * spin N Slot grading) = _
  simp only [Cfield,spin,jump_mul,Equiv.refl_trans,localPair,op_kron_mul,mul_one]

theorem spin_entry (i j : SpinIdx) :
    -(spinJ * grading) i j = spinCharge i.val j.val := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [Matrix.mul_apply,SpinIdx,Fin.sum_univ_succ,spinJ,grading,spinCharge,spinUpper]

theorem color_entry (i j : Sheet) :
    pairing i j = colorCharge true i.val j.val := by
  fin_cases i <;> fin_cases j <;> simp +decide [pairing,colorCharge]

theorem pull_charge (U : Bkg N) (e : Site N ≃ Fin v) :
    pull e (actualCharge U) = blockCharge true v := by
  ext x y
  rw [charge_form]
  change -(jump _ _ (e.symm (siteOf x),spinOf x,0,colorOf x)
      (e.symm (siteOf y),spinOf y,0,colorOf y)) = _
  rw [jump_apply,Equiv.refl_apply]
  simp only [Equiv.apply_eq_iff_eq,fullM,pairM,Matrix.kronecker_apply,Matrix.one_apply,
             if_true,one_mul,blockCharge,Matrix.of_apply,siteOf,Fin.ext_iff]
  split
  · rw [← neg_mul,spin_entry,color_entry]
    rfl
  · exact neg_zero

def startMatrix (e : Site N ≃ Fin v) (U : Bkg N) :=
  pull e (actualCharge U * (physicalFrame U).overlap)

def endMatrix (e : Site N ≃ Fin v) (U : Bkg N) :=
  pull e (actualCharge U)

theorem end_skew (e : Site N ≃ Fin v) (U : Bkg N) :
    (endMatrix e U)ᵀ = -endMatrix e U :=
  pull_skew e (majoranaChargeSkew (chargeSkew N) (gamma_inter U))

theorem lattice_input (e : Site N ≃ Fin v) (U : Bkg N)
    (h : PlaqBound matter U (1/60)) (m : ℂ) :
    LaplaceInput (startMatrix e U) (endMatrix e U) m increasing
      (onWave (pf (affine (startMatrix e U) (endMatrix e U) m))) :=
  original_input _ _ (pull_skew e (actual_skew U h)) (end_skew e U) m

theorem lattice_orientation (U : Bkg N) (e : Site N ≃ Fin v) (n : ℕ)
    (size : v = (2*n)^4) : pf (endMatrix e U) Finset.univ = 1 := by
  subst v
  rw [endMatrix,pull_charge]
  exact original_block true n

def ascending (v : ℕ) := chargeSlots slotAt (List.finRange v)
theorem ascending_len (v : ℕ) : (ascending v).length = 12*v := by
  have nd : (ascending v).Nodup := (slotAt_increasing v).imp (fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup nd,ascending,slotAt_full,Finset.card_univ,Fintype.card_fin]

theorem lattice_ordered (U : Bkg N) (h : PlaqBound matter U (1/60))
    (e : Site N ≃ Fin v) (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*v = 2*d + rows.length) (m : ℂ) :
    (inserted left (affine (startMatrix e U) (endMatrix e U) m)
      (pullRows e rows)).ofLp Finset.univ =
    rawPolynomial (numerator left (startMatrix e U) (endMatrix e U) d
      (pullRows e rows) (ascending v)) m := by
  have len : (ascending v).length = 2*d + (pullRows e rows).length := by
    rw [ascending_len,size,pullRows,List.length_map]
  have eq := original_ordered _ _ (pull_skew e (actual_skew U h)) (end_skew e U) m
    left d (pullRows e rows) (ascending v) (slotAt_increasing v) len
  rw [asPolynomial,ascending,slotAt_full] at eq
  exact eq

#print axioms pull_skew
#print axioms charge_form
#print axioms spin_entry
#print axioms color_entry
#print axioms pull_charge
#print axioms end_skew
#print axioms lattice_input
#print axioms lattice_orientation
#print axioms ascending_len
#print axioms lattice_ordered

theorem seams_def (N : Side) : seams N = anticut N := rfl

def numbering (N : Side) : Site N ≃ Fin (N.val^4) :=
  Fintype.equivFinOfCardEq (YM.Lattice.site_card N)

def massMatrix (e : Site N ≃ Fin v) (U : Bkg N) (m : ℂ) :=
  pull e (actualCharge U * (m • 1 + (1-m) • (physicalFrame U).overlap))

theorem pencil (e : Site N ≃ Fin v) (U : Bkg N) (m : ℂ) :
    massMatrix e U m = affine (startMatrix e U) (endMatrix e U) m := by
  rw [massMatrix,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one]
  ext i j
  simp only [pull,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    affine,Matrix.of_apply,startMatrix,endMatrix]
  ring

theorem mass_one (e : Site N ≃ Fin v) (U : Bkg N) :
    massMatrix e U 1 = endMatrix e U := by
  simp [massMatrix,endMatrix]

theorem adjoint_client (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (m : ℂ) :
    LaplaceInput (startMatrix e U) (endMatrix e U) m increasing
        (onWave (pf (massMatrix e U m))) ∧
    (inserted left (massMatrix e U m) (pullRows e rows)).ofLp Finset.univ =
        rawPolynomial (numerator left (startMatrix e U) (endMatrix e U) d
          (pullRows e rows) (ascending (N.val^4))) m ∧
    pf (massMatrix e U 1) Finset.univ = 1 := by
  rw [mass_one,pencil]
  exact ⟨lattice_input e U h m,lattice_ordered U h e rows left d size m,
    lattice_orientation U e n (by rw [even])⟩
#print axioms seams_def
#print axioms pencil
#print axioms mass_one
#print axioms adjoint_client
end Physical
end Actual1655
