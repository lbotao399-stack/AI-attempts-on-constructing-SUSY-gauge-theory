import Rotate

/-! Bilinear charge and covector transport in physical site, spin, color order. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.SU.Pair YM.CF.Lat Actual1655.Physical
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport

variable {N : Side} {v : ℕ}

def portMetric : Op Slot := (1 : Op (Fin 1)) ⊗ₖ pairing
def realCharge (N : Side) : Op (Model N) :=
  -((1 : Op (Site N)) ⊗ₖ ((spinJ * grading) ⊗ₖ (1 : Op Slot)))

theorem port_charge (U : Bkg N) :
    actualCharge U = -((1 : Op (Site N)) ⊗ₖ ((spinJ * grading) ⊗ₖ portMetric)) := by
  rw [charge_form,← jump_replicate]
  rfl

theorem transpose_kron {I J : Type} (A : Op I) (C : Op J) :
    (A ⊗ₖ C)ᵀ = Aᵀ ⊗ₖ Cᵀ := rfl

theorem charge_congr (q : UNI Slot) (pair : q.valᵀ * portMetric * q.val = 1) (U : Bkg N) :
    (fieldU N q).valᵀ * actualCharge U * (fieldU N q).val = realCharge N := by
  rw [port_charge,mul_neg,neg_mul]
  simp only [fieldU,localU,realCharge,transpose_kron,Matrix.transpose_one,
    op_kron_mul,one_mul,mul_one,pair]

theorem charge_flat (e : Site N ≃ Fin v) : pull e (realCharge N) = blockCharge false v := by
  ext x y
  change -(((1 : Op (Site N)) ⊗ₖ ((spinJ * grading) ⊗ₖ (1 : Op Slot)))
    (e.symm (siteOf x),spinOf x,0,colorOf x)
    (e.symm (siteOf y),spinOf y,0,colorOf y)) = _
  simp only [Matrix.kronecker_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,
    true_and,siteOf,Fin.ext_iff,blockCharge,Matrix.of_apply,colorCharge,
    ite_mul,one_mul,zero_mul]
  split
  · rw [← neg_mul,spin_entry]
    rfl
  · exact neg_zero

theorem field_det (N : Side) (q : UNI Slot) (hd : q.val.det = -1) :
    (fieldU N q).val.det = 1 := by
  norm_num [fieldU,localU,Matrix.det_kronecker,hd,SpinIdx]

theorem dirac_action (q : UNI Slot) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    (physicalFrame U).overlap * (fieldU N q).val =
      (fieldU N q).val * (rotated q U).overlap := by
  have t := rotate_D q U cap
  rw [twist_formula] at t
  change star (fieldU N q).val * _ * star (star (fieldU N q).val) = _ at t
  rw [star_star] at t
  rw [← t,← mul_assoc,← mul_assoc,(fieldU N q).property.2,one_mul]

theorem mass_congr (q : UNI Slot) (pair : q.valᵀ * portMetric * q.val = 1)
    (U : Bkg N) (cap : PlaqBound matter U (1/60)) (m : ℂ) :
    (fieldU N q).valᵀ * (actualCharge U * (m • 1 + (1-m) • (physicalFrame U).overlap)) *
      (fieldU N q).val =
    realCharge N * (m • 1 + (1-m) • (rotated q U).overlap) := by
  have comm : (m • 1 + (1-m) • (physicalFrame U).overlap) * (fieldU N q).val =
      (fieldU N q).val * (m • 1 + (1-m) • (rotated q U).overlap) := by
    rw [add_mul,mul_add,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
      one_mul,mul_one,dirac_action q U cap]
  rw [← mul_assoc,mul_assoc,comm,← mul_assoc,charge_congr q pair]

def rowMap (e : Site N ≃ Fin v) (q : UNI Slot) : Op (Slots v) :=
  pull e (fieldU N q).valᵀ

theorem row_det (e : Site N ≃ Fin v) (q : UNI Slot) (hd : q.val.det = -1) :
    (rowMap e q).det = 1 := by
  unfold rowMap Physical.pull
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_transpose,field_det N q hd]

theorem pull_mul (e : Site N ≃ Fin v) (X Y : Op (Model N)) :
    pull e X * pull e Y = pull e (X * Y) :=
  Matrix.submatrix_mul_equiv X Y (index e) (index e) (index e)

theorem row_transpose (e : Site N ≃ Fin v) (q : UNI Slot) :
    (rowMap e q)ᵀ = pull e (fieldU N q).val := rfl

theorem row_charge (e : Site N ≃ Fin v) (q : UNI Slot)
    (pair : q.valᵀ * portMetric * q.val = 1) (U : Bkg N) :
    rowMap e q * blockCharge true v * (rowMap e q)ᵀ = blockCharge false v := by
  rw [← pull_charge U e,row_transpose,rowMap,pull_mul,pull_mul,charge_congr q pair,charge_flat]

def realMass (e : Site N ≃ Fin v) (q : UNI Slot) (U : Bkg N) (m : ℂ) : Op (Slots v) :=
  pull e (realCharge N * (m • 1 + (1-m) • (rotated q U).overlap))

theorem row_mass (e : Site N ≃ Fin v) (q : UNI Slot)
    (pair : q.valᵀ * portMetric * q.val = 1) (U : Bkg N)
    (cap : PlaqBound matter U (1/60)) (m : ℂ) :
    rowMap e q * massMatrix e U m * (rowMap e q)ᵀ = realMass e q U m := by
  rw [row_transpose,rowMap,massMatrix,pull_mul,pull_mul,mass_congr q pair U cap]
  rfl

/-- For a covector represented by its column of coefficients, the port row
is rᵀ T†. There is no conjugation of the test data. -/
def portRow (q : UNI Slot) (r : Model N → ℂ) : Model N → ℂ :=
  (star (fieldU N q).val)ᵀ *ᵥ r

theorem row_inverse (q : UNI Slot) (r : Model N → ℂ) :
    (fieldU N q).valᵀ *ᵥ portRow q r = r := by
  rw [portRow,Matrix.mulVec_mulVec,← Matrix.transpose_mul,(fieldU N q).property.1,
    Matrix.transpose_one,Matrix.one_mulVec]

theorem pull_action (e : Site N ≃ Fin v) (X : Op (Model N)) (r : Model N → ℂ) :
    pull e X *ᵥ (r ∘ index e) = (X *ᵥ r) ∘ index e := by
  funext i
  exact Equiv.sum_comp (index e) (fun j => X (index e i) j * r j)

theorem transport_rows (e : Site N ≃ Fin v) (q : UNI Slot)
    (rows : List (Model N → ℂ)) :
    (pullRows e (rows.map (portRow q))).map (fun r => rowMap e q *ᵥ r) =
      pullRows e rows := by
  simp only [pullRows,List.map_map]
  apply List.map_congr_left
  intro r _
  exact (pull_action e _ _).trans (congrArg (fun x => x ∘ index e) (row_inverse q r))

#print axioms port_charge
#print axioms transpose_kron
#print axioms charge_congr
#print axioms charge_flat
#print axioms field_det
#print axioms dirac_action
#print axioms mass_congr
#print axioms row_det
#print axioms pull_mul
#print axioms row_transpose
#print axioms row_charge
#print axioms row_mass
#print axioms row_inverse
#print axioms pull_action
#print axioms transport_rows
end Actual1655.Transport
