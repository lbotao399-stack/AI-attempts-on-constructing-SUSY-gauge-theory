import LinkSigns

/-! Unitary change of the matter basis, on every fine link of the AP frame.
The pass to the sign uses the actual Safe projector on the port side. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat Actual1655.Physical
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport

variable {N : Side}

def rotateMatter (q : UNI Slot) : E →* UNI Slot where
  toFun g := q⁻¹ * matter g * q
  map_one' := by simp
  map_mul' g g' := by simp [mul_assoc]

theorem rotate_entry (q : UNI Slot) (g : E) :
    (rotateMatter q g).val = star q.val * (matter g).val * q.val := rfl

def localU (q : UNI Slot) : UNI (SpinIdx × Slot) :=
  ⟨(1 : Op SpinIdx) ⊗ₖ q.val,Matrix.kronecker_mem_unitary (unitary _).one_mem q.property⟩

def fieldU (N : Side) (q : UNI Slot) : UNI (Model N) :=
  ⟨(1 : Op (Site N)) ⊗ₖ (localU q).val,
    Matrix.kronecker_mem_unitary (unitary _).one_mem (localU q).property⟩

theorem field_jump (N : Side) (q : UNI Slot) :
    (fieldU N q).val = jump (Equiv.refl _) (fun _ => (localU q).val) :=
  (jump_replicate _).symm

theorem local_rotation (q : UNI Slot) (g : E) :
    star (localU q).val * color matter g * (localU q).val = color (rotateMatter q) g := by
  simp only [localU,color,op_star_kron,op_kron_mul,star_one,one_mul,rotate_entry]

theorem rotate_shift (q : UNI Slot) (U : Bkg N) (cut : Site N) (i : Axis) :
    twist (star (fieldU N q)) (shift matter U cut i) =
      shift (rotateMatter q) U cut i := by
  rw [twist_formula]
  change star (fieldU N q).val * _ * star (star (fieldU N q).val) = _
  rw [star_star,field_jump]
  simp only [shift,jump_star,Equiv.refl_symm,jump_mul,Equiv.refl_trans,Equiv.trans_refl,
    Equiv.refl_apply]
  congr 1
  funext x
  rw [hop,hop,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,local_rotation]

theorem rotate_spin (N : Side) (q : UNI Slot) (A : Op SpinIdx) :
    twist (star (fieldU N q)) (spin N Slot A) = spin N Slot A := by
  rw [twist_formula]
  change star (fieldU N q).val * _ * star (star (fieldU N q).val) = _
  rw [star_star,field_jump]
  simp only [spin,jump_star,Equiv.refl_symm,jump_mul,Equiv.refl_trans,
    localU,op_star_kron,op_kron_mul,star_one,one_mul,mul_one,
    show star q.val * q.val = 1 from q.property.1]

abbrev rotated (q : UNI Slot) (U : Bkg N) := frame (rotateMatter q) U (seams N)

theorem rotate_H (q : UNI Slot) (U : Bkg N) :
    twist (star (fieldU N q)) (physicalFrame U).H = (rotated q U).H := by
  let t := twist (star (fieldU N q))
  have tT (i) : t ((physicalFrame U).T i) = (rotated q U).T i := rotate_shift q U (seams N) i
  have tg (i) : t ((physicalFrame U).gamma i) = (rotated q U).gamma i :=
    rotate_spin N q (gammaOp i)
  have tc : t (physicalFrame U).chir = (rotated q U).chir := rotate_spin N q grading
  change t _ = _
  simp only [WilsonFrame.H,WilsonFrame.H0,WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,
    map_mul,map_add,map_sub,map_one,map_neg,map_sum,map_smul,map_star,tT,tg,tc]

theorem rotate_sign {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : UNI I) {H : Op I} (safe : Safe H) :
    twist q (polarity H) = polarity (twist q H) := by
  have proj (M : Op I) : projector M + projector M = 1 + polarity M := by
    rw [projector,← add_smul,add_halves,one_smul]
  have h := congrArg (twist q) (proj H)
  rw [map_add,projector_twist safe,proj _,map_add,map_one] at h
  exact add_left_cancel h.symm

theorem rotate_D (q : UNI Slot) (U : Bkg N) (cap : PlaqBound matter U (1/60)) :
    twist (star (fieldU N q)) (physicalFrame U).overlap = (rotated q U).overlap := by
  have tc : twist (star (fieldU N q)) (physicalFrame U).chir = (rotated q U).chir :=
    rotate_spin N q grading
  rw [WilsonFrame.overlap,WilsonFrame.overlap,map_smul,map_add,map_one,map_mul,tc,
    rotate_sign _ (band matter U (seams N) cap),rotate_H]

#print axioms rotate_entry
#print axioms field_jump
#print axioms local_rotation
#print axioms rotate_shift
#print axioms rotate_spin
#print axioms rotate_H
#print axioms rotate_sign
#print axioms rotate_D
end Actual1655.Transport
