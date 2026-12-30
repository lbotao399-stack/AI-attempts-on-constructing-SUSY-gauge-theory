import Direct
import YM.CF.Lattice.Slow
import YM.CF.Lattice.Overlap

/-! Port-specific Wilson symmetry. A constant symmetric-square pairing gives
exact covariance with no slow-field tolerance or path truncation. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.SU.Pair YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra

namespace Actual1655
namespace Physical
variable {N : Side}

def seams (N : Side) : Site N := fun _ => -1
def auxField (N : Side) : Site N → Vect :=
  fun _ => EuclideanSpace.single (0 : Aux) (1 : ℂ)

theorem aux_norm (x : Site N) : ‖auxField N x‖ = 1 := by simp [auxField]

def chargeU (N : Side) : UNI (Model N) := ⟨Cfield (auxField N), C_unit _ aux_norm⟩

theorem chargeSkew (N : Side) : (chargeU N).valᵀ = -(chargeU N).val :=
  C_skew _ aux_norm

theorem chargeReal (N : Side) : chargeCC (chargeU N).val = (chargeU N).val := by
  have pair : cc pairing = pairing := by rw [cc,pairing_star,pairing_trans]
  change cc (Cfield (auxField N)) = Cfield (auxField N)
  simp only [Cfield,jump_cc,localPair,fullM,pairM,op_cc_kron,spinJ_real,cc_one,pair]

abbrev physicalFrame (U : Bkg N) := frame matter U (seams N)

theorem shift_inter (U : Bkg N) (i : Axis) :
    (physicalFrame U).T i * (chargeU N).val = (chargeU N).val * cc ((physicalFrame U).T i) := by
  change shift matter U (seams N) i * Cfield (auxField N) =
    Cfield (auxField N) * cc (shift matter U (seams N) i)
  simp only [shift,Cfield,jump_cc,jump_mul,Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply]
  congr 1
  funext x
  exact hop_mult (auxField N x) x U (seams N) i

theorem kernel_inter (U : Bkg N) :
    (physicalFrame U).H * (chargeU N).val = (chargeU N).val * cc (physicalFrame U).H := by
  let W := physicalFrame U
  let K := chargeU N
  have zero (i : Axis) : skewError K (W.T i) 0 := by
    unfold skewError W K
    rw [shift_inter,sub_self,norm_zero]
  have step0 (i : Axis) : skewError K (W.inc i) 0 := by
    have a := (zero i).add (zero i).orth
    have b := (zero i).diff (zero i).orth
    have l : skewError K (W.lap i) (0+0) :=
      (skewError.one K).diff (skewError.half a)
    have d : skewError K (W.diff i) 0 := skewError.half b
    have t : skewError K (W.gamma i * W.diff i) 0 :=
      d.times (inter_spin (auxField N) _ (spinJ_inter i)) (W.gamma_norm i)
    simpa only [WilsonFrame.inc,zero_add] using l.add t
  have base : skewError K W.H0 0 := by
    simpa only [WilsonFrame.H0,mul_zero,add_zero] using
      (skewError.one K).neg.add (skewError.collect W.inc step0)
  have all : skewError K W.H 0 :=
    base.times (inter_spin (auxField N) _ spinJ_grading) W.chir_norm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp all)

theorem polarity_inter (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (polarity (physicalFrame U).H)ᵀ * (chargeU N).val =
      (chargeU N).val * polarity (physicalFrame U).H :=
  original_intertwiner (physicalFrame U).H (band matter U (seams N) h) (chargeU N)
    (chargeReal N) (kernel_inter U)

theorem gamma_inter (U : Bkg N) :
    (physicalFrame U).chirᵀ * (chargeU N).val = (chargeU N).val * (physicalFrame U).chir := by
  have sa : (physicalFrame U).chirᵀ = chargeCC (physicalFrame U).chir := by
    change _ = cc (physicalFrame U).chir
    rw [cc,(physicalFrame U).chirSA.star_eq]
  exact chargeTranspose (chargeReal N) sa (inter_spin (auxField N) _ spinJ_grading)

def actualCharge (U : Bkg N) := majoranaCharge (chargeU N).val (physicalFrame U).chir

theorem half_actual (U : Bkg N) :
    halfDirac (physicalFrame U).chir (polarity (physicalFrame U).H) =
      (physicalFrame U).overlap := by
  rw [halfDirac,WilsonFrame.overlap]
  ext i j
  simp [Complex.real_smul,mul_add]

theorem actual_skew (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (actualCharge U * (physicalFrame U).overlap)ᵀ =
      -(actualCharge U * (physicalFrame U).overlap) := by
  rw [← half_actual]
  exact majoranaHalfSkew (chargeSkew N) (gamma_inter U) (polarity_inter U h)
    (physicalFrame U).chirSq

#print axioms YM.CF.Lat.band
#print axioms YM.CF.Safe.antiunitary
#print axioms YM.CF.Lat.hop_mult
#print axioms aux_norm
#print axioms chargeSkew
#print axioms chargeReal
#print axioms shift_inter
#print axioms kernel_inter
#print axioms polarity_inter
#print axioms gamma_inter
#print axioms half_actual
#print axioms actual_skew
end Physical
end Actual1655
