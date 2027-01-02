import Paper.Index
import Paper.Wilson
import YM.CF.Index.Split
import YM.CF.Lattice.Anti
import YM.CF.Lattice.Slow
set_option autoImplicit false
noncomputable section

namespace Paper.MasslessRead
open YM.CF YM.CF.Lat YM.CF.SU YM.CF.Cube YM.CF.Index.Section YM.Lattice
open Function Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker Matrix BigOperators
attribute [local instance] opCStarAlgebra

/-- The extra i is essential: the literal Pauli basis without it transforms
the native symmetric color pairing to minus the identity. The gauge
representation and the projector intertwining are unaltered. -/
def plusBasis : Matrix Slot (Fin 3) ℂ := Complex.I • Paper.basis'

lemma plusBasis_turn (g : E) : (matter g).val*plusBasis=plusBasis*(Paper.adE g).val := by
  unfold plusBasis
  rw [Matrix.mul_smul,Matrix.smul_mul,Paper.basis_turn]

lemma plusBasis_iso : plusBasisᴴ * plusBasis=1 := by
  unfold plusBasis
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Paper.basis_iso,
    smul_smul]
  simp [Complex.star_def,Complex.I_sq]

lemma plusBasis_co : plusBasis*plusBasisᴴ=1 := by
  unfold plusBasis
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Paper.basis_co,
    smul_smul]
  simp [Complex.star_def,Complex.I_sq]

/-- Same-cut exact intertwining, no dependence on the occupation rank. -/
lemma physical_basis {N : Side} (W : Bkg N) (cut : Site N)
    (hR : PlaqBound matter W (1/60)) (hT : PlaqBound Paper.adE W (1/60)) :
    Carry (spread N plusBasis) (projector (frame matter W cut).H)
      (Paper.positivePart cut (fun i=>Paper.ofE (W i))) := by
  have h := (carry_frame matter Paper.adE plusBasis plusBasis_turn cut W).projector
    (band matter W cut hR) (band Paper.adE W cut hT)
  exact h

/-- The following receives the exact site-sign theorem, independently of
the color representation and any observable. It is not an added physical
assumption: the siteSign coboundary is explicitly proved separately. -/
def seamGauge {N : Side} {k : Type*} [Fintype k] [DecidableEq k]
    (z : Site N → ℂ) : Op (Tx N k) :=
  jump (Equiv.refl _) (fun x => z x • 1)

section
variable {N : Side} {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
variable (z : Site N → ℂ) (hz : ∀ x, z x*z x=1) (hr : ∀ x, star (z x)=z x)

include hz in
lemma seamGauge_sq : seamGauge (k:=k) z * seamGauge z = 1 := by
  unfold seamGauge
  rw [jump_mul,←jump_id]
  congr 1
  funext x
  rw [Equiv.refl_apply,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,hz,one_smul]

include hr in
lemma seamGauge_star : star (seamGauge (k:=k) z)=seamGauge z := by
  unfold seamGauge
  rw [jump_star,Equiv.refl_symm]
  congr 1
  funext x
  rw [Equiv.refl_apply,star_smul,star_one,hr]

lemma seam_spin (A : Op SpinIdx) : Carry (seamGauge (k:=k) z) (spin N k A) (spin N k A) := by
  unfold Carry seamGauge spin
  rw [jump_mul,jump_mul]
  congr 1
  funext x
  rw [Equiv.refl_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

variable {G : Type*} [Group G] (R : G →* UNI k) (W : RLink N G)
variable (c d : Site N)
variable (hs : ∀ x i, seam c x i = z x * seam d x i * z (x+step i))

include hz hs in
lemma seam_forward (i : Axis) :
    Carry (seamGauge (k:=k) z) (shift R W c i) (shift R W d i) := by
  unfold Carry seamGauge shift
  rw [jump_mul,jump_mul]
  congr 1
  · ext x; rfl
  funext x
  unfold hop
  rw [Equiv.refl_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,smul_smul,smul_smul,hs,advance]
  change ((z x*seam d x i*z (x+step i))*z (x+step i)) • _ = _
  rw [mul_assoc (z x*seam d x i),hz,mul_one,mul_comm]

include hz hr hs in
lemma seam_backward (i : Axis) :
    Carry (seamGauge (k:=k) z) (star (shift R W c i)) (star (shift R W d i)) := by
  have h := seam_forward z hz R W c d hs i
  unfold Carry at h ⊢
  have q := congrArg star h
  rw [star_mul,star_mul,seamGauge_star z hr] at q
  calc
    _ = seamGauge z*(seamGauge z*star (shift R W c i))*seamGauge z := by
      rw [←Matrix.mul_assoc (seamGauge z) (seamGauge z),seamGauge_sq z hz,one_mul]
    _ = seamGauge z*(star (shift R W d i)*seamGauge z)*seamGauge z := by rw [q]
    _ = _ := by
      simp only [Matrix.mul_assoc]
      rw [seamGauge_sq z hz,Matrix.mul_one]

include hz hr hs in
lemma seam_frame :
    Carry (seamGauge (k:=k) z) (frame R W c).H (frame R W d).H := by
  have hi (i : Axis) : Carry (seamGauge (k:=k) z)
      ((frame R W c).inc i) ((frame R W d).inc i) :=
    (Carry.one.sub (((seam_forward z hz R W c d hs i).add
        (seam_backward z hz hr R W c d hs i)).smul _)).add
      ((seam_spin z _).mul (((seam_forward z hz R W c d hs i).sub
        (seam_backward z hz hr R W c d hs i)).smul _))
  exact (seam_spin z _).mul (Carry.one.neg.add (Carry.sum _ hi))

include hz hr hs in
lemma seam_projector (hc : PlaqBound R W (1/60)) :
    Carry (seamGauge (k:=k) z) (projector (frame R W c).H)
      (projector (frame R W d).H) :=
  (seam_frame z hz hr R W c d hs).projector (band R W c hc) (band R W d hc)

end
end Paper.MasslessRead
