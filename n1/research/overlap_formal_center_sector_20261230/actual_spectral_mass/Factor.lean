import LatticeModes
import Kramers
import ExpansionPoly
import Power

/-! One oriented Pfaffian, with multiplicities from the actual model space. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock Majorana1655
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

variable {N : Side}
abbrev Order (N : Side) := Site N ≃ Fin (N.val^4)
abbrev Modes (N : Side) := Slots (N.val^4) → ℂ

def resolves (e : Order N) (U : Bkg N) (z : Modes N) : Prop :=
  ∃ V : UNI (Slots (N.val^4)), dir e U = V.val * Matrix.diagonal z * star V.val

theorem resolve (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    ∃ z, resolves e U z := by
  have hp := N.property
  letI : Nonempty (Slots (N.val^4)) := ⟨⟨0,by positivity⟩⟩
  obtain ⟨V,z,hz⟩ := normal_diag _ (actual_normal e U h)
  exact ⟨z,V,hz⟩

theorem count (e : Order N) (U : Bkg N) (z : Modes N) (hz : resolves e U z) (a : ℂ) :
    multiplicity z a = kernelDim U a := by
  obtain ⟨V,hV⟩ := hz
  rw [← dim_eq e U a]
  exact (normal_diag_count _ V z hV a).symm

theorem circle (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (z : Modes N) (hz : resolves e U z) : ∀ i, (z i).re = Complex.normSq (z i) := by
  obtain ⟨V,hV⟩ := hz
  exact mode_circle _ V z hV (actual_gw e U h)

theorem degeneracy (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z) :
    (∀ a, Even (multiplicity z a)) ∧
    (∀ a, multiplicity z (star a) = multiplicity z a) := by
  obtain ⟨V,hV⟩ := hz
  obtain ⟨sq,ch⟩ := actual_chir e U h
  exact ⟨mode_even _ _ V z hV (actual_dual e U h) (orientation n (by rw [even])),
    mode_conj _ _ V z hV sq ch⟩

theorem kernel_pairs (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (a : ℂ) :
    Even (kernelDim U a) ∧ kernelDim U (star a) = kernelDim U a := by
  let e := numbering N
  obtain ⟨z,hz⟩ := resolve e U h
  obtain ⟨he,hc⟩ := degeneracy e U h n even z hz
  rw [← count e U z hz a,← count e U z hz (star a)]
  exact ⟨he a,hc a⟩

def vacuum (e : Order N) (U : Bkg N) (m : ℂ) : ℂ :=
  pf (realMass e axes U m) Finset.univ

def vacuumExpansion (e : Order N) (U : Bkg N) : Expansion ℂ (6*N.val^4) :=
  portExpansion e [] true (6*N.val^4) U

def vacuumPoly (e : Order N) (U : Bkg N) : ℂ[X] := expansionPoly (vacuumExpansion e U)

theorem vacuum_size (N : Side) : 12*N.val^4 = 2*(6*N.val^4) + ([] : List (Model N → ℂ)).length := by
  simp only [List.length_nil,add_zero]; ring

theorem vacuum_eval (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (m : ℂ) :
    (vacuumPoly e U).eval m = vacuum e U m := by
  have p := (adjoint_client U h n even e [] true (6*N.val^4) (vacuum_size N) m).2.1
  rw [vacuumPoly,expansion_eval]
  exact p.symm.trans (axes_top e U h m true []).symm

theorem vacuum_coeff (e : Order N) (U : Bkg N) (j : ℕ) :
    (vacuumPoly e U).coeff j = mass (vacuumExpansion e U) (unitAt j) :=
  expansion_coeff _ _

theorem vacuum_one (e : Order N) (U : Bkg N) (n : ℕ) (even : N.val = 2*n) :
    vacuum e U 1 = 1 := axes_orientation e U n (by rw [even])

theorem vacuum_square (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (m : ℂ) :
    (vacuum e U m)^2 = (massive e U m).det := by
  have sk : (realMass e axes U m)ᵀ = -realMass e axes U m := by
    rw [axes_pencil e U h]
    exact affine_skew _ _ (real_skews e U h).2 (real_skews e U h).1 m
  have c := pf_det _ (real_skews e U h).1
  rw [orientation n (by rw [even]),one_pow] at c
  rw [vacuum,pf_det _ sk,real_pencil,Matrix.det_mul,← c,one_mul]

theorem massive_det (e : Order N) (U : Bkg N) (z : Modes N) (hz : resolves e U z) (m : ℂ) :
    (massive e U m).det = ∏ i, (m+(1-m)*z i) := by
  obtain ⟨V,hV⟩ := hz
  have act : massive e U m * V.val =
      V.val * Matrix.diagonal (fun i => m+(1-m)*z i) := by
    rw [massive,add_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,mode_action _ V z hV,
      ← Matrix.diagonal_add (fun _ => m) (fun i => (1-m)*z i),← Matrix.smul_one_eq_diagonal]
    have ds : Matrix.diagonal (fun i => (1-m)*z i) = (1-m) • Matrix.diagonal z :=
      Matrix.diagonal_smul (1-m) z
    rw [ds,mul_add,Matrix.mul_smul,mul_one,Matrix.mul_smul]
  have hd := congrArg Matrix.det act
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm _ V.val.det] at hd
  have hv : IsUnit V.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  exact mul_left_cancel₀ hv.ne_zero hd

theorem factor_poly (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z) :
    vacuumPoly e U = spectralPoly z := by
  obtain ⟨he,hc⟩ := degeneracy e U h n even z hz
  apply oriented_square
  · rw [vacuum_eval e U h n even,vacuum_one e U n even]
  · rw [spectralPoly_eval,paired_one]
  intro m
  rw [vacuum_eval e U h n even,vacuum_square e U h n even,massive_det e U z hz,
    spectralPoly_eval,product_paired z (circle e U h z hz) he hc]

theorem factor (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z) (m : ℂ) :
    vacuum e U m = m^(kernelDim U 0 / 2) * ∏ a ∈ upper z,
      ((q a : ℂ) + (1 - (q a : ℂ))*m^2)^(kernelDim U a / 2) := by
  rw [← vacuum_eval e U h n even,factor_poly e U h n even z hz,spectralPoly_eval]
  simp only [paired,count e U z hz]

#print axioms resolve
#print axioms count
#print axioms circle
#print axioms degeneracy
#print axioms kernel_pairs
#print axioms vacuum_size
#print axioms vacuum_eval
#print axioms vacuum_coeff
#print axioms vacuum_one
#print axioms vacuum_square
#print axioms massive_det
#print axioms factor_poly
#print axioms factor
end Actual1655.Spectral
