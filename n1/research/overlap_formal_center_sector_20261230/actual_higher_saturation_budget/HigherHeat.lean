import MomentEvent

/-! Shift-free heat powers of the actual half-overlap. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open MeasureTheory Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Higher1655

variable {N : Side}

/-- k indexes the positive power k+1, so the unit endpoint always drops out. -/
def heat (e : Order N) (U : Bkg N) (k : ℕ) : ℝ :=
  ((1 - star (dir e U) * dir e U) ^ (k+1)).trace.re

theorem heat_cont (β : ℝ) (b : Gauge1655.Faces N) (sym : SymmetricFaces b) (e : Order N)
    (k : ℕ) :
    Continuous (fun U : Gauge1655.supportSet β b => heat e U.val k) := by
  have hc : Continuous (fun U : Gauge1655.supportSet β b => dir e U.val) :=
    (Gauge1655.flatContinuous β b sym e).restrict
  exact Complex.continuous_re.comp ((((continuous_const (y := (1 : Op (Slots (N.val^4))))).sub
    (hc.star.mul hc)).pow (k+1)).matrix_trace)

theorem heat_modes (e : Order N) (U : Bkg N) (z : Modes N) (hz : resolves e U z) (k : ℕ) :
    heat e U k = ∑ i, (1 - q (z i)) ^ (k+1) := by
  obtain ⟨V,hv⟩ := hz
  let x := fun i => ((1 - q (z i) : ℝ) : ℂ)
  have vu : V.val * star V.val = 1 := Unitary.coe_mul_star_self V
  have gram : star (dir e U) * dir e U =
      V.val * Matrix.diagonal (fun i => star (z i) * z i) * star V.val := by
    nth_rw 2 [hv]
    rw [← mul_assoc, ← mul_assoc, star_action _ V z hv, mul_assoc V.val,
      Matrix.diagonal_mul_diagonal]
  have base : 1 - star (dir e U) * dir e U =
      V.val * Matrix.diagonal x * star V.val := by
    have y : x = fun i => 1 - star (z i) * z i := by
      funext i
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp [x,q]
    rw [gram,y,← Matrix.diagonal_sub (fun _ => (1:ℂ)),Matrix.diagonal_one,
      mul_sub,mul_one,sub_mul,vu]
  have power (j : ℕ) : (1 - star (dir e U) * dir e U)^j =
      V.val * Matrix.diagonal x ^ j * star V.val := by
    induction j with
    | zero => rw [pow_zero,pow_zero,mul_one,vu]
    | succ j ih =>
      rw [pow_succ _ j, ih, base, pow_succ _ j]
      simp only [← mul_assoc]
      rw [mul_assoc _ (star V.val) V.val, Unitary.coe_star_mul_self, mul_one]
  rw [heat,power,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,Matrix.diagonal_pow,
    Matrix.trace_diagonal,Complex.re_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.pow_apply]
    unfold x
    rw [← Complex.ofReal_pow,Complex.ofReal_re]

def slots (z : Modes N) (a : ℂ) : ℝ := ↑(Spectral.multiplicity z a / 2 : ℕ)

theorem heat_group (e : Order N) (U : Bkg N) (cap : PlaqBound matter U (1/60)) (n : ℕ)
    (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z) (k : ℕ) :
    heat e U k = 2 * (zeroPairs U : ℝ) +
      4 * ∑ a ∈ upper z, slots z a * (1 - q a)^(k+1) := by
  obtain ⟨he,hp⟩ := degeneracy e U cap n even z hz
  have h := congrArg Multiplicative.toAdd (regroup z (circle e U cap z hz) hp
    (fun a => Multiplicative.ofAdd ((1 - q a)^(k+1))))
  have hs (a : ℂ) : q ((starRingEnd ℂ) a) = q a := by simp [q]
  have h0 : q 0 = 0 := by simp [q]
  have h1 : q 1 = 1 := by simp [q]
  simp [toAdd_prod,toAdd_pow,toAdd_mul,hs,h0,h1,nsmul_eq_mul] at h
  rw [heat_modes e U z hz,h,count e U z hz 0,nullity U cap n even,Nat.cast_mul,Nat.cast_ofNat,
    Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  have hf : (Spectral.multiplicity z a : ℝ) = slots z a * 2 := by
    unfold slots
    exact_mod_cast (Nat.div_mul_cancel (even_iff_two_dvd.mp (he a))).symm
  rw [hf]
  ring

end Higher1655
