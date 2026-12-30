import HolonomyIndex

/-! A finite-polynomial certificate. The strict tests below still have
to be exhibited. They do not take the exact sign or nullity as inputs. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def truncD (W : WilsonFrame I) (k : ℕ) :=
  (1/2:ℝ) • (1 - W.chir) + W.chir * approxP W.H k

def remainderD (k : ℕ) : ℝ := 256 * rho^k

omit [Nonempty I] in
theorem chir_norm_left (W : WilsonFrame I) (A : Op I) : ‖W.chir * A‖ = ‖A‖ := by
  have h : W.chir ∈ unitary (Op I) := by
    constructor <;> rw [W.chirSA.star_eq,W.chirSq]
  exact CStarRing.norm_coe_unitary_mul ⟨_,h⟩ A

theorem trunc_error (W : WilsonFrame I) (safe : Safe W.H) (k : ℕ) :
    ‖W.overlap - truncD W k‖ ≤ remainderD k := by
  have d : W.overlap - truncD W k = W.chir * (projector W.H - approxP W.H k) := by
    rw [WilsonFrame.overlap,truncD,projector,mul_sub,Algebra.mul_smul_comm,mul_add,mul_one]
    module
  rw [d,chir_norm_left]
  apply (projector_tail k safe.good rho_lt).trans
  have ge := pow_nonneg rho_pos.le k
  rw [remainderD,show (1-rho)⁻¹ = 512 by norm_num [rho]]
  nlinarith [mul_le_mul_of_nonneg_right safe.bound ge]

def IndexTest (W : WilsonFrame I) (m : ℤ) (k : ℕ) : Prop :=
  (Fintype.card I:ℝ) * remainderD k + ‖(W.chir * (1 - truncD W k)).trace - (m:ℂ)‖ < 1

theorem trunc_index (W : WilsonFrame I) (safe : Safe W.H) (k : ℕ) (r m : ℤ)
    (idx : (W.chir * (1 - W.overlap)).trace = (r:ℂ)) (test : IndexTest W m k) : r = m := by
  let X := W.chir * (truncD W k - W.overlap)
  have b : ‖X‖ ≤ remainderD k := by
    unfold X
    rw [chir_norm_left,norm_sub_rev]
    exact trunc_error W safe k
  have bound : ‖X.trace‖ ≤ (Fintype.card I:ℝ) * remainderD k := by
    rw [Matrix.trace]
    apply (norm_sum_le_of_le _ (n:=fun _ => remainderD k)
      (fun i _ => (norm_entry X i i).trans b)).trans
    simp
  have less : ‖((r-m:ℤ):ℂ)‖ < 1 := by
    rw [Int.cast_sub,← idx,show W.chir * (1 - W.overlap) =
      X + W.chir * (1 - truncD W k) by unfold X; rw [← mul_add]; congr 1; abel,
      Matrix.trace_add,add_sub_assoc]
    exact (norm_add_le _ _).trans_lt ((add_le_add_left bound _).trans_lt test)
  rw [Complex.norm_intCast,← Int.cast_abs] at less
  have q : |r-m| < 1 := by exact_mod_cast less
  rw [abs_lt] at q
  omega

def PinTest (W : WilsonFrame I) (i : I) (Q : Op I) (k : ℕ) : Prop :=
  ‖1 - Q * (truncD W k + Matrix.single i i 1)‖ + ‖Q‖ * remainderD k < 1

theorem trunc_nonsingular (W : WilsonFrame I) (safe : Safe W.H)
    (i : I) (Q : Op I) (k : ℕ) (test : PinTest W i Q k) :
    (W.overlap + Matrix.single i i 1).det ≠ 0 := by
  let R := Matrix.single i i (1:ℂ)
  have diff : 1 - Q * (W.overlap + R) =
      1 - Q * (truncD W k + R) - Q * (W.overlap - truncD W k) := by
    rw [sub_sub,← mul_add]
    congr 2
    abel
  have le := (norm_mul_le Q (W.overlap - truncD W k)).trans
    (mul_le_mul_of_nonneg_left (trunc_error W safe k) (norm_nonneg Q))
  have lt : ‖1 - Q * (W.overlap + R)‖ < 1 := by
    rw [diff]
    exact (norm_sub_le _ _).trans_lt ((add_le_add_right le _).trans_lt test)
  have unit := isUnit_one_sub_of_norm_lt_one lt
  rw [sub_sub_cancel,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,isUnit_iff_ne_zero] at unit
  exact right_ne_zero_of_mul unit

variable {N : Side}

def firstLine (N : Side) (l : Label) (α : Axis → ℝ) :=
  lineFrame (N:=N) (angle l α) (0,0)

theorem finite_polynomial_witness (l : Label) (α δ : Axis → ℝ)
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (k j : ℕ) (p : ℤ) (idx : IndexTest (firstLine N l δ) (1+2*p) k)
    (i : LineSite N) (Q : Op (LineSite N)) (test : PinTest (firstLine N l α) i Q j)
    (β : ℝ) (b : Faces N) (h : Labelled b l) :
    chargedCount N l α = 1 ∧
    ∃ z, changeFaces b z = sheets (form l) ∧
      0 < gaugeDensity β b (recentered N l α z) ∧
      kernelDim (recentered N l α z) 0 = 2 ∧
      0 < (coeffAt e 1 (recentered N l α z)).re := by
  have eq : chargedIndex N l δ = 1+2*p :=
    trunc_index _ ((magnetic_safe N l δ hn).2.2 _) k _ _
      (line_trace_index _ (magnetic_cap N l δ hn) _) idx
  have d := trunc_nonsingular _ ((magnetic_safe N l α hn).2.2 _) i Q j test
  have upper : chargedCount N l α ≤ 1 := single_test _ i i d
  have one := (minimal_from_one_residue l e hn α δ ⟨p,eq⟩ (upper.trans (by decide))).1
  obtain ⟨z,hz⟩ := to_sheet b l h
  refine ⟨one,z,hz,witness_density_pos β _ _ (recentered_witness b l α z hz hn),
    ?_,(magnetic_coeff_one l α hn n even e z).mpr one⟩
  rw [transported_count N l α hn,one,mul_one]

#print axioms chir_norm_left
#print axioms trunc_error
#print axioms trunc_index
#print axioms trunc_nonsingular
#print axioms finite_polynomial_witness
end Actual1655.EvenFlux
