import Paper.WilsonRemainder
import Paper.LatticeCount

/-! # A local lower bound for the Wilson square

The two-path comparison follows YM.CF.Lattice.Frame, shiftNear.
Only the norm at the given site enters. Schur's inequality then
turns the row costs into a diagonal potential. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section

section
variable {N : ℕ+}
variable {A B : FieldOp N} {e l e' l' : ℝ}

theorem order_form (h : IsSelfAdjoint A) (p : ∀ v, 0 ≤ form' A v) : 0 ≤ A := by
  rw [Matrix.nonneg_iff_posSemidef]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr h) fun v => Complex.nonneg_iff.mpr ⟨p v,?_⟩
  symm
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def,← Matrix.star_dotProduct,star_mulVec,← dotProduct_mulVec]
  change star v ⬝ᵥ (star A) *ᵥ v = _
  rw [h.star_eq]

theorem block_form (A : FieldOp N) (v : Component N → ℂ) :
    form' A v = ∑ x : Lattice N, ∑ y : Lattice N,
      (star (fun i => v (x,i)) ⬝ᵥ (block A x y *ᵥ fun j => v (y,j))).re := by
  rw [form',dotProduct,Fintype.sum_prod_type,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.star_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type (α₁:=Lattice N),block,of_apply,
    Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]

theorem potential_form (ρ : Lattice N → ℝ) (v : Component N → ℂ) :
    form' (potential ρ) v = ∑ x : Lattice N, ρ x * sq (fun i => v (x,i)) := by
  rw [potential,form_diagonal,Fintype.sum_prod_type]
  simp only [sq,Finset.mul_sum]

theorem two_blocks (T : Op (Fin 4 × Fin 3)) (u v : Fin 4 × Fin 3 → ℂ) :
    2 * (star u ⬝ᵥ (T *ᵥ v)).re ≤ ‖T‖ * (sq u + sq v) := by
  have r : Real.sqrt (sq (T *ᵥ v)) ≤ ‖T‖*Real.sqrt (sq v) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (sq_nonneg' v)]
    exact sq_bound T v
  have a := (cross_bound' u _).trans (mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg _))
  have t : 2*Real.sqrt (sq u)*Real.sqrt (sq v) ≤ sq u+sq v := by
    nlinarith [Real.sq_sqrt (sq_nonneg' u),Real.sq_sqrt (sq_nonneg' v),
      sq_nonneg (Real.sqrt (sq u)-Real.sqrt (sq v))]
  linarith only [a,mul_le_mul_of_nonneg_left t (norm_nonneg T)]
end

section
variable {N : ℕ+}

/-- A Schur bound with the actual row sums in place of their maximum. -/
theorem block_majorant (A : FieldOp N) (h : IsSelfAdjoint A) :
    A ≤ potential (rows A) := by
  rw [← sub_nonneg]
  refine order_form ((IsSelfAdjoint.of_nonneg (potential_nonneg (rows_pos A))).sub h) ?_
  intro v
  rw [form_sub,sub_nonneg,block_form,potential_form]
  let f := fun x : Lattice N => sq (fun i => v (x,i))
  have b (x y : Lattice N) : ‖block A x y‖=‖block A y x‖ := by
    rw [← norm_star (block A x y),← block_star,h.star_eq]
  have s : (∑ x, ∑ y, ‖block A x y‖ * (f x+f y)) =
      2 * ∑ x, rows A x * f x := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun x y => ‖block A x y‖ * f y),two_mul]
    congr 1
    · simp only [rows,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [rows,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [b]
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 2)
  rw [← s]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    two_blocks (block A x y) (fun i => v (x,i)) (fun i => v (y,i))

set_option maxHeartbeats 600000 in
theorem local_wilson (W : WilsonFrame (Component N)) :
    1-potential (rows (remainder W)) ≤ W.H^2 := by
  have r (i j) : 0 ≤ retained W i j := star_left_conjugate_nonneg (W.lap_nonneg j) (1-W.T i)
  have t := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (r 0 1) (r 0 2))
    (r 0 3)) (r 1 2)) (r 1 3)) (r 2 3)
  have a : IsSelfAdjoint (remainder W) := by
    unfold remainder
    exact ((W.selfadjoint.pow 2).sub (IsSelfAdjoint.one _)).sub (IsSelfAdjoint.of_nonneg t)
  have e := block_majorant _ a.neg
  have u : rows (-remainder W) = rows (remainder W) := by
    funext x
    exact Finset.sum_congr rfl (fun y _ => norm_neg (block (remainder W) x y))
  rw [u] at e
  rw [sub_le_comm]
  refine le_trans ?_ e
  rw [← neg_sub,remainder]
  exact neg_le_neg (sub_le_self _ t)

open scoped Kronecker

theorem shift_transport (cut : Lattice N) (U : GaugeField N) (i) :
    Transport ((YM.CF.Lat.frame adjointHom U cut).T i) :=
  ⟨advance i,_,hop_mem adjointHom U cut i,rfl⟩

theorem gamma_transport (cut : Lattice N) (U : GaugeField N) (i) :
    Transport ((YM.CF.Lat.frame adjointHom U cut).gamma i) := by
  refine ⟨Equiv.refl _,fun _ => gammaOp i ⊗ₖ (1:Op (Fin 3)),fun _ => ?_,rfl⟩
  constructor <;> rw [op_star_kron,(gammaAdj i).star_eq,star_one,op_kron_mul,gammaOne,
    one_mul,Matrix.one_kronecker_one]

/-- The row cost of commuting two positive matter hops, including both seams. -/
theorem shift_rows (cut : Lattice N) (U : GaugeField N) {i j : Fin 4} (ne : i ≠ j)
    (x : Lattice N) :
    let W := YM.CF.Lat.frame adjointHom U cut
    rows (W.T i*W.T j-W.T j*W.T i) x ≤ ‖adjoint (plaquette U x i j)-1‖ := by
  change rows (YM.CF.Lat.shift adjointHom U cut i * YM.CF.Lat.shift adjointHom U cut j -
    YM.CF.Lat.shift adjointHom U cut j * YM.CF.Lat.shift adjointHom U cut i) x ≤ _
  unfold YM.CF.Lat.shift
  rw [jump_mul,jump_mul,show (advance i).trans (advance j)=(advance j).trans (advance (N:=N) i)
    by ext y : 1; change y+_+_ = y+_+_; abel,← jump_sub,rows_jump]
  simp only [advance,Equiv.coe_fn_mk,Pi.sub_apply,hop]
  rw [show seam cut (x+YM.Lattice.step i) j = seam cut x j by simp [seam,ne.symm],
    show seam cut (x+YM.Lattice.step j) i = seam cut x i by simp [seam,ne],
    Algebra.smul_mul_assoc,Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
    smul_comm (seam cut x j),← smul_sub,← smul_sub,norm_smul,norm_smul,seam_norm,seam_norm,
    one_mul,one_mul,← color_mul,← color_mul]
  exact color_comm_cost adjointHom

theorem lattice_remainder (cut : Lattice N) (U : GaugeField N) {e l : ℝ}
    (p : ∀ i j : Fin 4, i < j → ∀ x, ‖adjoint (plaquette U x i j)-1‖ ≤ e)
    (s : ∀ i j : Fin 4, i < j → ell (fun x => ‖adjoint (plaquette U x i j)-1‖) ≤ l) :
    ∃ ρ : Lattice N → ℝ, (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x ≤ 30*e) ∧
      ell ρ ≤ 30*l ∧ 1-potential ρ ≤ hermitianWilson cut U^2 := by
  have a := row_remainder (shift_transport cut U) (gamma_transport cut U)
    (fun i j hij => RowBound.mono (shift_rows cut U hij.ne) (p i j hij) (s i j hij))
  exact ⟨_,rows_pos _,a.maximum,a.total,by rw [← hermitian_is]; exact local_wilson _⟩
end

end
end Paper.LowModes
