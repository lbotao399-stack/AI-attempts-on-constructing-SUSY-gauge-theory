import Paper.BlockRows

/-! # Locate the errors in the Wilson square

Expand the six pairs as in YM.CF.Operator.Gap, WilsonFrame.cross_bound
and WilsonFrame.gap. Keep the row norms throughout the noncommutative
calculation instead of bounding the full operator by one constant. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section

section
variable {N : ℕ+}
variable {A B : FieldOp N} {e l e' l' : ℝ}

theorem Transport.unitary (a : Transport A) : A ∈ unitary _ := by
  obtain ⟨f,J,h,rfl⟩ := a
  exact jump_unitary f J h

theorem RowBound.reverse (a : RowBound (A*B-B*A) e l) :
    RowBound (B*A-A*B) e l := by rw [← neg_sub]; exact a.neg

theorem RowBound.adjoint_left (a : RowBound (A*B-B*A) e l) (h : Transport A) :
    RowBound (star A*B-B*star A) e l := by
  have u : star A*A = 1 := h.unitary.1
  have v : A*star A = 1 := h.unitary.2
  have t := (a.reverse.left h.adjoint).right h.adjoint
  rw [mul_sub,← mul_assoc (star A) A B,u,one_mul,sub_mul,
    mul_assoc (star A) (B*A),mul_assoc B A,v,mul_one] at t
  exact t

theorem RowBound.adjoint_right (a : RowBound (A*B-B*A) e l) (h : Transport B) :
    RowBound (A*star B-star B*A) e l := (a.reverse.adjoint_left h).reverse

variable {W : WilsonFrame (Component N)} {i j : Fin 4}

theorem RowBound.lap (a : RowBound (W.T i*B-B*W.T i) e l) (h : Transport (W.T i)) :
    RowBound (W.lap i*B-B*W.lap i) e l := by
  have t := (a.add (a.adjoint_left h)).half.neg
  rw [WilsonFrame.lap,sub_mul,mul_sub,one_mul,mul_one,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,add_mul,mul_add]
  convert t using 1
  module

theorem RowBound.diff (a : RowBound (W.T i*B-B*W.T i) e l) (h : Transport (W.T i)) :
    RowBound (W.diff i*B-B*W.diff i) e l := by
  have t := (a.sub (a.adjoint_left h)).half
  rw [WilsonFrame.diff,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,sub_mul,mul_sub]
  convert t using 1
  module

theorem RowBound.pair (a : RowBound (W.T i*W.T j-W.T j*W.T i) e l)
    (h : ∀ i, Transport (W.T i)) :
    RowBound (W.lap i*W.lap j+W.lap j*W.lap i -
      star (1-W.T i)*W.lap j*(1-W.T i)) (e+e) (l+l) := by
  let L := W.lap j
  let X := 1-W.T i
  have t : RowBound (W.T i*L-L*W.T i) e l := (a.reverse.lap (h j)).reverse
  have v : RowBound (star X*(X*L-L*X)) (e+e) (l+l) := by
    have r := t.reverse
    have s := r.sub (r.left (h i).adjoint)
    rw [show X*L-L*X=L*W.T i-W.T i*L by unfold X; noncomm_ring,star_sub,star_one,
      sub_mul,one_mul]
    exact s
  have w : RowBound ((L*star X-star X*L)*X) (e+e) (l+l) := by
    have r := t.adjoint_left (h i)
    have s := r.sub (r.right (h i))
    rw [show L*star X-star X*L=star (W.T i)*L-L*star (W.T i) by
      unfold X; rw [star_sub,star_one]; noncomm_ring]
    unfold X
    rw [mul_sub,mul_one]
    exact s
  rw [W.lap_factor]
  change RowBound ((1/2:ℝ) • (star X * X) * L + L * ((1/2:ℝ) • (star X*X)) -
    star X * L * X) _ _
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
  convert v.half.add w.half using 1
  simp only [mul_sub,sub_mul,mul_assoc]
  module
end

section
variable {N : ℕ+}
variable {A B : FieldOp N} {e l e' l' : ℝ}

variable {W : WilsonFrame (Component N)} {i j : Fin 4}

/-- Positive term retained from a pair of Wilson increments. -/
def retained (W : WilsonFrame (Component N)) (i j : Fin 4) : FieldOp N :=
  star (1-W.T i) * W.lap j * (1-W.T i)

/-- The other terms arise from interchanging signed shifts. -/
def defect (W : WilsonFrame (Component N)) (i j : Fin 4) : FieldOp N :=
  star (W.inc i) * W.inc j + star (W.inc j) * W.inc i - retained W i j

/-- The two Laplacian errors cost two, the two mixed commutators
cost two, and the Clifford commutator costs one. -/
theorem RowBound.cross (a : RowBound (W.T i*W.T j-W.T j*W.T i) e l)
    (ne : i ≠ j) (h : ∀ i, Transport (W.T i)) (g : ∀ i, Transport (W.gamma i)) :
    RowBound (defect W i j) (5*e) (5*l) := by
  have t (i j) : W.lap i * (W.gamma j * W.diff j) = W.gamma j * (W.lap i * W.diff j) := by
    rw [← mul_assoc, ← (W.spin_lap j i).eq, mul_assoc]
  have d (i j) : W.gamma i * W.diff i * (W.gamma j * W.diff j) =
      W.gamma i * W.gamma j * (W.diff i * W.diff j) := by
    rw [← mul_assoc, mul_assoc (W.gamma i), ← (W.spin_diff j i).eq]
    simp only [mul_assoc]
  have p := (((a.reverse.diff (h j)).reverse.lap (h i))).left (g j)
  have q := ((a.diff (h i)).reverse.lap (h j)).left (g i)
  have r := ((((a.reverse.diff (h j)).reverse.diff (h i))).left (g j)).left (g i)
  rw [← mul_assoc] at r
  convert (((a.pair h).add p).add q).sub r using 1
  · simp only [defect,W.star_inc]
    simp only [retained,WilsonFrame.inc,mul_add,sub_mul,t i j,t j i,d i j,d j i,
      W.cliff j i ne.symm,neg_mul,mul_sub,mul_assoc]
    abel
  · ring
  · ring

/-- The total error after all positive terms are subtracted. -/
def remainder (W : WilsonFrame (Component N)) : FieldOp N :=
  W.H^2-1-(retained W 0 1+retained W 0 2+retained W 0 3+retained W 1 2+
    retained W 1 3+retained W 2 3)

theorem row_remainder (h : ∀ i, Transport (W.T i)) (g : ∀ i, Transport (W.gamma i))
    (a : ∀ i j, i < j → RowBound (W.T i*W.T j-W.T j*W.T i) e l) :
    RowBound (remainder W) (30*e) (30*l) := by
  have t (i j) (hij : i<j) := (a i j hij).cross hij.ne h g
  have s := (((((t 0 1 (by decide)).add (t 0 2 (by decide))).add
    (t 0 3 (by decide))).add (t 1 2 (by decide))).add (t 1 3 (by decide))).add
    (t 2 3 (by decide))
  convert s using 1
  · rw [remainder,pow_two,W.H_square]
    simp only [WilsonFrame.H0,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
      add_zero,star_add,star_neg,star_one,add_mul,mul_add,mul_one,one_mul,neg_mul,mul_neg,
      W.self_inc,defect,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
      show ((2:Fin 3).succ) = 3 by decide]
    abel
  · ring
  · ring
end

end
end Paper.LowModes
