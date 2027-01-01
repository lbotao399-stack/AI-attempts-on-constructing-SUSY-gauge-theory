import NativeBound.Logarithm

/-! The original field scale and the independent fermion scale are both charged before restoring physical units. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {x : ℝ}

def sizeAt (tr : Trajectory) (x : ℝ) (n : ℕ) :=
  Real.exp ((Real.log (Real.log (reference tr x n)))^2)

def gluon (tr : Trajectory) (x : ℝ) (n : ℕ) :=
  reference tr x n ^ (-(1:ℝ)/2) * sizeAt tr x n

theorem at_least (tr : Trajectory) (x : ℝ) (n : ℕ) :
    1 ≤ sizeAt tr x n :=
  Real.one_le_exp_iff.mpr (sq_nonneg _)

theorem positive (m : Antitone tr.a) (p : 1 < x) (n : ℕ) :
    0 < gluon tr x n :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans (p.trans_le (start_le m x n))) _)
    (Real.exp_pos _)

theorem inverse_size (m : Antitone tr.a) (p : 1 < x) (n : ℕ) :
    (gluon tr x n)⁻¹ ≤ reference tr x n := by
  have u := p.trans_le (start_le m x n)
  rw [gluon,mul_inv,show -(1:ℝ)/2 = -(1/2) by ring,
      Real.rpow_neg (zero_lt_one.trans u).le,inv_inv]
  refine (mul_le_of_le_one_right (Real.rpow_nonneg (zero_lt_one.trans u).le _)
    (inv_le_one_of_one_le₀ (at_least tr x n))).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le u.le (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    (Real.rpow_one _).le

theorem stencil_cost (m : Antitone tr.a) (p : 1 < x) (h : ℕ → ℝ) (b : ∀ n, 1 ≤ h n)
    (r k : ℕ) :
    Subpower tr (fun n => (h n)⁻¹ ^ k * (gluon tr x n)⁻¹ ^ r) := by
  have e : Subpower tr (fun n => (h n)⁻¹) :=
    (constant tr zero_le_one).below (fun n => inv_nonneg.mpr (zero_le_one.trans (b n)))
      (fun n => inv_le_one_of_one_le₀ (b n))
  have f : Subpower tr (fun n => (gluon tr x n)⁻¹) :=
    (reference_cost m (zero_le_one.trans p.le)).below
      (fun n => (inv_pos.mpr (positive m p n)).le) (inverse_size m p)
  exact (e.power k).mul (f.power r)

end NativeBound

#print axioms NativeBound.at_least
#print axioms NativeBound.positive
#print axioms NativeBound.inverse_size
#print axioms NativeBound.stencil_cost
