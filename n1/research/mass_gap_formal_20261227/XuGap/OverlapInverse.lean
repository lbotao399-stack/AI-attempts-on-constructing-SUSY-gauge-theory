import XuGap.PhysicalWilson
import XuGap.PolarSign
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The half-overlap and its free inverse

For the free links, the Wilson modulus is at least one. If
the unitary polar factor had eigenvalue -1, the real part of
the negative Wilson operator on that vector would be at most
minus the norm squared. The antiperiodic seam forces a strict
inequality in the opposite direction.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S] (F : SpinTransport S)

def SpinTransport.polarStep := F.grade * polarSign F.kernel

def SpinTransport.halfOverlap := (1/2 : ℝ) • (1 + F.polarStep)

theorem SpinTransport.polar_unitary
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2) :
    F.polarStep ∈ unitary _ :=
  (unitary _).mul_mem F.grade_unitary (polarSign_unitary F.kernel_star h)

theorem SpinTransport.polar_factor
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2) :
    F.negativeWilson = F.polarStep * cfc (abs : ℝ → ℝ) F.kernel := by
  rw [SpinTransport.polarStep, mul_assoc, polarSign_factor F.kernel_star h,
    SpinTransport.kernel, ← mul_assoc, F.grade_square, one_mul]

theorem SpinTransport.polar_grade :
    star F.polarStep * F.grade = F.grade * F.polarStep := by
  rw [SpinTransport.polarStep, StarMul.star_mul, polarSign_star, F.grade_star, mul_assoc,
    F.grade_square, mul_one, ← mul_assoc, F.grade_square, one_mul]

theorem SpinTransport.half_grade :
    star F.halfOverlap * F.grade = F.grade * F.halfOverlap := by
  rw [SpinTransport.halfOverlap, star_smul, star_trivial, star_add, star_one,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    F.polar_grade]

theorem SpinTransport.half_identity
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2) :
    F.halfOverlap + star F.halfOverlap =
    (2 : ℝ) • (star F.halfOverlap * F.halfOverlap) := by
  have ha := unitary.star_mul_self_of_mem (F.polar_unitary h)
  rw [SpinTransport.halfOverlap, star_smul, star_trivial, star_add, star_one,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, one_mul, mul_add, mul_one, ha]
  module

theorem SpinTransport.half_gw
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2) :
    F.halfOverlap * F.grade + F.grade * F.halfOverlap =
    (2 : ℝ) • (F.halfOverlap * F.grade * F.halfOverlap) := by
  have he : F.halfOverlap * F.grade = F.grade * star F.halfOverlap := by
    calc
      _ = F.grade * (F.grade * F.halfOverlap) * F.grade := by
        rw [← mul_assoc F.grade, F.grade_square, one_mul]
      _ = _ := by
        rw [← F.half_grade, mul_assoc, mul_assoc (star F.halfOverlap), F.grade_square, mul_one]
  rw [he, ← mul_add, add_comm (star F.halfOverlap), F.half_identity h,
    Algebra.mul_smul_comm, mul_assoc]

theorem SpinTransport.real_direction (v : SpinSpace S) (i : Fin 4) :
    realForm v (F.direction i) = realForm v (F.second i) := by
  have h := realForm_star v (F.direction i)
  rw [F.direction_star, SpinTransport.direction, realForm_sub, realForm_add] at h
  rw [SpinTransport.direction, realForm_add]
  linarith

local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := S))

theorem SpinTransport.real_second (v : SpinSpace S) (i : Fin 4) :
    realForm v (F.second i) = 1/2 * ‖opS (1 - F.step i) v‖ ^ 2 := by
  rw [F.second_factor, realForm_scale, realForm_square]

theorem SpinTransport.strict_real (v : SpinSpace S)
    (h : opS (1 - F.step 0) v ≠ 0) :
    -(‖v‖ ^ 2) < realForm v F.negativeWilson := by
  have hp : 0 < ‖opS (1 - F.step 0) v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h)
  have hn : realForm v (-1) = -(‖v‖^2) := by
    rw [realForm, map_neg, map_one, ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply,
      inner_neg_right, Complex.neg_re]
    exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) v)
  simp only [SpinTransport.negativeWilson, Fin.sum_univ_four, realForm_add, hn,
    F.real_direction, F.real_second]
  linarith only [hp, sq_nonneg ‖opS (1 - F.step 1) v‖, sq_nonneg ‖opS (1 - F.step 2) v‖,
    sq_nonneg ‖opS (1 - F.step 3) v‖]

theorem SpinTransport.no_zero_of_strict (v : SpinSpace S)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 ≤ r ^ 2)
    (hv : opS (1 - F.step 0) v ≠ 0) : opS F.halfOverlap v ≠ 0 := by
  have hgap : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2 :=
    fun {_} hr => le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1) (h hr)
  intro hz
  rw [SpinTransport.halfOverlap, ← Complex.coe_smul (1/2 : ℝ), map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_zero] at hz
  have hm := hz.resolve_left (by norm_num)
  rw [map_add, map_one, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at hm
  have he : opS F.polarStep v = -v := eq_neg_of_add_eq_zero_right hm
  have he' : opS (star F.polarStep) v = -v := by
    have ht := unitary.star_mul_self_of_mem (F.polar_unitary hgap)
    calc
      _ = -(opS (star F.polarStep) (opS F.polarStep v)) := by rw [he, map_neg, neg_neg]
      _ = _ := by rw [← ContinuousLinearMap.mul_apply, ← map_mul, ht, map_one,
        ContinuousLinearMap.one_apply]
  have hb := F.strict_real v hv
  rw [F.polar_factor hgap, realForm, map_mul, ContinuousLinearMap.mul_apply] at hb
  have hh := realForm_star_right v (opS (cfc (abs : ℝ → ℝ) F.kernel) v) (star F.polarStep)
  rw [star_star, he', inner_neg_left, Complex.neg_re] at hh
  rw [hh] at hb
  exact (not_lt_of_ge (neg_le_neg (absolute_realForm_lower F.kernel_star h v))) hb

def physicalOverlap {n : ℕ} [NeZero n] (U : BoxGauge n) : CBlock (FullSlot n) :=
  (physicalFrame U).halfOverlap

theorem physicalOverlap_free_det (n : ℕ) [NeZero n] :
    (physicalOverlap (1 : BoxGauge n)).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w : SpinSpace (FullSlot n) := (EuclideanSpace.equiv _ ℂ).symm v
  let G := physicalFrame (1 : BoxGauge n)
  have hw : (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n)) (1 - G.step 0) w ≠ 0 := by
    intro ha
    have he : ((1 - fullShift (1 : BoxGauge n) 0) *ᵥ v) = 0 :=
      congrArg (EuclideanSpace.equiv (FullSlot n) ℂ) ha
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at he
    exact hv (fullShift_no_fixed 0 v he.symm)
  apply G.no_zero_of_strict w free_kernel_gap hw
  exact congrArg (EuclideanSpace.equiv (FullSlot n) ℂ).symm hz

end XuGap

#print axioms XuGap.SpinTransport.polar_unitary
#print axioms XuGap.SpinTransport.polar_factor
#print axioms XuGap.SpinTransport.polar_grade
#print axioms XuGap.SpinTransport.half_grade
#print axioms XuGap.SpinTransport.half_identity
#print axioms XuGap.SpinTransport.half_gw
#print axioms XuGap.SpinTransport.real_direction
#print axioms XuGap.SpinTransport.real_second
#print axioms XuGap.SpinTransport.strict_real
#print axioms XuGap.SpinTransport.no_zero_of_strict
#print axioms XuGap.physicalOverlap_free_det
