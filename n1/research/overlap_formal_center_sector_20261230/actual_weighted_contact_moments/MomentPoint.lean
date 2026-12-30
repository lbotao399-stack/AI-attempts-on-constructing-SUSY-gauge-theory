import MomentHaar

/-! Physical mixed contacts. The same links supply every matrix entry. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory Gauge1655 Finset
open scoped Matrix Polynomial ComplexOrder
namespace Moment1655

theorem polar_column (Y : Array36) (p : Fin 6) :
    ∑ c, ‖polar Y c p‖^2 ≤ (1 : ℝ) := by
  by_cases h : IsUnit (gram Y)
  · let P := polar Y
    have hp : P * Pᴴ = 1 := polarRows Y h
    have eq : (1 - Pᴴ * P)ᴴ * (1 - Pᴴ * P) = 1 - Pᴴ * P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        sub_mul,one_mul,mul_sub,mul_one, Matrix.mul_assoc,← Matrix.mul_assoc P,
        hp,Matrix.one_mul,sub_self,sub_zero]
    have t := Matrix.posSemidef_conjTranspose_mul_self (1 - Pᴴ * P)
    rw [eq] at t
    have v := t.diag_nonneg (i := p)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg, Matrix.mul_apply,
      Matrix.conjTranspose_apply,Complex.star_def, ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq] at v
    exact_mod_cast v
  · simp [polarZero Y h]

theorem cs {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    ‖∑ c, x c * y c‖ ≤ Real.sqrt (∑ c, ‖x c‖^2) * Real.sqrt (∑ c, ‖y c‖^2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)

variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4))

def column (U : supportSet β b) (r : Tag N) : ColourRow (N.val^4) :=
  fun x c => let Y := clover β b (e.symm x) U.val
             (if r.usePolar then polar Y else Y) c r.face

def sizeAt (U : supportSet β b) (r : Tag N) (x : Fin (N.val^4)) : ℝ :=
  if r.usePolar then 1 else Real.sqrt (∑ c, ‖clover β b (e.symm x) U.val c r.face‖^2)

theorem size_column (U : supportSet β b) (r : Tag N) (x : Fin (N.val^4)) :
    Real.sqrt (∑ c, ‖column β b e U r x c‖^2) ≤ sizeAt β b e U r x := by
  by_cases h : r.usePolar = true
  · simp only [column,sizeAt,h,if_true]
    exact Real.sqrt_le_one.mpr (polar_column _ _)
  · simp [column,sizeAt,h]

def contact (r s : Tag N) (U : supportSet β b) :=
  minorAt (experiment a β b sym e) [r] [s] U

def spinWeight (f g : Profile N) (x : Fin (N.val^4)) :=
  (a : ℂ)^4 * bilinear (sampled e f) (sampled e g) x

def envelope (f g : Profile N) : ℝ :=
  ∑ x, ‖spinWeight a e f g x‖

def localCost (r s : Tag N) (U : supportSet β b) : ℝ :=
  ∑ x, ‖spinWeight a e r.spin s.spin x‖ * (sizeAt β b e U r x * sizeAt β b e U s x)

theorem entry (r s : Tag N) (U : supportSet β b) :
    contact a β b sym e r s U = ∑ x, spinWeight a e r.spin s.spin x *
      ∑ c, column β b e U r x c * column β b e U s x c :=
  mixedTensor a (sampled e r.spin) (sampled e s.spin) (column β b e U r) (column β b e U s)

theorem entry_bound (r s : Tag N) (U : supportSet β b) :
    ‖contact a β b sym e r s U‖ ≤ localCost a β b e r s U := by
  rw [entry]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro x _
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((cs _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul (size_column β b e U r x) (size_column β b e U s x)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (size_column β b e U r x))

theorem det_two (r t s u : Tag N) (U : supportSet β b) :
    minorAt (experiment a β b sym e) [r,t] [s,u] U =
      contact a β b sym e r u U * contact a β b sym e t s U -
      contact a β b sym e r s U * contact a β b sym e t u U := by
  simp [contact,minorAt,dual,Contact1655.minor,Contact1655.dualRows,Contact1655.lastDet,
    Contact1655.alt]
  ring

theorem det_two_bound (r t s u : Tag N) (U : supportSet β b) :
    ‖minorAt (experiment a β b sym e) [r,t] [s,u] U‖ ≤
      localCost a β b e r u U * localCost a β b e t s U +
      localCost a β b e r s U * localCost a β b e t u U := by
  rw [det_two]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h := fun i j => entry_bound a β b sym e i j U
  exact add_le_add
    (mul_le_mul (h r u) (h t s) (norm_nonneg _) ((norm_nonneg _).trans (h r u)))
    (mul_le_mul (h r s) (h t u) (norm_nonneg _) ((norm_nonneg _).trans (h r s)))

theorem polar_cost (f g : Profile N) (p q : Fin 6) (U : supportSet β b) :
    localCost a β b e (polarLabel f p) (polarLabel g q) U = envelope a e f g := by
  simp [localCost,envelope,sizeAt,polarLabel]

end Moment1655
