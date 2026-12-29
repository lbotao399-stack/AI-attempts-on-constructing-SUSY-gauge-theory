import XuGap.Sprint19WindowPrice

/-!
# Holding physical coordinates in a finite Gaussian record

The injection lists the still integrated coordinates. A fixed base point
specifies all the others. Completing the square in the *joint precision*
gives an exact normalized slice for every base point, including hard data
of marginal measure zero. This is a pointwise density calculation.
-/

noncomputable section
namespace XuGap.Sprint19
open Matrix MeasureTheory Real
open scoped Matrix

namespace Slice
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  (e : T ↪ I)

def push (x : T → ℝ) : I → ℝ := fun i => ∑ j, if e j = i then x j else 0

omit [Fintype I] [DecidableEq T] in
theorem push_at (x : T → ℝ) (j : T) : push e x (e j) = x j := by
  unfold push
  rw [Finset.sum_eq_single j]
  · exact if_pos rfl
  · intro i _ hij
    exact if_neg (fun h => hij (e.injective h))
  · simp

omit [Fintype I] [DecidableEq T] in
theorem push_off (x : T → ℝ) {i : I} (h : i ∉ Set.range e) : push e x i = 0 := by
  exact Finset.sum_eq_zero fun j _ => if_neg (fun hj => h ⟨j, hj⟩)

omit [Fintype I] [DecidableEq T] in
theorem push_sub (x y : T → ℝ) : push e (x - y) = push e x - push e y := by
  funext i
  simp only [push, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp

omit [DecidableEq T] in
theorem adjoint (x : T → ℝ) (v : I → ℝ) : push e x ⬝ᵥ v = x ⬝ᵥ (v ∘ e) := by
  simp only [push, dotProduct, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq T] in
theorem isometry (x : T → ℝ) : push e x ⬝ᵥ push e x = x ⬝ᵥ x := by
  rw [adjoint, show push e x ∘ e = x from funext (push_at e x)]

omit [DecidableEq T] in
theorem restrict_mul (Q : Matrix I I ℝ) (x : T → ℝ) :
    (Q *ᵥ push e x) ∘ e = Q.submatrix e e *ᵥ x := by
  funext i
  change Q (e i) ⬝ᵥ push e x = (Q (e i) ∘ e) ⬝ᵥ x
  rw [dotProduct_comm, adjoint, dotProduct_comm]

omit [DecidableEq I] [DecidableEq T] in
theorem restrict_dot (v : I → ℝ) : (v ∘ e) ⬝ᵥ (v ∘ e) ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  rw [← Finset.sum_map (f := fun i => v i * v i) (e := e)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => mul_self_nonneg _

variable {k u : ℝ} {A : Chart I} (hA : Band A.C k u)

omit [DecidableEq T] in
theorem block_band (h : Band A.C k u) : Band (A.Q.submatrix e e) u k := by
  refine ⟨h.upos, h.kpos, ?_, ?_, ?_⟩
  · ext i j
    exact congrArg (fun M : Matrix I I ℝ => M (e i) (e j)) A.qsymm
  · intro x
    have hq : A.Q = A.C⁻¹ := (Matrix.inv_eq_left_inv A.left).symm
    have l := h.inverse_lower (push e x)
    rw [← hq, isometry, adjoint, restrict_mul, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ h.upos, mul_comm _ u] at l
    exact l
  · intro x
    have l := (Chart.precision_bound (A := A) h (push e x)).1
    rw [isometry, adjoint, restrict_mul] at l
    exact l

def fiber (h : Band A.C k u) (s : I → ℝ) : Chart T where
  C := (A.Q.submatrix e e)⁻¹
  Q := A.Q.submatrix e e
  m := (A.Q.submatrix e e)⁻¹ *ᵥ ((A.Q *ᵥ (A.m - s)) ∘ e)
  symm := by rw [transpose_nonsing_inv, (block_band e (A := A) h).symm]
  qsymm := (block_band e (A := A) h).symm
  left := mul_nonsing_inv _ (block_band e (A := A) h).unit_det
  right := nonsing_inv_mul _ (block_band e (A := A) h).unit_det
  lower := ⟨1 / u, one_div_pos.mpr h.upos, fun v => by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h.upos, mul_comm _ u]
    exact (block_band e (A := A) h).floor v⟩

/-- The vector from the joint mean to the most likely point at this held value. -/
def residual (h : Band A.C k u) (s : I → ℝ) : I → ℝ :=
  s + push e (fiber e (A := A) h s).m - A.m

theorem stationary (s : I → ℝ) :
    (A.Q *ᵥ residual e (A := A) hA s) ∘ e = 0 := by
  let X := fiber e (A := A) hA s
  have hx : X.Q *ᵥ X.m = (A.Q *ᵥ (A.m - s)) ∘ e := by
    change X.Q *ᵥ (X.C *ᵥ _) = _
    rw [mulVec_mulVec, X.left, one_mulVec]
  rw [show residual e (A := A) hA s = push e X.m - (A.m - s) by
    change s + push e X.m - A.m = _; abel, mulVec_sub]
  change ((A.Q *ᵥ push e X.m) ∘ e) - ((A.Q *ᵥ (A.m - s)) ∘ e) = 0
  rw [restrict_mul]
  exact sub_eq_zero.mpr hx

theorem square_split (s : I → ℝ) (x : T → ℝ) :
    let X := fiber e (A := A) hA s
    let d := residual e (A := A) hA s
    let v := s + push e x - A.m
    v ⬝ᵥ A.Q *ᵥ v = d ⬝ᵥ A.Q *ᵥ d + (x - X.m) ⬝ᵥ X.Q *ᵥ (x - X.m) := by
  intro X d v
  have eq : v = d + push e (x - X.m) := by
    rw [push_sub]
    change s + push e x - A.m = s + push e X.m - A.m + (push e x - push e X.m)
    abel
  have z : push e (x - X.m) ⬝ᵥ A.Q *ᵥ d = 0 := by
    rw [adjoint, show (A.Q *ᵥ d) ∘ e = 0 from stationary e hA s, dotProduct_zero]
  have z' : d ⬝ᵥ A.Q *ᵥ push e (x - X.m) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, A.qsymm, dotProduct_comm, z]
  rw [eq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, z, z',
    zero_add, add_zero, adjoint, restrict_mul]
  rfl

theorem factor (a : ℝ) (s : I → ℝ) (x : T → ℝ) :
    let X := fiber e (A := A) hA s
    let d := residual e (A := A) hA s
    A.pdf a (s + push e x) =
      exp (-(a / 2) * (d ⬝ᵥ A.Q *ᵥ d)) / A.mass a * X.weight a x := by
  intro X d
  unfold Chart.pdf Chart.weight
  rw [square_split e hA s x, mul_add, Real.exp_add, div_mul_eq_mul_div]

theorem normalized_slice {a : ℝ} (ha : 0 < a) (s : I → ℝ) (x : T → ℝ) :
    0 < (∫ t, A.pdf a (s + push e t)) ∧
    A.pdf a (s + push e x) / (∫ t, A.pdf a (s + push e t)) =
      (fiber e (A := A) hA s).pdf a x := by
  let X := fiber e (A := A) hA s
  let d := residual e (A := A) hA s
  let c := exp (-(a / 2) * (d ⬝ᵥ A.Q *ᵥ d)) / A.mass a
  have hc : 0 < c := div_pos (exp_pos _) (A.mass_pos ha)
  have f (t : T → ℝ) : A.pdf a (s + push e t) = c * X.weight a t := factor e hA a s t
  simp_rw [f]
  rw [integral_const_mul]
  exact ⟨mul_pos hc (X.mass_pos ha), mul_div_mul_left _ _ hc.ne'⟩

end Slice
end XuGap.Sprint19

#print axioms XuGap.Sprint19.Slice.push_at
#print axioms XuGap.Sprint19.Slice.push_off
#print axioms XuGap.Sprint19.Slice.push_sub
#print axioms XuGap.Sprint19.Slice.adjoint
#print axioms XuGap.Sprint19.Slice.isometry
#print axioms XuGap.Sprint19.Slice.restrict_mul
#print axioms XuGap.Sprint19.Slice.restrict_dot
#print axioms XuGap.Sprint19.Slice.block_band
#print axioms XuGap.Sprint19.Slice.fiber
#print axioms XuGap.Sprint19.Slice.residual
#print axioms XuGap.Sprint19.Slice.stationary
#print axioms XuGap.Sprint19.Slice.square_split
#print axioms XuGap.Sprint19.Slice.factor
#print axioms XuGap.Sprint19.Slice.normalized_slice
