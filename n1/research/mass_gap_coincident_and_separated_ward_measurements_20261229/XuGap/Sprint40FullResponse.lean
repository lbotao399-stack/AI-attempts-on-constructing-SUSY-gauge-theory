import XuGap.Sprint40HessianMass
import XuGap.Sprint40Collective

/-!
# The mixed two-mark coefficient of the entire fine Hessian

Opposite-chirality probes use a physical neutral bilinear, hence the
third rather than fourth power of the mesh. The original two current
profiles stay separated. No gauge-fixed history or extra measured row
is present. A signed permutation relates the two full Hessians.
-/

namespace XuGap.Sprint40

open Even4 Finset Filter Topology

/-- Tags 0 and 2 have one chirality, 1 and 3 the other. The two
off-diagonal contractions cross. The minus sign survives in the top. -/
def crossRemove (a b : ℂ) : Even4 ℂ := ⟨1, 0, -a, 0, 0, -b, 0, -(a*b)⟩

/-- The raw top equals the fully centered top termwise after integration
of the spin letters. The two remaining equal-chirality pairs have only
their onsite contacts. The original gap kills the product of contacts. -/
theorem crossSeparated (x : Even4 ℂ) (a b : ℂ)
    (h02 : x.c02 = a * x.scalar) (h13 : x.c13 = b * x.scalar) (gap : a * b = 0) :
    (wedge (crossRemove a b) x).top = x.top := by
  simp only [crossRemove, wedge, h02, h13]
  linear_combination x.scalar * gap

/-- At opposite probe chiralities the unmarked probe coefficient vanishes
by inversion. There is no contribution from the marked denominator. -/
theorem crossCoefficient (z t u q : ℂ) (hz : z ≠ 0)
    (h : wedge (singlet z 0 t 0) (singlet 1 0 0 u) = singlet z 0 t q) :
    u = q / z := by
  have e := congrArg Even4.top h
  simp only [wedge, singlet, zero_mul, mul_zero, add_zero, sub_zero] at e
  rw [eq_div_iff hz, mul_comm]
  exact e

/-- Each center has the same translated color sum. A normalized
physical bilinear carries one power of the spacing at its site. -/
theorem cubicDensity {X : Type} [Fintype X] (a u : ℂ)
    (b kernel : X → ℂ) (hb : a ^ 4 * ∑ z, b z = 1)
    (shift : ∀ z, kernel z = 3 * u) :
    3 * u = a ^ 3 * (a * ∑ z, b z * kernel z) := by
  simp_rw [shift]
  rw [← sum_mul]
  calc
    _ = (a ^ 4 * ∑ z, b z) * (3 * u) := by rw [hb, one_mul]
    _ = _ := by ring

/-- With a bounded axial reading this gives a cubic estimate. -/
theorem cubicBound (a C : ℝ) (u joint : ℂ) (ha : 0 ≤ a)
    (h : 3 * u = (a : ℂ) ^ 3 * joint) (hb : ‖joint‖ ≤ C) :
    ‖u‖ ≤ C / 3 * a ^ 3 := by
  have e := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at e
  have he : (3 : ℝ) * ‖u‖ = a ^ 3 * ‖joint‖ := by simpa using e
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3 from by positivity)
  rw [he]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a ^ 3)).trans_eq (by ring)

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The unmarked matrix has a unique nonzero entry in each row and
column. The evidence here is supplied by the untransported frame. -/
theorem permutedEntries (A B U V : Matrix E E ℂ) (π : E ≃ E)
    (l r : E → ℂ) (hl : ∀ i, ‖l i‖ = 1) (hr : ∀ j, ‖r j‖ = 1)
    (row : ∀ i e, A i e = if e = π i then l i else 0)
    (col : ∀ j e, A e j = if e = π j then r j else 0)
    (hAB : A * B = 1) (hm : B * U + V * A = 0) (i j : E) :
    ‖U i j‖ = ‖V (π i) (π j)‖ := by
  have rowi := row i
  have colj := col j
  rw [← undoLegendre A B U V hAB hm]
  simp only [Matrix.neg_apply, Matrix.mul_apply, rowi, colj, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true, mul_ite, mul_zero, norm_neg, norm_mul, hl, hr,
    one_mul, mul_one]

/-- No operator ideal identifications are needed. The mass is the
squared Frobenius norm with every entry counted. -/
noncomputable def mass (U : Matrix E E ℂ) : ℝ :=
  ∑ i, ∑ j, ‖U i j‖ ^ 2

omit [DecidableEq E] in
theorem permutedMass (U V : Matrix E E ℂ) (π : E ≃ E)
    (h : ∀ i j, ‖U i j‖ = ‖V (π i) (π j)‖) :
    mass U = mass V := by
  unfold mass
  simp_rw [h]
  have e : ∀ i, (∑ j, ‖V (π i) (π j)‖ ^ 2) = ∑ j, ‖V (π i) j‖ ^ 2 :=
    fun i => Equiv.sum_comp π (fun j => ‖V (π i) j‖ ^ 2)
  simp_rw [e]
  exact Equiv.sum_comp π (fun i => ∑ j, ‖V i j‖ ^ 2)

variable {I : Type} [Fintype I]

/-- The gauge flips leave only the 4 by 4 spin blocks for a fixed
site and color. Count the whole matrix, including both triangles. -/
theorem blockMass (U : Matrix (I × Fin 4) (I × Fin 4) ℂ)
    (off : ∀ i j, i ≠ j → ∀ p q, U (i,p) (j,q) = -U (i,p) (j,q)) :
    mass U = ∑ i, ∑ p, ∑ q, ‖U (i,p) (i,q)‖ ^ 2 := by
  unfold mass
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_eq_single_of_mem i (mem_univ i) fun j _ hj => ?_
  apply sum_eq_zero
  intro q _
  have hz : U (i,p) (j,q) = 0 := by linear_combination (off i j (Ne.symm hj) p q) / 2
  simp [hz]

theorem fullMassBound (U : Matrix (I × Fin 4) (I × Fin 4) ℂ)
    (off : ∀ i j, i ≠ j → ∀ p q, U (i,p) (j,q) = -U (i,p) (j,q))
    (B C a : ℝ) (card : (Fintype.card I : ℝ) * a ^ 4 ≤ B)
    (entry : ∀ i p q, ‖U (i,p) (i,q)‖ ≤ C * a ^ 3) :
    mass U ≤ 16 * B * C ^ 2 * a ^ 2 := by
  rw [blockMass U off]
  calc
    _ ≤ ∑ _i : I, ∑ _p : Fin 4, ∑ _q : Fin 4, (C * a ^ 3) ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (entry i p q) 2
    _ = ((Fintype.card I : ℝ) * a ^ 4) * (16 * C ^ 2 * a ^ 2) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ B * (16 * C ^ 2 * a ^ 2) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by ring

theorem fullMassLimit {J : ℕ → Type} [∀ n, Fintype (J n)]
    (U : ∀ n, Matrix (J n) (J n) ℂ)
    (B C : ℝ) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, mass (U n) ≤ 16 * B * C ^ 2 * a n ^ 2) :
    Tendsto (fun n => mass (U n)) atTop (𝓝 0) := by
  have ht := (ha.pow 2).const_mul (16 * B * C ^ 2)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun n =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) h ht

end XuGap.Sprint40

#print axioms XuGap.Sprint40.crossSeparated
#print axioms XuGap.Sprint40.crossCoefficient
#print axioms XuGap.Sprint40.cubicDensity
#print axioms XuGap.Sprint40.cubicBound
#print axioms XuGap.Sprint40.permutedEntries
#print axioms XuGap.Sprint40.permutedMass
#print axioms XuGap.Sprint40.blockMass
#print axioms XuGap.Sprint40.fullMassBound
#print axioms XuGap.Sprint40.fullMassLimit
