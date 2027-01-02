import ModeProduct.Basis

/-! Determinant representation of the product with the singular values cut off from below. This representation is continuous in the original matrix, even across degeneracies. -/
namespace XuGap.ModeProduct
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A
variable (r : ℝ) (hr : 0 < r)

theorem capped_det :
    product A r = (cfc (capped r) L).det.re := by
  rw [evaluate,det_along,Complex.ofReal_re,product]

theorem continuous_product [Nonempty ι] :
    Continuous (fun M : Matrix ι ι ℂ => product M r) := by
  have h : Continuous (fun M : Matrix ι ι ℂ => star M * M) :=
    continuous_star.mul continuous_id
  have f : Continuous (capped r) := by unfold capped weight; fun_prop
  have z : Continuous (fun M : Matrix ι ι ℂ => cfc (capped r) (star M*M)) :=
    h.cfc_of_mem_nhdsSet (s:=Set.univ) _ Filter.univ_mem
      (fun M => (hermitian M).isSelfAdjoint) f.continuousOn
  simp only [capped_det]
  exact Complex.continuous_re.comp z.matrix_det

theorem continuous_mass :
    Continuous (fun t : ℝ => product A t) := by
  unfold product capped
  fun_prop

theorem monotone_mass : Monotone (product A) := by
  intro x y h
  exact Finset.prod_le_prod (fun _ _ => le_trans (Real.sqrt_nonneg _) (le_max_right _ _))
    (fun _ _ => max_le_max_right _ h)

theorem at_zero :
    product A 0 ^ 4 = (star A*A).det.re := by
  rw [product,← Finset.prod_pow,diagonalize,det_along,Complex.ofReal_re]
  exact Finset.prod_congr rfl (fun i _ => by
    rw [capped,max_eq_right (show 0 ≤ weight (spectrum A i) from Real.sqrt_nonneg _),
      root (nonnegative A i)])

theorem product_nonneg : 0 ≤ product A r :=
  Finset.prod_nonneg fun _ _ => (Real.sqrt_nonneg _).trans (le_max_right _ _)

theorem upper [Nonempty ι] (a : ‖A‖ ≤ 1) (h : r ≤ 1) : product A r ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (Real.sqrt_nonneg _).trans (le_max_right _ _))
    (fun i _ => max_le h (unit (interval A a i)))

end

/-! Minimize the interpolation estimate over all positive row scales. The infimum is measurable by its open strict sublevel sets. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A
variable (k : ℕ)
local notation "v" => fun i => weight (spectrum A i)

def leading := ⨅ x : Set.Ioi (0:ℝ), product A x.1 / x.1^k

theorem lower :
    BddBelow (Set.range (fun x : Set.Ioi (0:ℝ) => product A x.1 / x.1^k)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,rfl⟩
  exact div_nonneg (product_nonneg _ _) (pow_nonneg (le_of_lt x.property) _)

theorem leading_nonneg : 0 ≤ leading A k :=
  le_ciInf (fun x => div_nonneg (product_nonneg _ _) (pow_nonneg (le_of_lt x.property) _))

theorem optimal (r : ℝ) (hr : 0 < r) :
    leading A k ≤ product A r / r^k := ciInf_le (lower A k) ⟨r,hr⟩

theorem characterization (b : ℝ) :
    b ≤ leading A k ↔ ∀ r : ℝ, 0 < r → b * r^k ≤ product A r := by
  constructor
  · intro h r hr
    exact (le_div_iff₀ (pow_pos hr k)).mp (h.trans (optimal A k r hr))
  · intro h
    exact le_ciInf (fun x => (le_div_iff₀ (pow_pos x.property k)).mpr (h x.1 x.property))

theorem sublevel [Nonempty ι] (b : ℝ) :
    IsOpen {M : Matrix ι ι ℂ | leading M k < b} := by
  rw [isOpen_iff_forall_mem_open]
  intro M h
  have d : ¬ b ≤ leading M k := not_le.mpr h
  rw [characterization] at d
  push Not at d
  obtain ⟨r,hr,a⟩ := d
  refine ⟨{A | product A r < b * r^k},?_,
    isOpen_lt (continuous_product r) continuous_const,a⟩
  intro K c
  exact lt_of_le_of_lt (optimal K k r hr) ((div_lt_iff₀ (pow_pos hr k)).mpr c)

theorem leading_le [Nonempty ι] (a : ‖A‖ ≤ 1) : leading A k ≤ 1 := by
  refine (optimal A k 1 zero_lt_one).trans ?_
  rw [one_pow,div_one]
  exact upper A 1 a le_rfl

end

end
end XuGap.ModeProduct
#print axioms XuGap.ModeProduct.capped_det
#print axioms XuGap.ModeProduct.continuous_product
#print axioms XuGap.ModeProduct.continuous_mass
#print axioms XuGap.ModeProduct.monotone_mass
#print axioms XuGap.ModeProduct.at_zero
#print axioms XuGap.ModeProduct.product_nonneg
#print axioms XuGap.ModeProduct.upper
#print axioms XuGap.ModeProduct.leading
#print axioms XuGap.ModeProduct.lower
#print axioms XuGap.ModeProduct.leading_nonneg
#print axioms XuGap.ModeProduct.optimal
#print axioms XuGap.ModeProduct.characterization
#print axioms XuGap.ModeProduct.sublevel
#print axioms XuGap.ModeProduct.leading_le
