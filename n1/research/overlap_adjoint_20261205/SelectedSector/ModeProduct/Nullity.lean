import ModeProduct.Path

/-! The same Gram eigenbasis diagonalizes the massive Gram matrix. This gives a positive product formula for the fourth power of the actual Pfaffian. -/
namespace XuGap.ModeProduct
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
local notation "D" => overlap U
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (lo : 2 ≤ n) (even : Even n)
local notation "V" => frame D
local notation "d" => spectrum D
local notation "M" => massive U m
local notation "p" => fun t => Complex.re (vacuum U t)
open PowerTrace (along det_along)

theorem scale {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix.unitaryGroup ι ℂ)
    (e : ι → ℝ) (c : ℝ) :
    (c:ℂ) • along W e = along W (fun i => c * e i) := by
  unfold along
  rw [← map_smul,← Matrix.diagonal_smul]
  simp only [Complex.ofReal_mul]
  rfl

include g in
theorem complement : star (1-D)*(1-D) = 1 - star D * D := by
  rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,actual_overlap_circle β U g]
  module

include g in
theorem grams :
    star M*M = along V (fun i => d i + m^2 * (1-d i)) := by
  rw [MassPair.gram β U g,complement β U g,diagonalize,← PowerTrace.one V,
    PowerTrace.sub,scale,PowerTrace.add]

include g hm u even in
theorem product_formula :
    (p m)^4 = ∏ i, (d i + m^2*(1-d i)) := by
  have a := congrArg (fun A => Complex.re (Matrix.det A)) (grams β U g m)
  rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,
    ← MassPair.square β U g m hm u even,MassPair.real β U g,
    star_pow,Complex.star_def,Complex.conj_ofReal,← pow_add,← Complex.ofReal_pow,
    Complex.ofReal_re,det_along,Complex.ofReal_re] at a
  exact a

end

/-! For any positive comparison mass not exceeding one, optimizing at each field recovers or improves the massive vacuum bound. The excess of the cutoff product is supported only below the threshold. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
local notation "D" => overlap U
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (lo : 2 ≤ n) (even : Even n)
local notation "V" => frame D
local notation "d" => spectrum D
local notation "M" => massive U m
local notation "p" => fun t => Complex.re (vacuum U t)
open PowerTrace (along det_along)
variable (r : ℝ) (hr : 0 < r)

theorem at_scale {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (z : 0 ≤ m) (h : m ≤ 1) :
    (capped (Real.sqrt m) x)^4 ≤ x + m^2*(1-x) := by
  have w := sub_nonneg.mpr b
  unfold capped
  rcases le_total (Real.sqrt m) (weight x) with e|e
  · rw [max_eq_right e,root a]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_left e,show 4=2*2 by decide,pow_mul,Real.sq_sqrt z]
    nlinarith [mul_nonneg a (sub_nonneg.mpr (pow_le_one₀ z h (n:=2)))]

include g hm u lo even in
theorem comparison :
    product D (Real.sqrt m) ≤ p m := by
  have c := ActualU2ChargeOrientation.actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g m hm u
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) c.le
  rw [product_formula β U g m hm u even,product,← Finset.prod_pow]
  exact Finset.prod_le_prod (fun _ _ => by positivity)
    (fun i _ => at_scale m (nonnegative D i) (interval D (dirac U) i) hm.le u)

include g hm u lo even in
theorem recovery (k : ℕ) :
    leading D k ≤ p m / (Real.sqrt m)^k :=
  (optimal D k (Real.sqrt m) (Real.sqrt_pos.mpr hm)).trans
    (div_le_div_of_nonneg_right (comparison β U g m hm u lo even) (by positivity))

include g lo even in
theorem unchanged (d0 : ∀ i, r ≤ weight (d i)) :
    product D r = p masslessTuning := by
  dsimp only
  rw [← vacuum_zero β U g lo even,leading_zero,product,product]
  exact Finset.prod_congr rfl (fun i _ => (max_eq_right (d0 i)).trans
    (max_eq_right (show 0 ≤ weight (d i) from Real.sqrt_nonneg _)).symm)

end

/-! For indices up to the matrix dimension the optimized factor is positive precisely when all null modes can be absorbed by the unrestricted slots. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A
variable (k : ℕ)
local notation "v" => fun i => weight (spectrum A i)

theorem weight_zero (i : ι) : v i = 0 ↔ spectrum A i = 0 := by
  constructor
  · intro e
    have d := root (nonnegative A i)
    rw [show weight (spectrum A i) = 0 from e,zero_pow (by decide : 4 ≠ 0)] at d
    exact d.symm
  · intro e
    simp [e,weight]

theorem positive_iff (h : k ≤ Fintype.card ι) :
    0 < leading A k ↔ (Finset.univ.filter (fun i => spectrum A i = 0)).card ≤ k := by
  constructor
  · intro t
    by_contra! d
    exact t.ne' (vanish A k d)
  intro r
  obtain ⟨s,a,b,c⟩ := largest A k h
  rw [c]
  apply Finset.prod_pos
  intro i e
  by_contra! z
  have v0 (l : ι) : 0 ≤ v l := Real.sqrt_nonneg _
  have u : insert i s ⊆ Finset.univ.filter (fun l => spectrum A l = 0) := by
    intro l w
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(weight_zero A l).mp ?_⟩
    rcases Finset.mem_insert.mp w with rfl|w
    · exact le_antisymm z (v0 _)
    exact le_antisymm ((b l w i e).trans z) (v0 l)
  have t := (Finset.card_le_card u).trans r
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp e),a] at t
  omega

end

end
end XuGap.ModeProduct
#print axioms XuGap.ModeProduct.scale
#print axioms XuGap.ModeProduct.complement
#print axioms XuGap.ModeProduct.grams
#print axioms XuGap.ModeProduct.product_formula
#print axioms XuGap.ModeProduct.at_scale
#print axioms XuGap.ModeProduct.comparison
#print axioms XuGap.ModeProduct.recovery
#print axioms XuGap.ModeProduct.unchanged
#print axioms XuGap.ModeProduct.weight_zero
#print axioms XuGap.ModeProduct.positive_iff
