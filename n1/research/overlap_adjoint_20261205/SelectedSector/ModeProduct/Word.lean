import ModeProduct.Rank

/-! Use the physical charge and the original ordered orientation. At zero unrestricted positions the optimized factor equals the nonnegative Pfaffian. -/
namespace XuGap.ModeProduct
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
local notation "D" => overlap U
variable (r : ℝ) (hr : 0 < r)
local notation "T" => changeBasis D r

theorem dirac : ‖D‖ ≤ 1 := by
  have d := BareBound.dirac masslessTuning U
  rwa [massive_zero,show max 1 |masslessTuning|=1 by norm_num [masslessTuning]] at d

include g in
theorem form : (T)ᵀ * majoranaMatrix U masslessTuning * T = charge * (D*T^2) := by
  have nrm : Commute (star D) D := actual_overlap_normal β U g
  have b := bilinear D nrm _ PowerTrace.charge_unitary
    (actual_overlap_charge_bilinear β U g) (factor r)
  change (T)ᵀ * charge = charge * T at b
  have e : Commute T D := commute D nrm _
  rw [majoranaMatrix,massive_zero,← mul_assoc,b,mul_assoc charge,e.eq,mul_assoc,
    mul_assoc,pow_two]

include g hr in
theorem contraction : ‖(T)ᵀ * majoranaMatrix U masslessTuning * T‖ ≤ 1 := by
  rw [form β U g]
  exact (norm_mul_le _ _).trans (mul_le_one₀ (BareBound.op_one
    PowerTrace.charge_unitary).le (norm_nonneg _) (kinetic_norm D r hr))

include hr in
theorem cancel : (orderedMatrix T).det * (product D r : ℂ) = 1 := by
  have e : (orderedMatrix T).det = (T).det := Matrix.det_reindex_self (slotOrder n) T
  rw [e,determinant,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
    (positive_product D r hr).ne')]

include g in
theorem vacuum_zero (lo : 2 ≤ n) (even : Even n) :
    leading D 0 = (vacuum U masslessTuning).re := by
  rw [leading_zero]
  have a := at_zero D
  rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,
    ← MassPair.square_zero β U g even,MassPair.real β U g,
    star_pow,Complex.star_def,Complex.conj_ofReal,← pow_add,← Complex.ofReal_pow,
    Complex.ofReal_re] at a
  exact (pow_left_inj₀ (product_nonneg D 0)
    (ActualU2ChargeOrientation.actual_pointwise_massless_nonnegative ⟨n,lo,even⟩ β U g) (by decide : 4 ≠ 0)).mp a

end

/-! Optimize after multiplying all row bounds. Zero test norms and zero comparison factors need no division. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A
variable (k : ℕ)
local notation "v" => fun i => weight (spectrum A i)

theorem optimize {x b : ℝ} (a : 0 ≤ b)
    (f : ∀ r : ℝ, 0 < r → x ≤ product A r / r^k * b) :
    x ≤ leading A k * b := by
  rcases a.eq_or_lt with e|e
  · simpa [← e] using f 1 zero_lt_one
  rw [← div_le_iff₀ e]
  exact le_ciInf (fun r => (div_le_iff₀ e).mpr (f r.1 r.property))

theorem overfull (h : Fintype.card ι < k) (a : ∀ i, v i ≤ 1) :
    leading A k = 0 := by
  apply le_antisymm _ (leading_nonneg A k)
  have d := Nat.sub_pos_of_lt h
  have t : Filter.Tendsto (fun x : ℝ => (1/x)^(k-Fintype.card ι)) Filter.atTop (nhds 0) := by
    have z : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    simpa [one_div,zero_pow d.ne'] using z.pow (k-Fintype.card ι)
  apply ge_of_tendsto t
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with r hr
  have e : product A r = r^(Fintype.card ι) := by
    rw [saturate A Finset.univ r (fun i _ => (a i).trans hr)]
    simp
  refine (optimal A k r (zero_lt_one.trans_le hr)).trans_eq ?_
  rw [e,div_pow,one_pow,div_eq_div_iff (by positivity) (by positivity),← pow_add,
    Nat.add_sub_of_le h.le,one_mul]

end

/-! The massless field word uses the optimized product at the number of unrestricted positions. Equation factors may be interleaved at any other positions. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
local notation "D" => overlap U
variable (r : ℝ) (hr : 0 < r)
local notation "T" => changeBasis D r
open OrderedBound (length right)
variable {k : ℕ} (F : Fin k → Slot n → ℂ) (s : Finset (Fin k)) (B : Fin k → ℝ)
    (b : ∀ i ∈ s, length (F i) ≤ B i)
    (e : ∀ i ∉ s, ∃ f : Slot n → ℂ, F i = f ᵥ* overlap U ∧ length f ≤ B i)
local notation "costs" => fun i => (ite (i ∈ s) r⁻¹ 1) * B i

include g hr in
theorem word :
    ‖fieldWord U masslessTuning k F‖ ≤ product D r * ∏ i, length (F i ᵥ* T) := by
  have z := RelativeWord.transported F _ _ _ (contraction β U g r hr) (cancel U r hr)
  rw [Complex.norm_real,Real.norm_of_nonneg (positive_product D r hr).le] at z
  exact z

omit [NeZero n] in
theorem costs_product : (∏ i, costs i) = (r^s.card)⁻¹ * ∏ i, B i := by
  rw [Finset.prod_mul_distrib,← Finset.prod_filter]
  simp

include b e

theorem nonneg_row (i : Fin k) : 0 ≤ B i := by
  by_cases d : i ∈ s
  · exact (OrderedBound.positive _).trans (b i d)
  obtain ⟨f,_,c⟩ := e i d
  exact (OrderedBound.positive _).trans c

include g in
theorem mixed :
    ‖fieldWord U masslessTuning k F‖ ≤ leading D s.card * ∏ i, B i := by
  apply optimize _ _ (Finset.prod_nonneg (fun i _ => nonneg_row U F s B b e i))
  intro y hy
  rw [div_eq_mul_inv,mul_assoc,← costs_product y s B]
  refine (word β U g y hy F).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => OrderedBound.positive _) (fun i _ => ?_))
    (product_nonneg _ _))
  by_cases d : i ∈ s
  · rw [if_pos d]
    exact (right _ _).trans (mul_le_mul (cost _ _ hy) (b _ d)
      (OrderedBound.positive _) (by positivity))
  obtain ⟨f,t,c⟩ := e i d
  rw [if_neg d,one_mul,t,vecMul_vecMul]
  exact (right _ _).trans ((mul_le_of_le_one_left (OrderedBound.positive _)
    (derivative_norm _ _ hy (dirac U))).trans c)

include g in
theorem null (a : s.card < (Finset.univ.filter (fun i => spectrum D i = 0)).card) :
    fieldWord U masslessTuning k F = 0 := by
  have z := mixed β U g F s B b e
  rw [vanish D s.card a,zero_mul] at z
  exact norm_le_zero_iff.mp z

end

end
end XuGap.ModeProduct
#print axioms XuGap.ModeProduct.dirac
#print axioms XuGap.ModeProduct.form
#print axioms XuGap.ModeProduct.contraction
#print axioms XuGap.ModeProduct.cancel
#print axioms XuGap.ModeProduct.vacuum_zero
#print axioms XuGap.ModeProduct.optimize
#print axioms XuGap.ModeProduct.overfull
#print axioms XuGap.ModeProduct.word
#print axioms XuGap.ModeProduct.costs_product
#print axioms XuGap.ModeProduct.nonneg_row
#print axioms XuGap.ModeProduct.mixed
#print axioms XuGap.ModeProduct.null
