import WindowJets.Rows

/-! One physical cost for the projected Gram and the source. Every inactive diagonal is completed by the identity. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 WickJets
variable {F : Type} [Fintype F] (W : Windows I G) {V : E → Rows G F}
    {J : F → G → ℝ} {a : F → G} {T H N : ℝ}

variable (p : RowsAt K u t D V J T) (b : Prices d ρ a J H N) (g : Geometry d) (hr : 0 ≤ ρ)


def gramWeight (J : F → G → ℝ) : Matrix G G ℝ :=
  fun x y => (∑ i, J i x*J i y) + (if x = y then 1 else 0)

omit [Fintype I] [Fintype G] [DecidableEq I] in
include p in
theorem RowsAt.gram (x y : G) :
    marked K u t (D+D) (gramWeight J x y) (fun w => fullSelectedGram W (V w) x y) := by
  have m := total _ _ (fun i => (p.project W i x).mul (p.project W i y))
  have e : ‖(if x ∉ W.active ∧ x=y then (1:ℝ) else 0)‖ ≤ if x=y then 1 else 0 := by
    by_cases h : x = y <;> simp [h]
    split <;> simp
  exact add m (fixed _ e p.ht (add_nonneg p.hd p.hd))

omit [DecidableEq G] in
include b g hr in
theorem Prices.unweighted (x : G) : ∑ i, J i x ≤ N := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans (b.col x)
  exact le_mul_of_one_le_right (b.nn _ _) (Real.one_le_exp (mul_nonneg hr (g.nn _ _)))

omit [Fintype I] [DecidableEq I] in
include p b g hr in
theorem RowsAt.source (x : G) :
    priced K u (D+D) (t*(N*T)) (fun w => fullSelectedSource W (V w) x) := by
  have v (i) : priced K u (D+D) (t*(J i x*T)) (fun w => W.coeff (V w) i x * (V w).f i) := by
    rw [mul_left_comm]
    exact KernelJets.multiply (p.project W i x).plain (p.offset i)
  refine finite _ v p.ht (add_nonneg p.hd p.hd) (fun i => mul_nonneg (b.nn i x) p.hf) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (b.unweighted g hr x) p.hf

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.gramWeight
#print axioms XuGap.WindowJets.RowsAt.gram
#print axioms XuGap.WindowJets.Prices.unweighted
#print axioms XuGap.WindowJets.RowsAt.source
