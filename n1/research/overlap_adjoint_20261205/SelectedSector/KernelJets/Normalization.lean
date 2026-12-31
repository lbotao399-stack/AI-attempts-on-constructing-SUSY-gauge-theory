import KernelJets.Whiten
import KernelJets.Relative

/-! The exact complex normalizer quotient depends only on the positive real determinant ratio. The covariance used here already includes the prescribed real marginal scale. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : E → Matrix ι ι ℝ) (u : E)
    (pos : ∀ w, (A w).PosDef)
    (hd : 0 ≤ D) (hb : 0 ≤ B)
    (data : ∀ i j, priced K u D B (fun w => A w i j))
    (inv : ∀ i j, ‖(A u)⁻¹ i j‖ ≤ B)
variable (β : ℂ) (hp : 0 < β.re)

theorem partition_ne (Q : Matrix ι ι ℝ) (hq : Q.PosDef) (β : ℂ) (hb : 0 < β.re) :
    originalComplexPartition944 Q β ≠ 0 :=
  norm_pos_iff.mp (originalComplexPartitionCompare944 Q hq β hb).1

theorem precision_det (C : Matrix ι ι ℝ) :
    Real.sqrt (C⁻¹).det = (Real.sqrt C.det)⁻¹ := by
  rw [det_nonsing_inv,Ring.inverse_eq_inv',Real.sqrt_inv]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include pos hp in
theorem normalization (w : E) :
    originalComplexPartition944 (A u)⁻¹ β / originalComplexPartition944 (A w)⁻¹ β =
      ((Real.sqrt (relative A u w).det)⁻¹:ℝ) := by
  have eq := (partition _ (pos u).inv β).trans (partition _ (pos w).inv β).symm
  rw [precision_det,precision_det] at eq
  have pn := partition_ne _ (pos w).inv β hp
  have a : (Real.sqrt (A u).det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos u).det_pos).ne'
  rw [relative,det_mul,Real.sqrt_mul (pos w).det_pos.le,precision_det]
  push_cast at eq ⊢
  apply (div_eq_iff pn).mpr
  rw [_root_.mul_inv_rev,inv_inv,mul_assoc]
  rw [← eq,mul_inv_cancel_left₀ a]

def normalRate (n K : ℕ) (D B : ℝ) :=
  expense K (fun y : ℝ => (Real.sqrt y)⁻¹) 1 * (n*rowRate n D B)

theorem normalRate_nn {n K : ℕ} (hd : 0 ≤ D) (hb : 0 ≤ B) :
    0 ≤ normalRate n K D B := by
  unfold normalRate expense rowRate
  positivity

theorem toComplex {f : E → ℝ} (r : priced K u D B f) :
    priced K u D B (fun w => (f w : ℂ)) := by
  let L := Complex.ofRealCLM
  have small : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one
    (fun v => by rw [one_mul]; exact (Complex.norm_real v).le)
  refine ⟨L.contDiff.comp r.1,fun k hk => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  exact (L.norm_iteratedFDeriv_comp_left r.1.contDiffAt hn).trans
    ((mul_le_of_le_one_left (norm_nonneg _) small).trans (r.2 k hk))

include pos hd hb data inv hp in
theorem normalizer :
    priced K u (normalRate (Fintype.card ι) K D B) 1
      (fun w => originalComplexPartition944 (A u)⁻¹ β / originalComplexPartition944 (A w)⁻¹ β) := by
  have r := root (by unfold rowRate; positivity) (relative_price A u pos hd hb data inv)
    (by rw [relative_center A u pos,Matrix.det_one]) (relative_det A u pos)
  simp_rw [normalization A u pos β hp]
  exact toComplex u r

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.partition_ne
#print axioms XuGap.KernelJets.precision_det
#print axioms XuGap.KernelJets.normalization
#print axioms XuGap.KernelJets.normalRate
#print axioms XuGap.KernelJets.normalRate_nn
#print axioms XuGap.KernelJets.toComplex
#print axioms XuGap.KernelJets.normalizer
