import ConeSymbol

/-!
# Localizing spectral multipliers inside an arbitrary small ball
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open Band PoincareRep Set Filter Topology

theorem cutoff {f : Test} (h : HasCompactSupport f) {p : E4} {r : ℝ}
    (hr : 0 < r) (s : tsupport f ⊆ Metric.ball p r) :
    ∃ χ : Test, (∀ q, symbol χ q * f q = f q) ∧
        ∀ μ q, ‖symbol (mom μ χ - (p μ : ℂ) • χ) q‖ ≤ r := by
  obtain ⟨b,_,i,k,l⟩ := exists_cutoff h Metric.isOpen_ball s
  refine ⟨ofSym b,fun q => ?_,fun μ q => ?_⟩
  · rw [symbol_ofSym]
    by_cases c : f q = 0
    · rw [c,mul_zero]
    have e := (k.filter_mono (nhds_le_nhdsSet (subset_tsupport _ c))).self_of_nhds
    rw [e,one_mul]
  · rw [symbol_difference,symbol_ofSym,norm_mul,Complex.norm_real]
    by_cases m : b q = 0
    · simpa [m] using hr.le
    obtain ⟨a,e,u,hb⟩ := l q
    have br : ‖b q‖ ≤ 1 := by rwa [hb,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]
    apply (mul_le_of_le_one_right (norm_nonneg _) br).trans
    have near : ‖q - p‖ < r := by
      simpa only [Metric.mem_ball,dist_eq_norm] using i (subset_tsupport _ m)
    exact (PiLp.norm_apply_le (q-p) μ).trans near.le

theorem acts (T : Theory) {f χ : Test} (h : ∀ q, symbol χ q * f q = f q) (v : T.H) :
    smear T.U χ (smear T.U (ofSym f) v) = smear T.U (ofSym f) v := by
  rw [← smear_conv]
  congr 2
  apply symbol_inj
  funext q
  rw [symbol_conv,symbol_ofSym,h]

#print axioms SUSYCone.cutoff
#print axioms SUSYCone.acts
end SUSYCone
