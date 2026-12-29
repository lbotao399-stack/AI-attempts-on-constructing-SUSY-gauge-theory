import GoT.Compat
import GoT.Lib.Band
import GoT.Stmt.SymbolBound
import GoT.Stmt.LowEnergy


noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform Convolution
  GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory

theorem GoT.Proof.LowEnergy : GoT.Stmt.SymbolBound → GoT.Stmt.LowEnergy := by
  intro bound H _ _ _ U sp E hE
  open GoT GoT.Band GoT.PoincareRep in
  refine ⟨isClosed_low U E, low_le_smooth U sp E, fun x v hv => trans_mem_low U hv x,
    fun μ v hv => ?_⟩
  have key {E' : ℝ} (h : E < E') : ∃ g : Test, (U.P μ v : H) = smear U g v ∧
      ∀ p ∈ forwardCone, ‖symbol g p‖ ≤ E' := by
    obtain ⟨f, -, fs, f1, fr⟩ := exists_low_cutoff h
    refine ⟨mom μ f, P_smear U μ f v v
      (smear_low_eq_self U isClosed_forwardCone subset_rfl sp hv f f1).symm, fun p hp => ?_⟩
    obtain ⟨r, r0, r1, e⟩ := fr p
    by_cases h0 : symbol f p = 0
    · rw [symbol_mom, h0, mul_zero, norm_zero]; linarith
    · have hpE : p 0 < E' := fs (subset_tsupport _ h0)
      rw [symbol_mom, e, ← ofReal_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg r0]
      have a := abs_le_of_cone hp μ
      nlinarith [abs_nonneg (p μ)]
  constructor
  · obtain ⟨g, e, -⟩ := key (lt_add_one E)
    rw [e]
    exact smear_mem_low U hv g
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have n := norm_nonneg (v : H)
    obtain ⟨g, e, b⟩ := key (lt_add_of_pos_right E (div_pos hε (by linarith : 0 < ‖(v : H)‖ + 1)))
    have k := bound H U forwardCone isClosed_forwardCone sp g _ b v
    rw [e, smear_apply]
    refine k.trans ?_
    have : ε / (‖(v : H)‖ + 1) * ‖(v : H)‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith [add_mul E (ε / (‖(v : H)‖ + 1)) ‖(v : H)‖]
