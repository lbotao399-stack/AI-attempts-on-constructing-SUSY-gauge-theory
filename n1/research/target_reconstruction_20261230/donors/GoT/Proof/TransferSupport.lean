import GoT.Lib.Band
import GoT.Lib.Move

/-!
# Transfers between vectors of bounded energy

`elt_conv`: `⟨w, φ_V(χ * f) v⟩ = ∫ χ(z) ⟨w, φ_V(f(· - z)) v⟩ dz`. `elt_ker`: between vectors fixed by a
smear `b`, `⟨w, φ_V(f) v⟩ = ∫ ⟨U(s) w, φ_V(k_s * f) v⟩ ds` where the symbol of `k_s` lives on the
differences of the support of the symbol of `b`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace FourierTransform LineDeriv

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.TransferSupport

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ## The symbol of a product of tests -/

open Band PoincareRep

/-- `x ↦ f(-x)`. -/
def rf (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E4 ≃L[ℝ] E4) f

theorem rf_apply (f : Test) (x : E4) : rf f x = f (-x) := rfl

/-- The complex conjugate. -/
def cj (f : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

theorem cj_apply (f : Test) (x : E4) : cj f x = conj (f x) := rfl

theorem symbol_rf (f : Test) (p : E4) : symbol (rf f) p = symbol f (-p) := by
  rw [symbol, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [rf_apply]

theorem symbol_cj (f : Test) (p : E4) : symbol (cj f) p = conj (symbol f (-p)) := by
  rw [symbol, symbol, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cj_apply, map_mul, ← Complex.exp_conj, conj_I, conj_ofReal]
  congr 2
  simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

end GoT.TransferSupport
