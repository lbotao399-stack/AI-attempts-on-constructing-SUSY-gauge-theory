import GoT.Lib.Band
import GoT.Proof.SymbolBound

/-!
# Unrestricted translation multipliers and their momentum residuals
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open Band PoincareRep GoT.FourierTransform

theorem universal (T : Theory) : T.U.SpectrumIn Set.univ := by
  intro f h v
  have i : symbol f = 0 := by
    ext x
    by_contra a
    exact Set.disjoint_left.mp h (subset_tsupport _ (show x ∈ Function.support (symbol f) from a))
      (Set.mem_univ _)
  have z : f = 0 := symbol_inj (by rw [i]; funext x; simp [symbol])
  simp [z]

theorem sup_bound (T : Theory) (f : Test) (C : ℝ) (hf : ∀ p, ‖symbol f p‖ ≤ C) (v : T.H) :
    ‖smear T.U f v‖ ≤ C * ‖v‖ :=
  GoT.Proof.SymbolBound T.H T.U _ isClosed_univ (universal T) f C (fun p _ => hf p) v

theorem symbol_scalar (f : Test) (c : ℂ) (p : E4) :
    symbol (c • f) p = c * symbol f p := by
  have h : 𝓕 (c • f) = c • 𝓕 f := map_smul (FourierTransform.fourierCLM ℂ Test) c f
  rw [symbol_eq_fourier, symbol_eq_fourier, h, GoT.smul_apply, smul_eq_mul]

theorem symbol_difference (p : E4) (μ : Fin 4) (f : Test) (q : E4) :
    symbol (mom μ f - (p μ : ℂ) • f) q = ((q μ - p μ : ℝ) : ℂ) * symbol f q := by
  rw [symbol_sub, symbol_scalar, symbol_mom,Complex.ofReal_sub,sub_mul]

#print axioms SUSYCone.universal
#print axioms SUSYCone.sup_bound
#print axioms SUSYCone.symbol_scalar
#print axioms SUSYCone.symbol_difference
end SUSYCone
