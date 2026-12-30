import ChVSymbols
import VaEnd

/-!
# Polarized spectral coefficients are determined by all real translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open GoT.BorelCalculus

theorem characteristic (B : T.U.BorelCalculus) (v : T.H) (x : E4) :
    ⟪v,T.U.trans x v⟫_ℂ = ∫ p, character x p ∂B.μ v := by
  rw [← B.trans,B.measure _ (character_bdd x)]

theorem polarize (B : T.U.BorelCalculus) {f} (h : BddSymbol f) (u v : T.H) :
    ⟪u,B.read f v⟫_ℂ = GoT.BorelCalculus.B B.μ f u v := by
  have eq : B.read f = read B.finite (characteristic B) f := by
    apply op_ext
    intro w
    rw [B.measure _ h,read_self B.finite (characteristic B) h]
  rw [eq,read_B B.finite (characteristic B) h]

theorem symbol_zero (B : T.U.BorelCalculus) {f} (h : BddSymbol f) {u v : T.H}
    (k : ∀ x, ⟪u,T.U.trans x v⟫_ℂ = 0) : ⟪u,B.read f v⟫_ℂ = 0 := by
  rw [polarize B h]
  refine Meas.zero (B_meas B.finite u v) ?_ h
  intro x
  rw [B_char (characteristic B),k]

theorem symbol_fixed (B : T.U.BorelCalculus) {f} (h : BddSymbol f) {u : T.H}
    (k : Fixed T u) (v : T.H) : ⟪u,B.read f v⟫_ℂ = f 0 * ⟪u,v⟫_ℂ := by
  rw [polarize B h,mul_comm]
  have n : Meas fun g => ⟪u,v⟫_ℂ * ∫ p, g p ∂(Measure.dirac (0 : E4)) :=
    Meas.smul _ (Meas.base _)
  have e (x : E4) : GoT.BorelCalculus.B B.μ (character x) u v =
      ⟪u,v⟫_ℂ * ∫ p, character x p ∂(Measure.dirac (0 : E4)) := by
    rw [B_char (characteristic B),Move.inner_trans,k,integral_dirac]
    simp [character]
  simpa only [integral_dirac] using Meas.ext (B_meas B.finite u v) n e h

#print axioms ChiralValues.characteristic
#print axioms ChiralValues.polarize
#print axioms ChiralValues.symbol_zero
#print axioms ChiralValues.symbol_fixed
end ChiralValues
