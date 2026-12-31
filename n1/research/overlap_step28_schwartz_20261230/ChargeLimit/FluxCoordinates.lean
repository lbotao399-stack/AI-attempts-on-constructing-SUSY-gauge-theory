import ChargeLimit.FluxReading

/-! Recover the real contravariant vector from complex derivative
insertions. Reflection forces the required reality of each entry. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral Physical
namespace Flux

structure Coordinates (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (x : D)
    (z : Fin 4 → ℂ) : Prop where
  time : HasDerivAt (fun r => G x (S r 0 x)) (-z 3) t
  space : ∀ i : Fin 3, HasDerivAt (orbitEntry G S t (spatialAxis i) x x)
    (I * z i.castSucc) 0

def raise (z : Fin 4 → ℂ) (μ : Fin 4) := metric μ * (z μ).re

namespace Coordinates
variable {x : D} {z : Fin 4 → ℂ} (h : Coordinates G S t x z)
    (w : ShiftLaw G S) (hg : Gram G) (ht : 0 < t)
include h w hg ht

lemma real (μ : Fin 4) : ((z μ).re : ℂ) = z μ := by
  apply conj_eq_iff_re.mp
  cases μ using Fin.lastCases with
  | last =>
    have he : star (-z 3) = -z 3 := by
      apply h.time.star.unique
      apply h.time.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht] with s hs
      simpa using (w.swapped hg hs 0 x x).symm
    exact neg_injective ((star_neg _).symm.trans he)
  | cast i =>
    have he : I * z i.castSucc = -star (I * z i.castSucc) := by
      apply (h.space i).unique
      apply (Polar.reverse_derivative (h.space i)).congr_of_eventuallyEq
      refine Eventually.of_forall fun r => ?_
      dsimp only [orbitEntry]
      rw [neg_smul]
      exact w.swapped hg ht _ _ _
    rw [star_def,map_mul,conj_I,neg_mul,neg_neg] at he
    exact (mul_left_cancel₀ I_ne_zero he).symm

lemma lower (μ : Fin 4) : ((metric μ * raise z μ : ℝ) : ℂ) = z μ := by
  rw [raise,← mul_assoc,show metric μ * metric μ = 1 by unfold metric; split <;> norm_num,
    one_mul,h.real w hg ht]

lemma axes : Axes G S t x (raise z) where
  time := by
    have he : HasDerivAt (heatEntry G S x) (-z 3).re t :=
      reCLM.hasFDerivAt.comp_hasDerivAt _ h.time
    simpa [raise,metric] using he
  space i := by
    have hn : i.castSucc ≠ 3 := Fin.castSucc_ne_last i
    simpa [raise,metric,hn,h.real w hg ht] using h.space i

end Coordinates
end Flux
end ChargeLimit.Heat
