import XuGap.RawSpan

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The same mode, index and arbitrary measurable flag partition
-/

open MeasureTheory

variable {r : XuGap.ActualU1FiniteRegulator} {F : r.gaugeConfig → ℂ}

theorem RawSum.flags (h : RawSum r F)
    {ι : Type} [Fintype ι] [DecidableEq ι] (flags : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (flags i)) :
    (∫ U in Set.univ, F U ∂linkMeasure r.geometry.n) =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : ι → Bool, ∫ U in indexSector r k j ∩ patternSet r flags p,
            F U ∂linkMeasure r.geometry.n := by
  induction h with
  | zero => simp
  | base q c hq hc => exact tested_flags _ q c hq hc flags hm
  | @add f g a b ih jh =>
    have t (S : Set r.gaugeConfig) :
        (∫ U in S, f U + g U ∂linkMeasure r.geometry.n) =
          (∫ U in S, f U ∂linkMeasure r.geometry.n) +
          (∫ U in S, g U ∂linkMeasure r.geometry.n) :=
      integral_add (a.integrable S) (b.integrable S)
    simp only [t,ih,jh,sum_add_distrib]

theorem RawSum.off_support (h : RawSum r F) (U : r.gaugeConfig)
    (a : gaugeDensity r.beta U = 0) : F U = 0 := by
  induction h with
  | zero => rfl
  | base q c _ _ => simp only [source_zero_off r q U a,mul_zero]
  | add _ _ ih jh => simp only [ih,jh,add_zero]

#print axioms XuGap.OriginalMeasure.Occupied.RawSum.flags
#print axioms XuGap.OriginalMeasure.Occupied.RawSum.off_support

end XuGap.OriginalMeasure.Occupied
