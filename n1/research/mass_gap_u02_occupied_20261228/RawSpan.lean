import XuGap.PhysicalMatch
import XuGap.FiniteMeasure

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Finite linear combinations over the same original Haar integral

The coefficient c may depend on the links. The denominator stays
in sourceDensity, with one and the same value in every summand.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator)

inductive RawSum : (r.gaugeConfig → ℂ) → Prop
  | zero : RawSum (fun _ => 0)
  | base (q : XuGap.ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) :
      InDomain r q → Covered r c → RawSum (fun U => c U * sourceDensity r q U)
  | add {F G} : RawSum F → RawSum G → RawSum (fun U => F U + G U)

variable {r} {F G : r.gaugeConfig → ℂ}

theorem RawSum.multiply (h : RawSum r F) (c : r.gaugeConfig → ℂ) (hc : Covered r c) :
    RawSum r (fun U => c U * F U) := by
  induction h with
  | zero => simpa only [mul_zero] using (RawSum.zero (r := r))
  | base q b hq hb =>
    simp only [← mul_assoc]
    exact RawSum.base q _ hq (covered_product r c b hc hb)
  | add _ _ ih jh =>
    simp only [mul_add]
    exact .add ih jh

theorem RawSum.scale (h : RawSum r F) (z : ℂ) : RawSum r (fun U => z * F U) :=
  h.multiply _ (continuous_covered _ continuous_const)

theorem RawSum.sub (h : RawSum r F) (g : RawSum r G) : RawSum r (fun U => F U - G U) := by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using h.add (g.scale (-1))

theorem RawSum.sum {κ : Type} (s : Finset κ) (f : κ → r.gaugeConfig → ℂ)
    (h : ∀ i, RawSum r (f i)) : RawSum r (fun U => ∑ i ∈ s, f i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | insert x s hx ih =>
    simp only [sum_insert hx]
    exact .add (h x) ih

theorem RawSum.continuous (h : RawSum r F) : Continuous F := by
  induction h with
  | zero => exact continuous_const
  | base q c hq hc => exact tested_continuous _ q c hq hc
  | add _ _ ih jh => exact ih.add jh

theorem RawSum.integrable (h : RawSum r F) (S : Set r.gaugeConfig) :
    IntegrableOn F S (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact (h.continuous.integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)).integrableOn

#print axioms XuGap.OriginalMeasure.Occupied.RawSum.multiply
#print axioms XuGap.OriginalMeasure.Occupied.RawSum.scale
#print axioms XuGap.OriginalMeasure.Occupied.RawSum.sub
#print axioms XuGap.OriginalMeasure.Occupied.RawSum.sum
#print axioms XuGap.OriginalMeasure.Occupied.RawSum.continuous
#print axioms XuGap.OriginalMeasure.Occupied.RawSum.integrable

end XuGap.OriginalMeasure.Occupied
