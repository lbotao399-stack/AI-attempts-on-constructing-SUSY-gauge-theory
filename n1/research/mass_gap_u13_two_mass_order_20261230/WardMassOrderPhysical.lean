import XuGap.WardMassOrderIntegrated

/-!
# Measured order test on the same original trajectory, with a smaller positive mass
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
open XuGap.WardImbalance
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem measured_tail (hs : small v h) (L : ℕ)
    {a b R : ℝ} (h0 : fit r a b R v)
    (hl : fit r a b R (step v (-h))) (hu : fit r a b R (step v h))
    {f g w : r.gaugeConfig × r.gaugeConfig → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable w (joint r v h)) (hw : ∀ x, 0 ≤ w x)
    {e d c : ℝ} (hm : ∀ x, w x < 1 → f x ≤ score v h x.1 + e)
    (hn : ∀ x, w x < 1 → score v h x.2 ≤ g x + d)
    {m : ℝ} (hpos : 0 < m)
    {n : ℕ} (hn' : 0 < n) {A B : ℂ} {q t D u E K : ℝ}
    (hq : 0 < q) (h₁ : q ≤ 1) (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi)
    (hd : 0 ≤ D)
    (hr : Real.exp (c+e+d) *
      (Real.exp (4*R) * (((central L).card:ℝ)*(q+1/(n:ℝ)) + attenuation h L)^2) +
      (∫ z, w z ∂joint r v h) < compareAt (joint r v h) f g c)
    (hc : sampleBounds r (Real.sqrt v) A B D t n)
    (hk : (D-Real.log q)/damping t ≤ K)
    (hv : 0 ≤ u) (hrays : fourRays r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (he : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * strong r m goldStep ≤ 256*(u*K+E) :=
  sector_tail r m hpos hn' (Real.sqrt_pos.mpr hs.1) hq h₁ ht hπ hd
    (measured_window r hs L h0 hl hu hf hg hi hw hm hn hr) hc hk hv hrays h₀ he

#print axioms XuGap.WardMassOrder.measured_tail

end XuGap.WardMassOrder
