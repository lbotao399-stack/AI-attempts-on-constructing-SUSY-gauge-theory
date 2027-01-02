import ActualCorrectedFreshUnscaledGradesJan02
import ActualCorrectedCurrentMayerDispatchBoundsJan02
import Mathlib.Tactic

/-! Physical ζ=1 pointwise receiver for genuine actual local radial
Taylor bounds. The original grade/source and same endpoint profile
are unchanged. Actual local physical Taylor witnesses (including finite
cut T2) are required; compact witnesses can be instantiated separately.
Source candidate pending native elaboration. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix

def actualSharpClassicalShortPriceJan02
    (β:ℂ)(B2 B3 B4 Br:ℝ):ℝ:=
  actualCurrentCompactMayerPriceJan02 (‖β‖*(B2+B3+B4+Br))

def actualSharpUnscaledShortPriceJan02 (B2 Br:ℝ):ℝ:=
  actualCurrentCompactMayerPriceJan02 (B2+Br)

theorem actualSharpClassicalEndpointEnergyJan02(f:ℝ→ℂ)
    (B2 B3 B4 Br:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)
    (h1:actualOldShortTaylor432 f 1=0)
    (h2:‖actualOldShortTaylor432 f 2‖≤B2)
    (h3:‖actualOldShortTaylor432 f 3‖≤B3)
    (h4:‖actualOldShortTaylor432 f 4‖≤B4)
    (hr:‖actualOldShortRemainder432 f 4‖≤Br):
    ‖f 1‖≤B2+B3+B4+Br:=by
  have he:f 1=
        actualOldShortTaylor432 f 2+actualOldShortTaylor432 f 3+
        actualOldShortTaylor432 f 4+actualOldShortRemainder432 f 4:=by
    unfold actualOldShortRemainder432
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h0,h1,add_zero]
    ring
  rw [he]
  have ha:=norm_add_le (actualOldShortTaylor432 f 2+actualOldShortTaylor432 f 3+
    actualOldShortTaylor432 f 4) (actualOldShortRemainder432 f 4)
  have hb:=norm_add_le (actualOldShortTaylor432 f 2+actualOldShortTaylor432 f 3)
    (actualOldShortTaylor432 f 4)
  have hc:=norm_add_le (actualOldShortTaylor432 f 2) (actualOldShortTaylor432 f 3)
  linarith

theorem actualSharpUnscaledEndpointEnergyJan02(f:ℝ→ℂ)
    (B2 Br:ℝ)
    (h0:actualOldShortTaylor432 f 0=0)
    (h1:actualOldShortTaylor432 f 1=0)
    (h2:‖actualOldShortTaylor432 f 2‖≤B2)
    (hr:‖actualOldShortRemainder432 f 2‖≤Br):
    ‖f 1‖≤B2+Br:=by
  have he:f 1=actualOldShortTaylor432 f 2+actualOldShortRemainder432 f 2:=by
    unfold actualOldShortRemainder432
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h0,h1,add_zero]
    ring
  rw [he]
  have h:=norm_add_le (actualOldShortTaylor432 f 2) (actualOldShortRemainder432 f 2)
  linarith

/-- Use true same-class Taylor witnesses (actual grade1,2,3 sizes)
on its nonzero genuine protected endpoint. Zero profile never evaluates
a potentially inadmissible local radial source. -/
theorem actualSharpClassicalRadialMayerOnePriceJan02
    (f:ℝ→ℂ)(β:ℂ)(outer:ℝ)(B2 B3 B4 Br:ℝ)
    (ho:0≤outer∧outer≤1)
    (hB2:0≤B2)(hB3:0≤B3)(hB4:0≤B4)(hBr:0≤Br)
    (h0:outer≠0→actualOldShortTaylor432 f 0=0)
    (h1:outer≠0→actualOldShortTaylor432 f 1=0)
    (h2:outer≠0→‖actualOldShortTaylor432 f 2‖≤B2)
    (h3:outer≠0→‖actualOldShortTaylor432 f 3‖≤B3)
    (h4:outer≠0→‖actualOldShortTaylor432 f 4‖≤B4)
    (hr:outer≠0→‖actualOldShortRemainder432 f 4‖≤Br):
    ‖actualCorrectedRadialClassicalMayerJan02 f β outer 1‖≤
      actualSharpClassicalShortPriceJan02 β B2 B3 B4 Br:=by
  by_cases hz:outer=0
  · simp [actualCorrectedRadialClassicalMayerJan02,hz,
      actualSharpClassicalShortPriceJan02,actualCurrentCompactMayerPriceJan02]
    positivity
  rw [actualCorrectedRadialClassicalMayerOneJan02 f β outer (h0 hz) (h1 hz),if_neg hz]
  exact actualCompactProfileExponentBoundJan02 β (f 1) outer (B2+B3+B4+Br) ho
    (actualSharpClassicalEndpointEnergyJan02 f B2 B3 B4 Br
      (h0 hz) (h1 hz) (h2 hz) (h3 hz) (h4 hz) (hr hz))

/-- True unscaled localPair/Haar/C2 physical profile price, no beta. -/
theorem actualSharpUnscaledRadialMayerOnePriceJan02
    (f:ℝ→ℂ)(outer:ℝ)(B2 Br:ℝ)
    (ho:0≤outer∧outer≤1)(hB2:0≤B2)(hBr:0≤Br)
    (h0:outer≠0→actualOldShortTaylor432 f 0=0)
    (h1:outer≠0→actualOldShortTaylor432 f 1=0)
    (h2:outer≠0→‖actualOldShortTaylor432 f 2‖≤B2)
    (hr:outer≠0→‖actualOldShortRemainder432 f 2‖≤Br):
    ‖actualCorrectedRadialUnscaledMayerJan02 f outer 1‖≤
      actualSharpUnscaledShortPriceJan02 B2 Br:=by
  by_cases hz:outer=0
  · simp [actualCorrectedRadialUnscaledMayerJan02,hz,
      actualSharpUnscaledShortPriceJan02,actualCurrentCompactMayerPriceJan02]
    positivity
  rw [actualCorrectedRadialUnscaledMayerOneJan02 f outer (h0 hz) (h1 hz),if_neg hz]
  have h:=actualCompactProfileExponentBoundJan02 1 (f 1) outer (B2+Br) ho
    (actualSharpUnscaledEndpointEnergyJan02 f B2 Br (h0 hz) (h1 hz) (h2 hz) (hr hz))
  simpa [actualSharpUnscaledShortPriceJan02] using h

end Step17Source.Occupied.Marked
