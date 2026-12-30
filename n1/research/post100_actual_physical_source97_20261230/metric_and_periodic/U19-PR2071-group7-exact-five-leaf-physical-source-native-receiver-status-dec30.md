# #2071 exact group7: five open leaves and their original same-law suppliers

Pin #2071 head93ee15873a429387944db139bc5de07f0b35349b (LatticeOpen.Leaves, Massless, Final); compare #2057 cb55e93d6e043db64faf7c08a14ee6ae244dde55. No leaf is removed or scored by this crosswalk. Original toolchain4.19 not available in this executor, thus only source-level adapters plus separately labelled strict generic4.32 helpers.

| Exact field in CommonLeaves | Actual result and native receiver | Still requires |
|---|---|---|
| twistedPair : Xi.TwistedPair X | Original Direct Pair(4),(9),(10) plus fixed smooth MagneticLimit§5 profile pre-x, exact formal Xi.plus normalization and same A subtraction; D01 notes15:00:56,15:13:55 (B7 strict narrow ACCEPT). This gives ≥b·vacuum for every late i,N, stronger than #2057 PairWindows and with positive vacuum. Native Xi.pairLower_of_leaves / PhysicalSector.windows_of_twisted consume it; existing native #1426 ActualPair9SharedRawSourceAt lower and companion vacuum ceiling yield a finite profile sum (not single fixed-profile positivity for all late i). The finite roster diagonal15:02:08 selects one profile and thins both indices to get TwistedPair on the resulting restricted programme, or use direct smooth profile before x without thinning. | Strict original full shared raw terminal graph/rank/cap/marked plus unmarked estimates (U03/U04 original hierarchy; U14/U15 numerical source). The same positive real compensation cancels exactly. Generic common-profile helper verified4.32 only; original adapter15:09:10 unapplied. No assumption ξ. |
| periodicEstimate : Split.PeriodicEstimate X | Actual Functional§§2-3 same original marked-history common-lift comparison (4),(5), positive fixed terminal vacuum bounds from Pair and common normalization. D01 exact compact-test-hull and finite seminorm quantifier note15:20:58; existing native estimate_of_uniform, periodicBound, MassLift.periodicLimits consume literal bound and prove extraction from it, not a new compactness hypothesis. | Full original marked all-orders over arbitrary finite k/derivative/test classes, actual normalized vacuum and uniform class cutoff. U03/U04 and full source comparison, not obtainable from finite U15 pair alone. |
| periodicDerivative : ∀ G t,Theories … → PeriodicDerivative(auxOf X t) … | D01 actual full coordinate transport15:23:05: #1905 one map finite R_N fixed; explicit derivative on profile is a coordinate in 𝒱, not necessarily a fixed bare derivative label. Original Functional(7) transfers R(W)+P_μR(V) ∈𝒩 by A Derivatives. Native PeriodicLocal consumes it and TorusTranslation (proved Recon.torusTranslation in #2071) supplies finite shifts/periods. | Full-coordinate original null/field equation source; cannot claim derived merely from existing label NullInP and A derivative. |
| nullInP : ∀ G t,Theories … → Xi.NullInP(auxOf X t) | Same D01 full-coordinate transport15:23:05, actual Functional§4(7), Field equations Theorem1. Every existing convergent s,q,e can further thin only actual coordinates without changing its limits; Tiny follows by uniqueness. Existing PeriodicRows.descend and actual_ordered_centered_quotient consume true row+small-remainder data, not supply them. At massless Xi.massZero_of_massless exact identity already eliminates residual comparison. | U03/U04 + original EOM rank and small remainder all weights + actual P complete-line/force deletion on same law. |
| sameExpansion : ∀ G t,Theories … → Xi.SameExpansion(auxOf X t) | Original Functional§5(9)-(11) exact same A coefficient/scalar and actual full merged variable on both A/P. D01 literal filtered parity/order correction15:19:01 (B7 strict narrow ACCEPT) ensures q parity mismatches paid by lower actual input bounds n',m'. Universal preselected interior radii, compact center support. Existing native AuxiliaryTransfer/positive_pair uses it to transfer ξ, no ξ input. | Full actual marked all-array predecessor overlap, one-map quotients and common original A/P local expansion across both scales; not implied by abstract ExpansionBound on A alone. |

Two critical formal distinctions:
1. #2057 PairWindows is weaker than #2071 TwistedPair, but direct single smooth actual receiver stronger than both, while native finite-roster-only lower can be upgraded to TwistedPair *after the permitted further restriction*, using true finite profile and cutoff diagonal. Do not simply cast PairWindows to TwistedPair on the unreduced programme.
2. The G,t universal quantifiers in the last three fields are not bypassed by selecting one favorable continuum theory. Their formulas depend on the actual words and quotient; on any already convergent selection, further coordinate subsequences preserve the given word limits by uniqueness. This is exactly the #1905 'all selections' mechanism. If a physical programme is not built from that actual original one-map/source, the antecedents of these supplies do not hold automatically.

Most tractable next native leaf receiver: a short TwistedPair theorem from actual single-profile compensated floor and positive compensated vacuum; no analytic proof in the theorem, inputs are the actual source outputs. Next useful native abstraction is a single full-coordinate null data record yielding the two formal leaves via exact label/derivative representations and common limits, but one must bind its actual source first. None of the five can honestly be deleted from #2071 now solely by existing strict native contracts because the outstanding actual hierarchy inputs are not yet native discharged.

### Unapplied literal #2071 TwistedPair receiver

In namespace LatticeDag.Xi, with variables {P : Programme} {X : Auxiliary P}, import LatticeDag.Xi. This is the exact theorem source candidate for the direct single-profile physical lower (not for the native finite roster sum on an unthinned programme). Ordinary positive vacuum is supplied by the actual companion bound from Pair, so no dependence on the #2057 positivity theorem is required.

```lean
open Filter GoT LatticeGap LatticeGap.Xi
namespace LatticeDag.Xi
variable {P : Programme} {X : Auxiliary P}

theorem twistedPair_of_compensated_single_floor
    (w : ℕ → ℕ → ℝ) (b C c : ℝ) (hb : 0 < b) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      c ≤ Real.exp (-w i N) * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ∧
      Real.exp (-w i N) * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ C ∧
      b ≤ Real.exp (-w i N) * (pairInt X i N).re) : TwistedPair X := by
  refine ⟨b/C, div_pos hb hC, ?_⟩
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hN
  have hpos := Real.exp_pos (-w i N)
  have vpos : 0 < (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
    exact (mul_pos_iff_of_pos_left hpos).mp (hc.trans_le hN.1)
  have ha : (b/C) * (Real.exp (-w i N) *
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re) ≤ b := by
    calc
      _ ≤ (b/C) * C := mul_le_mul_of_nonneg_left hN.2.1 (div_pos hb hC).le
      _ = b := div_mul_cancel₀ _ hC.ne'
  have hh : Real.exp (-w i N) * ((b/C) *
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re) ≤
      Real.exp (-w i N) * (pairInt X i N).re := by
    rw [← mul_assoc, mul_comm (Real.exp (-w i N)) (b/C), mul_assoc]
    exact ha.trans hN.2.2
  exact ⟨vpos, (mul_le_mul_left₀ hpos).mp hh⟩
end LatticeDag.Xi
```

The exact physical H must come from the original same-A-fit terminal source with that fixed profile, true finite source scalar and both numerator/denominator actual bounds. This is an arithmetic receiver eliminating all unnecessary windows and limit assumptions, not itself a reason to remove twistedPair from #2071. Original4.19 replay needed before integration.
