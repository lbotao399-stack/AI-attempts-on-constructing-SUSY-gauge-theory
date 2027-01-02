# Actual spin schedule discharges the variable filter digit radius

This completes the exact source crosswalk required in ACTUAL-VARIABLE-SMOOTH-FILTER-STATIC-STRIP.md, for the original allowed chronological schedule only. No fixed smoothing-power substitution is used.

Tracked main45ce403 sources:
- n1/research/dot_actual_old_flat_wave_and_tag_source_20261231/B7ActualSameGaugeSpinHistoryConvention432.lean blob e032cb9e95cdd2ba50b7baff68cb1370bfb8207b. actualSmoothStepFromGauge432 sets m=J-1 on exactly the same registered physical gauge ordinary step, actualSmoothHistoryFromGauge_width432 and actualSmoothHistoryFromGauge_filter432 identify the actual fine-to-coarse occupied history list with the reverse coarse-to-fine actualSpinHistoryFilter. Hard2 is not part of this ordinary fermion blocking history.
- B7ActualVariableSpinHistorySymbolAndPath432 defines actualSpinWidth and actualSpinHistoryFilter recursively: a step's histBox L argument is multiplied by the product of all finer widths (actualSpinWidth tail), power J-1. This is the exact mixed-radix product of the previous note in the correct ordering, not an arbitrary extra roster.
- n1/research/overlap_adjoint_20261205/overlap_schedule_bands_dec26.md blob 74bd292239c35addb62e0774ca61a0914f78a452 §§1,2. Actual L_s>=3 odd powers of three, J_s>=6, 0<=J_{s+1}-J_s<=1, m_s=J_s-1, and exact history product (1)–(3). The reference level s uses finer widths M_{t,N}. This is the specific schedule; a master receiving arbitrary spinHs must enforce this actual relation to its own registered gauge stage list before invoking the theorem.

For s<N set M=M_{s,N}, m0=m_{s+1}. In the exact product identity (3), split H_{s,N} as h_M times the extra probability product
  Q=h_M^(m0-1) prod_{t=s+2 to N} h_{M_{t-1,N}}^(m_t-m_{t-1}).
Every exponent is a nonnegative integer and each centered probability factor has coordinate support radius (its width-1)/2. On the original normalized coordinate q=p/M the extra support radius per axis is bounded
  R = ((m0-1)(M-1) + sum_t (m_t-m_{t-1})(M_{t-1,N}-1))/(2M)
    <= (m0-1)/2 + (1/2)sum_t 1/M_{s,t-1}
    <= (m0-1)/2 +1/4
    <= (J_s-1)/2 +1/4.
The middle inequality uses the actual increment <=1 and each L>=3: sum_{k>=1} 3^-k=1/2. The last uses m0=J_{s+1}-1<=J_s. At s=N the empty history has R=0. This exactly supplies R0 depending only on the current index even as finer J grows unbounded, regardless of finer depth, period or ratios. The actual first current spin step in source B7 has m=J-1, no hard2 spin smoothing; the same argument applies to the two neighboring stages used by the corrected physical ordinary master.

The previous explicit Fourier-strip proof and V0,V2 weighted row/column formula therefore apply to the actual occupied source with this R0 at each true admitted stage, provided the exact actualSpinHistoryFromGauge adapter (source above) is used and the actual schedule rate 16 a max(1,L)<=sigma0/2 (see nested pair rate reserve) is imposed before fields. The original Spin history §3 independently provides the same uniform pole/rank estimate and true sharp direct open ends at transitions; §4 supplies the actual paired curvature donor for fixed current L and genuine measured stationary graph rate, but its analytic geometry receipts still need reentering on the corrected same-law source. This closes the original occupied smooth history and R0 crosswalk, not the entire all-depth corrected physical cap or native master. No score.
