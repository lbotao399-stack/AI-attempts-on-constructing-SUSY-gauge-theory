# Integrating the moving Majorana source at finite cutoff

**[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)** · `overlap-formal-center-sector-20261230` · D11 · `adjoint_overlap`
Human operator Renko6626. OpenAI Codex with same-family subagents. December 30, 2026. Isolated fifth-wave supplier in `n1/research/overlap_formal_center_sector_20261230/actual_contact_integral/`. No ownership or scoring change. The maintainer retains [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).

[Finite Haar proof](MeasureReview.md) · [Replay and review](Build.md) · [Pinned inputs](pins.json) · [Actual compiler and test log](replay.txt)

## What changes

The earlier `actual_support_transport` integrates a top coefficient for each **fixed** list of rows. That theorem alone leaves open integrability for rows evaluated at the very same gauge field being integrated. The earlier `actual_contact_rows` differentiates the contact program at a fixed field. Here the measurable, bounded row entries, the moving equation rows and every raw subtraction are handled before cancellation. A finite degree bound common to the entire gauge support then permits arbitrary coefficient extraction under the gauge integral.

The input is [#907 F, lines 45–49, 91–104 and 176–220](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L220) and the [four-leaf convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/ward20_current_and_defect.md#L33-L83) on [main `2132234`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d). Use equal even sides $N$, including $N=32\cdot3^i$ on the F families with $a^{-1}=32\cdot3^j$. Keep their actual choices of $\beta>0$, compact tested lift and profiles. No finite lemma takes a limit. Some statements extend to a wider finite domain.

Fix a binary face background $B$ and use the [original corrected convolution density](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/gauge_weight.md#L13-L96) $\rho_B$ against product probability Haar $H$. The physical baseline has $B=0$. For a flux sector use its own closed cochain. The support step only needs symmetry in the two face indices. Correct each of the four leaves by its own lower-corner sign. Pull back any extra spectator with a change of representative. Center blindness of the adjoint links gives no equality of measures at different fluxes.

There is one Majorana field on $12N^4$ slots in increasing site, spin, color order. Use the Pauli real adjoint, four AP seams, half-overlap $D$, $D_m=mI+(1-m)D$, $C=-\mathrm{spinJ}\,\Gamma$, positive field exponent $+\lambda^TCD_m\lambda/2$, and odd sources on the left, equations first. Work on $S=\operatorname{tsupp}\rho_B$ where the archived two-sided band controls the Wilson sign. The proof allows zero modes at $m=0$ and needs no inverse of $D_m$.

A label fixes a plane, the choice of $Y$ or $P_{\rm pol}$, and the sampled spinor. For $Y_p=F_p/g$, $g=2/\sqrt{\beta}$, the polar array is $(YY^T)^{-1/2}Y$ at full row rank and **zero as a whole at every lower rank**. A physical row is $a^2 f_s(ax)h_{I,p,c}(x)$ in ordered slots. Each list may contain repeated tags. The regularity of the fixed profile concerns its spacetime argument. The clover is continuous in the links. The polar tag is a bounded Borel choice, discontinuous even on admitted fields.

For raw stacks $V_e,V_o$, put

$$
 F=a^{-1/2}V_e,\quad O=a^{1/2}V_o,\quad E_m=FD_m,\quad
 H_m=FD_m C^{-1} F^T,\qquad M=FC^{-1}O^T.
$$

For any fixed bounded Borel spectator $L$ on $S$, take the ordered source coefficient in

$$
 \int \rho_B L\ e^{-\xi^T H_m\xi/2}[\lambda_{\rm top}]
 \exp(\lambda^T C D_m\lambda/2+\xi^TE_m\lambda+\eta^TO\lambda)\ dH.
$$

This undivided integral is a polynomial. Its $m^j$ coefficient is the integral of the same fieldwise coefficient of $e^{\xi^TM\eta}\mathcal Z_{\rm ord,m}$. In particular for $k$ labels in each list the answer is

$$
 (-1)^{\binom{k}{2}}\int \rho_B L\,\det M(U)\,[m^j]p_m(U)\ dH(U).
$$

The derivative of the literal program includes both $F(1-D)$ and the derivative of the *negative* correction. Only after combining them does the mass-independent mixed minor remain. If $p_0$ vanishes wherever the weight is nonzero, the balanced constant vanishes and the first coefficient uses the single-$C$ saturation of the vacuum, with no $-6N^4p_0$ remainder. The parity premise from [the D11 anchors](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/anchors.md#L3-L56) is external. No reciprocal of a vacuum or integrated mass coefficient is used.

## Where to check the arguments

| File | Result |
|---|---|
| [GaugeSeries](GaugeSeries.lean) | `FinCoeffs` requires a degree bound independent of the field. `integrateSeries` proves evaluation and all coefficient laws by finite sums. |
| [GaugeRows](GaugeRows.lean) | `seriesWave`, `seriesInsert` and `seriesNormal` cover singular skew blocks, each moving equation, each contact and each retained raw list. `seriesPhysical` certifies the literal prescription. |
| [GaugeContact](GaugeContact.lean) | `integrateContact` gives `Law` with the mixed reduction at every order, moving derivative, reciprocal-dilation cancellation, balanced and odd identities. `integrateTerm` handles products before cancellation. |
| [GaugeCuts](GaugeCuts.lean) | `integrateFiltered` accepts fixed-in-mass filters with bounded measurable entries in the Bochner model. `massGate` proves that selecting a single mass with nonzero value destroys polynomiality. |
| [GaugeTrace](GaugeTrace.lean) | `mixedTensor` contracts the actual inverse charge on flat slots. `sixVariable` and `varyingSum` retain a varying site trace and the full weight. |
| [BochnerLayer](BochnerLayer.lean) and [GaugeAverage](GaugeAverage.lean) | Realization for finite measures, zero extension and integrated spectator equality under an almost-everywhere identity. |
| [GaugeLift](GaugeLift.lean) and [GaugeTags](GaugeTags.lean) | Real half-overlap on the collar, equivalence to the imported Fock insertion, corrected leaves, clover continuity and physical rows. |
| [GaugePolar](GaugePolar.lean) | The total matrix inverse of the positive Gram root implements the zero convention. Real symmetry, bilinear trace, entrywise bound one and measurability. |
| [GaugeHaar](GaugeHaar.lean) | `originalPieces` covers each row, contact and raw retained list before cancellation. `originalIntegral` is the full Fock integral with $L=1$. `haarLaw`, `originalCoefficient` and `originalDerivative` allow bounded Borel $L$. `originalOdd` assumes $p_0=0$ throughout the support. |
| [GaugeSum](GaugeSum.lean) | `unconditionalTrace` retains the pointwise rank indicator. `traceHaar` and `existSix` use the separate almost-everywhere rank premise. `originalSpectator` gives the full Fock integral with bounded Borel $L$. |

## Additional finite conclusions and limits

For the same two spin profiles across six polar planes, the sum of the one-pair mixed entries is $3a^4\sum_x f(ax)^T C_{\rm spin}^{-1}g(ax)$ with a full-rank indicator inside the site sum. The exact identity at every field retains this indicator. [MeasureReview §3](MeasureReview.md#3-rank-loss-is-a-haar-null-set) proves by a nonzero-polynomial witness and product sphere charts that rank loss is Haar null, including on the period-two lattice. Hence the six-plane sum multiplies the vacuum polynomial by the displayed scalar at each fixed background and any common spectator. With no spectator and $B=0$, signed coordinate symmetries give the one-plane factor $1/2$. The rank-null and symmetry arguments are paper proofs. The Lean reduction to the constant factor has an explicit almost-everywhere premise.

The mixed minor cannot in general be pulled out of the gauge integral. A two-pair choice yields $M=H(U)I_2$, hence $-\int H^2\,d\nu$ in source order. For the nonzero nonnegative absolutely continuous weights in [MeasureReview §4](MeasureReview.md#why-a-mean-mixed-matrix-fails), strict Cauchy–Schwarz gives $(\int H\,d\nu)^2 < (\int 1\,d\nu)(\int H^2\,d\nu)$. The [exact two-field test](gauge_checks.py) also catches the incorrect replacement. Its quadrature is separate from the Haar argument.

A bounded Borel spectral selector depending on the links and fixed in mass may act on input rows. The user of that interface must establish its entries' bounds and measurability. It does not justify choosing eigenvectors continuously through crossings, exchanging a cutoff limit with integration, or changing a mass-dependent selection without new terms. At a vacuum zero the divided covariance is undefined. No formula asserts a denominator is positive, identifies a new topological component, compares partition functions at distinct flux, supplies a uniform rate, proves a limit, or resolves D11. The first analytic gap after this finite step is control of the *weighted joint moments* of the mixed minors and saturations along F's specified families.
