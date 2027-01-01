# A logarithmic coupling window for the full signed coefficient

[Actual marginal](ACTUAL.md) · [Tail error](CUTOFFERROR.md) · [Massless response](INTEGRATEDLOG.md) · [Axial multiplier](AXIAL.md) · [Verification](VERIFY.md)

There is **one** `Paper.IsCutoff` \(c\) and there are constants \(C,B>0\)
such that, for every \(N\ge4\), every \(\beta\ge C\log N\), and all
twelve ordered pairs \(i\ne j\), the following hold. Write
\(C_N,B_N,D_{\beta,N}\) for the bare Wilson cost, exact Schur cost
and actual signed coefficient of [HARDSTEP](HARDSTEP.md).
The corresponding gauge-only coefficient is \(D^{\rm g}_{\beta,N}\).
For \(b=2/(3\pi^2)\), in conventional Wilson units,
\[
 \left|\frac{\beta(D^{\rm g}_{\beta,N}-B_N)}{C_N}\right|\le B,\qquad
 \left|\frac{\beta(D_{\beta,N}-B_N)}{C_N}-b\log N\right|\le B,
 \qquad
 \left|\beta\left(\frac{D_{\beta,N}}{B_N}-1\right)-b\log N\right|\le B .
\]
See [`BoxLaw.logarithm`](ChargeLimit/HarvestLimit.lean) and the exact
quantifiers in [`Readings`](ChargeLimit/HarvestUniform.lean).
The limits after division by \(\log N\) hold along arbitrary families
with \(N\to\infty\) in this window. In particular, for
\(\beta=\kappa\log N,\ \kappa\ge C\),
[`Readings.at_log`](ChargeLimit/HarvestLimit.lean) gives
\[
     D_{\beta,N}/B_N\ \longrightarrow\ 1+b/\kappa .
\]

## Proof

1. [`Setup.entries`](ChargeLimit/HarvestEntry.lean) bounds the absolute
   transfer error by \(N^{-k}\) at every pair of coarse impulses,
   for a threshold depending on \(k\).
   [`Setup.rows`](ChargeLimit/HarvestRow.lean) takes \(4+k\)
   to control the \(k\)-th absolute row moment. There are \(12N^4\)
   entries in the row, each at fine distance at most \(2N\). The
   reference part has [exponential decay](BOXRESPONSE.md).
2. [`Setup.variation`](ChargeLimit/HarvestPath.lean) identifies half
   the actual subtracted Hessian on the diagonal with the quadratic
   variation along **any** differentiable coarse path with that
   velocity. Gauge invariance of the exact integral and exact minimum
   now gives [the two gradient identities and zero divergence](ChargeLimit/HarvestWard.lean)
   at each fixed \(\beta>0\). This step uses the true marginal.
3. [Longitudinal subtraction](ChargeLimit/HarvestModes.lean) gains
   two powers of the wave number after pairing cosine with sine.
   The second row moment gives [an area bound](ChargeLimit/HarvestArea.lean),
   enough to control the gauge contribution in Wilson units.
4. [`Setup.estimates`](ChargeLimit/HarvestPair.lean) adds the exact
   finite-temperature matter difference. [`Setup.readings`](ChargeLimit/HarvestUniform.lean)
   uses the exact Schur multiplier to pass to the intrinsic normalization.

The cutoff is chosen with a fixed narrow support and a plateau near the
identity. The more general [high-power window](HARDSTEP.md) allows any
admissible cutoff. The present bound is for the zero-amplitude Hessian
of a single two-link marginal. It places no smallness claim on \(C\).
It does not identify a physical tuning trajectory or a beta function
for repeated blocking.
