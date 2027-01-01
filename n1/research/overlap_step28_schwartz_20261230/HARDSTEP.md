# A simultaneous limit in the full signed marginal

[Normalization](WAVES.md) · [Matter alone](INTEGRATEDLOG.md) · [First correction](GAUGEWAVE.md) · [Matching](MATCHING.md) · [Verification](VERIFY.md)

Fix an admissible cutoff, a link direction \(i\) and a distinct wave
direction \(j\). Use the cosine and sine probes \(A_s\) at the
physical cut and write \(P_s(t)=\mathrm{Tree.lift}(A_s,t)\). Let
\(\rho_{\beta,c}\) be the **actual massless signed coarse density**
at zero source on one two-link blocking step. Put
\[
  B_N=\tfrac1{16}\sum_s\mathrm{Tree.effective}(A_s),\quad
  D_{\beta,N}=\tfrac14\sum_s\mathrm{Thermal.Vacuum.coefficient}
                          (\beta,c,P_s).
\]
Both are in conventional Wilson units. For \(C_N\) the bare
MID cost, define
\[
  F_{\beta,N}(t)=
  \frac{1}{t^2 C_N}\sum_s
    \left[\log\frac{\rho_{\beta,c}(1)}{\rho_{\beta,c}(P_s(t))}
         -\tfrac\beta4\,\mathrm{Optimum.minimum}(P_s(t))\right],
 \qquad
  F_{\beta,N}(0)=\frac{\beta(D_{\beta,N}-B_N)}{C_N}.
\]
The minimum is taken at **the same finite amplitude** over the whole
constrained fiber. [`original` and `actual`](ChargeLimit/CouplingMeasured.lean)
identify the two expressions. The coefficient at zero is a limit of
quotients at fixed \(N,\beta\). The analogous gauge-only experiment
uses the same classical subtraction.

## Theorem

For every \(R>0\), \(W\ge0\), uniformly for all sufficiently large
\(N\) and all \(\beta,t\) satisfying
\[
    (45 N^4)^{18}\le R\beta,\qquad |t|N^4\le W,
\]
[`HardStep.estimates`](ChargeLimit/CouplingLog.lean) gives
\[
   |F_{\beta,N}(t)-\tfrac{2}{3\pi^2}\log N|\le C,\qquad
   |F^{\rm gauge}_{\beta,N}(t)|\le C.
\]
Here \(C\) and the threshold on \(N\) may depend on the fixed data
and \(R,W\). `joint` proves the limits after division by \(\log N\)
along arbitrary such families. [`coefficient_limit`](ChargeLimit/CouplingMeasured.lean)
specializes this directly to \(D_{\beta,N}-B_N\).

## Proof and scope

[Pairing](ChargeLimit/CouplingPair.lean) uses the exact sum \(N^4\)
of the two squared lengths. [`quantitative`](ChargeLimit/CouplingRate.lean)
bounds the absolute difference from each corresponding first correction
by \(P(N^2u+|t|N^4)\) when \(u\) and \(|t|N^2\) are small, with
\(u\) the [matching parameter](MATCHING.md). For \(m=45N^4\),
[`sixth`](ChargeLimit/CouplingSize.lean) gives
\[
   (N^2u)^6\le 2m^{18}/\beta+(\log\beta)^{18}/\beta .
\]
Thus both smallness conditions eventually hold and the absolute
error is bounded. The [full first correction](GAUGEWAVE.md) supplies
the logarithm with the displayed sign.

This high-power condition is sufficient for general cutoffs and a finite
amplitude window. [LOGWINDOW](LOGWINDOW.md) reaches logarithmic
coupling for the full Hessian with a fixed narrow cutoff. The isolated
[fermionic difference](INTEGRATEDLOG.md) has a separate theorem at
all positive couplings. No flow of repeated blockings is assumed or
concluded here.
