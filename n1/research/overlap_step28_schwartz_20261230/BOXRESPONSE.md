# Locality of the finite-coupling reference response

[Reference law](WALL.md) · [Mean Hessian](STIFFNESS.md) · [Verification](VERIFY.md)

Let \(E\) extend free coordinates by zero. In the full chart with
energy \(\mathcal E_\beta\) including the free Haar barrier, set
\[
   Z_r(X)=\int_{[-r,r)^{135N^4}}
             \exp(-\mathcal E_\beta(X+Eu))\,du.
\]
The walls in ambient coordinates translate with \(X\).
Write \(Y_d\) for the anchored Schur lift of unit coarse impulse \(d\).
[`BoxLaw.exponential`](ChargeLimit/MarginTheorem.lean) gives
\(C>0,\ 0<p<1\) such that for every period, \(\beta\ge1\) and every
admissible positive radius from [WALL](WALL.md),
\[
 |H_{-\log Z_r}(0)[Y_d,Y_e]-\beta H_{S_W}(0)[Y_d,Y_e]|
   \le C p^{\mathrm{steps}(\mathrm{cross}(d),\mathrm{cross}(e))}.
\]
`summable_rows` gives absolute row moments of every fixed order.
At this point the integration law has only the translated walls.
Comparison to a cutoff integral must account for their motion.

1. [`Valid.smooth` and `Valid.second`](ChargeLimit/MarginSmooth.lean)
   establish finite-order regularity and the second derivative of
   the translated integral. [`Region.identity`](ChargeLimit/MarginResponse.lean)
   identifies its negative logarithmic Hessian with
   \(\mathbb E H_{\mathcal E}-\operatorname{Cov}(D\mathcal E,D\mathcal E)\)
   in two independent directions.
2. [`optimal`](ChargeLimit/StressScore.lean) proves
   \(H_{S_W}(0)[Y_d,E v]=0\) for the exact Schur lift.
   The residual derivative on the free fiber involves
   [six nearby plaquettes](ChargeLimit/StressStar.lean) and
   [one diagonal Haar term](ChargeLimit/StressVolume.lean).
   Thus the [expected square of each component](ChargeLimit/StressVariance.lean)
   costs at most a constant times \(\beta q^{2d}\), with \(d\)
   the distance to the source.
3. [`Region.weighted`](ChargeLimit/StressWeight.lean) sums these
   bounds with reciprocal weights. The factor of \(\beta\)
   cancels against the weighted spectral gap. This proves
   [`Region.score_covariance`](ChargeLimit/StressCovariance.lean).
   The mean Hessian estimate completes the proof.
