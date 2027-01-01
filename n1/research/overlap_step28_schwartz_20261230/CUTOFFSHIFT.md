# Exact cutoff dependence of the first correction

[Construction](CONSTRUCTION.md) · [Trace formula](TRACEFORMULA.md) · [Six limits](EXCHANGE.md) · [Tree normalization](TREE.md) · [Verification](VERIFY.md)

Write $c(g)=k(\operatorname{Re}\operatorname{tr}g)$ and set
$\eta_c=k'(2)/k(2)$. The article requires $k(2)>0$.
[`intrinsic_shift`](ChargeLimit/TraceIntrinsic.lean) proves that the
ratio depends only on $c$. Its proof reads $3\eta_c/4$ as the same
two-sided limit along an actual three-colour group path for every
extension $k$ representing $c$.

[`shell_rays` and `shell_response`](ChargeLimit/TraceSplit.lean)
give the sharper form of the [trace formula](TRACEFORMULA.md)

$$
 v_c=\tfrac14\operatorname{tr}
       \left(H^{-1}H''-(H^{-1}H')^2\right)
       +\frac{\eta_c}8\,\mathrm{Tree.effective}(A).
$$

The massless value subtracts $\tfrac12(\log p)''$ as before.
The proof uses the [actual minimizing path](ChargeLimit/TraceCollar.lean).
Its rooted tangent is the unique minimizing linear lift. The single
plaquette logarithmic limit and the exact kinetic sum then give
$-\eta_c\,\mathrm{Tree.effective}(A)/8$ for the quadratic coefficient
of $\log Q$. The opposite sign in the displayed formula comes from
the negative logarithm of the integral.

For two admissible cutoffs, [`compare_cutoffs`](ChargeLimit/TraceComparison.lean)
eliminates both the full minimum and the determinant. At fixed period
on the canonical ray, the limits

$$
\lim_{\beta\to\infty}\frac\beta4(C_{\beta,c}-C_{\beta,d})
=\lim_{\beta\to\infty,\ t\to0}
\frac{\beta}{4t^2}\,[R_{\beta,c}(P(t))-R_{\beta,d}(P(t))]
=\frac{\eta_c-\eta_d}{8}\,\mathrm{Tree.effective}(A)
$$

hold for the actual Wilson rates and for the signed massless rates.
In particular the entire cutoff difference at this order vanishes
when the two logarithmic slopes agree, even for distinct cutoff
profiles. This statement concerns the first correction to the
quadratic response. It does not assert equality at finite temperature.
