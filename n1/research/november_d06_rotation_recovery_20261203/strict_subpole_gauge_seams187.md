# R187 addendum: #541 pays the sharp envelope and gauge-only spin seam comparison in the strict subpole band

D06 Issue #300 / PR #303, Renko6626, native ChatGPT Astra.
Parent b8549ce12f35b496e53fb6f3646678a782c44a1b.
New input main [#541 merge][main]
f606c803ba774e185320e63950c5b250f40aff44; reviewed proof
[all-period strict subpole §§1,5][new], blob
e0e8de1200d4d29ab6c524701ae97ccd132639bb;
[separate review][review] 441693950967c135eda9edd39cdbfd4984249eca.
Use the identical original bare gauge links, charge normalization,
mass and signed real seams, not a new positive continuum measure.

**Corollary.** At every sufficiently large integer \(N\),
\(\beta=4\log N/K\) with \(K>0\) fixed,
\(-b/\beta\le m\le m_1\), and strict fixed \(0<b<b_{\rm pole}\),
the sharp clipped partition comparison from R170/R179 is paid
for \(0<u\le c/\beta\), uniformly among all sixteen seams:
\[
  1\le B_u^\eta=Z_{u}^{\sharp,\eta}/Z_\eta
                \le1+C e^{-c'\beta^2}.
\]
Moreover the **original normalized signed gauge marginals**
for any two spin seams differ in total variation by
\(O(e^{-c'\beta^2})\) (here variation denotes full \(L^1\),
not half). The same bound holds between the normalized
sharp positive marginal and the original signed one in the
same seam. These statements are on gauge histories only.
In particular the original unprojected R187 time-difference
conclusion transfers to all-AP in this **narrow strict band**
for its seam-independent polynomial gauge readouts. This
does not prove the physical sharp margin at a tuned outside
trajectory, transfer a spectral projection between
Hamiltonians, or estimate the R160 marked heat of the
seam-dependent physical operator.

## 1. Same sharp envelope, same oriented denominator

Let \(p_\eta=\operatorname{Pf}(-CD^\eta_m)/\operatorname{Pf}(C)\)
be the exact oriented density relative to the common unnormalized
gauge measure \(d\mu_\beta\), and \(Z_\eta=\int p_\eta d\mu_\beta\).
On each field \(\sigma_1\le\cdots\le\sigma_{6V}\) are the singular
values once per skew pair, in #541's original charge units.
The maximum \(F_k=\prod_{i>k}\sigma_i\) is the absolute
undivided complementary coefficient in those units, including
at zeros. Elementary ordering gives the exact identity
\[
       M_u^\eta=\prod_i\max(\sigma_i,u)=
                 \max_{0\le k\le6V}u^k F_k(m,\eta).
\]
Thus the maximum at \(c/\beta\) in #541 Eq. (1) is exactly
the sharp positive clipped envelope, **not** the smooth
determinant \(\prod_i\sqrt{\sigma_i^2+u^2}\). Each
\(u\le c/\beta\) uses the monotonicity of the envelope,
and \(M_u^\eta\ge |p_\eta|\). For \(Z_u^\sharp=\int M_u^\eta d\mu_\beta\),
\[
 \int\left|p_\eta/Z_\eta-M_u^\eta/Z_u^\sharp\right| d\mu_\beta
 \le \int(M_u^\eta-p_\eta)d\mu_\beta/Z_\eta
       + (Z_u^\sharp/Z_\eta-1)
 =2(B_u^\eta-1).
\]
Here \(|M_u^\eta-p_\eta|=M_u^\eta-p_\eta\) pointwise
even when the original Pfaffian is negative. The bound
does not apply to a new source-modified or smooth product.
At the previous physical small cutoff \(u\asymp a\asymp
N^{-1/2}\) the strict-band hypothesis \(u\le c/\beta\) is
eventually automatic. Other mass/volume regimes, including
unconstrained massless free toy pressures, are not compared.

## 2. Same-field comparison on the common good event

Use #541's common exceptional event \(\mathcal B\), independent
of \(m,\eta\). It has integrated envelope mass at most
\(C e^{-c'\beta^2}Z_\eta\) in each seam. On \(G=\mathcal B^c\),
the **unshifted** \(p_\eta>0\) and all singular values are
bounded below by \(d=c_0/\beta\) and above by fixed \(B\).
This is the \(P=0\) good-event case in the last paragraph of
#541 §5. For each fixed \(U\in G\), set
\(Q_\eta=(D_m^\eta)^\dagger D_m^\eta\). The traces of powers
\(Q_\eta^j\) for \(2j<N\) coincide across seams by the
nonwinding closed-word path expansion (both original
Wilson hops kept). The same conclusion holds for
\((I-Q_\eta/B^2)^j\) at these degrees. Here
\(0\le I-Q_\eta/B^2\le(1-d^2/B^2)I\).
Using the first \(\lfloor (N-1)/2\rfloor\) terms of the
uniform logarithm series on this interval and
\(\log p_\eta=\tfrac14\operatorname{Tr}\log Q_\eta\) up to the
common charge normalization, we get the pointwise bound
\[
 \left|\log(p_\eta/p_{\eta'})\right|
   \le C V\beta^2 e^{-cN/\beta^2} \qquad (U\in G).
\]
This deliberately uses a weaker elementary approximation
than the Chebyshev calculation in #541; both are smaller
than \(e^{-c'\beta^2}\) for \(\beta\asymp\log N\).
There is no determinant logarithm or positivity assumption
on the bad event.

The original denominators satisfy the seam ratio of #541
Eq. (2). On \(G\) combine this ratio with the positive
pointwise bound and \(\int |p_\eta|/Z_\eta\le1+Ce^{-c'\beta^2}\).
On \(\mathcal B\) bound the absolute normalized difference by
the sum of the two absolute envelope masses. This proves
\[
       \int |p_\eta/Z_\eta-p_{\eta'}/Z_{\eta'}|\,d\mu_\beta
                          \le C e^{-c'\beta^2}.
\]
It compares actual normalized original signed densities
as linear functionals on **the same gauge histories**;
it is stronger in this respect than a partition ratio.
Any gauge-invariant bounded gauge function shared by the
two seams can be tested, and factors growing polynomially
in \(N\) are harmless. The gap in this argument is a
microscopic Wilson singular value gap off an exceptional
event, not a physical time transfer log-gap.

## 3. Actual unprojected R187 observables do transfer

The original \(O_\Delta=\operatorname{Tr}(H^3Y_\Delta H)\)
is itself an exact gauge polynomial with four Wilson hops,
at the original emitted row, and has no nonzero winding.
Thus the scalar observable before giving it a signed Haar
representation is identical in all seams. \(F_i\), \(M\),
and the two loop matches \(C_i^{\rm loop}\), as well as the
actual gauge-motion contacts, are likewise gauge-only
finite nonwinding words; the gauge Hodge stencil has
no spin seam. Apply the \(L^1\) bound termwise to every
expectation in the two signed connected polynomials, in
[the R187 predictor](actual_loop_match187.md). Products of
the actual means obey the same exponential comparison,
using fixed-supremum bounds and only polynomial factors
in the normalization. This works for all translations in
R187, including actual overlap and fixed rigid strips.
No comparison of the explicitly fermionic representation
\(J_\Delta\) separately is being assumed here.

In particular the difference \(H^\eta-H^{\eta'}\) in
[the R187 unprojected error](matched_residual_time187.md),
at each \(\tau\), is smaller than every inverse power of \(N\)
in this band. The \(N\) translates, fixed time stencils and
\((1+d_\tau)^{j-1}\) weighting only cost a polynomial,
so the \(o(\beta^{-1/2})\) matched error and the actual
weighted time-\(\ell^1\) difference result transfer from
AP/P to strict all-AP. This gives no **unprojected \(j=0\)**
absolute sum, and does not identify the projected high-band
as the same gauge function in a different transfer.

The comparison also applies to nonwinding gauge-only
closed trace-polynomial reads of length \(o(N)\) with a
polynomial bound on the observable and its normalization,
without asserting such bounds uniformly for all
growing-read physical families. A function with
explicit spin dependence (e.g. the actual marked heat,
orientation/cofactor transport or a transfer spectral
projection) needs its own pointwise/summed comparison,
including same-law physical contacts. No mass tuning, R160
closure, spatial angular bound, or change in D06 follows.

[main]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/541
[new]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f606c803ba774e185320e63950c5b250f40aff44/n1/research/november_majorana_transfer_20261201/wilson_subpole_every_period_dec12.md
[review]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f606c803ba774e185320e63950c5b250f40aff44/n1/research/november_majorana_transfer_20261201/wilson_subpole_scope_dec12.md
