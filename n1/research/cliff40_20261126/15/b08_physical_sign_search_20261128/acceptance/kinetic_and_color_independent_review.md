# Independent analytic review of the complete kinetic and color calculations

28 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_audit`. Authors reviewed:
`/root/ward_mass`. Scientific input:
`db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

**Decision.** Accept the stated complete-operator inequalities and the
complete color-trace identity, with their stated domains and limitations.
They prove no ordered original numerator sign, mixed-current relative
bound, or original tuned mass. No B08.3 completion credit follows.

The exact files reviewed are pinned in `independent_review_receipt.json`.
This reviewer participated in the parallel original link-product-rule
calculation and suggested the Dirichlet supplier. The independent review
below concerns the distinct author's complete Bessel, magnetic-label,
time-displacement, and color-source calculations. It is not independent
acceptance of this reviewer's own temporal-clover proof.

## 1. All kinetic coefficients and both original channels

The complete positive Bessel series gives the exact recurrence

\[
I_n-I_{n+2}=\frac{2(n+1)}\beta I_{n+1}.
\]

The integral formula in the proof is normalized correctly: integration
of \(e^{\beta u}(1-u^2)^{n+1/2}\) by parts gives its ratio as the
weighted mean of u. After combining u and minus u, the ratio is the
mean of \(y\tanh(\beta y)\). Increasing n multiplies the positive
weight by \(1-y^2\). The former function is strictly increasing, the
latter strictly decreasing, and the density has full support in (0,1).
The stated covariance argument therefore proves strict decrease of
the adjacent ratios, without discarding a Bessel-series term.

Inserting this strict decrease into the recurrence gives both inequalities
in the author's equation (8), including their directions. Consequently

\[
\frac{\lambda_l}{\lambda_0}
\le \exp\!\left[-\frac{l(l+1)}{2(\beta+l)}\right].
\]

The Haar-normalized multiplication rule uses both Clebsch–Gordan
coefficients and the dimension factor
\(\sqrt{(l+1)/(l\pm1+1)}\). Each entire neighboring channel is a
contraction; orthogonality is used only between its distinct complete
output representations. Both channel maps are added. The upward and
downward scalar commutator coefficients have opposite signs and satisfy

\[
\frac{|\lambda_{l\pm1}-\lambda_l|}
{\sqrt{\lambda_l\lambda_{l\pm1}}}
\le\frac{2(l+2)}\beta.
\]

Their complete sum proves the stated constant 4 in the Casimir-weighted
inequality. It does not yield a bounded half-power sandwich without the
Casimir weight.

For the quarter-power bound, the two ranges \(l\le\beta\) and
\(l\ge\beta\) give

\[
\sup_{l\ge0}(l+2)\sqrt{\lambda_l/\lambda_0}
\le3\sqrt\beta\qquad(\beta\ge4).
\]

The large-label maximum used in the proof is
\(8e^{-7/8}<4\), and its elementary lower bound on \(e^{7/8}\)
is valid. Each complete adjacent map then contributes at most
\(6\sqrt{\lambda_0}/\sqrt\beta\). Keeping the square roots of
all other original link factors proves

\[
\|K^{-1/4}[U_e,K]K^{-1/4}\|
\le\frac{12}{\sqrt\beta}\|K\|^{1/2}.
\]

The explicit full-operator test vectors verify the claimed unboundedness
of the half-power sandwich. They do not replace the original physical
Hilbert space. The proof expressly keeps the original kinematic charged
intermediates until the full color contraction and does not identify
powers of K with powers of the padded transfer.

## 2. Exact complete thermal time displacement

For the original complete positive readout, every coefficient of the
paired thermal \(\cosh[(N/2-t)E]\) expansion is nonnegative. At
\(t=N/3\), the distance \(N/2-t\) is at least 6. On each complete
pair, the identity in the author's equation (18) and
\(\tanh(E/2)\le\tanh[(N/2-t)E]\) imply

\[
c_2(t-\varepsilon)
\le c_2(t)-2\varepsilon\partial_0^cc_2(t),
\qquad c_2(t+\varepsilon)\le c_2(t),
\quad0\le\varepsilon\le1.
\]

Convexity supplies the fractional factor \(\varepsilon\); the zero
energy term is included by equality. Both thermal images remain. The
statement prices the displacement with the original derivative readout;
it does not establish a constant multiple of the original signal.

## 3. Complete color reduction and the original source derivative

For the original conventions, direct application to the full link matrix
gives

\[
[L^k,L^\ell]=-\epsilon_{k\ell j}L^j,
\qquad [R^k,R^\ell]=\epsilon_{k\ell j}R^j.
\]

The full fundamental traces are
\(\operatorname{tr}_2(T_jT_k)=-\delta_{jk}/2\) and
\(\operatorname{tr}_2(T_jT_kT_\ell)=-\epsilon_{jk\ell}/4\).
These fix all signs in the outgoing and incoming formulas (5)–(6).

In particular, retaining the entire original coefficient between the
two Haar kernels gives

\[
\begin{aligned}
\sum_{k,\ell}\epsilon_{k\ell j}
L^kK vF_\kappa[\lambda^j]L^\ell K
={}&K\sum_{k,\ell}\epsilon_{k\ell j}
[L^k,vF_\kappa[\lambda^j]]L^\ell K\\
&-KvF_\kappa[\lambda^j]L^jK.
\end{aligned}
\]

The right-flow version has a plus sign in its last term. Thus the
symmetric second-order Haar derivative cancels in the antisymmetric
color contraction; the derivative of the full middle source remains.

Multiplying the outgoing trace by minus one half and the incoming trace
by plus one half gives the exact remaining local term

\[
-\frac2{\beta^2}K vF_\kappa[\lambda^j]
(L_e^j+R_b^j)K.
\]

The elementary ordered identity
\(2fD=\{D,f\}-[D,f]\), applied to this entire coefficient, converts
it into the author's exact \(-\beta^{-1}T_{\chi^E}\), together with
the retained density derivative. The two score cross terms on each bond
have the same negative sign in the full current remainder. The left and
right source-derivative color terms have opposite signs. These are
precisely all terms of the author's equation (10), including the
prefactors \((2\kappa)^{-12N^3}\), \(\beta^{-1}\), and
\(2\beta^{-2}\).

No term in this check replaces \(vF_\kappa[\lambda]\) by a scalar,
commutes it through a Haar derivative, or omits a spinor output. The
source derivatives include the spatial gauge force, full Fock density,
and coherent source. Their signed mixed correlations are not controlled
by the vacuum kinetic bounds alone.

## 4. Executed verification and precise replay scope

The kinetic checker was replayed with

```sh
python -I -B ../ward_mass/verify_complete_wilson_link_commutator.py --check
```

It passed 7 scientific groups and 15,276 internal assertions. These
include all 220 polynomial multiplication identities in its finite test
range and the complete 110-column Haar isometry into its 182-coordinate
image, with both channels retained. These finite identities support the
unrestricted analytic proof; they are not a finite physical regulator.

The script does not implement a read-only `--check` mode. It rewrote its
deterministic certificate during this replay. Its resulting SHA-256 was
verified unchanged against the previously frozen certificate. This
command behavior was reported to the coordinating author; no scientific
author file changed content.

The later complete-color replay instead imported only the three pure
check functions, leaving the author's `main` routine uncalled. It passed
3 groups and 195 internal assertions, with the source held as a
noncommuting symbol and with arbitrary coefficient/test functions.
Before-and-after hashes confirm that all three color author files were
unchanged. Its evidence is `color_and_interval_review_replay.json`.

This review accepts the stated operator algebra and inequalities only.
It does not accept an inference from them to a sign of the original
gauge-integrated numerator or to B08.3 completion.
