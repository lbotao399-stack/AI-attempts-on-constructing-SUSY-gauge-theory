# A signed count criterion after the local comparison

Fix one sign $\chi$ and the original flux. Let
$I=\{|\nu|=2h\}$ and let $A=\{\nu=2\chi r\}$, or restrict $A$
further to the complement of the unions in [repair](repair.md)
for that sign. Keep the same restriction for all spectral
thresholds. Use (R2) with **strictly negative** exponents if
removing those unions. For example use all connected masks up
to $10\log N/\log\log N$ at the fitted slope with $\theta=0$
and both possible minimal signs. One may include the eligible
box families as well. No restriction is put on the minimal
denominator. The scaled protected integral $\lambda^r Z_\chi(\text{unions})/z_h$
on the removed unions is bounded by a negative power of $N$. On the remaining
set the following exact diagnostic applies.

Use the constant positive **floor** of low_rank_pressure/ranks,
$$
 C(y)=\prod_{i=1}^{6V}\max(\sigma_i,y),\qquad
 n(y)=\#\{i:\sigma_i\le y\},\qquad dP_y=C(y)\,d\mu_B/\int C(y)\,d\mu_B .
$$
On $I$ the index forces at least $h$ slots. On $A$ it forces
at least $r$. These tests include fields with more kernel than
forced. For any $0<t\le1$ define
$$
 \begin{split}
 L(t)&=\log\frac{P_t(A)}{P_t(I)},\\
 D(t)&=\int_0^t
 \left( \mathbb E_{P_y}[n(y)-h\mid I]
            -\mathbb E_{P_y}[n(y)-r\mid A]\right)\frac{dy}{y}.
 \end{split}
$$
At each cutoff with positive endpoint masses,
$$
 \boxed{\displaystyle
 \frac{\lambda^r Z_\chi(A)}{z_h}
 =\frac{\lambda^r}{t^2}\exp\{ L(t)+D(t)\} .}                       \tag{O1}
$$
For the displayed families positivity follows from the
arguments in §2. A vanishing protected endpoint contributes
zero and needs no formula.

## 1. A measurable test with two independently checkable terms

To see (O1), on $T=I,A$ write $k=h,r$ respectively and
$Q_T(y)=y^{-k}\int_T C(y)\,d\mu_B$.
The integrand after division is bounded by one. Its limit is
$H_k$ because of the forced zeros. Thus $Q_I(0)=z_h$,
$Q_A(0)=Z_\chi(A)$. On positive compact intervals the
logarithmic derivative of $Q_T$ is
$\mathbb E_{P_y}[n(y)-k\mid T]$ almost everywhere by absolute
continuity, Fubini and positivity. Integrate before taking
the lower endpoint. Each resulting integral converges separately
at a fixed cutoff. This is the conditional version of the
identity (R9), keeping the **difference** of conditional
excesses. It makes no independence assumption. At threshold
$t$ the quotient $Q_A/Q_I$ is $t^{-2}P_t(A)/P_t(I)$.
This proves (O1) including the power two for both parities.

In particular at $t=\lambda^{r/2}$ the desired boundedness on
this remainder is equivalent to an upper bound on $L(t)+D(t)$.
One falsifiable sufficient input would be a uniform upper bound
on the clipped index odds there and a uniform bound on the
integral of the **positive part of the difference** of the two
excess means. It does not require either excess by itself
to have bounded integral. The corresponding threshold at
$b_*$ of diffuse.md is
$$
 L(b_*)+D(b_*)\ \le\ r\log(1/\lambda)+2\log b_*+O(1).
$$
Even if the endpoint clip paid for index odds, a significant
excess of near-zero **unprotected** slots in the minimal law
would still have to be compared against that on the protected
law. Conversely equalizing the conditional excesses would leave
the index odds. No bound on these two errors at the displayed
precision is inferred from pressure.

With $A$ unrestricted or containing the whole tube of (F1),
however, both $|L(b_*)|$ and the two individual integrals
defining $D(b_*)$ are $o(M)$. Indeed the total $C(b_*)$
integral is at most $e^{o(M)}\mathcal M_0$ by R (P1), and
the restricted integrals are at least
$b_*^r Z_\chi(\mathcal T_\chi)$ and $b_*^h z_h$ respectively.
Both lower bounds are $e^{-o(M)}\mathcal M_0$. Thus this
comparison isolates the remaining subextensive error on
the original gauge law, with full orientation.

## 2. Which complements retain the quantitative lower bound?

By [boundary](boundary.md) (F6), the tube avoids **all**
eligible connected masks of (R2) and all eligible Dirichlet
boxes of $o(\beta)$ links simultaneously, at any $\eta_N=o(1)$.
Indeed their numbers of exposed three-faces are respectively
$O(\beta/\ell)$ and $o(\beta^{3/4})$. The argument extends
to arbitrary translated shapes of $o(\beta)$ links with
$\eta_N=O(\sqrt{\ell/\beta})$. Thus on the complement left
by these families the protected endpoint integral is positive
and the $o(M)$ estimates above apply unchanged.

If removing more general eligible families with $o(\beta)$
links at slower $\eta_N\to0$, positivity alone still follows.
Near the smooth protected anchor, all corrected chords are
$O(N^{-2})$ and the index and exact kernel rank persist in some
sufficiently small open neighborhood at each $N$. Its regional
energies on **every** such mask are $O(m/N^4)$. By (G2)
this excludes each low-energy minimal filling. This last
argument alone gives no quantitative pressure comparison.
