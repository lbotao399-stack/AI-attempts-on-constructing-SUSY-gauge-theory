# One scalar growth test for the two-point comparison

[Guide](README.md) · [Scalar bounds](SCALAR.md) · [Index selection](SECTORS.md) · [Centered comparison](SEPARATED.md) · [Verification](VERIFY.md)

Use the [original massless scalar moments](SCALAR.md)
$M_j=\langle S^j/j!\rangle_0$, with no mixing, and let $m=6N^4$ be
the number of component pairs. Assume `Finite.IndexWindow N c`
for the finite identities below. This controls the lattice index
on the support of the Wilson weight. A [single admissible cutoff](ChargeLimit/AxialWindow.lean)
realizes it at all multiples of a fixed even period.

## The low moments

At every real coupling the exact identities are

\[
 M_0=1,\quad M_1=m,\qquad
 M_3=(m-2)\left(M_2-\frac{m(m-1)}3\right).
\]

See [`first_mean` and `third_mean`](ChargeLimit/SusceptibilityOdd.lean).
Since every $M_j$ is nonnegative, we get the
[finite bounds](ChargeLimit/SusceptibilityCost.lean)

\[
 m\le \frac{m(m-1)}3\le M_2,\qquad M_3\le M_2^2.
\]

Fix a scaling sequence and suppose the index window holds
eventually. As before, `Slow` means growth slower than every
$\exp(\epsilon/a)$ for $\epsilon>0$. The
[complete scalar condition through order three](ChargeLimit/SusceptibilityOne.lean)
is equivalent to `Slow` for **just $M_2$**.

There is a direct test using the two subtracted bilinears of
`Paper.latticeField`. Put

\[
 H=\tfrac12\sum_x(\mathcal B_+(x)+\mathcal B_-(x)),\qquad
 \chi=\langle H^2\rangle_0.
\]

This is a literal sum including all same-site products and has no
mesh factors. [`literal`](ChargeLimit/SusceptibilityLiteral.lean)
gives $H=S-m$. Therefore $\chi=2M_2-m^2$ as an equality in
$\mathbb C$. In particular $\chi$ is real. The
[equivalent test](ChargeLimit/SusceptibilityValue.lean) asks that
both $m$ and $|\chi|$ are slow. This does not assume a sign for
the subtracted field product.

With valid transport and the [external and first-column costs](SEPARATED.md)
slow, [`Susceptibility.compare`](ChargeLimit/SusceptibilityOrders.lean)
identifies the internal centered two-point test with `Push.Estimate`
under this single scalar condition. It allows either projected
charge per probe. The [orders theorem](ChargeLimit/SusceptibilityOrders.lean)
retains the other calibration, limit and nondegeneracy assumptions.
The growth test itself and the breaking estimate remain open for
the proposed construction.
For a graded external strength [a sharper version](NEUTRAL.md)
uses just the zero-index part of the second moment.

## Why all odd orders can be dropped

Let $V_j=W_1(S^j)$ be the literal representative of the centered
power. The finite Grassmann recurrence is

\[
 V_0=1,\quad V_1=S-m,\qquad
 V_{j+1}=V_j S-(m-2j)V_j+j(m-j+1)V_{j-1}
 \quad(j\ge1).
\]

This [identity](ChargeLimit/SusceptibilityWick.lean) holds in the
exterior algebra itself. For a right contracted derivative,
$\delta_p S^j=-j S^{j-1}\lambda_p$ by the
[charge-square calculation](ChargeLimit/SusceptibilityDelta.lean).
The first right insertion gives $(S^j-jS^{j-1})\lambda_p$.
After the second insertion, the [internal pair contraction](ChargeLimit/SusceptibilityPair.lean)
contributes exactly $m$. [Summation](ChargeLimit/SusceptibilityExpand.lean)
and inversion give the formula, including all contractions on
coincidences.

In centered variables the quarter turn sends $S$ to $-S$.
On the index window this [kills every odd $V_j$](ChargeLimit/SusceptibilityParity.lean)
in the actual normalized law. No pointwise nonzero determinant
is needed. In particular
$V_3=S^3-3(m-2)S^2+3(m-1)(m-2)S-m(m-1)(m-2)$, giving the
third-moment identity above.

More generally consider $\operatorname{Re}\langle V_j S^t\rangle_0$.
When the volume and all moments of order below $j+t$ are slow,
the [triangular equivalence](ChargeLimit/SusceptibilityTriangle.lean)
says this reading is slow exactly when $M_{j+t}$ is slow. The
leading term has constant coefficient $(j+t)!$. Induct on the
order, taking $t=0$ at each odd step. Thus
[`even_iff`](ChargeLimit/SusceptibilityEven.lean) proves for every
$k$ that the scalar part of the centered comparison is equivalent
to checking only the positive even orders at most $k+2$.
Order two already pays for the volume. This statement concerns
the sufficient growth hypothesis, without asserting its necessity
for the continuum theory.
