# What the actual moving observer sees

Use the hypotheses, old tags and selected tests of
[Bands](bands.md). An output count alone would allow all
the readings of the new modes to be arbitrarily small. We
obtain a quantitative bound on a subspace of **each chirality**
on the same history. No singular vector is used to choose
the probes.

## 1. Two finite implications

Let $k>0$, $E=E_b$, $0<u=u_b\le v\le1/2$, $0<m\le1$.
Factor the $k$-row matrices of [Trace](trace.md) as
$F=L W,\ G=R W$. Let $\|L\|,\|R\|\le C$, $C>0$, and suppose
$\|W E\|\le z$, $z>0$. Write $M=F E K G^\dagger$.
If $M$ has **no** approximation as in Trace (4) at rank $r$,
then with
$$
                  \lambda=\frac{|\mu|\,u}{2k C^2 z}                 \tag{1}
$$
there exist two subspaces $S_-,S_+\subset\operatorname{ran} E$,
each of dimension greater than $r$, with
$$
     \Gamma y=\pm y,\qquad
     \lambda\|y\|\le\|W y\|\le z\|y\|\qquad (y\in S_\pm).
$$
In particular the conclusion holds for every vector in each
space, including linear combinations chosen after the draw.

Indeed $M=(F E)(E K)(G E)^\dagger$ with $\|EK\|\le1/u$.
If $F E$ or $G E$ admits a rank-$r$ approximation in operator
norm within $\tau=C\lambda$, replacing that factor produces
a rank-$r$ approximation to $M$ with trace-norm error at most
$k\tau C z/u=|\mu|/2$. This uses $|\operatorname{tr}P A|
\le k\|A\|$ for each output contraction $P$.
[Aperture](Aperture.lean) and [Reading](Reading.lean)
prove these implications including the right-hand adjoint.

For $A=F E$ or $G E$ take the spectral projection $P$ of
$A^\dagger A$ on $(\tau^2,\infty)$. The complementary
part of $A$ has norm at most $\tau$ and
$\|APy\|\ge\tau\|Py\|$. Thus $\operatorname{rank}P>r$.
Since $P=A^\dagger H$ for some $H$, its range is in
$\operatorname{ran} E$, with the indicated chirality by the
test signs and commutation with $E$. Apply the coefficient
norm bound to obtain (1).
[Frame](Frame.lean), [Comparison](Comparison.lean),
[Threshold](Threshold.lean), [Singular](Singular.lean),
[Middle](Middle.lean) and [Sectors](Sectors.lean) prove
the singular-space construction and the two signs.

Here is the second implication. For any comparison $T$,
$$
             \|W E\|\le\|T\|+(m+2v)\|(W-T)K\| .                   \tag{2}
$$
Put $J=W-T$. Using $K D_m=1-D$ and $ED=DE$,
$$
 JE=J K \left[m E+(1-m)D E\right]+J E D E .
$$
Thus $(1-v)\|JE\|\le(m+(1-m)v)\|JK\|$.
After division the coefficient is $m+v/(1-v)$.
This proves (2) with no count of fine heights.
[InverseError](InverseError.lean) and
[TrueReading](TrueReading.lean) apply it at the original
sea mass. [Receiver](Receiver.lean) combines both
implications. [Failure](Failure.lean) bounds the measure
of failure by any uniform bound on the mass of the
approximation event, plus the mass of the exception
in (2). The condition on the readings is measurable here.
The rank and projection identities and the singular lower
inequalities are finite real polynomial conditions after
introducing real and imaginary coordinates, with the lower
inequalities written as positive semidefinite forms.
Quantifying the two projections preserves semialgebraicity
in this finite array. Pull back by the Borel data.

## 2. Size and strength at the same growing stop

Take $W=B_{t,N}$ with every wave and the original profile
and $T=\widetilde B_t$ as in Bands §1. Write
$$
                s_*=(q x^\zeta)^{1/2}.
$$
The coefficient matrices $L,R$ act on the **retained**
indices at $t$, with the $\sqrt{1-m}$ factors and the
indicated partner on the positive side. Their individual
row norms are bounded by $x^{o(1)}$ by [Probes §1](probes.md).
At each input site only a bounded number of their supports
meet. Squaring each row evaluation and using Cauchy–Schwarz
on its support, then summing, gives $C=x^{o(1)}$ also for
their operator norms. We may choose $C\ge1$.

The stopped estimate (A) cited in Bands holds for the full
difference $(W-T)K$ in Hilbert–Schmidt norm, before the test
coefficients are applied. Use the same deterministic bound
on each old tag and the same odd division as in Bands (3).
Outside a set of either measure of mass smaller than every
fixed inverse power of $x$, we have
$\sqrt a\|(W-T)K\|\le1$. By (2) and Bands (2) we may take
$z=s_* x^{o(1)}$, since $(m+2v)/\sqrt a\le
s_* x^{\gamma-(1+\zeta)/2+o(1)}$ when $\gamma\le(1+\zeta)/2$.
For general $\gamma$ use instead the stronger event
$\sqrt a\|(W-T)K\|\le x^{-2-\gamma-\zeta}$, with the same
rapid exception. This latter choice gives the asserted
$z$ in every case.

For $0\le\sigma<4\zeta$ take $r=\lfloor x^\sigma\rfloor$.
Outside the events in Bands (5) and the rapid exception
above, (1) gives the following lower bounds on both
subspaces, with losses tending to zero in the exponent,
$$
 \begin{aligned}
    \lambda_e &\ge s_*\,x^{\delta-\zeta-o(1)},\\
    \lambda_o &\ge (m x^\kappa/s_*)\, x^{-o(1)} .                   \tag{3}
 \end{aligned}
$$
We used the same center $|\mu|\ge 3k/\pi^4$ for both.
In the even case, for every $\epsilon>0$ choose
$\zeta-\epsilon<\delta<\zeta$. Then the least reading on
both spaces exceeds $s_* x^{-\epsilon}$ eventually on the
stated good set. The bound on the odd measure is much
smaller. No assumption on its total mass has been added.

The two subspaces are orthogonal. Their images under $W$
are also orthogonal, since the full column intertwines
chirality. Thus the bounds hold on their direct sum.
One may impose the old equations $U y=0$ as well, losing
at most $h$ dimensions in either space by rank-nullity.
For any additional map out of the observer of rank at
most $r$, its kernel on each image contains a nonzero
vector, even if it is chosen on the draw.

## 3. Size of the visible fraction on a logarithmic scale

For the even law, hold $\zeta,\gamma$ fixed with
$0<\zeta<\gamma$. In the low interval $[0,v)$ the same
upper bound on $\|W\mathbf1_{[0,v)}\|$ holds by (2) with
the projection enlarged down to zero. The proof of (2)
needs only $\|DE\|\le v$ and $\|E\|\le1$. For this
restriction of $W$, write its stable rank as the squared
Hilbert–Schmidt norm over the squared operator norm, with
value zero for the zero map. For each $\sigma<4\zeta$,
$\sigma\ge0$, its stable rank is greater than $x^\sigma$
outside a set of mass tending to zero with a power saving.
Indeed use a slightly larger rank exponent in (3) and
take $\zeta-\delta$ smaller than half the remaining
margin. Sum the squared lower estimate on an orthonormal
basis and divide by the squared upper estimate. The rank
of the output is at most $12 V_t=x^{4\zeta+o(1)}$.
This identifies the exponent. It gives no positive
constant fraction of the output, and does not give a
Gram floor on the **entire** low space.

One can take $\gamma=1$ and any $\zeta<1$. The band then
lies below the fixed physical height one. For any cap
$x^\sigma$ with $\sigma<4$, choosing $\zeta$ and then
$\gamma$ both below one and sufficiently close to one
places the same rank obstruction strictly below **every**
fixed positive physical height eventually. For a moving
bare upper threshold $h_N$ with $h_N/(q x^\gamma)\to\infty$
for every fixed $\gamma>0$, the obstruction beats every
fixed polynomial in $x$ by the same selection. All these
consequences leave room for a much larger moving observer.
