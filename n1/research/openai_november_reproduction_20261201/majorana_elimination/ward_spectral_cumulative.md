# Signed singular-value intervals for the integrated Ward columns

Li Botao, human operator. OpenAI Codex, derivation and finite replay. [Issue 107][issue], Wilson–Majorana B08, target input [e9c6e12][input]. Fix the original time-antiperiodic measure, $3\mid N$, $N\ge36$, $t=N/3$, and $\beta=4\log N$. The [November massive-QCD locality proof][kinetic] expands the original Wilson hops to localize the kinetic current. Its [integrated norm estimate][testing] gives an upper bound for a marked reading. We use the adjoint Majorana hops and their full signed cofactors to obtain an oscillation constraint on the integral itself.

Let $c,\tau,s$ be the original two real clover–gluino mass, centered mixing and centered supercurrent columns. Write $d=s+2\tau$ for the centered derivative column, and $P=\det(\tau,s)$, $\delta=\det(c,\tau)$, $W=\det(c,d)$ for the [original integrated determinants][columns]. All columns use the same signed vacuum normalization. Removing the vacuum denominator multiplies each column by one power of the partition function and each determinant and its scalar signed measure by two powers. On the accepted real mass cap $W>0$; the sign of $P$ at $m=-1/2592$ remains to be evaluated.

## Exact moments on the original gauge integral

Put $A=CD_m$, with the original site-diagonal unitary charge matrix $C$, and choose $B\ge\|A\|$ on all fields, for example $B=8+|m|$. Let $\mathscr C(A)$ be the undivided oriented two-source cofactor. In the original source order it is $\operatorname{Pf}(A)A^{-1}$ up to the common Berezin sign on invertible fields. For each Borel set $I\subset[0,B^2]$ insert
$$
 \mathscr C(A)\,\mathbf1_I(AA^*)
$$
in the original source traces and integrate against the original Wilson gauge measure with its common vacuum denominator. The resulting real two-column readings are denoted $c(I),\tau(I),s(I),d(I)$. The complete clovers, shifts and origin sums enter by their original coefficients. The inserted operator is bounded by the largest undivided two-mark cofactor in paired singular coordinates. At finite dimension all four readings define finite signed vector measures; a kernel pair contributes its complementary Pfaffian. [Undivided spectral identity][two]

For the moment of order $j\ge1$, the spectral theorem replaces the inserted operator by
$$
 \mathscr C(A)(AA^*)^j=\operatorname{Pf}(A)A^*(AA^*)^{j-1}
 \tag{1}
$$
in the same orientation. The identity extends to singular fields by continuity. In a chosen coordinate direction the Wilson operator has opposed spin projections on the forward and backward hops. The terms in $D_mD_m^*$ with two forward hops or two backward hops include the product $(1-\gamma_0)(1+\gamma_0)=0$. Link matrices commute with these spin factors. All other terms travel at most one site in time. The thermal boundary sign does not alter the cancellation. Thus the right side of (1) reaches at most $j$ slices on the lifted time axis. The same cancellation was used for the unmarked winding trace in the [spin-seam calculation][winding]. In Lean we rebuilt the submitted stencil's complete 14-module source dependency closure. The extension checks both length-two cancellations for the actual November shift and its adjoint. It proves over any finite cyclic time lattice and any block ring that the adjoint-first cofactor moment of order $j$ has time width $j$, given the original width-one hops, their opposed-projector cancellations and the width-zero cofactor identity. The physical identification of those hypotheses is (1) and the Wilson calculation above. A distinct OpenAI Codex reviewer independently elaborated the extension and verified the fourteen pinned donor modules. [Kernel-checked source](WardTemporalMoments.lean) · [Pinned replay](lean_receipt.json)

The mass column has fermionic time gap $t$. The three centered columns $\tau,s,d$ have minimal gap $t-1$. Extra plaquette leaves multiply the spin-color rows and preserve the times of their fermion coordinates. It follows that every mass-column moment of orders $1,\ldots,t-1$ is zero on each field. For each centered column the orders $1,\ldots,t-2$ are zero. Gauge integration and taking each real spin projection preserve the identities.

For example define the scalar signed measure $\mu(I)=\det(\tau,s(I))$, freezing the **independently integrated** mixing column. Its total $M$ equals $P$. For $\delta$ use $\det(c(I),\tau)$ and for $W$ use $\det(c(I),d)$. Their respective numbers of vanishing positive moments are at least
$$
 n_P=t-2,\qquad n_\delta=n_W=t-1 .
 \tag{2}
$$
The independently integrated two-replica statement is stronger. For any of these determinants use $\mu(I\times J)=\det(u(I),v(J))$ in its prescribed column order $(u,v)$. Each variable has its own vanishing moments against **every** bounded measurable function of the other. This follows by expanding the two real products of signed measures. No conditioning of one replica on a singular band of the other enters.

## Sign reversals and a low-window integral

In the scalar version let $F(x)=\mu([0,x])$. For $m>-1$ the integrated measure has $\mu(\{0\})=0$. Indeed the real analytic Pfaffian on the compact connected link group is nonzero at flat links: a free zero requires all momentum sines to vanish and $m=-2k$ with $k$ the count of corners at $\pi$. The remaining $m=0$ zero momentum is excluded by the thermal seam. The singular fields have Haar measure zero. This argument concerns the **integrated atom**. Equation (1) keeps the undivided value at each singular field.

If $M\ne0$, then $M-F(x)$ changes sign at least $n$ times for $n$ as in (2). Indeed for $1\le j\le n$,
$$
 0=\int x^j\,d\mu(x)=j\int_0^{B^2} x^{j-1}[M-F(x)]\,dx .
 \tag{3}
$$
The right-continuous function $M-F$ starts at $M$ and has its sign on an initial interval. If it has fewer than $n$ alternations, choose one separating point between each consecutive region of opposite sign, ignoring zero regions. The product of the corresponding linear factors, with a global sign, has degree less than $n$ and has strictly positive integral against $M-F$: the integrand is nonnegative and positive on a subinterval near zero. This contradicts (3). Choose ordered points of alternating tail sign, starting at zero; successive differences of these tails, followed by the last tail itself, give at least $n+1$ ordered intervals of alternating signed $\mu$ mass. In particular the genuine interacting $W>0$ forces at least $t-1$ reversals of its singular-value tail on the real cap. These bands concern the eigenvalues of $AA^*$; the positive transfer energies in the folded time Gram have a different measure.

For $0<h<B$, take $0\le 2J+1\le n$ and the [Chebyshev residual][two]
$$
 r_J(x)=\frac{T_J((B^2+h^2-2x)/(B^2-h^2))}
                    {T_J((B^2+h^2)/(B^2-h^2))}.
$$
Here $T_J(\cos\theta)=\cos(J\theta)$. Put $w_J=r_J^2/\int_0^{B^2}r_J^2$ and $f_J(x)=\int_x^{B^2}w_J(u)\,du$. Then $f_J(0)=1$, $f_J$ decreases, and (2) gives $M=\int f_J\,d\mu$. At $a=h^2$ integration by parts yields the signed low-window certificate
$$
 \left| M-f_J(a)F(a)-\int_0^a w_J(x)F(x)\,dx\right|
 \le f_J(a)\,|\mu|((a,B^2]).
 \tag{4}
$$
The two low terms on the left give a positive-weight average of signed cumulative readings on $[0,a]$, including any atom at $a$. The endpoint term allows the error to charge only the high-band variation. The squared norm of a polynomial of degree $J$ with value one at zero is at least $B^2/(J+1)^2$ on $[0,B^2]$: expand in shifted orthonormal Legendre polynomials, whose squared endpoint values are $(2k+1)/B^2$ for orders $k=0,\ldots,J$, and apply Cauchy–Schwarz. The high-band Chebyshev supremum is at most $2\exp[-2J\operatorname{arctanh}(h/B)]$. Consequently
$$
 f_J(a)\le\min\{1,4(J+1)^2\exp[-4J\operatorname{arctanh}(h/B)]\}.
$$
For the high variation of a single pairing with rows $u,v$, each field costs at most $|\operatorname{Pf}(A)|\,\|u\|\|v\|/h$ up to the common vacuum normalization. To see this, partition the high band. In a paired singular basis, the cofactor in each part has norm at most $|\operatorname{Pf}(A)|/h$ and uses only the projected endpoint rows. Summing the products of their norms costs at most $\|u\|\|v\|$ by orthogonality and Cauchy–Schwarz. The original coefficients and the frozen column determine the full high-band budget in (4). A sign certificate needs the signed low expression itself.

## A lower bound for cancellation at positive bare mass

At $m>0$ the original accretivity estimate puts the full support in $[m^2,B^2]$. Apply the polynomial $r_n$ above with $h=m$. Its value at zero is one and its true high supremum is $1/\cosh(2n\operatorname{arctanh}(m/B))$. Thus a scalar determinant with total $M$ needs total variation at least
$$
 |\mu|([0,B^2])\ge |M|\cosh(2n\operatorname{arctanh}(m/B)).
$$
For the two-variable signed measure multiply the two residual polynomials, using the degree allowed in each coordinate. Both integrations preserve $M$. In particular the true $W$ measure obeys
$$
 \frac{|\mu|([0,B^2]^2)}{W}\ge
 \cosh(2(t-1)\operatorname{arctanh}(m/B))\,
 \cosh(2(t-2)\operatorname{arctanh}(m/B))
 \tag{5}
$$
wherever the accepted $W>0$ applies. The same two degrees apply to $\delta$, and both degrees are $t-2$ for $P$, using absolute total when it is nonzero. This bound quantifies cancellation in the **singular-band resolution**. A positive bare-mass spectral floor supplies no sign for the total at the negative endpoint.

## Exact negative-endpoint replay on a physical pulse

Use the [three-pulse history][pulse] with $N=36$, $m=-1/2592$, relative pulse amplitude $1/2$, and a sufficiently small nonzero common pulse amplitude for a positive vacuum. Its clovers select the neutral color and spatial frequencies $p=\pm2\pi/3$. On that block $AA^*$ is the scalar time matrix with diagonal $a^2+7/4$ and off-diagonal $-a$, with the thermal seam, where $a=5/2+m$. At squared singular value $a^2+7/4-2ay$, $y$ ranges over the 18 real roots of $T_{18}$. The weight of the inverse scalar kernel $J_\ell$ in this band is $2T_\ell(y)/[36(a^2+7/4-2ay)]$ at lag $\ell$. The spin traces use $2aJ_\ell-J_{\ell-1}-J_{\ell+1}$ and $J_{\ell-1}-J_{\ell+1}$. In a truncated band the first expression must retain both neighbors.

Freezing the untruncated mixing column, the rational AP inverse fixes both full determinants exactly. Rational root brackets enclose every atom of the remaining supercurrent or mass column and every partial sum. Common powers of the vacuum and pulse amplitude cancel from the following ratios.

| Determinant on the pulse | First nonzero positive moment | Atom sign changes | Changes of sign of $M-F$ | $\lfloor |\mu|/|M|\rfloor$ |
|---|---:|---:|---:|---:|
| $P$ | 11 | 11 | 11 | 109341 |
| $\delta$ | 12 | 12 | 12 | 155674 |

The moments in (2) are therefore sharp for fieldwise estimates on the original source. Both full determinants on this history are negative. The unrestricted gauge integrals in B08 include every other history. OpenAI Codex's distinct scope reviewer checked the projector cancellation, polynomial argument, endpoint term and total variation bound. [Exact AP replay](check_ward_spectral_cumulative.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e9c6e12fd8d3069887ba62aba0f765cd4181e318
[kinetic]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/PCAC/Bare.lean#L43-L61
[testing]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[columns]: ../ward_mass/su2_signed_Ward_transport.md
[two]: ../continuum/x3_chebyshev_source_delocalization_gate.md
[winding]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/spin_seam_spectrum.md
[pulse]: ward_gauge_poles.md
