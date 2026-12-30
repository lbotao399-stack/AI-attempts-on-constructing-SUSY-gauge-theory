# A curved family missed by bounded opening maps

Use the [Bloch construction](Bloch.md), its notation and the main
input pinned in [Build](Build.md). Denote its alternating field (B1)
by $R$ and retain $F$ for the commuting comparison. O denotes
sections 1–5 of `actual_higher_saturation_budget/Opening.md` at
`16d3c3388c4ee82517a573a7b65eded3f7df2d18`. L and T refer to
`Local.md` and `Tube.md` of `actual_one_link_opening_coverage`
at `f307b2962259547cec44d6081b84733c9f452b2d`.

## 1. A uniform frame of loops

Fix a physical side $d>0$, $a=d/N$, $\beta\asymp\log N$ on the
common fitted four-AP trajectory, $B=0$ and no sea mass. Write
$\epsilon=\beta^{-1/2}$, $\theta=\beta^{-1/3}$ and $V=N^4$.
Take any fixed $A_0>0$ in (B1). Constants below may depend on it.
The two target scales used here are
$$
 w=a,\qquad w=a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor .
$$
Both satisfy $\theta/(Nw)\to0$. Let $\mathcal R$ be the following
open set. Fix one spanning tree and a root. Transform a field $U$
by the unique based gauge making its tree links equal to those of
$R$. Require each remaining positive link to have fundamental operator
chord less than
$$
                       r_N=\kappa\theta/N                           \tag{R1}
$$
from its reference, with $\kappa>0$ fixed sufficiently small.
The based gauge is periodic, acts unitarily on the AP spinors and
preserves all the spectral products. All estimates use this frame.
The conclusions about heights and endpoint bounds are gauge invariant.
Estimates on marks are uniform over unit Lie axes.

For every based positive plaquette one has, uniformly,
$$
 U_{\mu\nu}(x)=1-i\eta(x)\epsilon(A_\mu-A_\nu)\cdot\boldsymbol\sigma
                +O(\epsilon^2+\epsilon/N+r_N).                     \tag{R2}
$$
Indeed the two outgoing steps start on opposite parities, and the
two subtracted link exponents have the opposite signs to their
parallel partners. At zero stagger the constant axial factors
commute, so their entire pure contribution cancels. The error for
the four perturbed links is at most $4r_N$. Thus **every** chord
lies between $A_0/(2\sqrt\beta)$ and $C/\sqrt\beta$. The whole
family avoids T (T13) for any prescribed fixed positive fraction
and fixed threshold constant $c_\eta$ by taking $A_0>2c_\eta$.
All fields are eventually in the positive interior and have
index zero by (B1) and continuous contraction in (R1).

At each site the three based loops $U_{1j}$, $2\le j\le4$, satisfy
$$
 \sum_{j=2}^4 |(\operatorname{Ad}U_{1j}-1)v|^2
       =(8 A_0^2+o(1))\beta^{-1}|v|^2 .                            \tag{R3}
$$
Use the adjoint angle twice the Pauli exponent and
$\sum_i|e_i\times v|^2=2|v|^2$, also for complex vectors. Each pair
of these fundamental loops has additive commutator norm
$(2A_0^2+o(1))/\beta$ by the Pauli product. This excludes a common
invariant color axis. Moreover with the actual signed shifts,
$$
             \sum_\mu\|(1-T_\mu)z\|^2\ge c\beta^{-1}\|z\|^2 .
$$
Indeed the seams cancel in the loops. Telescoping each four-shift
product, each term is bounded in norm by the corresponding forward
difference using unitarity. Square and sum (R3). Thus even a
covariant Laplacian gap of this size need not give the analogous
overlap gap.

## 2. The soft projection on the entire set

The Wilson resolvent formula L (L2) and its exponential row bound
give
$$
 \Delta=D(U)-D(R),\qquad \|\Delta\|_{2\to2}
       +\|\Delta\|_{\infty\to\infty}\le C r_N .                      \tag{R4}
$$
Both use the bounded stencil degree and integrability of
$(1/2+t^2)^{-1}$. By (B5), Weyl comparison with small fixed $\kappa$
gives
$$
 \sigma_i(U)\asymp\theta/N\ (1\le i\le4),\qquad
 \sigma_5(U)\ge c/N,\qquad H_4(U)\ge e^{-CV}.                       \tag{R5}
$$
Use (B8) for the last assertion and the relative change $O(\kappa
\theta)$ per hard slot. Let $P_*$ project to the first eight
complex slots of $D(U)$ and $P_R$ to the corresponding group of
$D(R)$. We claim
$$
                   \|P_*\|_{2\to\infty}\le C/\sqrt V.              \tag{R6}
$$
An operator norm comparison of projections alone loses too much
here. We detail a kernel estimate on the AP grid.

For $|\zeta|\le c'/N$ with $c'$ less than half the reference hard
gap constant, set
$T_R(\zeta)=(D(R)-\zeta)^{-1}_{P_R^\perp}(1-P_R)$.
Then
$$
            \|T_R(\zeta)\|_{\infty\to\infty}\le C N .              \tag{R7}
$$
To see this, use (B2) twice per orbit, exchanging both labels on
swapping the waves. Equivalently sum over the full grid using
just the output row of the first wave. This is the sum of two
ordinary matrix Fourier multipliers, acting on the input and on
the input times $\eta$, respectively. The only small denominators
are near $0,\boldsymbol\pi$ on the unfolded torus. Write $r$ for
the distance to the nearer one. For $r\ge K/N$ with fixed large
$K$ the inverse is the full inverse on each block, bounded by
$C/r$ even at continuous momenta. Indeed in (B4) the holonomy
shifts and $\zeta$ can then be made a small fraction of the linear
bound, and the remaining compact region is gapped. Derivative
order $j$ of this inverse costs at most $C_j r^{-1-j}$ by differentiating
the inverse and using smoothness in (B3).

Use smooth annuli of dyadic radii $\rho$ from $2K/N$ to a fixed
constant about either point, then a smooth outer piece. One can
telescope differences of radial cutoffs equal to one on the unit
ball and zero past radius two. Thus order $j$ derivatives of each
cutoff cost $C_j\rho^{-j}$, including across its smooth zero
extension. The remaining core has $O_K(1)$ grid points and norm
$O(N)$ at each by (B5), so its kernel has row sum $O_K(N)$.
On an annulus there are $O(V\rho^4)$ grid points, including the
fixed mesh enlargements for differences up to order six. Each
order-$j$ finite difference costs at most
$C_j N^{-j}\rho^{-1-j}$ by integrating the derivative of the
cutoff multiplier. In a coordinate of largest periodic separation
$|x_m|$, summation by parts on the shifted grid puts a factor
$(1-e^{2\pi i x_m/N})^6$ on the kernel. For $|x_m|\le N/2$ the
base has modulus at least $4|x_m|/N$. Combining with the trivial
bound gives
$$
                 |K_\rho(x)|\le C\rho^3(1+\rho|x|)^{-6}.
$$
AP translation through a wrap contributes a unit scalar. Summing
over sites gives $C/\rho$, then summing scales proves (R7).

For a unit soft eigenvector $z$ of the normal $D(U)$ with eigenvalue
$\zeta$, one now has
$$
 (1-P_R)z=-T_R(\zeta)\Delta z,\qquad
 \|z\|_\infty\le C/\sqrt V+C\kappa\theta\|z\|_\infty
$$
by (B7), (R4) and (R7). Absorption and the bounded rank prove (R6).
In particular the distinct-link conclusion of [Coercivity](Coercivity.md)
uses an estimate valid on the entire perturbed set.

## 3. Testing all bounded endpoint changes

Use O's right and left line weights, menu and competitor counts
without modification. L (L8)'s argument applies verbatim using (R6),
because both soft lines lie in $P_*$, including at ties. Thus
$$
       q_e\le C/[V(1+\sqrt\beta)]                                  \tag{R8}
$$
for every mark and any fixed finite menu. With $s=\sigma_2$ we
have $s=o(w)$ and $Q_e=o(w)$ uniformly. O (O9)'s fixed-threshold
score vanishes on this entire set, even before excluding competitors.
This coexists with many nonzero first responses, as proved in
[Coercivity](Coercivity.md) (C10).

More generally, let $E$ be **any** endpoint in the closed support
changing at most $k\ge1$ positive links, chosen after observing
the entire configuration. Put $s_*=\sigma_4(U)$. Then
$$
 \begin{split}
 \sigma_4(E)&\le s_*+C\sqrt{k/V},\\
 g_0(E)c_0(E)&\le e^{Ck}g_0(U)(s_*+k/V)^4 H_4(U).
 \end{split}                                                       \tag{R9}
$$
The first estimate follows by (R6), L (L3) and min-max. For
the second we verify the missing hard inverse input to L (L12).
Let $J=1-P_*$ and $T=(D(U)|_J)^{-1}J$. For unit $x$ put
$v=T^\dagger x$. By (R5), $\|v\|_2\le CN$ and
$$
 (1-P_R)v=T_R(0)^\dagger(Jx-\Delta^\dagger v).
$$
The right side is bounded in site supremum norm by (B7),(R4).
Also $\|P_R v\|_\infty\le CN/\sqrt V$. Thus
$\|T\|_{1\to2}\le C$. By L (L2)'s exponential localization
$\|T\Gamma (H_U-it)^{-1}\iota_y\|\le C(1/2+t^2)^{-1/2}$
for any one-site injection $\iota_y$.

For clarity, with $A=D(E)-D(U)$, L (L2) now gives
$\|TA\|_{\rm tr}\le Ck$, $\|TA P_*\|\le Ck/\sqrt V$,
$\|P_* A\|\le C\sqrt{k/V}$ and $\|P_* A P_*\|\le Ck/V$.
Indeed sum the at most $2k$ changed directed hops of bounded
rank between the two resolvents with the $U$ resolvent leftmost.
For an end with $P_*$ use (R6) and the exponential row bound.
For the single soft end without $T$ square-sum over hops using
bounded incidence as in L (L3) for the adjoint.
With $b=s_*+k/V$ the matrix
$$
           (b^{-1/2}P_*+T) D(E) (b^{-1/2}P_*+J)
$$
differs from identity in trace norm by $O(1+k)$, using rank eight
on the soft and mixed blocks. Its absolute determinant is at most
$e^{C(1+k)}$. The two multiplier determinants together have
modulus $b^{-8}H_4(U)^{-2}$. Taking the Majorana square root
gives the second bound of (R9) before the gauge factors.
By (R2) each starter face has weight between $e^{-C}W_*$ and
$W_*=W_\beta(1)$, using the smooth bump autocorrelation at its
positive maximum and the trace term. Every final weight is
at most $W_*$. At most $6k$ faces change, proving (R9).
No hard inverse at $E$ or division by $c_0(E)$ occurs.

For $j=1,2$, $H_j(U)\asymp(\theta/N)^{4-j}H_4(U)$. Thus for
$k=o(\log\beta)$,
$$
  \frac{g_0(E)c_0(E)}{g_0(U) w^j H_j(U)}
      \le C e^{Ck}\left(\frac{\theta}{Nw}\right)^j=o(1).           \tag{R10}
$$
At either scale there is polynomial decay in $\beta$ in the last
factor. A height of order $w$ alone requires $k\gtrsim Vw^2$.
These are different conclusions. For comparison, changing the
common axial phase parameter in (B1) from $\theta$ to a small fixed
$\theta_0>0$ changes $4V$ links by $O(1/N)$ and achieves a gap
$\ge c(\theta_0)/N$ by (B4) and the flat counting argument.
One can make the same right multiplications in the fixed tree
frame at $U$ by (R4), with the new reference replacing $R$.
For transverse alternating links the true cycle holonomies can
differ. This calculation gives a height on the physical scale.
[Collective](Collective.md) proves a separate joint gauge and
determinant comparison using both signs of an axial shift.

## 4. Exact size to exponential accuracy

By conditioning on the tree, the $M=3V+1$ other link coordinates
are independent Haar **before weighting**, since their left and
right translations are fixed by the conditioned links. The Haar
volume of (R1) is $(\Theta(r_N^3))^M$ by three-dimensional ball
volume on $S^3$. By (R2),(R5) for $j=0,1,2$,
$$
 \log\left(\frac{w^j\int_{\mathcal R,\ s\le w}H_j\,d\mu_0}
                     {W_*^{6V}}\right)
        =-9 V\log N-3V\log\beta+O(V).                              \tag{R11}
$$
Thus each deleted weight is strictly positive on a full-dimensional
open set. The same estimates and T §3.1's elementary tree lower
bound $z_0\ge W_*^{6V}N^{-9V}e^{-CV}$ make (R11) negligible
relative to the vacuum. Using in addition T §5's pressure comparison
at $N=32\cdot3^i$ gives
$$
 \log\left(\frac{w^j\int_{\mathcal R,\ s\le w}H_j\,d\mu_0}{z_0}\right)
        =-9V\log N+\tfrac32 V\log\beta+O(V).                        \tag{R12}
$$
The restriction of (O9) to $\mathcal R$ fails for every menu and
all its allowed $M,L'$ (here $M$ denotes O's competition cutoff).
The magnitude (R12) precludes an inference of typical failure.
[Payment](Payment.md) bounds a much larger class of rough events,
including configurations with only partial local repetitions and
arbitrary remaining links.
