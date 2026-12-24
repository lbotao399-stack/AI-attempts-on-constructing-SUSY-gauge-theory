# The cubic term in the local pressure and the plaquette derivative

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the two frames (1)–(6)](overlap_thermal_density_frames_dec24.md)
at **783077a7f3dd106d22f4c3e1c0d06cdfade540b0** and the original
law there. Work in one passing $H$-site cube. Thus
$\beta^{6/25}/3\le H\le\beta^{2/5}$,
$q=\ell^{10}/\sqrt\beta$, and $\beta^{1/5}/2<r\le\beta^{1/5}$.
Use a height $t$ between $\ell^2/H$ and $2\ell^2/H$.
The nonnegative site weight $\phi$ is bounded by one, supported
in the central $(3/8,5/8)^4$ in units of $H$, with Lipschitz
constant at most $C/H$. Use the cutoff $\chi$ from
[local quadratic §3](overlap_local_quadratic_dec19.md).
Write $E_{\rm tot}$ for the sum of all fundamental face deficits.
All powers of $\ell$ in estimates below are fixed independently
of $H,m,t,\phi$ and the field.

## 1. The third coefficient with one argument fixed

Let $W_\phi(t)$ denote the free-subtracted trace on the cube
as in [site readings](overlap_thermal_density_masks_dec24.md).
Use the matrix $T^\phi$ and $L^\phi=\Delta^{-1}T^\phi$ of
local quadratic. For an array $\xi$ on the internal links let
$\mathcal T(\xi,\xi,\xi)$ be $[z^3]W_\phi(t;\exp(z\xi))$,
with zero extension, using the symmetric polarization. For an
internal array $\|\xi\|_\infty\le Cq$ in any one frame,
$$
 \left|W_\phi(t)-\langle \xi,T^\phi\xi\rangle
                      -\mathcal T(\xi,\xi,\xi)\right|
                   \le C H^4\ell^C q^4 .                            \tag{1}
$$
The coefficient of degree one vanishes by global color invariance.
For each fixed link and color coordinate in any one of the
three slots the sum of absolute coefficients in the two
remaining slots is at most $C$. Restricting all arguments
of $\mathcal T$ to initial sites in $[1/4,3/4]^4$ costs
at most $C_L H^4\beta^{-L}$ in (1), for every fixed $L>0$.

Here are the estimates. The proof of local quadratic (1)–(6)
uses $2H\mid N$, $tH\ge\ell^2$, $q/t\to0$, polynomial bounds on
$H,t^{-1}$ and the stated support, maximum and Lipschitz bounds
on $\phi$. In the trace calculation the lower bound on the
average of $\phi$ is unnecessary. These hypotheses hold here.
Repeat $\xi$ periodically with period $H$ and use the factor
$H^4/V$ in the weighted trace as in local quadratic §1.
Exponential locality compares the original value to the
repeated one and the complex disk $|z|\le2$ compares all
three Taylor coefficients to those of the single extension.
Both errors have the displayed arbitrary decay by $tH\ge\ell^2$.
On the repeated real path the Wilson contour gives
$\|\partial_z^j A\|\le C_j q^j$ through order four, by the
eight hopping terms and the product rule. Here $A=\Gamma D_m$.
The free inverse comparison is bounded by two for all
$s\ge t$ by $q/t\to0$. In the fourth derivative of the
integrated resolvent, a term with $k$ derivatives of $A$
whose orders add to four has $k+1$ resolvents.
For $k=1,2,3$ the integral of their Schatten Hölder cost
per volume is bounded by the integrals in local quadratic §1.
For $k=4$ the additional bound needed is
$$
 \frac1V\|(A-\mathrm i s)^{-1}\|_5^5\le C/s,\qquad t\le s\le1
$$
by the thermal count in dyadic bands at the free field, then
the inverse comparison. Above one use $s^{-k-1}$.
The total cost is $C H^4 q^4(1+|\log t|)$, proving (1).

For the absolute coefficient bound first expand the third
derivative at zero under the integral. With $k$ differentiated
factors of $A$, $1\le k\le3$, the $k+1$ free resolvents are
joined cyclically at the weighted site and the insertions.
A Riesz derivative is a sum of visits to the differentiated
links in their respective orders, with exponential kernels
between visits, exactly as in local quadratic §2. The third
derivative adds either one further visit or a repeated
derivative of a single hopping matrix. Fix one named
insertion, bound the site weight by one, sum the other
insertions and the site. The resulting bound is a cyclic
convolution at zero of $k+1$ scalar free kernel majorants
and a fixed number of summable exponential kernels. Endpoints
differing by a unit shift have the same bounds. Coincident
hopping derivatives require fewer sums and may be bounded
by inserting a unit point mass for the equality of slots.

For $s\le1$ use the majorant
$C_j R^{-3}(1+sR)^{-j}$ for $R=1+\operatorname{dist}(z,0)$
from [transported resolvent (3)](../joint65_20261211/transported_resolvent_dec12.md).
Young's convolution inequality with each of the $k+1$ factors
in counting exponent $(k+1)/k$ bounds this evaluation.
At $k=1,2$ each norm is bounded. At $k=3$ the fourth power
of the $4/3$ norm is at most $C(1+|\log s|)^3$ by shell
summation. All these costs are integrable down to zero.
For $s>1$ use summable majorants with factor $1/s$ on
each resolvent. This proves the coefficient assertion.
If a link lies at distance at least $cH$ from the weight,
the chain travels at least that far. Use also the weighted
resolvent proof at the end of local quadratic §3. For
$t\le s\le1$ each kernel costs at most $C s^{-1}$ times
an exponential of rate $ct$, and the contour segments have
fixed exponential decay. Extract half the exponential of
the total distance and sum the rest at cost polynomial in
$1/t$. For $s>1$ the same argument keeps the integrable
factor $s^{-k-1}$. This proves the asserted truncation.

## 2. A velocity in the second frame

Set $Z(\xi)=\chi L^\phi \xi$ and let $\mathcal V_1$ act
on the internal links by
$$
              \dot U_e=g'_x Z(X')_e(g'_x)^{-1} U_e,\qquad e=(x,y),
$$
with zero velocity elsewhere. Here $X'$ is the actual internal
logarithm in frame $g'$, zero outside. By local quadratic (5)–(6)
the velocity has maximum norm $Cq\ell^2$ and the matrix of
$Z$ restricted to internal links has both absolute row and
column sums at most $C\ell^2$.
Let $\mathcal P(\xi,\xi,\xi)$ be the symmetric polarization
on the diagonal of
$$
 [z^3]\left.\partial_\lambda
 E_{\rm tot}\big(\exp(\lambda z Z(\xi))\exp(z\xi)\big)
                                                   \right|_{\lambda=0}.
$$
These are products **on each bond**, with the inverse
orientation defined by reversal. Only faces meeting the
support of $\chi$ contribute. At the field under test,
holding the frame fixed for the directional derivative,
$$
 \left|\mathcal V_1 E_{\rm tot}
      -\langle B X', B Z(X')\rangle
      -\mathcal P(X',X',X')\right|\le C H^4 q^4\ell^2.               \tag{2}
$$
Indeed the degree-two term is the polarization of the linear
curl energy divided by two, since the quaternion deficit is
half the squared chord. The directional derivative is linear
in $Z$ and the plaquette is analytic in its four logarithms.
Terms of degree at least three in those logarithms cost
$Cq^3\|Z\|_\infty$ per incident face. The trilinear form
$\mathcal P$ has absolute sum at most $C\ell^2$ with any
one link coordinate fixed, by the row and column bounds
on $Z$ and bounded face degree. All three arguments may
be restricted to the region $[1/16,15/16]^4$ in the cube,
at cost $C_L H^4\beta^{-L}$ for inputs bounded by one.
The two face arguments are already there. For the remaining
argument use the far-column estimate for $L^\phi$ in local
quadratic §3 and the polynomial volume of the cube.

Restrict both forms to this last region and write
$\mathcal C=\mathcal T-\mathcal P$ for the restricted
difference. The arrays may now be defined on the entire
periodic lattice. By (1), (2), local quadratic (6) and
[frames (5)](overlap_thermal_density_frames_dec24.md),
$$
 \boxed{\begin{aligned}
 \big|W_\phi(t)-\mathcal V_1 E_{\rm tot}
      -\mathcal C(X^{(1)},X^{(1)},X^{(1)})\big|
       &\le C H^4\ell^C(q^2/H^2+r q^4),\\
 \big|\operatorname{div}\mathcal V_1
           -a_N(m,t)S_\phi\big|
       &\le C H^4\ell^C q^2(\sqrt H+r),
       \qquad S_\phi=\sum_{y\ {\rm sites}}\phi(y).
 \end{aligned}}                                                       \tag{3}
$$
The replacement of one cubic argument costs at most $Crq^2$
in maximum norm, while the other two cost $Cq$ each. The
quadratic error uses **the exact** $X'$ until after (2).

## 3. The Haar trace of the moving velocity

For the second line of (3) use the invariant link axes as in
[pressure variation §3](overlap_pressure_variation_dec19.md).
In the frame $g'_x$ let $v$ run over the three orthonormal
imaginary units at the tested link $e$. Use (6) of frames
for $\Omega'_z=(g'_z)^{-1}\dot g'_z$. The derivative at any
internal link $f=(z,z')$ is
$$
 \begin{aligned}
 \dot X'_f&=\mathbf1_{\{f=e\}}v+(d\Omega')_f\\
 &\quad+\tfrac12[\mathbf1_{\{f=e\}}v-\Omega'_z,X'_f]
             +\tfrac12[X'_f,\Omega'_{z'}]+O(q^2).
 \end{aligned}                                                       \tag{4}
$$
This is the linear part and the two first commutators in
the left and right derivatives of the logarithm of the product.
The remainder is uniform by boundedness in frames (6).
Extend $\Omega'$ by zero. The full gradient is killed by
$L^\phi d=0$ and its adjustment on crossing links costs
$C_L\beta^{-L}$ at a tested link by the distant columns.
In the commutators replace each $\Omega'$ by its scalar
multiple of $v$. This costs at most $Cq^2(\sqrt H+r)$
before applying $Z$. Every remaining commutator is orthogonal
to $v$, since the imaginary quaternion metric is invariant.
Simultaneous adjoint rotations commute with $T^\phi$, so
each link-to-link block of $Z$ is scalar in color. The
same orthogonality applies to the derivative of the outer
conjugation $[\Omega'_x,Z_e]$, at error
$Cq^2\ell^2(\sqrt H+r)$. Thus only the diagonal of $\chi L^\phi$
remains in the leading Haar trace. Local quadratic (6) gives
$a_N(m,t)S_\phi$ up to arbitrary polynomial decay. This proves
(3). The divergence here is on the open passing region before
introducing any selection weights.

Finally, for fixed three link labels, the color tensor of
$\mathcal C$ is invariant under simultaneous rotations.
It vanishes whenever two of its arguments coincide. For
coordinate units the rotations by $\pi$ around each axis
force each basis label to occur once, and rotations by
$\pi/2$ give antisymmetry under interchange. Trilinearity
gives the assertion in every frame. This concerns color at
**fixed** link labels, compatible with symmetry under
permuting complete link and color arguments together.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
