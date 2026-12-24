# All amputated orders at physical resolution and the axial contact

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap B08.5, C14.2 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [analytic (1)–(5)](overlap_connected_analytic_dec24.md) at
**c475ddf6344dda4f470e5baa5bb1722b999de036** with all its periods,
compatible frames, selected levels and complex gauge sources $b$.
Use the left Legendre convention of
[full amputation (11)–(17)](full_source_legendre_axial_dec07.md),
blob **6bf054b919411cb4bde43e428df8ca2a752c26c7**.
There the uniform bound concerns the **quadratic** inverse on
the actual zero-mass law. Here we estimate the entire nonlinear
inverse on the stated **positive** mass domain, including sequences
with $m/a\to0$. These are different domains.

## 1. The inverse and the full vertex

Keep $S$ of [chain (1)](overlap_connected_chain_dec24.md).
The source map, its inverse and the vertex are defined by
$$
 \varphi=\partial_\eta^L W_b(\eta),\qquad
 \eta=\eta_b(\varphi),\qquad
 \Gamma_b(\varphi)=W_b(\eta_b(\varphi))-\eta_b(\varphi)^T\varphi .
$$
For the contact $W_*=\eta^T S C^{-1}\eta/2$ put
$\eta_*(\varphi)=CS^{-1}\varphi$ and
$\Gamma_*(\varphi)=\varphi^T CS^{-1}\varphi/2$.
The inverse exists for every sufficiently large cutoff index
uniformly in the stated domain, and for each fixed $R>0$,
$$
 \boxed{\displaystyle
 |\eta_b-\eta_*|_{R A_*}+
 |\Gamma_b-\Gamma_*|_{R A_*}
                  \le C_{R,M,\alpha}\beta^{-\epsilon/64}.}          \tag{1}
$$
All fixed source derivatives and the bounded gauge derivatives
of analytic §3 have the same estimate with their own constants.
Terms of degree at least $n$ gain $2^{-n}$ with $2R$ used for
the constants. In particular there is no bound on the number
of retained sites or on the number of simultaneous physical
resolutions beyond the finite thermal geometry.

Indeed let $E=\partial^L(W_b-W_*)$. By (4) of analytic and
its derivative rule, $|E|_s+(d/ds)|E|_s$ costs
$C_{R,M,\alpha}\beta^{-\epsilon/64}$ at every radius
$s\le (2C_0 R+2)A_*$, where $C_0=3(1+1/\sqrt3)^2$
bounds $\|S^{-1}\|$. At $r=RA_*$ use the closed ball
of odd vector polynomials in $\varphi$ of (2) of analytic
with norm at most $2C_0r+1$. The map on this ball
$$
                     P\longmapsto CS^{-1}(\varphi-E(P))
$$
takes it into itself and has Lipschitz constant at most
$1/2$ eventually by analytic (3). The identity column has
norm $r$. The finite-dimensional ball is complete.
The fixed point inverts the full source map, and differs
from $\eta_*$ by at most $C_0|E|_{2C_0r+1}$. Its linear
term is invertible since it is a right inverse on a square
space. Successive inversion in odd degrees then gives the
unique two-sided polynomial inverse, independent of the ball.

The plus sign in $\Gamma_*$ follows from the odd transpose,
$\eta_*^T\varphi=-\varphi^T CS^{-1}\varphi$.
Writing $\eta_b=\eta_*+P$ gives exactly
$$
 \Gamma_b-\Gamma_*=(W_b-W_*)(\eta_b)+\tfrac12 P^T S C^{-1}P .
$$
The linear term cancels by the contact inverse.
This proves (1). Under even variations the terms in
$\delta\eta_b$ cancel and $-\eta_b^T\delta\varphi
=\delta\varphi^T\eta_b$, so $\partial^L_\varphi\Gamma_b=\eta_b$.
The inverse is holomorphic in the gauge sources throughout
each stated strip for large $j$, by the finite inverse
recursion or the convergent iteration. Thus the Cauchy
bound of analytic §3 applies also to (1).

## 2. Physical units

With retained spacing $ah$ the actual raw classical variable
is $(ah)^{3/2}\lambda_{\rm physical}$, as for the field.
For physical columns $\psi_h$ use the supplied physical square
norm, writing $y_h=(ah)^2\psi_h$ so it is exactly the counting
square norm of the direct sum $y$. Thus
$\varphi_h=(ah)^{-1/2} y_h$. This substitution has operator
norm at most $A_*$. Hence in (1) the full vertex error on
the physical square ball of radius $R$ has the same bound.
Derivative estimates in the physical variables follow by
using $R+1$ first. At widths $h,h'$ the retained quadratic
contact in that physical inner product is exactly
$$
                  (ah)^{-1/2}(C S^{-1})_{hh'}(ah')^{-1/2}.
$$
In particular at a single width it is $C/(s_h ah)$.
Its possible growth when $ah\downarrow0$ has been displayed
separately. The original source substitution $(ah)^{5/2}f_h$
has counting norm squared $(ah)^5\|f_h\|^2$ at that level.
A bound on this sum over levels by $R^2 A_*^2$ suffices
for the analytic source estimates. No change of field
normalization is used.

## 3. The quarter-turn defect

Let $R_5=\mathrm i\,\mathrm{chir}$ on all the levels,
the rotation denoted by $R$ in full amputation §4.
With $J=S C^{-1}$ one has $R_5 J R_5^T=-J$ by spin
compatibility. Define the actual source defect
$$
      D_b(\eta)=W_b(R_5^T\eta)-W_b(\eta)+\eta^TJ\eta .
$$
It vanishes for $W_*$. Analytic (4) gives
$|D_b|_{RA_*}+|\partial^L D_b|_{RA_*}
\le C_{R,M,\alpha}\beta^{-\epsilon/64}$. With
$\eta=\eta_b(\varphi)$ the exact transformed column is
$$
 \begin{aligned}
 \varphi'&=\left.(\partial^L W_b)\right|_{R_5^T\eta}
         =R_5^{-1}\left(\varphi-2J\eta+
                                    \partial^L D_b(\eta)\right),\\
 \Gamma_b(\varphi')-\Gamma_b(\varphi)-\eta^TJ\eta
         &=D_b(\eta)-\eta^T\partial^L D_b(\eta).                   \tag{2}
 \end{aligned}
$$
Differentiate the source identity on the left and use
$(R_5^T\eta)^T\varphi'=\eta^T R_5\varphi'$ in the vertex.
This gives both signs. The actual transformation has fourth
power one by conjugation through the inverse source map.
The right sides measuring the deviation from the massless
formulas, including the extra derivative in the first line,
are bounded in (2) of analytic at radius $RA_*$ by
$C_{R,M,\alpha}\beta^{-\epsilon/64}$.
For the last product observe that $\eta^T\partial^L$ multiplies
each degree by its integer degree **before** substitution.
Double the source radius first to absorb this factor and
use the composition bound of §1. The same estimates apply
after physical substitution and fixed bounded gauge derivatives.

At zero mass the [exact untwisted identity](axial_block_contacts.md)
holds with this $S$ by (1) of the chain and compatibility
of the frames. The estimates in §1 do not continue the
higher coefficients to that mass. In particular no mass
response is obtained by differentiating these bounds.
The limiting two-point and vertex terms computed here are
contacts. They do not produce a propagating pole or identify
a soft gluino mass. The inverse source map is distinct from
the logarithm of the Wilsonian density at zero retained field.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
