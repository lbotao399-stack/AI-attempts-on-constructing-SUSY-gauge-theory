# One axial rotation with all the other links retained

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1, C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the thermal law](overlap_tree_window_target_dec24.md)
at **ac64982e1864c19bff6d99048580b3d598615842**.
All bounds are uniform in $0\le m\le1$.

## 1. Conditional cost

Use any axis and any fixed interval of
$L=\lceil\beta^{1+1/16}\rceil$ consecutive axial bonds.
Choose one transverse parity, the parity of the sum of the
three transverse coordinates. Free the $L$ axial bonds of
every line of this parity in the interval, keeping the actual
joint marginal of everything else. With $A=N^3$ transverse
sites there are $A/2$ free lines. A face meets at most one
free bond. With this exterior the pure gauge conditional
factors over all freed bonds. Write $\mu$ for the probability
using this conditional and the stated actual exterior.

For relative entropy $D_{\rm KL}(P\Vert Q)=\int\log(dP/dQ)\,dP$,
$$
              D_{\rm KL}(\mathbb P_m\Vert\mu)
                         \le C A\beta^{-1/8}\ell^{40}.             \tag{1}
$$
Indeed apply the conditional chain rule inside the slab of
$L+1$ slices in [moving mass §1](overlap_thermal_rows_gauge_dec23.md),
blob **2decb415dbfb49fcade8038dcfcde7b4dcac35b5**.
The proof there allows this larger length. In detail, use
[interleaving (5)–(6)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**, at length
$L+1$. The separation $D'=2^p(L+1)$ at level $p$ exceeds
the required $\beta\ell^2/4$. There are at most $C\ell$
levels below $\beta^{12}$ and $C\beta$ levels in total.
The rank terms in moving mass §1 have the same upper bounds
after multiplication by $16D'/N$. Its final exponential
series decreases faster than any inverse power of $\beta$.
The initial entropy per transverse site now costs
$C(L+1)\ell^{33}\beta^{-3/2}\le C'\ell^{33}\beta^{-7/16}$.
Translation with the restored thermal seam gives the bound
at each start. Condition first on the remaining links in
that slab and drop their nonnegative conditional divergence.

Use [the good staple test §2](overlap_straight_grid_dec22.md),
blob **e9d4e6e78cc72e85cda82244e4c20c289faf3ce4**.
On a good bond the six centers are within a sufficiently
small fixed chord of a common unit quaternion. This is
exterior measurable. The Wilson factor relative to its
maximum is $\exp(-\beta h|v-v_0|^2/2)$ with $3\le h\le6$
for the bond $v$ and normalized center sum $v_0$.
In a fixed ball about $v_0$ all six smooth collars are
bounded below. The normalizing integral in these units
is at least $c\beta^{-3/2}$.

On good bonds **in the reference only**, majorize the product
of the six collars by a strictly positive smooth function
agreeing on a smaller ball. Add a fixed positive constant
times a smooth cutoff of $|v-v_0|^2$ which is zero there and
one outside the first ball. The first two derivatives of
its logarithm are bounded independently of the exterior.
The normalizer increases by a factor at most $1+C e^{-c\beta}$
by the Wilson bound on the changed region. Leave bad bonds
unchanged. Denote the resulting probability by $\mu_+$.
The log density ratio $\log(d\mu/d\mu_+)$ is bounded above
$\mu$-almost everywhere by $CALe^{-c\beta}$. Hence (1)
holds also with $\mu_+$.

## 2. An action on the original link coordinates

On one free line write the positive links in path order as
$U_j$, $1\le j\le L$, and their successive products as
$Y_j=U_1\cdots U_j$, $Y_0=1$. Let $n_j$ count good bonds
through $j$, $n=n_L$. If $n<L/2$ take the identity action.
Otherwise for a fixed Pauli matrix $\sigma_i$ and $X=\mathrm i\sigma_i$
act by
$$
 Y'_j=e^{z n_j X/n}Y_j,\qquad
 U'_j=Y_{j-1}^{-1}e^{z(n_j-n_{j-1})X/n}Y_{j-1} U_j .              \tag{2}
$$
Thus the endpoint product is multiplied on the left by
$e^{zX}$. The bad bonds are unchanged and each displacement
is at most $2|z|/L$. The transformation to the $Y_j$ preserves
product Haar by successive left translations. So does (2).
At fixed exterior these are commuting one-parameter actions
on the separate lines. Use the same $X$ on every line.
Write $\Phi_z$ for the joint action with one real parameter
per line and $\Phi_{x,u}$ for parameter $u$ on just line $x$.

For the conditional reference density $q$ of $\mu_+$ with
respect to product Haar, the change of $-\log q$ along one
line is a sum over its good bonds. At the original field
each moving $U_j$ in (2) follows a fixed left generator
of norm $1/n$ as $z$ varies. Thus the absolute second derivative
is at most $C n(\beta+1)/n^2\le C'\beta/L$, including along
the whole orbit. Mixed derivatives on different lines vanish.
Terms with zero density at fixed bad bonds are immaterial
since those bonds are unchanged.

## 3. A bounded test of the whole smoothed field

Let $z$ now have law $\gamma$, independent Gaussians of
variance $\sigma^2=\beta^{-1/16}$ and mean zero on the free
lines, independent of $U$ drawn from $\mathbb P_m$. Write
$U'=\Phi_z U$. We claim for any bounded measurable test
$|F|\le1$ of the **entire** link field and every fixed free
line $x$,
$$
 \boxed{\displaystyle
 |\mathbb E F(\Phi_{x,u}U')-\mathbb E F(U')|
       \le C |u|\big(\sigma^{-1}\beta^{-1/16}\ell^{20}
                        +\sqrt{\beta/L}\big)
       \le C'|u|\beta^{-1/32}\ell^{20}.}                            \tag{3}
$$
The expectation includes both the field and the displacements.

Indeed change variables at fixed $z$ using (2). With
$\mathcal L$ denoting probability law, (1) and the second
derivative estimate give
$$
 \begin{aligned}
 D_{\rm KL}(\mathcal L(U',z)\Vert\mu_+\otimes\gamma)
   &=D_{\rm KL}(\mathbb P_m\Vert\mu_+)
                   +\mathbb E[\log q(U)-\log q(U')]\\
   &\le C A(\beta^{-1/8}\ell^{40}+\sigma^2\beta/L).
 \end{aligned}                                                       \tag{4}
$$
The first variation in $z$ integrates to zero. For a probability
$\nu$ of the displacements, Jensen applied after an exponential
tilt by a real vector $v$ gives
$D_{\rm KL}(\nu\Vert\gamma)\ge
 v\cdot\mathbb E_\nu z-\sigma^2|v|^2/2$.
Maximize in $v$, apply to the conditional law given $U'$
and drop the marginal entropy in (4). The result is
$$
  \frac1{2\sigma^2}\sum_{\substack{x\ \mathrm{free\ lines}}}
       \mathbb E|\mathbb E(z_x\mid U')|^2
       \le C A(\beta^{-1/8}\ell^{40}+\sigma^2\beta/L).
$$
Every term has the same value by transverse translation
preserving the chosen parity. The gauge marginal is invariant
even across the thermal seam by sign conjugation. Finally
translation of the Gaussian density in the chosen variable gives
$$
 \frac d{du}\mathbb E F(\Phi_{x,u}U')
       =\sigma^{-2}\mathbb E\big[F(\Phi_{x,u}U')\mathbb E(z_x\mid U')\big].
$$
Differentiation holds for bounded tests by integrability of
the Gaussian density derivative. Integrating this bound proves
(3). The calculation pays for all other free lines in (4).
It never replaces the conditional law of one original line
given all other lines by a product.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
