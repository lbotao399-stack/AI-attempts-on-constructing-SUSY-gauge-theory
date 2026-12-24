# Haar integration of a local vector along the gauge flow

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and D01.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the physical data](overlap_current_flow_target_dec24.md).
Here the probability is **pure** $\mathbb P_{\rm g}$ with
$N=32\cdot3^i$ and $\beta/\log N$ in a compact positive
interval. The original fermion integral is treated separately.

## 1. One patch and an arbitrary exterior weight

Take $1\le R\le 2\beta^{2/3}$ and the least ternary power
$D_0\ge R\ell^8$. On an inner cube of $D_0$ sites per axis
take a site $x$. The middle and outer concentric cubes have
$3D_0$ and $9D_0$ sites per axis. Use the [fold, mask and
stationary collar of patches §§1,3](overlap_folded_patches_dec24.md),
blob **f8c41bd5167591aaf7f9830e7fdffc496453fc06**,
on the outer cube, with the auxiliary torus of side
between $\beta^4$ and $\beta^6$ divisible by $18D_0$.
This just increases the buffer in that construction.
Put $q_0=\ell^{32}/\sqrt\beta$ and let $u$ be the maximum
of $|1-U_I|/(q_0\sqrt{L_I})$ over internal fundamental
rectangles of larger side $L_I$. Write $\chi$ for the
smooth mask there, one on $u\le1$, supported in $u<2$,
with sum of absolute first derivatives at most
$C\sqrt{D_0}/q_0$. In the frame of that proof the folded
logarithms satisfy [heat (1)](overlap_folded_heat_dec24.md)
at smoothing one with parameter $q=C_0 q_0$, and through
length $R$ or a fixed multiple thereof. In fact
$q_0\ell\sqrt{9D_0}=o(1)$. Heat (2) keeps this bound
with a constant factor.

Take any bounded nonnegative weight $W$ depending only
on links outside this patch, with $\mathbb E_{\rm g}W>0$.
Use $\mathbb E_W$ for expectation after multiplication by
$W$ divided by this mean, and set
$b=\mathbb E_W\mathbf1_{\{u>1\}}$.
For $1\le p\le\lceil\ell\rceil$ integral and a vector $Y$
use the norm
$$
       \|Y\|_{p,\chi}=
         \left(\mathbb E_W\chi |Y|^{2p}\right)^{1/(2p)} .
$$
The vector uses the finite real or Hermitian component metric.
Evaluate $Y$ at $\bar U(t)$, the folded field after gauge heat
with the site velocity of heat §1. Assume $|Y|^2$ is gauge
invariant. Use the translated chart $e^Z\bar U(t)$ of
[contracted variation (1)–(2)](overlap_folded_trace_dec24.md)
and the relative propagator $K_t$. With $Z$ now a list of
independent unit real Gaussians in the translated axes set
$$
 \begin{aligned}
 d_t^2&=\mathbb E_Z |Y'[K_t Z]|^2,\\
 b_t&=\mathbb E_Z Y''[K_t Z,K_t Z]+Y'[\widehat M_t],\\
 \widehat M_t&=M_t+K_t B_{\rm c}.
 \end{aligned}                                                       \tag{1}
$$
Here $M_t$ is the contracted second variation, and
$B_{\rm c}$ uses the degree-twelve collar polynomial of
[force (1),(4),(5)](overlap_folded_force_dec24.md)
without the spectral bands. In computing $b_t$ include
also $Y'[K_t(B_{\rm true}-B_{\rm c})]$ with $B_{\rm true}$
the gradient of the log collar product on the folded links.
This difference of forces is bounded by $Cq^{12}$ per
component. None of the vector derivatives in (1) requires
differentiating the frame used to obtain the initial bounds.

We use vectors centered at sites or bonds within $D_0/4$
of the inner cube. Their squared norms after the indicated
heat substitutions have first and second derivatives at
bonds $e_i$ bounded by
$$
 C\beta^C\exp\left(-c\max_i\operatorname{dist}(x,e_i)/(R\ell)\right)
                                                                    \tag{2}
$$
with $x$ the center of the vector. Values have a polynomial
bound. The same rules hold at all the times used below.
For a product of $p$ such squared norms at the same center,
the prefactor in (2) can be replaced by $e^{C\ell^2}$
by the product rule. We give the verifications of (2)
for the vectors at their use.

## 2. The moment inequality

For every $s\le C R^2$ put $S=\sup_{0\le t\le s}\|Y(\bar U(t))\|_{p,\chi}$.
Then
$$
 \boxed{\begin{aligned}
 S\le C\bigg(&\|Y(\bar U(s))\|_{p,\chi}
  +\left(\frac p\beta\int_0^s\|d_t\|_{p,\chi}^2\,dt\right)^{1/2}
  +\frac1\beta\int_0^s\|b_t\|_{p,\chi}\,dt\bigg)\\
  &+\left(e^{-c\ell^5}+e^{C\ell^2} b\right)^{1/(2p)} .
 \end{aligned}}                                                      \tag{3}
$$

In fact write $G=|Y|^{2p}$, $G_t=G\circ\Phi_t$ in the
original negative gradient flow $\Phi$ at the auxiliary
links. By invariance $G_t=|Y(\bar U(t))|^{2p}$.
The flow composition gives
$-\partial_t G_t=\nabla E_{\rm tot}\cdot\nabla G_t$,
where $E_{\rm tot}$ sums the fundamental plaquette deficits.
Restrict to link starts in the middle cube before integrating.
All other terms cost at most $e^{-c\ell^6}$ by (2) and the
polynomial number of auxiliary coordinates. In the middle
cube the actual and auxiliary plaquette forces agree.
An integration by parts on the **original** links gives
$$
 -\partial_t\mathbb E_W\chi G_t
   =\beta^{-1}\mathbb E_W\chi
         (\Delta_{\rm Haar}+B_{\rm true}\cdot\nabla)G_t
           +O(e^{-c\ell^6}+e^{C\ell^2} b).
$$
Indeed the original log density gradient is
$-\beta\nabla E_{\rm tot}+B_{\rm true}$. Use the actual
smooth weight at its boundary. On the mask all faces incident
to the differentiated link are inside the positive collar.
The derivative of the mask has support on $u>1$.
Every additional copy of an interior bond differentiated
through the fold is at least $D_0/2$ from the vector.
Thus (2) pays for all these derivative terms, including
inverse orientations, and for restoring the missing auxiliary
terms. The same argument works for merely measurable exterior
$W$ by integrating at fixed exterior links.

By force (4), the derivative on the right acts as (1)
and its quadratic variation on $Y$. With the real part
of the Hermitian inner product, its absolute value is at most
$$
   2p(2p-1)|Y|^{2p-2}d_t^2+2p|Y|^{2p-1}|b_t| .
$$
This uses (1) on the invariant scalar, with the vector
evaluated in any of the indicated relative frames.
Apply Hölder at each time. Put
$H(t)=\mathbb E_W\chi G_t+\epsilon$ with
$\epsilon=e^{-c'\ell^5}+e^{C'\ell^2} b$ chosen to dominate
the integrated error, including the time interval length.
Differentiate $H^{1/p}$, obtaining
$$
 -\partial_t H^{1/p}\le
     4p\beta^{-1}\|d_t\|_{p,\chi}^2
    +2\beta^{-1} H^{1/(2p)}\|b_t\|_{p,\chi}
    +\epsilon^{1/p}/(1+s).
$$
Integrate to $s$, take the supremum and solve the quadratic
inequality for $\sup H^{1/(2p)}$. Constants multiplying
$\epsilon^{1/(2p)}$ are absorbed by the two exponents
in (3).

## 3. From local moments to many simultaneous tests

Suppose the bound in (3), after the estimates on its
inputs, is $C\ell^{C}L$ plus the same type of error,
with $L$ and its reciprocal at most polynomial in $\beta$.
For the initial reading use the failure event
$$
 \mathcal B=\{u>1\}\ \cup\
   \{u\le1,\ |Y(\bar U(0))|>\ell^D L\}.
$$
For every fixed $P$ one fixed sufficiently large $D$
gives
$$
 \mathbb E_{\rm g}W\mathbf1_{\mathcal B}
 \le \beta^{-P}\mathbb E_{\rm g}W
          +e^{C\ell^2}\mathbb E_{\rm g}W\mathbf1_{\{u>1\}}.           \tag{4}
$$
Take $p=\lceil\ell\rceil$ in Markov's inequality.
The first cost before choosing $D$ is bounded by
$(C\ell^{C-D})^{2p}+e^{-c\ell^5+O(\ell^2)}$.

Use one patch per separated grid cube as in
[perimeter (1)](overlap_path_perimeter_dec20.md),
blob **b04d1288300390e994eb606583fd3f12c3dee45d**. Choose the
cube large enough to contain also the closed short-side
neighborhood of every internal rectangle strictly inside.
For any $l$ such patches, the joint pure probability that
$u>1$ in all of them is at most $\exp(-c l\ell^{64})$.
Use a union over $C(9D_0)^8$ witnesses in each and the
exponential bound there with $q_0^2\beta=\ell^{64}$.
Applying (4) in each of $k$ separated patches, taking all
other assigned events as exterior weights, gives
$$
 \mathbb P_{\rm g}\{\mathcal B\text{ in all }k\text{ patches}\}
       \le(\beta^{-P}+e^{C\ell^2-c\ell^{64}})^k .                    \tag{5}
$$
A zero exterior mean is immediate. This argument needs
the estimate with arbitrary exterior weights, since a
one-site probability and reflection positivity alone would
not give the upper bound in (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
