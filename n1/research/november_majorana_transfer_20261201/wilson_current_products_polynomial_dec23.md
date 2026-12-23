# Replacing all residual Wilson contractions by local polynomials

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana E13
at D03. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Use the [target cube and mass interval](wilson_current_products_target_dec23.md),
with its original evidence at **92b5d756487d51dfa08ea034e9476e1208e430d5**.
The intervening overlap and scoring changes on main
**6e09d536e5526a5fba21c27f188c3c984d87077d** leave the Wilson
inputs unchanged.

## 1. One polynomial for all currents

Write $D=D_W(m)$ and let $C$ act sitewise with the original
spin charge and the color identity. The physical field covariance
on invertible configurations is $D^{-1}C^{-1}$. Use
$$
 \begin{aligned}
 L&=\lceil\beta^{7/2}\rceil,\qquad
 U_L=\frac1{100}\sum_{\substack{0\le j<L\\\text{geometric series}}}
          (1-D^\dagger D/100)^jD^\dagger C^{-1},\\
 P_L&=\tfrac12(U_L-U_L^T).
 \end{aligned}                                                       \tag{1}
$$
The transpose exchanges **all** labels. The dagger is the adjoint
for the counting, spin and color metrics. In particular the transpose
does not complex conjugate. $P_L$ transforms on its two ends by the
adjoint gauge rotations. Every entry is a polynomial in the original
link matrices and their inverses with the correct thermal signs.
It vanishes beyond $2L$ bonds, and uses links within $2L$ of its
first site for either ordering, by reversing the transposed paths.
The sum of absolute coefficients after expansion into one-bond
representation entries is at most $\exp(C_1 L)$ per block. Indeed
every occurrence of $D$ has at most nine choices of shifts including
the identity, with bounded spin and color dimensions and coefficients.
Expand the two terms of each parenthesis as well.

By the [increment identity (1)](wilson_current_products_pole_dec23.md)
each increment has norm at most two. Thus $\|D\|\le8+|m|<9$,
$0\le1-D^\dagger D/100\le1$ and $\|P_L\|\le 9L/100$
on **every** field. Here $C$ is unitary in the original frame.
Use the good event $G$ of [the signed law §§1,4–5](wilson_orbit_signed_dec22.md)
and its reserve $d=g^{2+4/29}$, with $d$ used only in this estimate.
There $\|D^{-1}\|\le4/d$. Since $D^{-1}C^{-1}$ is skew,
the geometric series and skew projection give
$$
 \|P_L-D^{-1}C^{-1}\|
 \le (4/d)\exp(-L d^2/1600)
 \le C_2\beta^{31/29}\exp(-c\beta^{79/58}).                         \tag{2}
$$
This uses $g^2=4/\beta$, including the left mass endpoint.

## 2. A replacement inside the signed integral

First eliminate all equation rows by their exact contacts
[as in hierarchy §1](wilson_joint_current_hierarchy_dec23.md).
At a fixed list of sites expand local polynomials into boundedly
many coefficients and site rows. Keep the actual path entries, the
clover factors and any fixed number of entries of (1). For the
remaining ordered site rows replace the undivided Berezin
coefficient by
$$
       p_\eta\,\operatorname{Pf}\big(F P_L F^T\big),               \tag{3}
$$
where $F$ stacks their covectors in order and $p_\eta$ is the
original vacuum multiplier with the physical spin signs. Odd
coefficients are zero. For bounded row count and bounded row
norms, the absolute error integrated with $d\mu_{\rm g}/Z_1$
is smaller than $N^{-A}$ for every fixed $A>0$ eventually.
The same is true with any additional fixed polynomial cost in
$N$ in a bounded multiplier.

On $G$, expand the two Pfaffians by pairings and telescope using
(2). All other factors cost powers of $\beta$ and the integral of
$|p_\eta|/Z_1$ is bounded by [signed (2)](wilson_orbit_signed_dec22.md).
On the complement consider the event $\Omega_S$ of exactly the
nonempty set $S$ of failed boxes with $n_S$ sites. Use
[transport §3, (7) through the bound preceding (8)](../transport_bounds_20261216/wilson/README.md)
at zero tilt and source weight one, with the constants checked
in signed §5. Before summing in $S$ it bounds the original
coefficient, including the empty coefficient, by
$$
        C_3\beta^{D_0}p_{\eta,S}\exp(C_4 g\epsilon^{-1} n_S),
             \qquad \epsilon=g^{4/29}.
$$
Indeed every row singular value is bounded at fixed rank, the
transport denominator $m+h_0$ is at least $d$, and $p_{\eta,S}$
is the positive shifted multiplier of that proof. The empty
coefficient bound times the all-field estimate on (1) suffices
for (3). By signed (8) and the lower bound
$Z_1\ge(1-\delta_N)\int_G p_\eta\,d\mu_{\rm g}$ this costs at most
$$
  C_5\beta^{D_1}\frac{\delta_N}{1-\delta_N},\qquad
  \delta_N=N^4\exp(-c\epsilon^6/g^4),\qquad
  \epsilon^6/g^4=(\beta/4)^{46/29}.
$$
Both exponents $79/58$ and $46/29$ exceed one.
There is no approximation of an inverse at a singular field.
In particular (3) is used after bounding the original undivided
coefficients there. The exceptional event is never inserted into
a signed transport estimate.

## 3. Terminal Fourier summation

Use [the terminal norm and test convention](wilson_joint_current_target_dec23.md).
There are at most $N^{B_0}$ observed positive edges and a fixed
physical support. The additional matrix factors in §2 and all
explicit fields use a fixed number of neighborhoods of radius
$2L+O(1)$ and a bounded number of color transports from lower
cell corners along $x,y,z$, then time. This section also allows
the original site rows in place of (3).

Only boundedly many terminal edges are in or incident to the
cells meeting the enlarged test box. Take any one of these edges.
The nonlocal transports meet it in boundedly many intervals, each
carrying a bounded number of adjoint factors or inverses. Exclude
the local neighborhoods and split at transport endpoints and
turns. Some remaining interval has length at least $c_1 b$,
since $L/b\to0$. On this interval the observed representation
of doubled spin $l$ combines with at most $r$ adjoints for a
fixed $r$. For $l>4r$ every summand has doubled spin at least
$l/2$. Split at the ends of the interval and use the unitary
tensor decomposition there. The dimension, matrix entry, weight
and multiplicity costs are at most a fixed power of $1+l$.
All other portions are coordinate-monotone paths or their
reverses. Each exterior observed edge with $l>0$ can use its
entire length.

Apply [strips (1)](wilson_cell_strips_dec22.md) to these disjoint
intervals simultaneously. The proof uses the bound on $Z_2/Z_1$
of the target and the periods, independently of the physical
dilation. Expand (1) **only for this signed estimate**. Even
charging a separate dimension price for every one-bond factor
costs at most $e^{C_6 L}$ at fixed order. A selected edge then
costs a summable sequence $(1+l)^{D_2}e^{-c_2 lb/\beta}$, apart
from this single expansion cost. Including the choice of nonzero
exterior labels, the sum with any selected edge is bounded by
$$
 C_7 e^{C_6 L}
     \left[(1+C_8 e^{-c_3 b/\beta})^{N^{B_0}+C_9}-1\right].
$$
This is smaller than any inverse power of $N$, including after
the finite physical site sums and dilations. The bound applies
separately before and after (3). There remain only bounded labels
on boundedly many edges, where §2 applies entry by entry.
Consequently (3) holds in $\mathcal A_s$ with the same
arbitrary-power accuracy. This order of operations avoids
multiplying the error in (2) by the path coefficient sum.

## 4. Physical position count with polynomial factors

After (3), suppose $s'$ freely moving sites each carry a single
adjoint to their corner. Also allow boundedly many fixed such
paths and local neighborhoods as in §3. Count the moving sites
with weight $a^2$ each. Additional scalar masks may depend on
all positions but not on the links. For masks bounded by one
the result in $\mathcal A_s$ costs at most $C_{10}\beta^{D_3}$
uniformly in the fixed positions. This includes the local factors
of (1) and boundedly many unscaled link insertions. It suffices
that the full integrand apart from the vacuum and the prescribed
paths be a product of these local factors with bounded coefficients.

Indeed let $A=\lceil\beta^5\rceil$. A moving endpoint farther
than $2A$ in the maximum distance from every other carrying path,
all grid lines of the relevant cells and all fixed carrying paths
has a final length $A$ of its own path. A longest one of at most
four straight pieces has length at least $A/4$. Remove from it
the boundedly many neighborhoods, costing $O(L)$ bonds in total.
A straight segment of length at least $c_4 A$ remains, carrying
the adjoint only once. With the bounded observed labels of §3,
strips (1) gives
$$
         C_{11}\exp(C_{12} L-c_5 A/\beta).
$$
Here $A/\beta\ge\beta^4$ dominates $L$. This pays every position
sum. The remaining configurations use the **unexpanded** bound
of (1) and absolute vacuum comparison. Repeat
[the directed count (2)](wilson_magnetic_density_dec23.md).
Direct each endpoint to a witnessing path or to a sink made of
the grid lines and fixed paths of total length $O(b)$. A cycle
of length at least two costs $C b^4$ times a polynomial in $A$,
since monotonicity forces all cycle positions to be within $2s'A$
of each other. A noncycle position following an already fixed
path costs at most $C b(1+A)^4$. With $v$ cyclic sites in $u$
cycles, the power after all weights is
$$
       b^{4u+s'-v-2s'}=b^{-(s'-v)-2(v-2u)}\le1.                    \tag{4}
$$
The same proof counts sites with boundedly many additional offsets
of size at most $2L$ about each chosen position. The offset
choices cost only a power of $\beta$. No independence of the
local factors from the chosen sites is used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
