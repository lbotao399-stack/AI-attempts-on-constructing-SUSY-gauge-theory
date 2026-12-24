# A lower bound in the normalized occupied coordinates on the first thermal boxes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C18 at C16–17
and C14.2. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Output [this packet](./). Input main
**cf07e0d144f5192c017ba32b0627d7143f8b338c**, map 1.11.0,
ledger **83cac60ccfff3182cd289902554eede9cb2d48f9**,
assessment **398d4f4c949fb902a0b989d48b5c7db72c8eaf6d**.
Use the [trajectory](overlap_occupied_trajectory_dec24.md)
and [coordinate readings](overlap_occupied_readings_dec24.md)
at **89c18ddf0263a58947c15cb660b36d81944c4e8b**. The scalar to
bound is the original thermal partition function with **all**
removed scalar factors restored in its definition, divided by
the exponential of the actual total $u_s$ at the resolution in
question. The first requirement is a uniform lower bound in
these units, independent of ultraviolet depth.

We adapt [November §123, pp. 995–1000](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The center acts trivially on the adjoint. Averaging twists
of the gauge links cannot move a bad adjoint holonomy.
Here the original undivided scalar has a fixed sign.

## 1. Compensated integral

Use $L=3^k$, fixed as in [reset §1](overlap_occupied_reset_dec24.md),
and the provisional $x$ and $x_s=x+s\ell$ of trajectory §2.
Keep $h$ large enough for the constant in §2 below.
For $b(x)=\lceil(\log x)^2\rceil$ choose $n_0=32\cdot3^{j_0}$
as the least eligible such integer above $C_L b(x)$ with
$C_L$ fixed large enough for the geometric lower bounds.
After increasing $x$ first, $2\pi/n_0\le e^{-L}$ and
$n_0\le 3 C_L b(x)$. Both tests and the stationary choices
are fixed independently of subsequent variation of the target.

In trajectory (4) vary $\delta=R_x z$ with
$R_x=x/(8(1+\log x)^{30})$ and $|z|<1$.
Here $z$ is the terminal displacement coordinate,
distinct from the wave parameters $z_j$. Denote the
solution at physical side $3^i$ and depth $N\ge1$ by the
same subscripts $i,N$ on functions of this coordinate.
Write $V_s=n_s(i)^4$ for the number of sites and $\mathcal Z$
for the microscopic partition function with the bare coupling
from that solution. Set
$$
           D_{i,N}(z)=e^{-u_0}\mathcal Z .
$$
Let $\mathcal H_s$ be the density at resolution $s$ before
pairing with the physical plus bra, including the repair
tags with respect to their probability law. Its compensation
is $e^{-u_s}\mathcal H_s$. With probability Haar measure
also on the remaining links,
$$
 \begin{aligned}
  \mathcal Z
    &=\int\langle\Omega_+,\mathcal H_s\rangle,\\
  \|e^{-u_s}\mathcal H_s\|_\infty
    &\le \exp(C_{L,h}(1+x_s)V_s),\\
  \sup_{|z|<1}|D_{i,N}(z)|
    &\le e^{M V_0},\qquad M=C_{L,h}(1+x).
 \end{aligned}                                                       \tag{1}
$$
The norm is the essential supremum of the exterior Hilbert
norm. The densities, scalars and integrals in (1) are holomorphic
in the displacement on the disk before norms are taken. This follows from
[reset §§1,4](overlap_occupied_reset_dec24.md) and the
holomorphic fixed point of trajectory §2.

Indeed the real gauge bond law has mass one, continued as
such on the indicated complex band. The auxiliary wave
does not change the plus pairing, so the first identity
holds at all levels. In the clipped gauge action the direct
price is bounded by $2$ per plaquette before multiplying
by its coefficient. The remaining masked classical and
unscaled loop rows have uniformly bounded sums per root
in their prescribed weak domains by November (7.4) and
Theorems 8.1 and 9.1. The masks only select terms in these
bounds. The stationary scalar and graph on repaired links
have bounded absolute matrix sums per root by
[stationary (1)](overlap_occupied_stationary_dec24.md)
and [repair §2](overlap_occupied_repair_dec24.md).
The graph exterior multiplier is the exponential of
its number-preserving excitation, with operator norm
at most the exponential of the sum of the absolute
entries of the graph. The reference wedge has norm one.
The regular log costs at most $V_s$ times its anchored
norm, since a creation or removal on a projected unit
site column has norm at most one. For the disjoint gas
ignore restrictions in the absolute sum and bound the
sum over subfamilies by the exponential of the total
hit sum over all sites. This uses exactly the assigned
values of [components §1](overlap_occupied_components_dec24.md).
The bare case uses startup (2) and the other cases use
reset (1). These estimates give (1), including branches
on which the integrand vanishes.

At real $z$ the **scalar marginal** at held coarse links,
after the auxiliary tag integrations, is nonnegative.
Condition on the microscopic links and integrate every
normalized intermediate gauge likelihood with the last
coarse links fixed. The empty substitution returns the
same massless Majorana Pfaffian by readings (1)–(2),
also when its value is zero. Each remaining likelihood
is nonnegative, as are the original collar and Pfaffian by
[measure §§2–5](measure_and_chiral.md). No claim about
nonnegativity of individual terms of the packing is used.

## 2. A relative estimate on the weak neighborhood

For the first $k$ side exponents $0\le i<k$ write
$n=n_0(i)$, so $n\le C'_L b(x)$. The free terminal
reference $H(1)=P_{L^N}(1)$ has positive-spin compression
eigenvalues
$$
            d(p)=\frac1{1+v_{L^N}(p)\cdot v_{L^N}(p)}
                  \ge c|p|^2
$$
on the centered thermal mesh by
[bands (2)–(5)](overlap_occupied_bands_dec24.md).
Here $p$ denotes a centered real momentum and $|p|\ge\pi/n$.
The projection from the filled subspace to the plus space
has least singular value at least $c'/n$. Its inverse,
written as a graph over the plus space, has lower block
$X(1)$ with momentum norm at most $C/|p|$. For every
unit site coordinate $e$ this gives
$$
 \|X(1)e\|^2+\|X(1)^\dagger e\|^2
       \le \frac{C}{n^4}
                 \sum_{\substack{p\\\mathrm{thermal\ mesh}}}
                       |p|^{-2}\le C' .                             \tag{2}
$$
Extend the block by zero on the minus space. The last
inequality follows by counting at most $C(nr)^4$ modes
of radius between $r$ and $2r$ for $r\ge\pi/n$ and
summing the resulting $Cr^2$ on dyadic shells. Neither
constant depends on $N$ or $L$.

Restrict each of the $4V_0$ links to chord less than
$x^{-1}$. All tests are good and the repair is inactive.
The reference projection $H(U)$ differs from $H(1)$ by at
most $C_L/x$ in operator norm and has uniformly bounded
absolute row and column sums, by the summable paths
and derivatives of [curvature §2](overlap_occupied_curvature_dec24.md).
In particular the rank is unchanged. Transport the free
range by $H(U)$ restricted to it. This injection has
norm at most one and is onto the new range. Its
composition with the plus projection differs by
$C_L/x$ from that projection on the free range.
Consequently the new plus projection has least
singular value at least $c'/(2n)$. The inverse
difference formula on the fixed free range gives
$$
     \|X(U)-X(1)\|\le C_L n^2/x,\qquad
     A(U)=\langle\Omega_+,\Psi_{H(U)}\rangle
                      \ge (c'/(2n))^{6V_0}.                        \tag{3}
$$
Indeed $X(U)$ is the minus component of the transported
basis times the inverse of its plus component. The
overlap magnitude is the product of the $6V_0$ singular
values. The paired basis fixes its phase to be positive.

Let $T=\bigwedge(1+X(U))$. Then $T\Omega_+=\Psi_{H(U)}/A(U)$,
$\langle\Omega_+|T=\langle\Omega_+|$ and
$(1+X(U))^{-1}=1-X(U)$. Conjugating an ordered product
by $T^{-1}$ on the left and $T$ on the right changes
a creation column by $1-X(U)$ and a removal column
by $1+X(U)^\dagger$. Thus each unit site slot, including
projection by $H$ or $1-H$, has norm bounded by one
common constant after conjugation. For projected slots
use the absolute column sums of the projection in
(2)–(3). They are bounded independently of $L$ and $N$
on this neighborhood by the common free strip and the
summable projection expansion for small chords. We
can take the letter weight $h$ above this constant.
This argument uses the site estimates in (2). Taking
the operator norm of the full inverse at every slot
would not give a fixed letter weight.

The stationary displacement $C_0(U)$ vanishes at
identity and its absolute entry sum is at most
$C_L V_0/x$ on this neighborhood by the stationary
derivative bounds. Its exterior action is
$\exp(d\Gamma(C_0))$ since $C_0^2=0$. The regular
exponent has conjugated operator norm at most
$V_0 w(x)/1000$. No flagged term survives, so the
packing is one. For $R_0$ the regular log and $E_H$
the evaluation of the excitation algebra,
$$
 \left|\frac{\langle\Omega_+, E_H(e^{R_0})
                 \bigwedge(1+C_0)\Psi_H\rangle}{A(U)}-1\right|
 \le \exp\{V_0(w(x)/1000+C_{L,h}/x)\}-1\le\tfrac12 .                 \tag{4}
$$
Use the absolutely summed product of the two exponential
series after the conjugation, with the constant omitted.
The final inequality holds by $V_0\le (C'_L b(x))^4$
and $w(x)\le S_x/x$ after increasing $x$. This estimate
does not expand in the inverse of the original Pfaffian.

## 3. First lower bound

The full remaining scalar gauge weight and stationary
factor on this neighborhood are real, with product at
least $\exp(-M V_0)$ after increasing $M$ in (1).
This follows from the same absolute action estimates.
Equations (3)–(4) hold with the terminal repair inactive,
so averaging its tags leaves the bound unchanged. The
Haar mass of the chord ball is at least $c_1 x^{-3}$
by the identity chart in three dimensions. Using the
nonnegative marginal on its complement gives, for every
real $|z|<1$,
$$
  D_{i,N}(z)\ge
     \tfrac12 e^{-M V_0}
        (c_1 x^{-3})^{4V_0}(c'/(2n))^{6V_0}
                    \ge e^{-A_0 V_0}
       \qquad(0\le i<k,\ N\ge1).                                    \tag{5}
$$
The finite $A_0$ depends on the fixed choices and $x$
alone. No bound uniform in unbounded $i$ follows from
restricting this neighborhood since (4) uses the first
size bound. The cost in (5) is extensive even there.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
