# The mass increment at an interior thermal join

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **dfedeae326fea9ebc0d8294d55fd7dffab122008**.

## 1. Original field and reflected intervals

Use [translated tests §§1–2](overlap_sewing_tests_dec20.md)
and [transmitted volume §§1–3](overlap_transmitted_volume_dec22.md).
Thus $N=32\cdot3^i$, $V=N^4$, $A=N^3$, $\beta/\log N$ stays in
a compact positive interval. The links are periodic with the original
smooth interacting product $d\mu_\beta$. Spin is antiperiodic only
in time. With chirality $\Gamma$ and Hermitian Wilson kernel $H$,
keep the November adjoint $D=(1+\Gamma\,\mathrm{sign}(H))/2$,
$D_m=m+(1-m)D$, one positive Majorana $p_m=|\det D_m|^{1/2}$,
$Z_m=\int p_m d\mu_\beta$ and $d\mathbb P_m=p_m d\mu_\beta/Z_m$.
Take $0\le m\le1$. Let $\rho$ be invariant under translations
and time reflection, of relative entropy $D(\rho\mid\mathbb P_m)\le A$.
Every expectation below uses this same probability.

On any interval $I$ of $2\le |I|\le N/2$ consecutive time slices
use both end rows of its own reflected double, in the original
orientation. At mass $z$ write
$$
 \begin{aligned}
 T_{I,z}&=\sqrt{1-z}\,T_I,\qquad
 b_{I,z}=(1+z)\Gamma+(1-z)(K_I+\mathrm i T_I T_I^\dagger),\\
 W_{I,z}&=T_{I,z}^\dagger b_{I,z}^{-1}T_{I,z},\qquad
 p_{II,z}=2^{-12A|I|}|\det b_{I,z}|.
 \end{aligned}                                                       \tag{1}
$$
Here $K_I$ is the first diagonal block of the reflected Wilson
sign. By [surface trace §1](overlap_surface_trace_dec20.md) the
singular list of $b$ occurs twice in $2\Gamma D_{II,z}$ in
absolute value. It increases slotwise with $z$ by the circle
law, and is bounded below by $2z$. Work on the full probability
set of finite slice costs, where all reflected inverses exist
even at zero. We use $\|W_{I,z}\|\le1$,
$\|T_{I,z}\|_{\rm HS}^2\le C A$, and
$\mathbb E_\rho\|W_{I,m}\|_1\le C A$ by translated tests (2).
The subscript 1 denotes trace norm. All counts use complex
multiplicity. Write
$$
 \ell=1+\log\beta,\qquad s=\ell^{33}\beta^{-3/2},\qquad
 u_0=\sqrt{\log\beta/\beta},\quad
 \theta=u_0^{12/7},\quad d_*=\lceil u_0^{-16/7}\rceil .
$$
Use the comparison mass $v=\max(m,\beta^{-16})$ and the
nonnegative quantity
$$
                  L(I)=\log(p_{II,v}/p_{II,m}).
$$
Uniformly in the indicated lengths,
$$
                  0\le\mathbb E_\rho L(I)\le C V s .                \tag{2}
$$
Indeed when $v>m$ complete $I$ to a partition of the time
circle with at most three intervals, each of length between
two and $N/2$, splitting the complement into nearly equal
parts. By [surface trace (2)](overlap_surface_trace_dec20.md)
at the two masses,
$$
 \tfrac12 L(I)\le\tfrac12\sum_{J\ {\rm pieces}} L(J)
 \le\log(p_v/p_m)+C\sum_{J\ {\rm pieces}}
               [\|W_{J,m}\|_1+(1+\log(1/v))\|W_{J,v}\|_1].
$$
The expectation of the first log is at most
$A+\log(Z_v/Z_m)$ by entropy, cancelling on $p_m>0$.
[Corner pressure (2)](overlap_corner_pressure_dec19.md)
bounds the latter by $C V(v^2+s)$. The other terms cost
$C A(1+\ell/v)$ by (1), which is $o(Vs)$ as $N$ grows.
If $v=m$ the left side is zero.

## 2. The interior compression

Let $d=\lceil\beta^{3/4}\rceil$. Split $Y$ of length
$N/9\le k\le N/2$ into its two ends of length $d$ and the
middle $I$. On the direct sum of all piece boundary spaces
let $P$ select the four ends at the two interior cuts.
Use the direct sums $\mathcal T_z,\mathcal W_z,\mathcal B_z$
of $T_{J,z},W_{J,z},b_{J,z}$ respectively. In particular
$\mathcal B_z$ here is undoubled. By
[comparison of ends (4)](overlap_frequency_ends_dec20.md)
there is a common bounded multiplier with spectral reflection
$L_1=P L_1 P$, independent of $z$, such that
$$
 b_{Y,z}=\mathcal B_z+\mathcal T_z L_1\mathcal T_z^\dagger .
$$
Use the operator $G_z=1+L_1 P\mathcal W_z P$ **on the range
of $P$**. Finite cycling and multiplication give
$$
 \begin{aligned}
 \det G_z&=\det b_{Y,z}\big/\prod_{J\ {\rm pieces}}\det b_{J,z},\\
 G_z^{-1}&=1-L_1P\mathcal T_z^\dagger b_{Y,z}^{-1}\mathcal T_z P,\\
 \log|\det G_v|-\log|\det G_m|&=L(Y)-\sum_{J\ {\rm pieces}}L(J).
 \end{aligned}                                                       \tag{3}
$$
All determinants on boundary space differ from identity by
finite rank and are taken on a common finite subspace containing
the ranges of the perturbations and their adjoints. Changing
the subspace only adds unit slots.

For $h\ge40\ell$ let $q_h(Y)$ count the singular values of $G_m$
below $e^{-h}$. We prove
$$
 \boxed{\displaystyle
 \frac h2\,\mathbb E_\rho q_h(Y)
   \le \mathbb E_\rho[L(Y)-L(I)]+C A\theta\ell .}                    \tag{4}
$$
The increment can have either sign. Its signed value will
telescope over the **length**, without resampling the gauge law.

## 3. Comparing the two joins at a polynomial floor

We first verify two uniform estimates, with $\sigma_j$ listing
singular values. There are decompositions into finite-rank terms
such that
$$
 \begin{aligned}
 G_v-G_m&=R+E,\qquad
 \mathbb E_\rho\operatorname{rank} R\le C A\theta,\qquad
 \mathbb E_\rho\|E\|_1\le C A\beta^{-12},\\
 \mathbb E_\rho\#\{j:\sigma_j(G_v)<\beta^{-2}\}
                  &\le C A\theta .
 \end{aligned}                                                       \tag{5}
$$

First, for an interval of length at most $3d_*$ and at least
two, [reflected bands (2)](overlap_sewing_bands_dec20.md)
and translated tests §1 bound the expected number of slots
of $b_{J,m}$ below $u_0$ by $C A d_*u_0^4\le C A\theta$.
This applies to $b_{J,v}$ as well, by monotonicity.
In the identity
$$
 W_{J,m}-W_{J,v}=(1-m)T_J^\dagger b_{J,m}^{-1}
     (b_{J,v}-b_{J,m})b_{J,v}^{-1}T_J
               +(v-m)T_J^\dagger b_{J,v}^{-1}T_J
$$
keep the two inverses through norm $1/u_0$. Replacing
one at a time costs at most the sum of the two counts in rank.
The remaining trace norm is at most $C A\beta^{-16}/u_0^2$
by $\|b_{J,v}-b_{J,m}\|\le C|v-m|$.

Next, replace $W_{I,z}$ by the outer compression of the two
end intervals of $I$ of length $d_*$. For each $z=m,v$ the
error has expected rank at most $C A\theta$ plus a part of
expected trace norm at most $C A\beta^{-20}$. Here and below
such a statement means a sum of two matrices with the
respective controls. We give the details since the input law
has mass $m$, including when $z=v$.

For this replacement use
[volume sewing §2](overlap_volume_sewing_dec22.md) at its
original depth $d_*$, with the joining maps of comparison of
ends (4). The bounds there hold on $I$ since the trace and
join tests (2)–(3) of translated tests apply to every such
length. In detail let $\mathcal W$ now refer to the three
pieces of $I$, with outer selector $U$, interior selector
$P_*$, and $R_*=U+B_*P_*$, $\|B_*\|\le C e^{-cd_*}$.
The first term $R_*\mathcal W R_*^\dagger$ differs from the
outer compression in trace norm by at most
$C e^{-cd_*}\|\mathcal W\|_1$. In the subtracted term
$$
 R_*\mathcal W P_*(1+L_*\mathcal W|_{\rm in})^{-1}
        L_* P_*\mathcal W R_*^\dagger ,
$$
$\mathcal W|_{\rm in}$ means the two-sided interior compression,
$L_*$ the bounded interior multiplier. This order follows
from (3), or $(1+AB)^{-1}A=A(1+BA)^{-1}$.
By [transmitted volume (2)–(6)](overlap_transmitted_volume_dec22.md),
$R_*\mathcal W P_*$ has norm at most $C e^{-c_1/\theta}$
outside expected rank $C A\theta$. This uses the two opposite
transmissions and the exponentially small row correction.
The proof there for $v$ uses only the fourth bond moments for
the count (6), available under $\rho$ as in translated tests §1.

At $m$, the sum of positive inverse singular logs of the
interior join has expectation at most $C A$ by translated
tests (3). Indeed the positive forward logs cost
$C\|\mathcal W\|_1$ by the trace inequality and the determinant
is unchanged by interior compression. Discard expected rank
$C A\theta$ for an inverse norm at most $e^{c_1/(2\theta)}$.
At $v$, use instead (3) on $I$ to bound that norm by $C/v$
everywhere. Since $\mathbb E_\rho\|\mathcal W\|_1\le C A$ at
$m$ and $\|\mathcal W\|_1\le C A/v$ at $v$, all remaining
trace errors have the claimed bound. This proves the
replacement, hence the first line of (5) by the short
comparison and multiplication by $L_1$.

For the second line of (5) compare $G_v$ with the direct sum
of **two actual short joins**. At each interior cut join the
length-$d$ end of $Y$ with the neighboring length-$d_*$ end
of $I$, in their given order, reflecting each resulting union
of length $d+d_*$ at its two outside ends. Use exactly the
same spatial frames, spin signs inside and interior projections.
The compressed $\mathcal W_v$ for this direct sum is the
replacement just proved. The joining multiplier changes in
operator norm by at most $C e^{-cd_*}$.

To check the last assertion, use the construction in comparison
of ends §1. Keep the same two copies of the end projection
at each interior cut. On them the Wilson stencil change
$\mathcal L^\dagger(H_1-H_0)\mathcal L$ is identical, since
only the internal crossings of the two legs and their removed
mirror bonds occur. The remaining variable term is the
compression at these projections of
$(H_1-\mathrm i t)^{-1}$ for the joined double, surrounded
by the same bounded stencil factors. Compare the full joined
double to the direct sum of the two short joined doubles and
the reflected double of the leftover middle. The changed
Wilson hops are at least $d_*-1$ from both interior cuts
in the full doubled geometry, including paths passing through
an outer mirror. The resolvent identity with the full
resolvent on the left, exponential conjugation from the cut
set and the Wilson gap on both geometries give a difference
at most $C e^{-cd_*}/(1+t^2)$ on these projections. The spin
rotations and spectral reflection are the same. Taking the
supremum over the real spectral variable proves the asserted
operator bound. This argument also applies to one interior
cut with both lengths truncated, using the smaller retained
depth in the exponent.

For a short join (3) bounds its inverse by $C/u_0$ outside
expected rank $C A\theta$, by deleting only the slots below
$u_0$ of the **joined** short block. The trace error from
the multiplier change is at most $C e^{-cd_*}A/v$ by (1).
Thus the long and short joins differ by expected rank
$C A\theta$ plus expected trace error $C A\beta^{-20}$.
Discard also slots of the trace error above $\beta^{-3}$,
at expected rank cost $C A\beta^{-17}$. Since
$\beta^{-2}+\beta^{-3}<c u_0$ eventually, singular-value
interlacing proves (5).

## 4. Truncated logarithms

For the singular values of a matrix $G$ equal to identity
plus finite rank set
$$
                      F(G)=\sum_{j\ {\rm slots}}
                      \log\max(\sigma_j(G),\beta^{-2}).
$$
By (5),
$$
             \mathbb E_\rho |F(G_m)-F(G_v)|
                               \le C A\theta\ell .                  \tag{6}
$$
Indeed both matrices have bounded norm. Cap the scalar
function also above this common bound so intervening norms
are irrelevant. The bounded variation is $O(\ell)$, so
rank interlacing costs at most $C\ell$ per removed direction
by integration of the counting functions. The Lipschitz
constant is at most $\beta^2$. For the trace perturbation
apply the singular-value sum inequality
$\sum_j|\sigma_j(B)-\sigma_j(C)|\le\|B-C\|_1$ for identically
ordered lists. It follows, for example, from Hermitian
dilation and the eigenvalue sum inequality, with both sides
of the latter divided by two.

By (3), $\|G_v^{-1}\|\le C/v$, so (5) bounds the expectation of
$F(G_v)-\log|\det G_v|$ by $C A\theta\ell$. Each singular
value counted by $q_h(Y)$ contributes at least
$h-2\log\beta\ge h/2$ to $F(G_m)-\log|\det G_m|$. Subtract,
use (6), then (3) and $L(J)\ge0$ for the two short ends.
This proves (4). In particular an upper bound on the **whole**
inverse log sum of order $A$ is used only at the earlier
depth $d_*$. No new estimate follows by minimizing that
same bound independently at the new depth.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
