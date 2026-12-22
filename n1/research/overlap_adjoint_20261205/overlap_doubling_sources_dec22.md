# Subarea integrated source cost through rank N squared

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **44e04c2ee99f8c798e454329263b8c7051470a5d**.

Use [the cycle comparison (1)–(6)](overlap_doubling_cycles_dec22.md)
at **26277001cf4925cfc8bbd7d82da402d3e2b04390**. Keep the original
smooth gauge product $d\mu_\beta$, thermal time, periodic gauge
and spatial spin, the adjoint November half overlap $D$ and one
positive Majorana weight $p_m=|\det[m+(1-m)D]|^{1/2}$.
Use $Z_m=\int p_m\,d\mu_\beta$, $N=32\cdot3^i$, $A=N^3$,
$V=N^4$, $\beta/\log N$ bounded above and away from zero. Put
$\ell=1+\log\beta$, $\kappa=1/100000$. For sufficiently large $N$
and any power of two $\beta\le q\le\beta^3$ we prove
$$
 \boxed{\displaystyle
 t\ge C_0(\lfloor N/q\rfloor+1)(1+\log N)
 \quad\Longrightarrow\quad
 0\le\log(Z_{e^{-t}}/Z_0)\le C q A\ell\beta^{-1-\kappa}.}           \tag{1}
$$
Only the time cuts are varied. In particular the fine lattice
still has its specified length in all directions.

## 1. A random directed crossing

Use $\pi,\sigma$ of cycle §§3–4. Under each law choose a uniform
directed adjacency, of the $2q$ choices. Call its first leaf
$X$ and the neighbor $Y$. Orient both toward a common right end
by reversing as needed, keeping their internal data and endpoint
variables. Denote the common variable by $\xi$ and the far one
of $X$ by $\eta$. The marginal of this oriented $X$ is the same
under the two laws: the two equally likely incidences at a leaf
symmetrize its reversal class. The marginal of $Y$ is the same
as that of $X$ by exchanging directions. In particular both laws
give the same $(\xi,X)$ and $(\xi,Y)$ distributions. We have
$\mathbb E l_X+\mathbb E l_Y\le 2 C_6$ with $C_6$ of cycle §3.
Let $*$ be an independent single-end reference with this same
conditional law given $\xi$.

For each law separately,
$$
             I(X:Y\mid s_X,\xi,\eta)\le C H,\qquad
                 H=A\ell^2/\beta .                                 \tag{2}
$$
Here $s_X$ is the type of $X$ and $I$ denotes conditional mutual
information. To prove this, first fix the list and all split
variables. The reference in cycle (6) is now the product of
conditional single-leaf laws, each determined by its own two
variables and type. The expected conditional relative entropy
against that product is at most $C q H$ by the chain rule.
For each of the two disjoint pairings of adjacent leaves, the
sum of pair relative entropies against their two reference factors
is at most the full conditional entropy by superadditivity against
a product. Each pair cost bounds the relative entropy of one
leaf given the other against its own reference, in either order,
averaged over the other. Add the two pairings and two orders,
then divide by $2q$. In the oriented coordinates the reference
for $X$ uses just $s_X,\xi,\eta$, by reversal. Dropping the other
predictors except $Y$ decreases the conditional relative entropy
by convexity. Finally remove the nonnegative marginal cost of $X$
against that reference to obtain (2). This proof does not assume
that consecutive shared variables are independent.

For $x$ the first $R_0=\lceil\beta^{0.05}\rceil$ layers of spatial
links of $X$ in the inward temporal frame, and $u$ the next
spatial layer, use the pure conditional kernel $q_{\rm g}(dx\mid\xi,u)$
of [fluctuations §2](overlap_common_fluctuations_dec22.md). Then
under either law,
$$
 \mathbb E D\big(\mathcal L(x\mid \xi,\eta,s_X,u,Y,*)
                              \Vert q_{\rm g}(dx\mid\xi,u)\big)
                                            \le C A\ell^3/\beta .   \tag{3}
$$
First keep $\xi,\eta,u$ and the length on the original lifted
law before the level restriction. At any fixed leaf length and
direction the cost is at most $C A R_0\ell^{33}\beta^{-3/2}$.
Indeed the entropy against the pure gauge law on the $N$ torus
is at most $C V\ell^{33}\beta^{-3/2}$ by
[corner pressure (1)](overlap_corner_pressure_dec19.md) at
power two. Take disjoint copies of this strip with starts
separated by more than $2R_0+4$. Retain the additional split
at distance $k$ or $k+1$ in the specified direction for every
copy. One can choose at least $c N/R_0$ starts so none of the
extra splits meets a variable strip: when choosing one forbid
the neighborhoods of its start and both translates by the
specified length, each of size $C R_0$. Keep also a two-layer
space from each forbidden split. The conditional pure product
and entropy chain argument of fluctuations §2 now gives the
stated bound after division. All other auxiliaries were
integrated out. Fixed temporal links and endpoint rotations
are handled there by separate Haar translations. In particular
the far variable can be retained without conditioning on an
entire field of intervening split variables.

Add the level of this leaf and the binary event of cycle §3 to
the predictors. Their entropy is bounded by a constant by the
unconditioned first moment of the level and comparison with
$2^{-l}$. Restrict to the event, of probability at least $1/2$.
The resulting estimate averaged over the directed adjacency
holds also for $\sigma$ by the common single-leaf law. Adding
$Y$ costs at most (2) by the chain rule, since $(x,u)$ is
part of $X$. The independent reference adds nothing. This
proves (3).

## 2. Cancelling the mixed term

By [exterior estimates (3)–(5)](overlap_doubling_ends_dec22.md)
with $H_0=A\beta^{-1-1/3000}$,
$$
 \left|\mathbb E_\pi\mathcal G-\mathbb E_\sigma\mathcal G\right|
             \le C q(\sqrt{H H_0}+A\beta^{-1-0.003}).               \tag{4}
$$
Here are the details with variable levels. Each $\mathbb E\mathcal G$
is $q\,\mathbb E g(X,Y)$ since the cut observation is symmetric
and invariant under simultaneous reversal. Replace it by
$\beta^{-1}Q_*(\widetilde a_X-\widetilde a_Y)$ at expected cost
$C\sqrt{H H_0}$ per cut using the bounded mean levels. Center
both arguments by $\widetilde a_*$. The two pure quadratic
terms agree in expectation by the common marginals. In the
mixed term write $h=h(\widetilde a_Y-\widetilde a_*)$ for the
linear predictor of [coordinates (8)](overlap_common_coordinates_dec22.md).
We claim
$$
 \left|\mathbb E\langle h,\widetilde a_X-a^\circ(\xi)\rangle\right|
                                    \le C A\beta^{-0.003}            \tag{5}
$$
with the same $a^\circ$ of fluctuations (4)–(5) for both laws.

Indeed repeat fluctuations §§3–4 on this single strip using
(3) here. For precision put $l'=l_X+l_Y+l_*$. The sup bound
of $h$ is unchanged, and its 2-norm is bounded by
$C\sqrt{l' A}\,\beta^{0.003}$. In that proof the last-layer
boundary term and the clipping error therefore acquire at most
$l'$ by the corresponding square-root test bounds for $X$.
The sum of fourth powers of the local magnitudes $M$ is at most
$C l_X A R_0^3$. The number of marks is at most $C l_X A/\beta$,
and the log number of possible masks at fixed $l_X$ is at most
$C l_X A\ell/\beta$ by the same subset count as in the residual
integral. The level is already a predictor. The contribution of
removed bonds in fluctuations (7) thus costs at most
$C l_X A\beta^{-0.49}$. All support margins are unchanged,
since the sup bound of the change vector is independent of level.

In fluctuations (8) the term with $\sum M^2$ acquires at most
$\sqrt{l_X}$, the Hessian error at most $l'$ by the squared
2-norm, and the convolution and single bump estimates are
unchanged. Apply its two signed Haar changes at
$\delta=\beta^{-0.26}$ on the tested masks. These require
only the local magnitude and mark bounds with the fixed
predictor level. Integration of the changed density for one
mask is at most one even when the level event itself is not
strip measurable, since one may enlarge to the local bounds.
Thus the expected gradient error is at most
$$
 C A\beta^{-0.04}\mathbb E l'
       + C\delta^{-1}(A\ell^3/\beta+(A\ell/\beta)\mathbb E l_X).
$$
Together with the last-layer and clipping estimates of
fluctuations (6),(8) this gives (5). The remaining mixed
expectation after this replacement depends only on $(\xi,Y,*)$.
It agrees under the two laws. Multiply (5) by $2/\beta$ to
obtain (4).

Finally insert (4) in cycle (5). Both errors per cut are bounded
by $C H_1\ell$ for $H_1=A\beta^{-1-\kappa}$. The shifts cancel,
and positivity of the log ratio follows from
$D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D$. This proves (1).

## 3. Rank erasure including the saturated sectors

Let $Y_1,Y_2$ be arbitrary maps from $r$ complex slots into
the fine field space of norms at most a fixed $B_0\ge1$. Put
$D'=D+Y_1Y_2^\dagger$, $p'=|\det D'|^{1/2}$, and
$\epsilon_N=\sqrt{\ell\beta^{-\kappa}}$. For $0\le r\le12V$,
$$
 \begin{aligned}
 \log\frac{\int\sup_{Y_1,Y_2}p'\,d\mu_\beta}{Z_0}
       &\le C_{B_0}
           \left(q A\ell\beta^{-1-\kappa}+\frac{r N\beta}{q}\right),
                          \qquad \beta\le q\le\beta^3,\quad q=2^j .
 \end{aligned}                                                       \tag{6}
$$
In fact if the singular values are listed in decreasing order,
$\sigma_{i+r}(D')\le\sigma_i(D)$, and the largest $r$ values of
$D'$ are at most $1+B_0^2$. As $D_m$ dominates every corresponding
singular slot of $D$ and has minimum at least $m$,
$$
                 p'\le(1+B_0^2)^{r/2} e^{rt/2}p_m .
$$
Use the least $t$ in (1), at most $C N\beta/q$. No configuration
of vanishing $p_0$ was discarded. This argument also controls
the pointwise supremum of original mixed unit-row words up to
even degree $r$ by [mixed words (5)](overlap_sewing_words_dec20.md).
Indeed one can raise the lowest $r$ singular slots to one by a
rank-$r$ update of norm at most one. Gauge spectators of absolute
value at most one are allowed.

For $0\le r\le N^2\beta^\kappa/\ell$, take the least power of
two at least $\beta\max(1,\sqrt r/(N\epsilon_N))$, at most
$2\beta\max(1,\epsilon_N^{-2})\le\beta^3$ eventually. This gives
$$
 \boxed{\displaystyle
 0\le \frac1A\log\frac{\int\sup_{Y_1,Y_2}p'\,d\mu_\beta}{Z_0}
    \le C_{B_0}\left(\ell\beta^{-\kappa}
                    +\frac{\sqrt r}{N}\sqrt{\ell\beta^{-\kappa}}\right).}
                                                                    \tag{7}
$$
The lower bound uses the zero update. In particular the log
is $o(A)$ whenever $r=o(N^2\beta^\kappa/\ell)$, including
$r=N^2$. For example, for the original unmodified law (1) also
gives $\log(Z_{e^{-N}}/Z_0)\le C A\ell\beta^{-\kappa}$ by choosing
the least power of two above a sufficiently large constant
times $\beta$. The previous [two-half bound (1),(8)](overlap_common_sources_dec22.md)
still gives the smaller upper bound at **fixed** rank. Neither
result bounds the fixed-resolution top integral divided by
$Z_0$ independently of the cutoff. The blocking trajectory,
full normalization and interacting limit remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
