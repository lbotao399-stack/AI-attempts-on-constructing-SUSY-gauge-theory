# A mass comparison on every interval down to a power of the coupling

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c74f7919453ea491c2e0432fc31a4f865dfb2f6d**.

Use the [November half overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
and [Wilson gap on the support](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L216).
The gap is for the Hermitian Wilson matrix inside the sign.
Take $N=32\cdot3^i$, $A=N^3$, $V=N^4$, $\beta/\log N$ in a
fixed compact positive interval, periodic links and spatial spin,
antiperiodic time. Use the original smooth gauge product $d\mu_\beta$,
$D_m=m+(1-m)D$ for the adjoint overlap $D$, and one positive Majorana
weight $p_m=|\det D_m|^{1/2}$. Use $Z_m=\int p_m\,d\mu_\beta$ and
$d\mathbb P_m=p_m\,d\mu_\beta/Z_m$ throughout. All estimates hold for
sufficiently large $N$.

## 1. Comparison between a union and its pieces

Use [mass increment (1)–(6)](overlap_length_increment_dec22.md)
and [translated tests (2)–(3)](overlap_sewing_tests_dec20.md) on
the input main. Thus for $0\le m\le\beta^{-16}=v$ set
$$
 \begin{aligned}
 \ell&=1+\log\beta,\quad s=\ell^{33}\beta^{-3/2},\quad
 \tau=s^{1/4},\quad d=\lceil\beta^{3/4}\rceil,\\
 u_0&=(\log\beta/\beta)^{1/2},\qquad
 \theta=u_0^{12/7},\qquad d_*=\lceil u_0^{-16/7}\rceil .
 \end{aligned}
$$
For an interval $I$ of $j$ slices, $2\le j\le N/2$, write
$L(I)=\log(p_{II,v}/p_{II,m})$ for the increase on its reflected
double, and $l_j=\mathbb E_m L(I)$, independent of its location.
The expectation is on the original torus. Almost surely all the
reflected inverses exist by the finite slice cost, even at $m=0$.
Then
$$
       \boxed{\displaystyle 0\le l_j\le C A(j s+\theta\ell).}        \tag{1}
$$
In particular the error from subdividing a very long interval can
be paid once per division at the shorter scale.

Take $Y$ of length at most $N/2$ and cut it into two or three
arbitrary consecutive pieces $J$ each of length at least two.
Use the interior projection $P$, direct sum of responses
$\mathcal W_z$ and join multiplier $L_1$ of mass increment (3).
For $z=m,v$ set $G_z=1+L_1P\mathcal W_zP$ on the interior.
For a single cut use [single join (3)](overlap_doubling_join_dec22.md).
The multiplier is independent of $z$, with norm bounded by a
common constant. For $h\ge40\ell$ we claim
$$
 \frac h2\mathbb E_m\#\{\sigma(G_m)<e^{-h}\}
    \le l_{|Y|}-\sum_{J\ {\rm pieces}}l_{|J|}+C A\theta\ell .         \tag{2}
$$
Unlike the earlier increment, this keeps **all** the subtracted
terms and permits either or both sides of a cut to be short.

Here are the checks on the pieces. On each $J$ of length
$\le3d_*$, the expected number of singular slots of $b_{J,z}$
below $u_0$ is at most $C A d_*u_0^4\le C A\theta$, by
[reflected bands (2)](overlap_sewing_bands_dec20.md) and
monotonicity with mass. The two-inverse subtraction in mass
increment §3 then changes $W_{J,m}$ to $W_{J,v}$ at this expected
rank plus expected trace norm at most $C A\beta^{-12}$.
For longer pieces use the replacement by the exterior compressions
of both $d_*$-ends there, at either mass. In detail, the two
transmissions are bounded by $C e^{-c/\theta}$ outside expected
rank $C A\theta$. For the interior inverse at $m$ remove this
order of expected rank to retain norm $e^{c/(2\theta)}$ by
translated tests (3) on $J$. At $v$ use $C/v$ directly.
The trace factors cost $C A$ in expectation at $m$, $C A/v$ at $v$.
The remaining error has expected trace norm at most $C A\beta^{-20}$.
Thus
$$
       G_v-G_m=R+E,\qquad
       \mathbb E_m\operatorname{rank}R\le C A\theta,\qquad
       \mathbb E_m\|E\|_1\le C A\beta^{-12}.                         \tag{3}
$$

For the small singular count of $G_v$, retain short pieces whole.
In each longer piece keep the two $d_*$-ends, deleting only the open
middle between them. At the original cuts join the resulting
neighboring pieces in their original order. This gives disjoint
consecutive intervals, each of length at most $9d_*$. In particular
two cuts can be in **one** interval if the middle piece is short.
Use the actual reflected double of each such interval. The direct
sum of its join matrices differs from $G_v$ by expected rank
$C A\theta$ plus expected trace error $C A\beta^{-12}$.
Indeed the response replacement was just proved. The stencil
changes on the two legs at the original cuts are identical.
In the compressed full resolvent in $L_1$ the new mirror bonds
and removed hops are at least $d_*-1$ from every original cut,
also along paths through exterior mirrors. Add the deleted middles
as separate doubles when comparing stencils. The resolvent identity
and exponential conjugation in mass increment §3 give operator
error $C e^{-c d_*}$ in the multiplier, multiplied by a trace
factor at most $C A/v$. If no piece was shortened this error is zero.

On each new interval the inverse formula in mass increment (3)
bounds its join inverse by $C/u_0$ outside expected rank $C A\theta$
using bands (2) at its **joined length**. Discard trace errors
above $\beta^{-3}$, costing expected rank at most $C A\beta^{-9}$.
Since $\beta^{-2}+\beta^{-3}<c u_0$ eventually, interlacing gives
$\mathbb E_m\#\{\sigma(G_v)<\beta^{-2}\}\le C A\theta$.

Truncate the log at $\log\beta^{-2}$ as in mass increment §4.
On the common bounded norm range its variation is $O(\ell)$ and
its Lipschitz constant is at most $\beta^2$. Thus (3) costs
$C A\theta\ell$ in expected truncated sum. On returning to the
true logs the loss at $v$ costs at most the same by the count and
$\|G_v^{-1}\|\le C/v$. At $m$ the loss is at least $h/2$ per slot
below $e^{-h}$. Finally
$$
        \log|\det G_v|-\log|\det G_m|
                    = L(Y)-\sum_{J\ {\rm pieces}} L(J)
$$
by finite cycling. This proves (2).

Apply (2) to two equal lengths. If $2^a j$ is the largest such
multiple at most $N/2$, then $2^a j>N/4$ and
$$
 l_j\le 2^{-a} l_{2^a j}
       + C A\theta\ell\sum_{\substack{1\le i\le a\\\rm doublings}}2^{-i}
 \le C A(j s+\theta\ell)
$$
by mass increment (2) at the final length. Nonnegativity follows
slotwise. This proves (1).

## 2. Short intervals with two tested ends

For every $24d\le k\le N/2$, let $X$ have length $k$. With the
two outside compressions $W^{(d)}_{X,m}$ and the counting function
$n_h(B)=\sum_{j\ {\rm slots}}\min(1,e^h\sigma_j(B))$ of
[prescribed half (1)–(6)](overlap_length_boundary_dec22.md), we have
for a fixed sufficiently small $c>0$
$$
 \boxed{\displaystyle
 \mathbb E_m n_{2h}(W_{X,m}-W^{(d)}_{X,m})\le C A\tau^3,
                 \qquad h=c\tau d .}                                \tag{4}
$$

Indeed choose an integer $j$ uniformly in $[k/3,2k/3]$ and
split $X$ into lengths $j,k-j$. For either of these two intervals
separately use the three-piece cut at depth $d$. In (2) drop
the two outer $l_d$ terms. The mean of $l_j-l_{j-2d}$ costs at
most $C(d/k)A(k s+\theta\ell)$ by telescoping, (1) and
nonnegativity. Thus the expected number of inverse slots above
$e^{2h}$ costs at most
$$
          C A\frac{d s+\theta\ell}{\tau d}\le C A\tau^3,
$$
since $\theta\ell/(d s)\to0$ and $h/\ell\to\infty$. The
transmissions on the two $d$-ends are bounded by $e^{-8h}$
outside this same order of expected rank by prescribed half (2).
The retained part in its response formula (5) costs expected
trace norm $C A e^{-6h}$, including the exponentially small
row corrections, by translated tests (2). This proves (4) for
each of the two random pieces with their own outside compressions.

For the remaining cut between them, the interior responses now
agree with the adjacent $d$-compressions outside expected rank
$C A\tau^3$ up to norm $e^{-2h}$. The comparison of the multiplier
with the one on the actual union of length $2d$ has error
$C e^{-cd}$ as in §1. The inverse of the short join is bounded by
$C/u_0$ outside expected rank $C A d u_0^4\le C A\tau^3$.
Hence the actual inverse can be retained through $\beta^2$ with
this order of expected rank removed. To account for the factor
$\beta^2$ here, use the random-piece estimate above first at
twice the stated $h$, reducing the final $c$ if needed. The
subtraction in prescribed half (5) then costs at most
$C A\beta^2 e^{-4h}$ in expected retained trace norm using
the small exterior-to-interior row. The outer compressions are
the two specified ones independently of $j$. This proves (4).

## 3. Comparing the same samples to zero mass

Use the exact tests at [the ends (1)–(6)](overlap_doubling_ends_dec22.md)
including their reversal and the extra slice test in
[tree §3](overlap_doubling_tree_dec22.md). Put
$H_0=A\beta^{-1-1/3000}$. For every even $q$ and mass with
$$
 \boxed{\displaystyle
 \beta\le q,\qquad k=\lfloor N/q\rfloor\ge24d,\qquad
 m=e^{-t},\qquad t\ge C_0(k+1)(\ell+\log(k+1)),}                     \tag{5}
$$
all these tests have **bounded expected level per leaf** of
length $k$ or $k+1$, under the lifted thermal probability at $m$.
The only $q$-dependent estimates needing replacement in that proof
are (4) here and the following change of mass.

For $2\le |I|\le k+1$ let $x_i=\log^+(1/\sigma_i(b_{I,0}))$.
Use [mass comparison (2),(5)](overlap_frequency_mass_dec20.md)
and take its fixed $\epsilon>0$. By increasing $C_0$ we obtain
$$
 \begin{aligned}
 \#\{i:x_i>\epsilon t/2\}&\le C(k+1)^2+C A\beta^{-20},\\
 \mathbb E_m\sum_{i\ {\rm slots}}(x_i-\epsilon t/2)_+
      &\le C A (k+1)^3 e^{-c t/(k+1)}
                + C(k+1)^3(1+\log N)\le C A\beta^{-2}.             \tag{6}
 \end{aligned}
$$
The first term in the second line integrates the exponential
part of that counting bound. The second stops the remaining
count at $C(|I|+S_I)$ using translated tests (2). It is bounded
as claimed by $k+1\le 2N/\beta$ and $\log N\le C\beta$.
The factor $\log(k+1)$ in (5) pays for $(k+1)^3$ in the
exponential term. The factor $\ell$ pays any prescribed fixed
power of $\beta$ there.

Mass comparison §2 now bounds the expected log ratio on the
double and expected weighted trace difference from $m$ to zero
by $C H_0$. Indeed its dyadic sum of the counts at
$\epsilon(t+j)$ with weights $j^{1/8}$ is bounded by a constant
times the surplus sum in (6) by summing separately at each $x_i$.
The low-slot determinant terms cost $C A(k+1)e^{-t/2}$.
At frequency cutoff zero the inverse split in that proof gives
rank at most twice the first line of (6) plus trace norm at most
$C A e^{-c t}$ for the response difference. Thus (4) supplies
the $n_h$ test at both masses. For every dyadic split of the
leaf the zero-mass loss without its trace terms is bounded by
the corresponding loss at $m$ plus the double log ratio of the
leaf by monotonicity on the pieces. Sum the expected tests with
the same $(1+\log b)^{-2}$ weights as in the ends proof.
The individual end and auxiliary tests use only their specified
layers and the original conditional split at that cut, so all
their bounds continue to hold. The other splits integrate to
one. This establishes the assertion in (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
