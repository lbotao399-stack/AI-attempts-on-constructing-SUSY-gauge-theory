# One real target for the separated Ward condition and the compensated vacuum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C18.
Operator Li Botao. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [periods (3)](overlap_division_periods_dec24.md)
and [first boxes (1)](overlap_division_small_dec24.md).
We give the selection in [November (123.7)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
in the thermal, fixed-collar setting.

## 1. A common set of cutoff depths

Start with any strictly increasing prescribed sequence
of positive depths. At each fixed exponent $i$, restriction
to $|z|\le9/10$ is a compact family after closure in
the uniform norm by first boxes (1), Cauchy's estimate
and Arzelà–Ascoli. Diagonal extraction gives a single
sequence $N_j$ along which $D_{i,N_j}$ converges uniformly
there for **every fixed** $i$. Denote the corresponding
limit by $D_i$. It is holomorphic in the open disk,
nonnegative on the real interval, bounded by $e^{M V_0}$
and has value at least $e^{-A V_0}$ at some real $y_i$
with $|y_i|\le1/8$. In this paragraph and the next
$V_0=n_0(i)^4$ depends on the exponent.

For clarity, let $a$ run over the zeros with multiplicity
in $|a-y_i|\le1/2$. This is a finite set. For each zero use
the factor in the disk of radius $r=3/4$ about $y_i$,
$$
       B_a(z)=\frac{r(z-a)}
                        {r^2-\overline{(a-y_i)}(z-y_i)} .
$$
It has modulus one on the circle.
Divide $D_i$ by the product, obtaining $F$ with
$|F|\le e^{M V_0}$ by the maximum principle. For the
number $q$ of these zeros,
$$
  q\log(3/2)+ M V_0-\log|F(y_i)|
      \le M V_0-\log D_i(y_i)\le(M+A)V_0.
$$
The nonnegative harmonic function $M V_0-\log|F|$
on the radius $1/2$ disk is at most three times
its center value at $|z-y_i|\le1/4$ by Harnack.
For $0<t<1/8$ real,
$|B_a(t)|^{-1}\le 2/|t-\operatorname{Re}a|$.
The integral of its logarithm costs at most
$(\log2)/8+\int_{-1}^{1}-\log|u|\,du<4$,
since $|\operatorname{Re}a|\le5/8$. Hence
$$
  \int_0^{1/8}\left(M-\frac{\log D_i(t)}{V_0}\right)dt
      \le \frac{4(M+A)}{\log(3/2)}.                                 \tag{1}
$$
Point zeros can be assigned infinite deficit. Formula
(1) is an integrated inequality for nonnegative
functions, valid independently of $i$.

## 2. Choice of the physical data

Apply Fatou's lemma in (1), for example to the period
exponents in any fixed increasing sequence $i_l$.
For almost every real $t\in(0,1/8)$ the lower limit of
the deficits is finite. Also $D_i(t)>0$ for every
fixed exponent outside a countable set. Remove the
countable exceptional set in [trajectory §3](overlap_occupied_trajectory_dec24.md)
after the linear change $x_*=x+R_xt$. The very same
target now gives the finite Ward zero at distance $1/3$
and the simultaneous inverse coupling and wave fit at
all depths and periods. We may carry out this selection
for any fixed countable collection of increasing period
sequences, by intersecting the full-measure sets.
The subsequences selected within them can differ.

Choose one such $t$ once. For one prescribed sequence
take a subsequence of its periods on which the deficits
are at most $H_t<\infty$. At each retained period the
uniform convergence from §1 gives
$$
 D_{i,N_j}(t)\ge\tfrac12 e^{(M-H_t)V_0}
                    \ge e^{-w_0 V_0},\qquad
            w_0=|M-H_t|+\log2,                                     \tag{2}
$$
for all sufficiently large $j$ depending on $i$.
At every other fixed period the same conclusion holds
with a period-dependent constant by $D_i(t)>0$.
In particular the common target is chosen in the
original displacement interval. Neither the microscopic
collar nor any threshold or auxiliary column is redefined.

## 3. Every intermediate resolution

For levels $0\le s\le N_j$ put
$D^{(s)}=e^{-u_s}\mathcal Z$ at this target.
Use [reset (1),(7)](overlap_occupied_reset_dec24.md),
with the microscopic constant restored only at entry.
Since $V_s=L^{4s}V_0$,
$$
 \begin{aligned}
 -\frac{\log D^{(s)}}{V_s}
    &= -\frac{\log D_{i,N_j}(t)}{V_s}
                       +\frac{u_s-u_0}{V_s}\\
    &\le w_0 L^{-4s}
       + C_{L,h}\sum_{\substack{0\le r<s\\\mathrm{levels}}}
                  L^{-4(s-r)}(1+\log x_{r+1})\\
    &\le w_0 L^{-4s}+\frac{C_{L,h}}{L^4-1}(1+\log x_s).             \tag{3}
 \end{aligned}
$$
All powers are per site of the **observing** level $s$.
The bound is independent of the total depth and selected
period after the onset in (2). Together with first boxes
(1) it estimates the density divided by its full vacuum
in essential supremum by
$$
 \exp\left\{\left[C_{L,h}(1+x_s)+w_0L^{-4s}
       +\frac{C_{L,h}}{L^4-1}(1+\log x_s)\right] V_s\right\}.        \tag{4}
$$
For any fixed finite set of observing levels and each
fixed retained torus this is a cutoff-independent bound
for arbitrary terminal operators in terms of the integral
of their norms against the unweighted law of the links
and tags. The same inequality applies at any level with
the displayed level dependence. A sharper scalar result
holds on the full physical family without selection:
for a bounded gauge test on the retained raw links the
absolute normalized expectation is bounded by its
supremum by positivity of the marginal.

For an increasing diagonal one can require $N_j$ to
exceed any prescribed finite function of the selected
period, and retain all smaller fixed periods already
selected by taking the maximum of their finitely many
onset indices at each stage. Equations (2)–(4) then hold
on every one of those earlier selected tori as well.

The exponential in (4) remains for a general local
operator. Thus (3) settles a vacuum lower bound on this
family, while controlling normalized local readings
uniformly in the volume requires an additional argument.
No bound on the full physical source hierarchy or C18
completion is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
