# A moving retained start for the periodic chiral signal

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This compares the periodic paired
test of [Periodic testing](periodic-testing.md) to an ordinary
pure chiral pair on the same torus and fixes an order of
growth for the retained start. Use the increasing schedule
and the inputs of [Paired density](paired-density.md).
Use the pure columns and their finite coordinate bounds of
[Mass ratio](mass-ratio.md), [Products (6),(7),(10)–(12)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
on the selecting AP box, and the common absolute one- and
two-occurrence estimates of [Functional §2](../mass_gap_20261227/gap_periodic_functional_dec27.md)
for **ordinary** preparation on the smaller box. Include
the cover reserves used there. No marked estimates on a
paired trajectory enter the comparison.

## 1. Signal and answer

Use the fixed periodic torus $T$ of side $d$ in Periodic
testing. Use the larger AP selecting box $L$ to obtain the
physical column coordinates $G_2 v_+$ at each regulator,
with $v_+$ and $G_2$ as in Mass ratio (1). Any common fixed
nonzero conversion to the physical mass units is understood.
On the original microscopic start $N$ these coordinates
give **exactly** the two pure marks with coefficient
$z_2=a_N Z_2$ for each, on profiles $f,g$ as in Periodic
testing. The sign-reflected version uses $G_2 v_-$.
Keep the same finite coordinates at a retained start $t$,
using the physical AP maps for that start, with its actual
masks. No assertion of microscopic purity at $t$ is needed.

Write $S_N$ for the undivided integral of the pair on the
ordinary microscopic start, multiplied by $e^{-U_0^{L,0}}$
of Paired density at volume $d^4$. Write $\widetilde S_{N,t}$
for the retained pair on the paired preparation times
$e^{-U_0^{L,1}}$. Here and below $M_s=M_{0,s}=a_0/a_s$,
$V_s=V_0 M_s^4$. On the common tail, at $t<N$ sufficiently
large, for each $0<\gamma<1$ and $\delta>0$,
\[
  |S_N-\widetilde S_{N,t}|
      \le C M_{t-1}^{-1/20}
            + C_{\gamma,\delta}
                \exp(C_{\gamma,\delta}M_t^{4+\delta})
                                 2^{-\gamma(N-t)} .                  \tag{1}
\]
For the explicit growth bound we use the step size estimates
in §3. At fixed $t$ one can use a constant depending on $t$
instead. Thus the iterated limits for $s$ in Periodic testing
agree with those of $S_N$, whenever they exist, and a lower
floor on the latter passes to the former. With a moving start
the error can be made
\[
                     O_\eta(N^{-1/80+\eta})                          \tag{2}
\]
for each $\eta>0$. Here $N$ is **depth**, not inverse spacing.
This is a rate of *comparison*. Neither convergence of $S_N$
to its limit nor the size of that limit is estimated by (2).

## 2. Comparing the two physical starts on the periodic torus

Use Products (6) for the singletons. On $L$ their difference
below $t$ has bound
\[
    C M_s^{-1+\epsilon} M_{s,t-1}^{-1/20}
      = C M_{t-1}^{-1/20} M_s^{-1+\epsilon+1/20}.
\]
Set $\lambda=M_{t-1}^{-1/20}$. The scalar at a single
occurrence vanishes by charge modulo four on both ordinary
geometries. The finite mass coordinates are bounded. In
particular the estimate applies to the combination defining
the actual pure mass. The sum over roots is **not** taken
in this singleton bound.

Here are details of lifting the small factor to $T$. For
$s=t-1$ compare the two starts separately by Functional
(3)–(4) on the ordinary integration. The resulting side
difference of the change of starts is bounded by
$C e^{-c u_s}M_s^{-1+\epsilon}$ there, since the extra
factor $M_{s,t-1}^{-1/20}$ is one. For $s<t-1$ linearity
gives (3) there for the change of starts itself. Its full
$L$ input has the displayed small bound. Equivalently
divide the change by $\lambda$ and use
$K_s=C M_s^{-1+\epsilon+1/20}$. The initial side error
at $t-1$ is then bounded by $C e^{-c u_{t-1}} K_{t-1}$.
Propagate this error with $\prod B_i$ and use the sum in
Functional (4) for the new errors. In particular on $T$
the singleton difference is at most
$C\lambda M_s^{-1+\epsilon+1/20}$. The argument requires
linearity in the entire singleton with the background
held fixed. Bounding the two starts separately at each
step would not prove this estimate.

The supports are fixed and disjoint. For a two-label
connected array or its emitted scalar the large-$s$ cover
gain on $T$ is $\exp(-c M_s^{19/20})$ by the same support
proof as Products (10). Indeed both descendant points are
needed on the shorter torus, and their periodic distance is
bounded below. At and above $t-1$ use the individual mixed
estimates of Functional (5), with no initial mixed entry.
Their sum, including $V_s$ for the scalar, is
$O(\lambda)$ since
$\lambda^{-1}\le M_s^{1/20}$ there. Below $t-1$ the
single mixed input is propagated linearly and each
two-singleton forcing difference has one changed singleton.
After dividing by $\lambda$ both singleton bounds grow at
most polynomially in $M_{s+1}$. The induction of Functional
(5) therefore gives the same exponential gain with a smaller
$c$, also for the emitted scalar, and finitely many remaining
steps cost a constant. Counting $V_s$ roots leaves a summable
sequence. The two profiles admit no common local subtraction.
These statements retain the joint scalar generated in the
integration itself.

At the terminal level expand over the singleton partition
and the mixed partition with the common density and the
emitted scalars. The difference is $O(\lambda)$ by the
preceding estimates and the undivided terminal upper bound.
The individual readings are bounded. This proves the first
term of (1). It uses only ordinary scalar and mass estimates
on $T$ and makes no comparison of inverse propagators.

## 3. Changing the preparation at the retained level

Use Paired density (5) on the entire retained pair. At a
fixed $t$ it gives the second term in (1) with a constant
depending on $t$. To give a moving choice we detail the
dependence. In this step use the rooted and total hit
bounds of the unmarked histories and the delays of
[Integration (3)–(5)](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md)
also for the permitted neighboring data of Reflection.
In particular include the fixed-ratio constants of the
unrestricted absolute density estimate in these delays.

At level $t$ each projected exterior operator has norm at
most one, the reference wedge has unit norm, and the sum
of regular costs and the total packing costs are at most
$V_t$ times their rooted and hit bounds. The absolute
clipped gauge cost is at most $C'_{J_{t+1}}(1+x_t)V_t$
by the bounded link price as in [Fixed vacuum (1)](../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md).
Here $x_t$ denotes the running inverse coupling. For a
changed entry pay another rooted or hit factor, $V_t$,
and the numerical step loss of Paired density §2.
The latter before absorbing in an exponential can be
taken of the form $C'_j x_t^{C'_j}$. The bounds for the
winding part in (2) there are already uniform after fixing
$\gamma$. For the ordinary fitted part the loss just
displayed multiplies $2^{-(N-t)}$. The scalar changes
between compensating at $t$ and at zero use
\[
    \sum_{s<t} C'_j(1+\log x_{s+1}) V_s
\]
in the exponent. In a difference use also Paired density
§2 and (9) of Reflection below $t$, retaining one changed
factor. For $s<t<N$ these scalar steps do not include the
heat startup.

For any $\delta>0$ all these absolute exponent costs are
at most $C_\delta V_t M_t^{\delta}$, allowing a smaller
$\delta$ first to absorb the external polynomial factors.
In fact $x_t=O(1+\log M_t)$, each prescribed $C'_j$ is
at most $(1+\log\log x_t)^{1/10}$ on the delayed tail,
and $\sum_{s\le t}V_s\le2V_t$. The operator multiplying
the density costs at most $\exp(CV_t)$ by Products (12).
It is the same at both starts of this comparison, acting
at $t$ before any substitutions below. This proves the
second term of (1).

For $0<\eta<1/80$ take $0<\alpha<1/4$ with
$\alpha/20>1/80-\eta$ and then $\delta>0$ with
$\alpha(4+\delta)<1$. Take the last $t$ with $M_t\le N^\alpha$.
Then $t=O(\log N)$ and $M_{t-1}=N^{\alpha-o(1)}$ by the
upper bound on the two consecutive ratios in Integration (3).
The second term of (1) is exponentially small in depth,
and the first gives (2).

The same estimate allows a bounded sequence of AP mass
coordinates converging only along a further subsequence.
For the physical identification take the iterated limits
with the coordinates of Mass ratio (6). In particular, if
the ordinary periodic lower estimate of [Undivided pair (3)](undivided-pair.md)
is proved with the corresponding marked and unmarked
inputs, (1) supplies the change to the paired test in
Periodic testing. The hypothesis on a small AP box in
that result is separate. All these comparisons concern the
original physical zero-mass trajectory. The real comparison
mass is used only inside the second preparation.

## 4. Testing a lower endpoint without roots

Let $x\ge0$ be a candidate **strict** lower endpoint for
$\xi$. Use bounds on the actual ordered readings. Let $B>0$
bound the compensated AP vacuum from above, $S$ bound the
modulus of the original compensated pair from below and
$P,H,D$ bound respectively the change of preparation including
the retained start, the sum of the fitted shell errors, and
the movement error. Weight the last two with their actual
quadrature and fit coefficients before summing. Let $F$ bound
the AP reading (1) of Periodic testing with the true physical
scalar subtracted. For example use its §3 bound on the combined
vector, scalar error and remainders, independent of the value
of that scalar. A sufficient test is
\[
      y=S-P-H-D-Bx>0,\qquad y^{16}>B^{15}F .
\]
Indeed if $\xi\le x$, (4) of Spin reflection and the triangle
inequality give $y\le B^{15/16} F^{1/16}$. Substitution of
an arbitrary trial number in $F$ changes this argument.

[paired_bounds.py](paired_bounds.py) checks these strict
inequalities in rational arithmetic and computes the finite
propagation and scalar-sum bounds of Paired density (1),(3)
from supplied caps and losses. [The test](test_np_paired.py)
also computes the exact envelope by enumerating the level of
the first active cap. The arithmetic does not furnish the
input bounds.
