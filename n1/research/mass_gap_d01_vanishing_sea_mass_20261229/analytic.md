# Removing the extensive scalar before summing mass insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

Use [Start](start.md) and the unscaled ket of [Source §1](source.md).
We work only from $N$ to $s$. The lower steps have their original
probability kernels. Zero-source reference data at **all** levels are
those of the massless calculation. The marked calculation is a
representation of a different bare action relative to that fixed
reference. There is no change to a fit during propagation.

## 1. Finite Taylor orders with a bound independent of order

Take the regular exponent and exceptional entries, including every
assignment, predicate and negative test, of
[Step §§1–3](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
For the additional increments use six derivatives, two moments and
the cover exponents of
[Local §2](../overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md).
The restriction of orders and the fixed-$J$ changes to the initial
raw step are those of that section and
[Interval §§2–3](../overlap_adjoint_20261205/overlap_window_interval_dec28.md).
The linear operation on a singlet includes extraction of the
short scalar and its mask correction. This removes the constant
at identity in each short regular scalar, leaving a numerical
factor in the exponential. Use the exact scalar extraction of
[Linear §§1–4](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
and [Connected §§1–3](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
In particular a scalar with a failed test cannot just be pulled
out of that test. Its compensating term is still attached.

Put $a\sum_{x,\sigma} Z_\sigma(x)$ on the first raw list, on
the left of the input ket. To order $n$ one may replace the
single coefficient $z$ by a sum of $n$ commuting square-zero
variables. The coefficient of their full product in any formal
output divided by $n!$ is its ordinary Taylor coefficient.
This can also define the calculation one finite order at a time.

Here are the details about the norm in this use of Connected.
Use the **same rooted decomposition** of a mass occurrence each
time. Retain a separate location for each original insertion.
At a merge one can average the choices of first mass root over
the label order, or store an ordered incident root in each
ordered multilinear term. These are choices of support records,
with the corresponding mask corrections of Linear. Fix the
choices by the inputs to each operation independently of the
external names. For each degree take the sum of costs per anchor,
with all other positions included, as in Connected (1). Give a
coefficient of degree $n$ weight $(2\rho)^n$.

For specificity, the same majorant can be obtained by using $M$
independent names, all with weight $2\rho/M$. A sum on each
subset of $n$ names has the $n!$ above. The resulting weight on
an ordinary Taylor coefficient is $(2\rho)^n (M)_n/M^n$ for
$n\le M$, where $(M)_n=M(M-1)\cdots(M-n+1)$. Alternatively at
an ordered multilinear operation of arity $k$ with degrees
$n_1,\ldots,n_k$ the number of allocations of the $n$ names
is $n!/\prod_i n_i!$. Division by $n!$ gives precisely the
Cauchy product of ordinary coefficients. We use the latter
argument also with distinguished, separately square-zero
indices. An occupied entry cannot be used twice with the same
name. Repeated raw coordinates already vanish after the fixed
ordering within their list. All these restrictions are imposed
before the independent positive majorant. The symmetric
multilinear coefficient in Connected (3) already includes the
$1/k!$ from polarization. There is no further factorial in
the product bound.

The asserted uniformity in this argument is in **mass** order.
The higher orders of the unmarked calculation stay fixed on
the plateau. Connected §3 uses repeated inputs at fixed
derivative and cover reserves, including unboundedly many
intersecting marked supports. The only changes with the
incoming index here are the constants of Local §2 and the
initial raw end and common chart estimates of Interval.
The linear term sums $L^4$ children, the nonlinear term uses
one inherited root with the other inputs at hits. The hit
conversion spends one unit of input cover. Path lengths,
derivative anchor changes, slot choices and the change of
masks in the two connected sums use the same spare reserves
there. There is no requirement of derivatives in the gauge
field of order equal to the number of mass derivatives.
With this fixed $J,L$ one can bound every such one-step
polynomial by a common $p\le P_N$, increasing it to include
the fixed factors for arity at least two. In particular the
nonlinear bound is
$$
             \sum_{k\ge2}p^{k-1}D^k\le2pD^2,\quad pD\le1/2 .       \tag{1}
$$
Here $D$ is the input increment norm. Extracted numerical
terms never enter $D$ at the next step.

## 2. Two different linear estimates

Write $h_j=P_N^0(2\rho)a_j$ with a **fixed polynomial bound**
$P_N^0\ge1$ in this formula. For the degree-one mass direction
the per-anchor bound is $h_j$ by
[Probe (2)](../overlap_adjoint_20261205/overlap_window_probe_dec28.md).
Indeed both signed placements there have weight $a$ per site
and $L^{s-j}=a_j/a_s$. It is the product of the actual
charged columns, including their orientation errors, that
costs only a polynomial over the interval. This estimate
includes the raw start. No single such insertion gives a
numerical scalar by charge two modulo four.

Let $G_j$ be the sum of the costs at degrees at least two,
including the newly extracted numerical terms at that step
per anchor. All degrees use even singlets. From Connected (2),
Local (4) and (1), for $N$ sufficiently large,
$$
 G_N=0,\qquad
 G_j\le C_J L G_{j+1}
       +2p(h_{j+1}+G_{j+1})^2,\qquad
                         G_j\le16p h_j^2 .                         \tag{2}
$$
For the last assertion require $C_J/L\le1/2$ before fixing
the ratio. Increase $N$ to have $16p h_s\le1/2$.
Then $G_{j+1}\le h_{j+1}$, $p(h_{j+1}+G_{j+1})\le1/2$
and the two terms are bounded by $8p h_j^2$ and
$8p h_j^2/L^2$, respectively. The estimate is simultaneous
in every Taylor truncation. Using $C_J L$ also for the
degree-one part would introduce an uncontrolled $C_J^{N-s}$.

Consequently at every step $j$ the nonempty mass increments
have total norm at radius $2\rho$ at most
$$
                   H_j=P_N\rho a_j .                              \tag{3}
$$
The same bound with a scale polynomial converts to a hit.
It is smaller than any inverse power of $1+y$, uniformly
in $s\le j\le N$. In contrast the sum of extracted scalar
costs over the lattice can be as large in our bound as
$$
        C_d P_N\rho^2\sum_{j=s}^{N-1} a_j^{-2}.
$$
This is finite for each $N$. We do **not** expand its
exponential in an estimate uniform in the cutoff.

## 3. Exact normalization

Write $b_N(z)$ for the sum of the additional numerical
exponents through $s$. At each finite $N$ they are convergent
at radius $2\rho$ by (2). Factor out $e^{b_N(z)}$ from every
coefficient, including every occurrence of the vacuum. This
is exact for truncated formal series and hence for the
analytic values. In detail, at fixed $N$ the residual series
converge absolutely in the integrated norms by (1)–(3) and
the final evaluation below. Multiplication by the exponential
of the numerical series is legitimate at that $N$. Each
Taylor coefficient agrees with the undivided source
polynomial by the square-zero construction, so their sums
agree. The extraction uses the same unmarked scalar at zero,
with $b_N(0)=0$.

Let $A_s$ contain the level-$s$ links and tags and any
remaining draws down to zero. For a vector density below
we denote by an arrow the pushforward to these data, and
use variation with the Hilbert norm on the whole output.
Claim
$$
 \left\| (A_s)_*
   \frac{(e^{-b_N(z)}T^m_s-T^0_s)\,d\mu}{\mathcal Z_0}
                       \right\|_{\rm TV}\le P_N\rho .              \tag{4}
$$
Use [Variation §4](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
and [Probe §3](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
at this fixed $s,d$. The unmarked scalar divided by the
original vacuum has bounded exponential there. The absolute
unmarked regular and packing evaluations, with their actual
slot weights and branch sums, cost at most $\exp(C_s V_s)$,
where $V_s=(d/a_s)^4$. A positive-degree term of the residual
has at least one of the increments (3). The extra absolute sum
is bounded by $\exp(C_s V_s H_s)-1$ times the unmarked majorant
by expanding the regular exponential and summing the disjoint
entries with a marked choice. This proves (4), also with an
absolute Taylor sum in the difference. In (4) the integration
over the finer histories is **inside** the norm. Adding the
lower conditional draws has cost one.

Reading the empty entry of (4) gives
$$
      \left|e^{-b_N(z)}\mathcal Z_m/\mathcal Z_0-1\right|
         \le P_N\rho .
$$
In particular this quotient is bounded away from zero on
the stated tail. Divide the residual by this quotient. By
[Source (5)](source.md) and the fixed complete-line evaluation
we obtain
$$
 \boxed{\quad
 \left\|(A_s)_*\left(\frac{T^m_s}{\mathcal Z_m}
                   -\frac{T^0_s}{\mathcal Z_0}\right)d\mu
       \right\|_{\rm TV}\le P_N\rho,\qquad
            \int d\nu_m\le C_{s,d} .\quad}                         \tag{5}
$$
In the first expression the differential belongs inside
the pushforward. The same estimates apply after the physical
scaling of each output slot by $\sqrt{1-m}$, since the
dimension is fixed and $m\le a\rho$. Equation (5) holds
also for $0\le z\le\rho$. It proves convergence on the
retained data. Extra measured arguments on the finer links
will require separate estimates.
