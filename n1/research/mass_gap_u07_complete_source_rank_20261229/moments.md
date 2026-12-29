# Keeping the probe estimates with a fixed occupied output

Use [Conditioning](conditioning.md) and the precise raw probes of
[Readings §§1–4](../overlap_adjoint_20261205/ObserverRank/readings.md).
Fix $s,d$ first. Use an interior $q$, $K_q=\lceil\sqrt{\log x_q}\rceil$,
$t=q+2K_q>s$, $M=M_{q,t}$, $V_j=(d/a_j)^4$ and the same $k$
separated centers, $c_d V_q\le k\le C_d V_q$.
Write $B_q=p_q^C x_q^C M^C$ for costs with exponents allowed to
increase a fixed number of times. In particular
$\log B_q=o(x_q)$ and $B_q V_t/k^2\to0$. Constants may depend
on $s,d$. The test level $t$ stays fixed while $N$ tends to
infinity. This order matters for both proofs below.

Let $f_i,g_i$ be the negative and positive one-slot rows at center
$i$ with their two charge partners. Use $T$ of Conditioning (2).
On the support of $\lambda_A$ put
$$
 Z_{ij}=(1-m) f_i T C^{-1}g_j^T,\qquad S=\operatorname{tr}Z,\qquad
 H_Z=\sum_{i,j}|Z_{ij}|^2 .
$$
Write $\mu_*$ for the **ordinary**, unconditioned vacuum mean
of the sum with $K$ in place of $T$. Then for all large interior
$q$, and sufficiently late cutoffs depending on $q$, we claim
$$
 |\mu_*|\ge 2k/\pi^4,\qquad
 \int \big(H_Z+|S-\mu_*|^2\big)\,d\lambda_A
          \le C_{s,d} B_q V_t .                                   \tag{1}
$$
In particular no lower bound on $\lambda_A(1)$ is needed. We prove
this with the same hypotheses as Readings. The new step is to
compare **two evaluations at the fixed level $s$** of the same
vector generated above it.

## 1. A terminal change of reading at zero mass

Use distinct square-zero odd labels for the $4k$ occurrences,
including partners, and keep degrees zero through four. At $t$
use the linear exponent of Readings §2. There is no new
coincidence term. In source order let $L$ denote the massless
generating function of the ordinary readings, normalized by the
unmarked vacuum. Define $L_A$ by additionally testing the fixed
signed complete word $A$ at level $s$. Equivalently, on each
input history include its rows $B_{s,t}B_{t,N}$ after the test
list. This is the exact centered substitution, as the slots
are the original centered ones and $A$ is an output coefficient
at $s$. It does not require propagating an $s$-level field
backwards as a local insertion at $t$. Use the same Lebesgue
or Haar integrations and the same unmarked divisor in both
evaluations. Both polynomials have only even degrees. Write
$\alpha=L_A(\varnothing)$, with $0\le\alpha\le C_{s,d}$ and
$L(\varnothing)=1$.

In this truncated algebra there is a unique even $R_A$ with
$L_A=L R_A$. Its degree-zero coefficient is $\alpha$. The
estimates needed for the other two degrees are
$$
       \sum_{|I|=j}|R_A(I)|
          \le C_{s,d} B_q M_{s,t}^{3j/4},\qquad j=2,4 .             \tag{2}
$$
Take one ordering per label set throughout. To see the bound,
perform the common integration through $s$ and factor off the
**same** scalar exponential with positive label degree on all
steps down to and including the formation of the output at $s$.
The exponent is numerical, independent of the terminal
coefficient. This operation on the open vector precedes both
evaluations. In the notation of Readings §2 the nonnumerical
root costs at this stop are bounded by
$A_s(j)\le B_q M_{s,t}^{3j/4}$ for $1\le j\le4$. Their sum
already counts all assignments inside the root bound. In
particular a partial scalar discarded at an earlier step is
not inserted as a new marked occurrence at a later one.

For precision, the estimates used here are the coefficient
bounds of [Connected §§1–3](../overlap_adjoint_20261205/overlap_division_connected_dec24.md)
and [Products (7)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
with the per-child and hit sums of Readings (3)–(4).
They hold at this intermediate $s$ before any final evaluation.
At $s$ take the absolute regular exponential and packing
evaluation with that scalar removed. As in
[Variation §4](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md),
the cost of the unmarked evaluation with its vacuum divisor is
bounded by a constant depending on $s,d$. The output norm, all
row and cover costs at $s$, and the sums over its $V_s$ possible
anchors are fixed. At degree $j\le4$ at most $j$ occurrences
are marked. For any composition $j_1+\cdots+j_l=j$ with
positive parts, sum over their assigned roots and bound by
$C_{s,d}\prod_\nu A_s(j_\nu)$. Dropping disjointness only
increases this majorant. Reading $A$ costs at most the Hilbert
norm of that output, since it is a signed coordinate in paired
order. The empty reading costs the same bound. Thus both
residual degree sums are bounded by $C_{s,d}B_q M_{s,t}^{3j/4}$.
The residual empty reading of the denominator at degree zero
is one. Form its truncated inverse by the finite geometric
formula. The canceled numerical exponential has disappeared,
and the degree sums of products are bounded by products of
degree sums. This proves (2), including for $\alpha=0$.

## 2. What cancels in the two double sums

For an ordered pair $a,b$ write $L_{ab}=L(a,b)$ and
$r_{ab}=R_A(a,b)$. In the source convention of Readings the
two- and four-slot identities are
$$
 \begin{aligned}
 L_A(a,b)&=\alpha L_{ab}+r_{ab},\\
 L_A(a,b,c,d)&=\alpha L(a,b,c,d)+R_A(a,b,c,d)\\
   &\quad+L_{ab}r_{cd}+r_{ab}L_{cd}
       -L_{ac}r_{bd}-r_{ac}L_{bd}
       +L_{ad}r_{bc}+r_{ad}L_{bc}.
 \end{aligned}                                                      \tag{3}
$$
All letters have independent odd labels even on the same center.
The global reversal sign is multiplicative on the even blocks.
In the complete list $(f_i,f_i',g_j,g_j')$ both within-center
$L$ pairs vanish by charge. Each remaining product has a crossed
$r$ pair. Its two labels determine $i,j$ with bounded multiplicity,
and the other factor is bounded by the one-pair maximum of
Readings (2). The four-letter $R_A$ sum uses (2) directly.
Since $M_{s,t}^3\le C_{s,d}V_t$, Readings (5) gives
$$
     \sum_{i,j}|L_A(f_i,f_i',g_j,g_j')|
        \le C_{s,d}B_q V_t .                                      \tag{4}
$$

For $(f_i,g_i,f_j',g_j')$ put $\mu_0=\sum_i L(f_i,g_i)$
and $\tau_0=\sum_i L_A(f_i,g_i)$. Simultaneous charge
partnership gives the complex conjugate on the second pair,
also for $L_A$. This follows at positive mass from (3) of
Conditioning and quaternionic reality, then at zero by the
finite undivided polynomial identity. Thus the two *uncrossed*
products in (3) sum to
$2\operatorname{Re}(\bar\mu_0(\tau_0-\alpha\mu_0))$.
With the crossed estimates just proved, Readings (5) yields
$$
 \left|
 \sum_{i,j}L_A(f_i,g_i,f_j',g_j')
       -2\operatorname{Re}(\bar\mu_0\tau_0)+\alpha|\mu_0|^2
 \right|
       \le C_{s,d}B_q V_t .                                       \tag{5}
$$
The two potentially extensive disconnected terms have canceled
before absolute values. Treating the terminal insertion simply
as a positive spectator in an absolute moment inequality would
not yield this cancellation.

## 3. Transfer and the quadratic estimate

At fixed $s,q,t,d$ pass to the positive mass with
[Analytic (5)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md).
Apply it after the finer integration at the fixed plateau stop
$b\ge t$. Both the test list and the terminal subset are bounded
linear readings after the common lower substitutions. Use the
factor $\sqrt{1-m}$ on the test slots only. The empty test with
$A$ is now $\alpha_m=\lambda_A(1)$ and its two-slot sum is
$\tau_m=\int S\,d\lambda_A$. The unconditioned sum is $\mu_*$.
Every list and every product of these finite sums changes by
$o(1)$ on the common trajectory. In particular (4) and (5)
hold for those massive readings with enlarged constants and
$\mu_0,\tau_0,\alpha$ replaced by $\mu_*,\tau_m,\alpha_m$.
The mean lower bound is Readings (6). Only linear undivided
word integrals and their products have been transferred.

At positive mass (3) of Conditioning identifies all these
integrals with those of the conditional contractions under
$\lambda_A$. In particular with $W_{ij}$ the interlaced
four-test Pfaffian and $P_{ij}$ the negative of the complete
four-test Pfaffian, [Rank (1)](../overlap_adjoint_20261205/ObserverRank/rank.md)
gives on every nonsingular draw
$$
 |Z_{ij}|^2\le P_{ij},\qquad
 2|W_{ij}-Z_{ii}\overline{Z_{jj}}|\le P_{ij}+P_{ji}.
$$
Use (4) to bound the integral of $\sum P_{ij}$. Use the
last inequality to replace the sum of $W_{ij}$ by $|S|^2$
in the integral in (5). The resulting expression is exactly
the nonnegative integral of $|S-\mu_*|^2$. This proves (1).
There is no squared comparison error between two sea laws.
