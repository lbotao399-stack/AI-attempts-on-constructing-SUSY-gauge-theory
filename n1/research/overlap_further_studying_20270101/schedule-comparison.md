# Comparing two ultraviolet continuations of a marked gauge step

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. The full field problem uses
[Spin history](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md)
and [Step](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
Even if the current insertion is fixed, the order of smoothing
above its scale may grow without bound. Here we prove the
uniform extension of the real gauge estimates and a continuity
bound for the **selected conditional Gaussian** as the finer
part of the history is varied.

This is a comparison of the physical gauge kernels on the
same data. We hold the configurations and all discrete reads
fixed when comparing their numerical formulas. The target
expectations in [Recovery](mass-ward-recovery.md) also
involve the coarse measure, its scalar normalization and
fermionic coefficients. No comparison of different measures
follows by simply taking a supremum of this conditional result.

The diagonal recursion is that of
[Gauge rows](../overlap_adjoint_20261205/overlap_gauge_rows_dec25.md)
with the filters of
[the fixed source, pp. 48–59](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).
For the regularized covariance rate see also
[the earlier variable-history calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/540e1006b828750e13bc30ce9f625988265ad956/n1/research/dot_actual_old_flat_wave_and_tag_source_20261231/B7-actual-old-variable-gauge-history-regularized-diagonal-covariance-and-free-stationary-row-rate-dec31.md).

## 1. The estimate

Use $L=L_s$, $j=J_s\ge6$ at the step $s\to s-1$,
$J_{u+1}-J_u\in\{0,1\}$, and arbitrary later odd ratios at
least three. Two histories coincide through $v\ge s$, with
$M=M_{s,v}=\prod_{s<u\le v}L_u$. One may stop at $v$.
Use the original Wilson terminal, the same normalized noise
and the same stage choices on the common part, including the
deterministic exterior homotopy, the complement constants and
the paths. Write
\[
                       \epsilon_M=(1+\log M)/M^2 .
\]

**Claim.** The row and column bounds of
[Completion](gauge-completion.md), including the map $A$
of [Remote response](remote-response.md), hold with constants
using only $j$ and neighboring data. The bounds hold also for
the difference between the two histories with an extra factor
$C_j\epsilon_M$. In particular the absolute row bounds after
$k\le j-2$ fine differences are $C_j L^{-1-k}$ for $A$ and
$C_j L^{-2-k}$ for $T$ and $\Psi=H^{-1}TH'$. For each
multi-index $\alpha$ of order $k$ the exact equality
\[
                 \nabla_f^\alpha\Psi=\Psi_\alpha\nabla_c^\alpha
\]
has the same $C_j L^{-2-k}$ row bound on $\Psi_\alpha$,
including its difference estimate. These statements use
exponential weights in the units of the indicated kernels.

For the same real data at this step the estimates of
[Windows](window-floor.md) on the precision, source,
columns of compressed inverses, covariance, mean, inverse
on any read list, and the small residuals also hold for
their differences with a factor $C_{j,L}\epsilon_M$
at a possibly reduced rate. The numerical parameters
$t,t',r$ are fixed in this comparison. All estimates
include ordered derivatives through any prescribed finite
stage order with the stated direction weights. In particular
there is no factor depending on the number of active
coordinates, even for two histories ending on different
plateaus. Statements about a matrix on one list use that
same list on both sides.

## 2. Uniform regularization, with the common part kept exactly

Write $W_u=M_{s,u}$, and at depth $n\ge v$ put $W=W_n$.
Let $b_D$ denote the four-dimensional centered box of side
$D$ and $r_D$ the one-direction normalized line. For
$W>1$ the cumulative box multiplier is
\[
 B_{s,n}(k)=b_W(k)^{J_{s+1}}
       \prod_{u=s+2}^n b_{W/W_{u-1}}(k)^{J_u-J_{u-1}} .               \tag{1}
\]
Each factor telescopes, and each individual step is counted
with exponent $J_u$. For $W=1$ the multiplier is one.
At $k=(p+2\pi l)/W$ on a small complex thickening of the
centered cube, with $l$ centered modulo $W$, the first
factor costs $C_j w_a(l)$ where
$w_a(l)=\prod_i(1+|l_i|)^{-a}$, $a=J_{s+1}$.
Every additional box is bounded by
$\exp(\|\Im p\|_1/(2W_{u-1}))$ from the probability sum.
Their product is uniformly bounded. At $l=0$ each extra
factor in coordinate $i$ is
$\operatorname{sinc}(p_i/(2W_{u-1}))/\operatorname{sinc}(p_i/(2W))$.
The absolute logarithms sum to a bounded constant by
$\sum W_{u-1}^{-2}<\infty$, using the analytic logarithm near
one. The first box and line at this momentum are bounded
below by the sine inequality on a small enlargement. Thus
all lower bounds here use only the neighboring index.

For component $i$ put
$U_{s,u,i}(k)=B_{s,u}(k)^2 r_{W_u}(k_i)r_{W_u}(-k_i)$.
For $q_{D,l}=(p+2\pi l)/D$ and
$\Delta(k)=4\sum_i\sin^2(k_i/2)$, the literal covariance is
\[
 G_i(p)=\sum_{l\bmod W}\frac{U_{s,n,i}(q_{W,l})}
                                   {W^2\Delta(q_{W,l})}
       +\kappa^{-1}\sum_{u=s}^{n-1}W_u^{-2}
                    \sum_{l\bmod W_u}U_{s,u,i}(q_{W_u,l}).            \tag{2}
\]
This follows by composing the line factors with their
counting adjoints. Each noise term stops at its own width
and never sees the later smoothing. Set
$S=W^2\Delta(p/W)$, $\ell_i=U_{s,n,i}(p/W)$ and let $R_i$
be (2) with the terminal principal term removed. Then
\[
 B_i=\ell_i+S R_i,\quad
 h=B_{s,n}(p/W)^{-2}
          -\sum_i\frac{q_i^* q_i R_i}{\ell_i B_i} .
\]
Here $q_i=e^{ip_i}-1$, and $B_i$ denotes the regularized
diagonal as in Completion. The identity
$\sum_i q_i^*q_i/\ell_i=S/B_{s,n}(p/W)^2$
proves $h=\rho/S^2$ off the pole. The estimates after
(1) sum both series for $R_i$, since for $l\ne0$ the
scaled denominator is bounded below by $c(1+|l|)^2$
as in Completion §1. On the real cube $B_i\ge c_j$ and
$h=\sum_i q_i^*q_i/(S B_i)\ge c_j$ off zero, with
$h(0)=1$. The complex bounds and Cauchy estimates extend
the lower limits uniformly to a smaller strip.

For clarity, compare the two finite histories directly.
The case $M=1$ uses the uniform bounds alone. Otherwise
their first exponent agrees. On $|l|_\infty\le(M-1)/2$ set
$\zeta=p+2\pi l$. For the extra boxes whose numerator is
common to both histories, replacing a denominator
$\operatorname{sinc}(\zeta_i/(2W))$ by one costs
$C(1+|l|)^2/W^2$. This follows by Taylor expansion of
the reciprocal on a compact set avoiding the nonzero
sinc roots. There are at most $C(1+\log W)$ denominators
including the common power with a stage constant.
For factors after $v$, replacing the whole ratio by
one costs $C(1+|l|)^2/W_{u-1}^2$ per direction. These
errors are summable, and products of the other factors
are uniformly bounded. Indeed a subproduct of ratios is
bounded by the probability estimate, and for sinc numerators
alone the integral representation gives the same bound.
The initial sinc numerators give the common decay
$w_a(l)$. The line product has the same estimate with the
phases canceled. We conclude
\[
 |\delta U_i(l)|\le C_j \epsilon_M(1+|l|)^2 w_a(l)^2 .                \tag{3}
\]
Here $\delta$ compares terminal aliases at their respective
widths. For nonzero common aliases,
$|W^2\Delta(\zeta/W)-\zeta\cdot\zeta|
 \le C(1+|l|)^4/W^2$, so the inverse denominators differ
by at most $C/M^2$. Remaining terminal tails off this
common cube cost $C_j/M^2$ by the summable weights and
the inverse denominator. The noise terms through $u<v$
coincide, and all later ones together cost $C_j/M^2$.
It follows that $R_i,\ell_i,S,B_i,h,H,H^{-1},K$ differ
by at most $C_j\epsilon_M$ on the strip. Here use
$H_{ij}=1/(B_iB_j h)$ and $K=d^*Hd$. This argument has
not taken the supremum of the pole in (2). At the
output replace $M$ by $LM$ with at most the same error.

## 3. Stationary response including differences

Use $b_l,F_l,P_l,d_l$ of Completion §1 for the one step
of side $L$, independent of the finer history. On the
nonprincipal alias $k_l=(p+2\pi l)/L$, the change of
$S(k_l)$ is at most $C|k_l|^4/M^2$ by the same Taylor
argument. Its lower bound $c(1+|l|)^2/L^2$ therefore
gives the relative control required to compare
$G_l=B_l/S_l$ and $\rho_l^{-1}=1/(S_l^2 h_l)$.
Specifically, their differences are bounded by
$C_j\epsilon_M$ times $L^2/(1+|l|)^2$ and
$L^4/(1+|l|)^4$, respectively. In this paragraph $B_l$
in the fraction means the regularized diagonal evaluated
on that alias. With primes indicating output, put
\[
 g_l=\operatorname{tr} G_l/4,\quad
 V=b_0 b_0^*\operatorname{tr} B_0/4+
              S' L^{-2}\sum_{l\ne0} b_l b_l^* g_l .
\]
The sum after multiplication by $L^{-2}$ is bounded,
also in difference with the extra factor. The first
term bounds $V$ below on the real cube, uniformly
also on a smaller strip. Here $S_0=S'/L^2$.

For $l\ne0$ the stationary column can now be evaluated
without any singular output inverse,
\[
 A_l=L^{-4}G_l F_l^* K'
       + q_l b_l^* g_l\,
         \frac{q'^* (B')^{-1}}{L^2 V h'} ,\qquad
 A_0=F_0^{-1}\left(1-\kappa^{-1}K'
                         -\sum_{l\ne0}F_l A_l\right).                \tag{4}
\]
Here $q_l=q(k_l)$ and the second term is an outer
product. On the punctured real cube the second term
equals
\[
 q_l\,\frac{b_l^* g_l}{\sum b_h b_h^* g_h}\,
                \frac{q'^*G'^{-1}}{\rho'} .
\]
Using this latter form also for the principal alias
solves the equation defining $A_0$, by (2) and
$F_l q_l=b_l q'$. Multiplying the first term by $K_l$
gives $L^{-4}F_l^* K'$ because $q_l^*F_l^*K'=0$.
This verifies the prescribed stationary representative,
including consistency across alias changes and analyticity
at zero by (4). In particular $A_0(0)=L^{-1}1$. The
nonprincipal row bound is
$C_j w_j(l)/(L(1+|l|))$, and the principal bound is
$C_j/L$ since $\|F_0^{-1}\|\le C_j/L$. Every product
in these estimates changes by at most its displayed
majorant times $C_j\epsilon_M$ by §2 and telescoping.
These are upper envelopes, without division by the
value of a vanishing multiplier.

The same comparison applies to $T$ in Completion §1.
For the principal divided difference use the explicit
formula
\[
 D_{ik}=H_{0,ik}\left(
      R_i^{\rm step}/B'_i+
      (1-S'R_i^{\rm step}/B'_i)R_k^{\rm step}/B'_k\right),
 \quad R^{\rm step}=\kappa^{-1}1+
           L^{-4}\sum_{l\ne0}F_lG_l F_l^* .
\]
In particular $D$ and the regularized expression for
$T_0$ have difference bounds $C_j\epsilon_M$ and
$C_j L^{-2}\epsilon_M$. This uses the incoming $H_0$.
The nonprincipal formula with $\rho'(1-\Pi)$ expanded
costs $C_j L^{-2}w_j(l)$ with the same extra factor
in difference. Both $A_l$ and $T_l$ for $l\ne0$ have
a simultaneous factor $b_l^*$, vanishing to order $j$
at $p_i=0$ in **each** nonzero alias direction $i$.
This property persists for the differences and for
$\Psi_l=H_l^{-1}T_lH'$.

A fine difference multiplies by at most $C(1+|l_i|)/L$
in its direction. For exact transfer divide by
$q'_i$ as well. If $l_i=0$, the ratio is the inverse
of the principal line in that direction, bounded by
$C/L$. Otherwise divide first by $(q'_i)^{\alpha_i}$.
On a fixed small circle around zero its inverse there
is bounded by a stage constant. The maximum principle
in the disk and the lower bound outside the disk on
the remaining cube preserve the alias majorant.
Other coordinate zeros are untouched. Now multiply by
$q_{l,i}^{\alpha_i}$. In each direction the remaining
power of $(1+|l_i|)^{-1}$ is at least two. The residue
sums and their differences converge with the bounds
in §1. In overlap regions the quotient agrees before
continuation where its denominator is nonzero, so one
can use the same Fourier displacement. This also proves
the all-two-form transfer at the harmonic point. The
cell norm bounds, by the factor $L^4$ in the squared
norm, hold for differences with the same gain.

## 4. Completion and selection at a fixed step

For an input index $j$ use the constants in (4) of
Completion for all allowed neighboring data. Choose
$\sigma(i)\ge 2+\max(C_1(i),C_1(i+1))$, then impose
$L(j)^2\ge\sigma(j) C_2(j)$. The positive contribution
at the output uses $\sigma(J_{s-1})$ and is therefore
sufficient even at a change of index. The incoming
subtraction still uses $\sigma(j)$. This proves a
uniform floor on each specified step. Fix $c_d(i)$
and the addition to the three-form square at that
stage with the same common margins.

Pass the difference through the formulas of Completion
§§2–4. In a product $T^* H^{-1}T$ use the cell bounds
on the strip. All inversions occur with a uniform
inverse bound, so $X^{-1}-Y^{-1}=X^{-1}(Y-X)Y^{-1}$
preserves the gain. The double exterior homotopy is
linear on the difference with fixed width losses.
Symmetry projections and the positive modification by
a common coefficient times $d_3'^*d'_3$ preserve it.
For square roots telescope the convergent series there,
using $\sum_{n\ge1}n a^{n-1}<\infty$ at fixed $a<1$.
Conversion back to lifted paths and physical units
now gives the row and column difference estimates for
$\ell,\ell',M_f,M_n,N$. Here $M_f,M_n$ denote the two
blocks of the row map, independent of the notation
$M$ for the length of the common history. All group
transporters act on identical arguments. Truncation
before products and the tail estimates therefore
preserve these bounds. Periodization sums the same
displacement lists and costs no period factor.

In the selected affine rows the same local functionals
of the links are applied to the two coefficient sets.
Every changed constant row still contains a weak
source, and every positive derivative of a coefficient
row still costs the physical increment. Thus the bounds
of Windows §2 for the completed Gram and its source
hold in difference, with $C_{j,L}\epsilon_M$ in addition.
For example the fixed frozen cutoff value is multiplied
by the difference of its coefficients, never by an
inverse fluctuation scale. Geometry, cutoffs and all
orientation rotations are common.

For any principal set use the inverse identity just
given at common spectral shift $u\ge0$. Differentiate
in order, with estimates from Windows §3. Every product
contains the changed Gram, and a positive derivative
supplies at least one factor $t$. The undifferentiated
difference now has denominator $(1+u)^2$ as well.
The distance costs and rates are uniform over the set.
For a column error $E_u$ the interior vanishes on both
sides. Outside, telescope the same two factors as in
Windows (4). In each term the span is at least $r/25$,
so one retains both $\epsilon_M$ and $e^{-c_{j,L}r}$
in the tail. Substituting in the identities for the
transpose mean, symmetric covariance and both residuals
proves the remaining bounds. For the inverse marginal
apply the inverse identity **after** restriction. The
entire argument is entrywise under a common absolute
exponential envelope and so also bounds the supremum
over admissible lists of any particular entry.

The flags and the actual partition implications of
[Sector energy](sector-energy.md) are unaffected by a
change of smoothing in later steps. The proof there
uses only the uniform row estimates at the present
step. The relative comparison and the pre-ratio
derivative term in Remote response require the
bounds on $A,d_1 A,K'$ just verified. Thus all three
real inputs apply with $R_s=J_s+1$ and $P_s=J_s-2$
of Step, using the incoming orders or any larger fixed
order requested at that stage. When $J_s$ increases
these are stage estimates. One chooses a new delay
for the finitely many requirements at that index.
No lower bound on a final, possibly incomplete,
plateau was used.

In particular at fixed level and fixed physical data
the indicated Gaussian kernels and all displayed jets
are Cauchy along any one schedule, and two continuations
agree to the stated accuracy through their common
part. The comparison never identifies the realized
configurations, seed lists or vacuum denominators
of two different interacting cutoff measures.
