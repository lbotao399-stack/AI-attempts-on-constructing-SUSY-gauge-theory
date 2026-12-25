# Fixed physical chiral tests and their complete Gaussian prediction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D05.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [sparse sampling](overlap_spectrum_sparse_dec25.md) through
**4e16e064ebac09af7df87d821189e0cdb9eb16c3**.
Use [D05](../../milestones/catalog.md#d05) and
[obstruction G12](../../milestones/obstructions.md#g12).
We specify the tests and the comparator before estimating
the charged expectation. These are additional physical
observations at a fixed positive resolution.

## 1. The prescription on microscopic fields

Use [trajectory (1)–(4)](overlap_occupied_trajectory_dec24.md),
blob **861e6c03a5bd8857304e336f339076d1115f7b58**, at the
single real target of [target §2](overlap_division_target_dec24.md),
blob **6936a3f4221a396b3ca9ba879d862c113940fb99**.
Use the original thermal torus, first at side one. Fix
a level $s$ independently of the microscopic depth $N>s$.
Its spacing in physical units is $a_s=1/(n_0 L^s)$.
The unmarked gauge Hessian after the prescribed stationary
subtractions equals $x_*$ in units of the classical response,
the projected wave remainder at $\pi/n_0$ is zero,
and the mass reading at physical distance $1/3$ is zero.
The bare input uses $m_{\rm bare}=0$, $\beta_{\rm bare}=\beta_N-2\kappa$
and [running (4)](overlap_occupied_running_dec24.md),
blob **52565373e8e22a80c3396679b6485691534042a8**,
$$
        \lim_{N\to\infty}
           \frac{\beta_{\rm bare}}{\log(1/a_N)}=\frac3{\pi^2}.
$$
The coupling, all the wave factors and the auxiliary
probability kernels are determined by the unmarked
reading [including its actual original-coefficient
realization](overlap_occupied_readings_dec24.md),
blob **a92a78a081cec9d934485e182e62f6b4763a7286**.

Given the microscopic links, use the probability law
of the gauge histories down to $s$ in
[variation §2](overlap_division_variation_dec24.md),
blob **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
For each draw let
$$
 B_s=(e^{z_s/2}S_s)\cdots(e^{z_{N-1}/2}S_{N-1}).
$$
Each $S_j$ is the fourfold centered probability box,
times $L^{3/2}$ and the ordered transport average of
[stationary §1](overlap_occupied_stationary_dec24.md)
with the clipped raw-tree prescription of
[integrand §1](overlap_occupied_integrand_dec24.md),
blob **2d7533f6e81eb64d8a9b608248764072445d4367**.
All rows are real, spin blind and covariant from the
microscopic endpoint to the root. Indeed the tree gauge
fixes the roots, the replication transforms by the
root gauges, and clipping the discrepancy commutes
with conjugation. Undoing the tree gauge gives the
original endpoint law. Include every winding sign.
The measured ternary observables retain their own
columns and noise throughout.

In field units the tested linear row is $a_s^{-3/2} B_s\lambda$.
In fact $a_s^{-3/2}L^{3(N-s)/2}=a_N^{-3/2}$,
so this is the original dimensional row averaged
with the prescribed waves. We take sources in the
corresponding fixed cell units $a_s^{3/2}$ per slot.
This leaves precisely $B_s$ in the formulas below.
For example the zero-field scalar convolution, before
the dilation and waves, samples the sum of four
independent centered radix-$L$ expansions of a
uniform point in a cell. One expansion through
$N-s$ digits has the uniform distribution on the
$L^{4(N-s)}$ subcell centers, by uniqueness of
centered digits. Each omitted tail has maximum norm
at most $a_N/2$. The physical smoothing width is fixed
throughout the limit.

For a list of retained slots use left odd sources
$\eta$ and the following polynomial on the original
gluino $\lambda$ at a draw, including its constant:
$$
   \exp\!\left(-\tfrac12\eta^T B_s C^{-1}B_s^T\eta\right)
   \exp(\eta^T B_s\lambda).                                         \tag{1}
$$
Average its specified coefficients over the local
draws conditional on the microscopic links. The first
exponential fixes **all** subtractions before integrating
any field. By readings (1), after the original Berezin
integral (1) is precisely the centered polynomial of the
individually substituted ket. The prescription is
defined even where the vacuum density vanishes.

At a root $v$ and chirality $\sigma=+1,-1$ use the
two spin partners and the three adjoint colors in
[sites §1](overlap_division_sites_dec24.md),
blob **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
For $0\le r_{v,+},r_{v,-}\le3$ select from (1)
the sum over all subsets of $r_{v,\sigma}$ distinct
colors separately in each chirality, taking both
partners of every selected color and multiplying
by $\sigma$ per line. Order the selected sources
by site, chirality, color and then partners $1,2$.
If extracting in the original site, spin, color
order instead, include the permutation sign
$(-1)^{\binom{r_{v,\sigma}}2}$ per site and
chirality, one interchange per pair of colors.
Write $F_v(r_{v,+},r_{v,-})$ for this local
operator after the conditional average. The empty
operator is one. In the centered $X$ calculus the
operation before that average is the product over
the two chiralities of
$$
  \frac1{r_{v,\sigma}!}
  \left(\sigma\sum_{\substack{1\le l\le3\\\mathrm{adjoint\ colors}}}
    (B_s X)_{v,\sigma,1,l}(B_s X)_{v,\sigma,2,l}
  \right)^{r_{v,\sigma}}.                                         \tag{2}
$$
The even terms commute and repeated colors in the
same chirality vanish. Each sum is invariant by
orthogonality of the adjoint action at the root.
For one line the field expression summed over colors
is $\tfrac12(B_s\lambda)_{v,\sigma}^T C_\sigma
(B_s\lambda)_{v,\sigma}-\operatorname{tr}_{\rm color}
(B_s B_s^T)_{vv}$, with $C_\sigma$ the original
Weyl block and the trace on the spin-independent
color block. Higher powers in (2) use the joint
coefficient of (1), including the cross contacts
within that root.

## 2. Disjoint physical observables

By [birth §1](overlap_division_birth_dec25.md),
blob **170603305e81144c98941902622042c53fb9ad61**,
the radius in the child spacing of one pullback,
including its conditional gauge sampling and the
independence range of repair instructions, is at most
a fixed $C_L$. In particular the radius of a root
observation in physical units is at most
$$
    C_L\sum_{\substack{s<j\le N\\\mathrm{child\ levels}}} a_j
           \le C'_L a_s,\qquad C'_L=C_L/(L-1).
$$
The support here includes every gauge argument, also
for paths selected off the weak charts. The predictor
stencil, trees and repair cap and windows are fixed
at fixed $L$ before the letter weight $h$. Enlarge
$C_L$ if needed to include endpoints. It involves
neither the analytic expansion radius $b(x_j)$ nor
the value of a fitted coupling.

Take $K$ a power of three larger than $2C'_L+4$
before choosing $h$ in sparse §3. Use all roots
of the sparse set there. Its fixed physical profiles
can be taken smooth in the physical torus, supported
in balls of radius $a_s/4$, with value $a_s^{-4}$
at their own center. Against $a_s^4$ times the
site sum they give exactly the indicated root tests.
The distance between distinct enlarged supports
is at least $(K-2C'_L-1)a_s>0$.
Conditional on the original links the draws used at
the different roots are jointly independent by the
restriction statement of birth §1. In particular unused
bond laws integrate to one at fixed common choices,
and the repair instructions factor on each separated
region against the union of the others. Across roots
$B_s C^{-1}B_s^T$ vanishes because the fine endpoint
sets are disjoint. Thus the product of the separately
defined $F_v$ is obtained by one history in (1)
using all the roots. No such factorization is used
at a single root or after integration of the original
links.

For a pattern $r$ of the indicated multiplicities
write $q(r)$ for twice the total plus line count
minus twice the total minus line count. Declare the
finite separated witness in cell units to be
$$
 \boxed{\displaystyle
 \sum_{\substack{r:\ |q(r)|=8\\\mathrm{multiplicity\ patterns}}}
    \left\langle\prod_{\substack{v\\\mathrm{sparse\ roots}}}
                 F_v(r_{v,+},r_{v,-})\right\rangle_0 .}             \tag{3}
$$
The expectation uses the full microscopic Haar and
Berezin numerator divided by the original massless
partition function. Every pattern has at least two
nonempty roots since $|2(r_{v,+}-r_{v,-})|\le6$.
There is no index, small-field, gauge-event or
cutoff-dependent choice of terms in (3).

## 3. All Wick pairings

The independent [two-slot identity (4)](../joint60_20261209/overlap/separated_wick_excess.md),
blob **a6e8de2be169b2941992bf090265f0b90e859857**,
gives the same-Weyl block $-C^{-1}$ in field order
times the vacuum Pfaffian on every original link
configuration. On invertible fields this follows
from $D^{-1}+\Gamma D^{-1}\Gamma=2$. On singular
fields every two-slot complementary Pfaffian
vanishes because the nullity is at least four.
In left-source order the block is $C^{-1}$.
Equivalently [words (5)](overlap_occupied_words_dec24.md)
excludes a centered word of surplus two before
any gauge average. This fixes the data independently
even against arbitrary bounded gauge tests.

In a joint even Gaussian theory the gauge–single-gluino
covariance is zero by parity. The elementary fermionic
Gaussian factors from the even variables. Condition
on those variables and all the auxiliary choices
before applying the row matrices. In fact allow any
law of the even coefficients and any mixed-chirality
skew covariance at a draw, retaining the independently
fixed same-chirality data. Writing $J$ here for the
mixed block in the tested left-source order, the
complete normalized Wick polynomial of (1) is
$$
 \exp(-\tfrac12\eta^T B_s C^{-1} B_s^T\eta)
 \exp(\tfrac12\eta^T B_s C^{-1} B_s^T\eta+\eta_+^T J\eta_-)
                  =\exp(\eta_+^T J\eta_-).                          \tag{4}
$$
All same-Weyl internal and external contractions
were included. Each term on the right contains
equal plus and minus counts, hence the prediction
for every pattern of (3) is exactly zero. This
calculation does not infer Gaussianity of a
gauge-dependent smeared row from that of the
elementary fields. Even if the even sector or the
mixed block is changed in the limit, this selection
rule on the complete matched hierarchy persists.
A separate lower estimate for (3) and its continuum
realization are required.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
