# Divergence of the regular rank in full retained variation

Use [Conditioning](conditioning.md), [Moments](moments.md) and
the [stated inputs](README.md). Fix $0<\epsilon<1$. Put $x=x_N$,
$u_N=a x^{-1-\epsilon}$, $v_N=a x^{-1+\epsilon}$ and
$$
   E=\mathbf 1_{[u_N^2,v_N^2)}(D^\dagger D),\qquad
   \mathcal B_r=\{\operatorname{rank}_{\mathbb C} E\le r\}.
$$
The projection uses whole native heights, including ties at the
lower end and excluding ties at the upper end. It is independent
of the auxiliary history. [ObserverBorel](../overlap_adjoint_20261205/ObserverRank/ObserverBorel.lean)
gives measurability. The proof below also works with the full
history as the integration space.

## 1. Remove a finite rank before estimating the inner tail

Work on the support of one even $\lambda_A$ at fixed $s$.
Use the $k$ test rows on each side of [Moments (1)](moments.md)
as matrices $F,G$ and write $h=2|A|$. Let $P,Q$ be the
orthogonal projections in the two output spaces onto the
orthogonal complements of the column spaces of
$F(K-T),G(K-T)$, respectively. They are measurable by the
finite Moore–Penrose formula, or by the limit of the positive
regularized range projections. By Conditioning (4),
$$
 \begin{gathered}
 \operatorname{rank}(I-P),\operatorname{rank}(I-Q)\le h,\\
 PF K=PF T,\qquad QG K=QG T .
 \end{gathered}                                                     \tag{1}
$$
These are proof projections on the **test indices**. They change
neither the bare spectrum nor the physical observer.

Recall $Z=(1-m)F T C^{-1}G^T$. Approximate it by
$$
 W=(I-P)Z+PZ(I-Q)^T+(1-m)PF E K C^{-1}(QG)^T.
$$
The first two terms cost at most $2h$ in rank. The last costs at
most $\operatorname{rank} E$. In particular
$$
 \begin{aligned}
  \operatorname{rank}W&\le2h+\operatorname{rank} E,\\
  Z-W&=(1-m)PF(I-E)K C^{-1}(QG)^T .                               \tag{2}
 \end{aligned}
$$
The transpose on the right of a covariance is the ordinary
transpose. The identity uses (1) at the left end. Retaining both
identities in (1) is essential for bounding the error.

Let $R$ be the sum of Euclidean column norms of $Z-W$.
For fixed probe levels $q,t$ we have
$$
                       \int R\,d\lambda_A=o(1).                     \tag{3}
$$

For the upper end first leave the test indices unprojected.
On each original opposite pair the expected absolute sum of
the entries with $c\ge v_N$, with the spectator $P_m(A)$, is at
most
$$
       C_{s,q,t,d,J} x^{\eta-\epsilon}
                 +\text{a rapid error},\qquad \eta=1/(4J).          \tag{4}
$$
Indeed use [Values (4)–(5)](../overlap_adjoint_20261205/CriticalHeights/values.md)
on **one** marked high line with the complete coefficient on
$A$ uncut. The top-height indicator is bounded by $c/v_N$.
The two comparison rows have squared norm at most
$C a x^{-1+\eta}$, giving (4) with $\lambda_A(1)$ absorbed
by (1) of Conditioning. Equivalently this is the one-edge term
of [Sharp §2](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
with the same improved row bound. For the unscaled spectator
one can undo its physical scaling by the bounded factor
$(1-m)^{-|A|}$. The line need not be independent of the complete
coefficient. The comparison changes just its two ends, at rapid
integrated cost. Projection on both output sides now costs at
most a fixed factor in the sum over $k^2$ entries, since all
projection entries have modulus at most one.

For the lower end write $f,g$ for rows of $PF,QG$. They still
have opposite chirality. On a whole height $c$ the same-chiral
real block of $K$ contributes nothing to this entry. The skew
part has magnitude $c\sqrt{1-c^2}/d_c^2$ and
$KK^\dagger$ has value $(1-c^2)/d_c^2$, where
$d_c^2=c^2+m^2(1-c^2)$. Thus for $0\le c<u_N\le1/2$ the
first scalar is bounded by $2u_N$ times the second. This
includes zero. Orthogonal resolution, charge conversion
and Cauchy–Schwarz give
$$
 \sum_{c<u_N}|(1-m) f E_c K C^{-1}g^T|
   \le 2u_N\|fK\|\|gK\|
   = 2u_N\|fT\|\|gT\| .                                             \tag{5}
$$
For the last equality we used (1) on **both** rows. They are
allowed to depend on the full history here. Their squared
$T$-norms are bounded by the sums of the corresponding squared
norms on the original test rows by the unit row norms of
$P,Q$. Apply [Conditioning (6)](conditioning.md) to those original
rows. The integral of (5) is bounded by
$C_{s,q,t,d,J} u_N\beta_N/a\le C'_{s,q,t,d,J} x^{-\epsilon}$.
Enlarge the fixed cost to sum all $k^2$ entries, then use the
column norm bound by the entrywise absolute sum. This proves
(3). In particular no unconditional estimate for
$\int\|fK\|^2d\lambda_A$ on an **unprojected** row has been
assumed.

For the precise [formal hypothesis](Conclusion.lean), the same
$\delta$ may be used for every pair of output multipliers with
entries of modulus at most one satisfying (1)'s two equalities.
Take the entrywise sum of the original upper tails multiplied
by $k^2$, plus $2u_N k$ times the sum of the squared $T$-norms
of all $2k$ test rows. Each multiplier row has squared norm at
most $k$. Use (5) with this extra factor and the scalar
arithmetic–geometric mean inequality. This measurable envelope
has integral $o(1)$ at fixed $k$ and does not require making
a measurable choice of the two output subspaces. In the
formal matrices absorb $1-m$ into the final charge factor $C^{-1}$.

## 2. The common sequence and the concentration bound

Use [Readings §4](../overlap_adjoint_20261205/ObserverRank/readings.md),
[Rank §3](../overlap_adjoint_20261205/ObserverRank/rank.md)
and [Selection §3](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
Keep their mass, fit, lower substitutions and fixed positive
sea prescription. At plateau $J$ include the first $J$ fixed
periods, retained levels and test levels through the frozen
stop, their finite coordinate bases and all subsets of the
fixed retained lines then tested. Include the first $J$ rational
$\epsilon$ in $(0,1)$. Equivalently enumerate the finite tuples
and include their first $J$, taking the stop beyond the levels
included. For each fixed tuple, choose the onset also to make
all constants in the tail estimates and (6) of Conditioning
at most $x^{1/J}$, and the rapid errors after fixed polynomial
and combinatorial costs at most $x^{-J}$. In (4)–(5) this is
done after collecting the fixed costs. The analytic errors in
the finite lists of Moments and in the odd complete readings
are taken to zero by the same procedure. The massless bounds
from the interior window are uniform on its specified tail.
All these choices are made **before** the diagonal cutoffs,
using the same reference and increasing the onsets if necessary.
They make (3) valid at each fixed test and each fixed rational
$\epsilon$. No uniformity in a moving test has been used.

On $\mathcal B_r$ the image of $W$ has dimension at most
$R_0=r+2h$. Project onto this image and apply
[Rank (3)–(4)](../overlap_adjoint_20261205/ObserverRank/rank.md)
with the error columns in (2). For clarity, writing $D_0=\sum_j
|Z_{jj}|$, the projected column inequality is
$D_0\le\sqrt{R_0 H_Z}+R$. Hence
$$
 \frac{|\mu_*|^2}2
      \le |S-\mu_*|^2+(R_0+1)H_Z+|\mu_*| R
            \quad\text{on }\mathcal B_r.                           \tag{6}
$$
Indeed $|\mu_*|^2\le |\mu_*|D_0+|\mu_*||S-\mu_*|$ and each
of the two quadratic Young estimates costs $|\mu_*|^2/4$.
This argument needs no assertion that $\mu_*$ is a conditional
mean. Multiply by the event indicator, enlarge the nonnegative
terms and apply Moments (1) and (3). Thus
$$
 \limsup_N\lambda_A(\mathcal B_r)
     \le C_{s,d}(r+2h+2) B_q V_t/k^2 .
$$
The event is independent of $q$. Now let $q$ run up the
interior windows. The right side tends to zero.
Odd subsets were paid by their total mass in Conditioning §1.
Summing the fixed finite set of subsets proves
$$
                  \boxed{\lim_N\nu_{m,s}(\mathcal B_r)=0.}         \tag{7}
$$
For any real $0<\epsilon<1$ use a smaller positive rational
exponent and inclusion of bands. The conclusion is simultaneous
in every **fixed** $d,s,r,\epsilon$ so obtained. It has no asserted
rate uniform over all these choices.

## 3. Sources, exceptions and scope

* By Conditioning (1), the full unscaled retained vector on
  $\mathcal B_r$ has vanishing integrated variation in vacuum units.
  Physical scaling only decreases the Hilbert norm. Arbitrary
  bounded history multipliers, any sublist, and all bounded linear
  readings of this fixed output are allowed. No uniform integrability
  relative to the vacuum law is required.
* The same holds for the actual **uncut** elementary lists of
  [Paths §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md)
  at fixed levels and fixed budgets. Their simultaneous reduction
  to $Z_{\rm c}T_s^{m,\mathrm{ph}}$ has rapid integrated error.
  The fixed contact coefficients $Z_{\rm c}$ have finite $L^p$
  costs under $\nu_{m,s}$ for $p>1$ as specified there. For any
  such coefficient the event contribution is at most
  $\|Z_{\rm c}\|_{L^p(\nu_{m,s})}\nu_{m,s}(\mathcal B_r)^{1-1/p}$
  plus the rapid error. Use the fixed-level bounded costs of
  [Sharp §3](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
  on the physical expansions where its hypotheses hold. This
  concerns the grouped word and its specified contacts. It
  does not control absolute variation of every individually
  marked inverse line at arbitrary valence.
* For any fixed $r,j$, $j\ge1$, outside $\mathcal B_{r+j-1}$
  every observer of rank at most $r$ misses at least $j$ independent
  vectors in this same regular band. The statement is simultaneous,
  allowing a detector chosen after the source or the history.
  Each missed nonzero vector violates a fixed positive bare physical
  kinetic floor eventually. Its Rayleigh quotient is strictly
  below $x^{-2+2\epsilon}$. Its uncut low Gram has a null direction.
  Thus for every such source almost **all its absolute mass**
  lies on the failure event, up to an additive $o(1)$. For a
  source of vanishing total mass this makes no relative claim.
  For the complete measure the total is at least one. A weighted
  inverse determinant moment with the infinite value at zero is
  then infinite at each sufficiently late cutoff.
* Conversely, if the failure integral tends to zero for an
  admissible variable-rank observer, the mass on every fixed rank
  cap must tend to zero under the same weight. The proof is the
  inclusion of that cap in the failure event union $\mathcal B_r$.
  This necessity on the **whole regular space** is compatible
  with growing observers such as the
  [moving halo proposal](../mass_gap_u07_uniform_actual_halo_criterion_candidate_20261230/README.md).
  It gives no sufficient rate, no exclusion for a separately
  justified reducing source quotient, and no assertion about
  the gap of the reconstructed Hamiltonian.
