# How much can a reducing source quotient discard?

[Transfer (7)](transfer.md) concerns the entire regular band.
There is a version for approximations of the kernel on **all fixed
probe lists on the same sequence**. It applies, in particular, to
the reducing weak-source prescription with a growing catalog below.
One arbitrary roster-dependent quotient is a different quantifier.

## 1. A necessary rank for approximate readings

Use exactly $d,s,\epsilon$ and $E$ of Transfer. Let $B_N$ be
a measurable matrix on the original fine space, chosen on each
draw. Its rule must give the **same** matrix when testing different
interior windows $q$. It need not be a projection. Suppose that
for each sufficiently large fixed interior $q$ the rows of
[Moments](moments.md) at $t=q+2K_q$ satisfy
$$
 \int\sum_{i,j}
     |(1-m) f_i (E-B_N) K C^{-1}g_j^T|\,d\nu_{m,s} \ \longrightarrow\ 0 .
                                                                    \tag{1}
$$
The condition concerns the original microscopic response. We have
not replaced it by the Schur inverse. Then for every fixed $r$,
$$
             \nu_{m,s}\{\operatorname{rank}B_N\le r\}\to0 .         \tag{2}
$$

Indeed replace just $E$ by $B_N$ in the approximant $W$ of
Transfer (2). The new rank allowance is $2h+\operatorname{rank}B_N$.
The extra residual is exactly the matrix of (1) multiplied by
$P,Q^T$ on the two sides. The sum of its column norms is at most
$k^2$ times the entrywise sum in (1), by the entry bounds on
$P,Q$. Each $\lambda_A$ is dominated by $\nu_{m,s}$. At fixed
$q$ this costs $o(1)$ for every subset. Use the same two moments,
then the same order of limits as in Transfer §2. This proves (2).
The argument does not require commutation, knowledge of masks on
one isolated line in a higher word, or an expectation over any
fresh history. It also applies with $B_NK$ replaced throughout
by a single arbitrary response matrix $L_N$ and with the rank
of $L_N$ in (2).

For a test-dependent matrix $B_{N,q}$ satisfying (1) only at its
own $q$, the proof up to the last limit gives instead
$$
 \limsup_N\nu_{m,s}\{\operatorname{rank}B_{N,q}\le r\}
      \le C_{s,d}(r+1) B_q V_t/k^2.                                 \tag{3}
$$
Here the fixed number of source rows has been absorbed into the
constant, and $B_q$ on the right is the scalar cost in Moments.
Thus one can force arbitrarily small bad mass by a single fixed
finite roster chosen for a prescribed accuracy and cap. This
bound alone does not let $q$ tend to infinity with a different
matrix on the left.

## 2. One original active catalog for the cutoff

Use [the U07 positive-sea projection](../mass_gap_u1_post_map140_actual_sources_20261229/notes/U07-positive-sea-actual-uncut-observer-source-criterion-dec30.md).
At each terminal plateau take *all* coordinate rows of the actual
$B_{b,N}$ at the same frozen stop $b$ used in Transfer. One may
append any of the first finite catalog of physical rows with the
counting caps of that note. Keep the full stack fixed throughout
this plateau. Write it as $\sqrt a\,O$. Its output dimension is
fixed on the plateau and $\|O\|\le P_N$ with the original polynomial
and fixed-plateau constants. Such catalogs may increase from
plateau to plateau. They are chosen before testing any particular
window. There is no bound on their dimensions independent of
the plateau.

On each full native height $c$ use the pinched Gram $G_c$ of that
note and the strict cut
$P_c=\mathbf 1_{\{G_c>\eta_0\operatorname{tr}G_c\}}$ inside $E_c$,
$\eta_0=\exp(-u)$, with $u$ the terminal delay parameter of Start.
Let $R_{\rm act}=\sum_c P_c$ and $B_N=E R_{\rm act}$.
This rule is intrinsic and Borel. It reduces the native Dirac,
charge and chiral matrices in the sense of that note. The weak
complement $R_c=E_c-P_c$ satisfies
$$
 \sum_c\|O R_c\|_{\rm HS}^2
 \le \dim(\operatorname{out}O)\,\eta_0\sum_c\operatorname{tr}G_c
 =8\dim(\operatorname{out}O)\,\eta_0\|O\|_{\rm HS}^2 .               \tag{4}
$$
Indeed $R_c O^\dagger O R_c$ is dominated on its support by
$\eta_0\operatorname{tr}G_c$ times the identity and has rank at
most the output dimension. This argument uses the rank of the
compression, never a bound on the multiplicity of $c$.

Each fixed $f_i,g_j$ has the form $\sqrt a\,l O$ with bounded
coefficient at a fixed plateau once $b\ge t$. Use the original
prefix $B_{t,b}$ and the test coefficients. Since $K$ respects
the complementary height projections and $\|K\|\le1/(a\rho)$,
both endpoint factors in (4) apply. The entrywise sum in (1)
is at most $P_N e^{-u}/\rho$ pointwise. This includes constants
of the fixed test, stop and catalog. It is rapid by
[Start (2)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
Integrate against (1) of Conditioning and include these finitely
many constants at each onset. The same catalog sequence serves
each fixed test eventually. Hence (2) gives
$$
         \nu_{m,s}\{\operatorname{rank}(E R_{\rm act})\le r\}\to0 .
                                                                    \tag{5}
$$
A countable catalog of fixed physical observations is allowed by
the same finite-prefix order. For arbitrary real $\epsilon$ use
inclusion as in Transfer, since $R_{\rm act}$ here is formed
before the band cut. On the reducing range, the missed directions
of Transfer §3 consequently still exist for every fixed-rank
observer, outside vanishing complete-source mass. With only a
single fixed $t$ in the catalog, (3) is the available conclusion.

This specifies one of the cases left distinct in
[ObserverRank](../overlap_adjoint_20261205/ObserverRank/README.md)
and in the [moving halo proposal](../mass_gap_u07_uniform_actual_halo_criterion_candidate_20261230/README.md).
There is no conflict with a growing-rank measurement. Nor does
(5) rule out an independently chosen quotient for a single
fixed small source that need not preserve all these probes.
An equivalence only of signed expectations, or a fit to several
entries with matrices allowed to vary between entries, does
not give (1).
