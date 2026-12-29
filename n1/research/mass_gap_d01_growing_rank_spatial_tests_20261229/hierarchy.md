# Simultaneous microscopic positions, including all partial diagonals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2, XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6ddcdc68e20c63e2008bd77066dd2c03883ca6ce).
[Separated measurements, proof commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229)
is the additional source input from [PR 1485](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1485).

## 1. A weighted trace estimate

Adopt the original hypotheses, one-division bracket, orders of
choice and notation of [Selection §1](selection.md) and
[Separated Probe §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229/separated_probe.md).
In particular $s,d,J,L$ and the preceding schedule are held
fixed. Use the actual $q=a/\beta_N$. Take $m$ ordered ordinary
labels, a fixed chirality for each, and sum over their
microscopic representative lines $e_1,\ldots,e_m$. Let
$y_i$ be their sites with periodic physical distance $d_{ij}$
and set
$$
  d'_{ij}=\min(1,\max(a,d_{ij})),\qquad
  d_1=1,\quad d_i=\min_{j<i} d'_{ij}\quad(i>1),\qquad
  \omega(\mathbf y)=\prod_{i=1}^m d_i .
$$
On a sublist use its inherited order and recompute the distances.
The empty product is one. The insertion order can be chosen for
the estimate independently of the original exterior order, since
permuting an antisymmetric list only changes a sign and complete
pairs commute.

Write $P_s$ for the nonnegative complete lines with **all**
subsets of complete output lines of the actual $B$ summed as
in [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md).
For $I=\varnothing$ or a single discrepancy coordinate $I=(f)$
of $F=B-T$, define
$$
   \mathcal P_{m,p}(I)=
      q^m\sum_{\mathbf e}\omega(\mathbf y)^p
                         P_s(I,e_1,\ldots,e_m).
$$
There are no distance exclusions. For every fixed $m$,
$$
 \begin{aligned}
  [\mathcal P_{m,2}(\varnothing)]&\le P_N,&
  [\mathcal P_{m,2}(f)]&\le P_N L^{-u/4},\\
  [\mathcal P_{m,p}(\varnothing)]&\le C_{m,p}\qquad(p>2).
                                                                    \tag{1}
 \end{aligned}
$$
The last bound is independent of the remaining depth $N$ on
this plateau. The lines may have either sign, coincide in site
and repeat their relative heights. Dependence on the fixed
trajectory prefix, $s$ and physical period is permitted.
This estimate treats raw complete pairs. It does not replace
the prescription for renormalized coincident physical fields.

## 2. Different widths in the marked recursion

The case $m=0$ is [Probe §§1–3](../overlap_adjoint_20261205/overlap_window_probe_dec28.md).
For $m=1$ the unmeasured bound with no loss is exactly
[Sharp §1](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md).
For all $m$ start with one nonnegative scalar profile $\phi_i$
per mark with supremum at most one and Lipschitz constant at
most $C_m/h_i$ for $a\le h_i\le1$. Require that marks $i,j$
have supports at physical distance at least
$c_m\max(h_i,h_j)$ whenever $\max(h_i,h_j)>a$. Two profiles
of width $a$ can overlap. There is no restriction from $f$.
Put $h_*=\min_i h_i$.

The two profile bounds, i.e. bounds for the brackets with
$q^m\prod_i\phi_i(y_i)$ summed over all coordinates, are
$$
 \begin{aligned}
  I=\varnothing:\quad & C(1+\log(1/h_*))^C\prod_i h_i^{-1},\\
  I=(f):\quad & P_N L^{-u/4}\prod_i h_i^{-1}.                     \tag{2}
 \end{aligned}
$$
Here is the refinement at the unmeasured end that keeps the
depth out of the first bound. Use the same one-mark linear
representatives and first raw step as Separated Probe §2.
The actual **constant** profile propagates from the bare
end to level $k$ with per-anchor cost
$$
 C(a/\beta_N)L^{N-k}\beta_N/\beta_k=C a_k/\beta_k\le C a_k
$$
by the signed running estimate of Probe §2 used in Sharp,
also before the final output. This uses the actual orientation
product including the unfinished interval. The error from
the parent value of $\phi_i$ satisfies
$d_k\le C_A Ld_{k+1}+C a_k^2/h_i$ with $d_N=0$. The ratio
$C_A/L<1$ after normalization yields
$$
                       D_k(i)\le C A_k(i),\qquad
        A_k(i)=a_k(1+a_k/h_i).                                    \tag{3}
$$
As in [Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
and [Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md),
the nonlinear forcing polynomial is in the **current** support
and norm parameters $1+b_{k+1}+S_{x_{k+1}}$, bounded by
$C(1+k)^C$ at fixed plateau data. The linear constant is
fixed before $L,h_{\rm letter}$ and the delay. No such
polynomial is a repeated linear multiplier.

For a pure subset $A$ of at least two marks, divide the
one-step inequality of Separated Probe (3) by
$\prod_{i\in A} A_k(i)$. The linear ratio is bounded by
$C_A L^{1-|A|}<1$. The initial connected coefficient
is zero. Induction in subset size gives forcing bounded
by $C(1+k)^C$ since every ordinary label occurs once in
a partition. The sum over earlier steps has this same
form as a function of $k$ alone, using
$\sum_{j\ge0}\lambda^j(1+k+j)^c\le C_{\lambda,c}(1+k)^c$
for a fixed $\lambda<1$. Both the true increment and the
current scalar extraction before summing root volume
therefore cost at most $C(1+k)^C\prod_{i\in A}A_k(i)$.

Consider the scalar on its recorded support and let
$H=\max_{i\in A} h_i$. The charge excludes singletons.
If $H>a$, an argument at that width and any other in $A$
are separated by at least $c_m H$. The true parent sites
and the spare cover exponent in
[Local (2)](../overlap_adjoint_20261205/overlap_division_local_dec24.md)
give the absolute volume-summed cost at $k$
$$
 C(1+k)^C\, a_k^{2|A|-4}\!
       \left(\prod_{i\in A}h_i^{-1}\right)
       (1+H/a_k)^{|A|}\exp[-cH/(b_k a_k)] .                        \tag{4}
$$
Here we used $A_k(i)=a_k^2 h_i^{-1}(1+h_i/a_k)$ and paid
$a_k^{-4}$ only once. If $H=a$, use the same estimate with
a larger constant because $H/a_k\le1$ even at a coincidence.
This includes the first true scalar, wherever it is extracted.

The nonnegative power $2|A|-4$ in (4) is crucial. Since
$b_k\le C(1+k)^C$, absorbing the factor $(1+H/a_k)^{|A|}$
uses only half the exponential and a polynomial in $1+k$.
For $k$ up to a fixed sufficiently large multiple of
$1+\log(1/h_*)$, the sum has the first bound of (2) on $A$.
After this range $H/a_k\ge c L^{k/2}$ by the fixed mesh
formula, and the remaining series is bounded by a constant
times $\prod_{i\in A}h_i^{-1}$. Scalar products on disjoint
label sets and the surviving arrays on the fixed output thus
give the claimed unmeasured bound after complete-line evaluation.
The fixed unmarked comparison to the single divisor is that
of Probe §3. No estimate of $[1]$ is needed.

With $f$ present use exactly the two odd indices, signs and
joint step of Separated Probe §4. For a mixed occurrence with
ordinary roster $A$ use the divisor $\prod_{i\in A}A_k(i)$.
Its ratio from $k+1$ is at most $L^{-|A|}$, including the empty
roster, and the factors still multiply exactly on every
partition. Thus all three intervals of that proof keep their
ratios and the final gain. Pure extracted factors cost at
most the first expression of (2) on their labels, with
$\log(1/h_*)\le\log(1/a)\le P_N$. This proves the second
bound. In particular raw products with coincident labels
of the smallest width use no strengthened integer-charge
hypothesis.

## 3. Removing the profile restriction at unequal widths

Assume $m\ge2$. For each site tuple set
$\ell_i=\min_{j\ne i}d'_{ij}$ and choose $h_i$ as the largest
element of $\{a,2a,4a,\ldots\}\cap[a,1]$ at most $\ell_i$.
Then $h_i\le\ell_i<2h_i$. Fix this **vector** of bins for
the moment. An eligible tuple satisfies
$d_{ij}\ge\max(h_i,h_j)$ whenever the latter exceeds $a$.

For each label tile the physical torus independently by cubes
with side between $c_d h_i$ and $h_i/50$ and diameter at most
$h_i/10$, choosing equal cells with an integer count in each
axis. The constant $c_d>0$ can be fixed at this period. Give
each cell a smooth cutoff supported inside and equal to one
on the central half in each direction. Translate the grid
uniformly by one cell. Independently give every cell of every
grid a fair active bit. Order the labels by decreasing width,
breaking ties by label. Suppress a cell of grid $i$ if it is
within $h_j/5$ of any initially active earlier grid-$j$ cell
with $h_j>a$. A profile is the sum of the unsuppressed active
cutoffs on its grid. Its Lipschitz cost is $O(1/h_i)$ and the
required pair separations hold by construction.

For an eligible tuple require the specified site of each grid
to be in its central part. This has probability at least a
fixed positive number. Conditional on the translations, its
designated cells need to be active. None of those designated
cells is a forbidden earlier neighbor of another, because
subtracting both diameters from the stated site distance leaves
at least $4h_j/5$ when $j$ is earlier and $h_j>a$. For each
$i$ and earlier $j$ only a bounded number of grid-$j$ cells
can approach the chosen grid-$i$ cell within $h_j/5$, since
$h_i\le h_j$. Require all these other cells to be inactive.
This uses at most $C_d m^2$ conditions on independent bits.
The expected profile product on every eligible tuple is bounded
below by a constant depending only on $m,d$. This proof also
allows **identical sites** when their two widths equal $a$.
Integrate the nonnegative tested coefficient over the
numerical grids and bits. Equation (2) bounds the full sum
on this bin with no count of spatial cells.

## 4. Why the product uses earlier neighbors only

For the clipped distances above one has
$$
               \omega^2\le 2^{m(m-1)/2}\prod_i \ell_i .           \tag{5}
$$
For a one-site prefix use nearest-other distance one.
Append a site at nearest earlier distance $r$. Its own
nearest-other factor is $r$. Among the previous sites at
most one can have its nearest-other distance reduced by
a factor greater than two. Otherwise two old sites would
have distance strictly smaller than the larger of their
two previous nearest distances, by the triangle inequality.
The clipped distances satisfy that inequality, also for
identical sites. For the possible exceptional site the ratio
of new to old nearest distance is at least $r$ since the
old distance is at most one. Every other ratio is at least
$1/2$. Thus the product on the right before its numerical
constant gains at least $r^2 2^{-(m-1)}$ at step $m$, proving
(5) by induction.

On the bin of §3, $\omega^2\le C_m\prod_i h_i$.
Multiplying (2) by this upper bound cancels the entire
product of width losses. There are $O((1+N)^m)$ bin vectors,
which gives both endpoint estimates in (1). For $p>2$ the
additional factor is bounded by
$C_{m,p}(\prod_i h_i)^{(p-2)/2}$. Sum each width on its
geometric scale from the largest downward. The logarithm of
the inverse minimum width is bounded by a constant times
one plus the sum of the indices from that end. Exponential
decay in the latter sum absorbs its fixed polynomial, uniformly
in the number of scales. This proves the last claim of (1).

## 5. Full coefficient tensors

Define on each draw
$$
 \Phi_{m,p}(I)^2=q^m\sum_{\text{all complex coordinates }j_1,\ldots,j_m}
    \omega^p\|\mathcal W_s(I,e_{j_1},\ldots,e_{j_m})\|^2 .
$$
The chirality of each position is as specified. In particular
different positions have independent coordinate sums. Then
$$
 \begin{aligned}
 [\Phi_{m,2}(f)]&\le P_N L^{-u/8},&
 [\Phi_{m,2}(\varnothing)]&\le P_N,\\
 [\Phi_{m,p}(\varnothing)]&\le C_{m,p}\qquad(p>2).                  \tag{6}
 \end{aligned}
$$
Apply Retained (1) to the external list with one representative
per line, summing its two partner choices. With $f$ held keep
both choices for it on the upper side of the inequality.
Each term on that side assigns every ordinary label to just
one of two factors, and the $f$ line, if present, to just
one. For an ordinary partition $A,B$ we have
$\omega(\mathbf y)\le\omega(\mathbf y_A)\omega(\mathbf y_B)$
because dropping earlier points only increases the remaining
distances. The coordinate sums on a term thus factor into
two $\mathcal P$ sums **on the same draw**, including coincident
labels. Take a square root, sum the finitely many assignments
and apply Cauchy–Schwarz in the bracket with (1). This proves
(6) on every rank and retains all the output coefficients.
When more than one chirality roster is possible, sum over its
fixed finite choices.

The preceding bounds alone allow a polynomial loss at exponent
two. [The endpoint calculation](endpoint.md) removes this loss
and gains a power of a logarithm, by keeping the running factor
and summing over mutual nearest pairs. The estimates feed into
[the word argument](words.md).

Signed by OpenAI Codex GPT-6 under Li Botao.
