# Complete fixed-degree mass responses in the actual first compact law

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating `/root` agent.
Task: the B08 continuation of Issue104, within Issue149's bounded
`n1/research/cliff40_20261126/15/` contribution. Internal mathematical
review is recorded separately.

## 1. Exact input and statement

Use the complete forest-block law and original sources in
[the complete compact quartic theorem][quartic], equations (1)--(3),
at the immutable PR53 input
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`. Its hypotheses are the
positive coupling/curvature rectangle of [the actual-law proof][law],
the original thermal sign and `|m| <= 1/2592`. The first coarse
connection can have arbitrary holonomies within that intrinsic
curvature rectangle. The full compact complement is included.

This is the existing forest average, which is constant in the
integrated forest coordinates. It is not the variable centered
shortest-path average of the preceding PR166 packet. No comparison
between the two conditional laws is assumed.

Keep the original complete quadratic expression

\[
q_2=-\frac12\chi^TC D_{\rm out}\chi
 +\sqrt3\,\eta^TFGQ^\dagger\chi
 -\frac12\eta^TFGC^{-1}F^T\eta,
\quad G=(D_W(m)+Q^\dagger Q)^{-1},
\quad D_{\rm out}=3I-3QGQ^\dagger.                    \tag{1}
\]

The expectation is in exactly `mu_av` times the independent original
forest Haar orbit measures. The factor `3^(-6 V_c)` remains in the
unnormalized density. Its cancellation in the body-normalized
expression is the existing source identity, not a change of physical
partition normalization.

The existing connected atom representation is `q_2 = sum_Y q_Y`.
The supports `Y` contain every original marked endpoint and every
compact variable of the atom, and are connected in the fine lattice.
At fixed retained and original-source radii `h,r_eta`, it obeys

\[
\sup_x\sum_{Y\ni x}e^{a|Y|}\|q_Y\|_{h,r_\eta}\le J_2.       \tag{2}
\]

The constants `a,J_2,b_N,R_N,kappa` and the expanded gauge/orbit
support `X_Y` are those of the source theorem. In particular

\[
|X_Y|\le5b_N|Y|,
\qquad
\sup_i\sum_{Y:i\in X_Y} e^{a|Y|}\|q_Y\|_{h,r_\eta}
\le b_NJ_2.                                               \tag{3}
\]

The combined gauge/orbit site sum already used there is

\[
T_u=5\left(\frac{1+e^{-u}}{1-e^{-u}}\right)^4,
\qquad u>0.                                               \tag{4}
\]

For an integer `n >= 2`, the connected coefficient, denoted by
`Cum`, means the coefficient multilinear in all `n` parameters of
the logarithm of their joint exponential expectation. Equivalently,
if `pi` runs through the set partitions of `{1,...,n}`,

\[
\operatorname{Cum}(q_{Y_1},\ldots,q_{Y_n})
=\sum_\pi(-1)^{|\pi|-1}(|\pi|-1)!
 \prod_{B\in\pi}\mathbb E\prod_{j\in B}q_{Y_j}.             \tag{5}
\]

All the atoms in (5) are even exterior polynomials. Their products
therefore commute, including when original generator labels overlap.
The coefficient norm is submultiplicative. No fermion or source
generator is removed.

**Result.** At every fixed `n >= 2`, for
`0 < nu < min{a,kappa/(n-1)}`, the complete degree `2n` obeys

\[
\begin{aligned}
&\big\|[-\log\mathbb E e^{q_2}]_{2n}\big\|_{
 \nu,\mathrm{root};h,r_\eta}\\
&\le \frac{50}{3}b_N^2(n+1)n^{n+1}
 \left(\sum_{\pi\text{ partition of }\{1,\ldots,n-1\}}
                 (|\pi|-1)!\right)
 \frac{J_2^n}{(a-\nu)^{n+1}}\\
&\hspace{10mm}\times
 \left[5b_N^2 T_{\kappa/(n-1)-\nu}
                 e^{2\nu(R_N+2)}\right]^{n-1}.             \tag{6}
\end{aligned}
\]

The rooted norm is exactly the source theorem's norm: every
canonically ordered exterior monomial is counted with all its
positive radii and its actual marked endpoints. The spatial
length is the minimum number of fine lattice edges in a connected
tree containing those endpoints; intermediate lattice vertices
are allowed.
The constants in (6) do not depend on volume. They do depend on
degree. This result estimates all degrees by a single formula; it
does not discard the degrees other than the one being estimated.

The accompanying mass-atom theorem supplies a complete connected
atom expansion of `partial_m q_2` and the scalar mass-score atoms
`s_Y`, with rooted
bounds `J_{partial_m q_2}` and `J_s`, respectively. The score is

\[
\sum_Ys_Y=\partial_m\log\mathcal W_f=\frac12\operatorname{Tr}G.
                                                               \tag{7}
\]

For `0 < nu < min{a,kappa/n}`, the full mass derivative satisfies

\[
\begin{aligned}
&\big\|\partial_m[-\log\mathbb E_m e^{q_2}]_{2n}\big\|_{
 \nu,\mathrm{root};h,r_\eta}\\
&\le\frac{50}{3}b_N^2(n+1)n^{n+2}
 \left(\sum_{\pi\text{ partition of }\{1,\ldots,n-1\}}
                 (|\pi|-1)!\right)
 \frac{J_2^{n-1}J_{\partial_m q_2}}{(a-\nu)^{n+1}}
 \left[5b_N^2T_{\kappa/(n-1)-\nu}e^{2\nu(R_N+2)}\right]^{n-1}\\
&\quad+\frac{50}{3}b_N^2(n+2)(n+1)^{n+3}
 \left(\sum_{\pi\text{ partition of }\{1,\ldots,n\}}
                 (|\pi|-1)!\right)
 \frac{J_2^nJ_s}{(a-\nu)^{n+2}}
 \left[5b_N^2T_{\kappa/n-\nu}e^{2\nu(R_N+2)}\right]^n.
                                                               \tag{8}
\end{aligned}
\]

The sharper fourth-degree theorem in this packet is preferable
when only `n=2` is needed. Equation (8) establishes a complete
fixed-degree hierarchy, rather than only its fourth-degree member.

## 2. All cuts of the connected coefficient

The actual replica theorem and its original-source extension give,
for any two complete bounded even local observables with supports
`X` and `X'`,

\[
\|\operatorname{Cov}(f,h)\|
\le\frac83\|f\|\|h\|
 \sum_{i\in X,j\in X'}e^{-\kappa\operatorname{dist}(i,j)}.
                                                               \tag{9}
\]

This follows from the actual open-component probability bound
`4 exp(-kappa dist)/3` and the half-oscillation covariance formula.
The same proof applies to products of any number of even atoms:
their supports are the unions, and their norm is at most the
product of the atom norms. It also applies coefficient by
coefficient before taking the complete exterior norm.

Fix any nonempty split `I,J` of the atom labels. Replace, in (5),
each moment of a block `B` by

\[
 \left(\mathbb E\prod_{j\in B\cap I}q_{Y_j}\right)
 \left(\mathbb E\prod_{j\in B\cap J}q_{Y_j}\right).           \tag{10}
\]

These are exactly the moments for independent copies of the two
groups. The complete connected coefficient for (10) is zero:
the joint moment generating function factors into the two group
functions, and its formal logarithm is their sum. This argument
still holds when the atoms share exterior generator labels.

Subtract (10) from (5). Telescope the product over blocks in each
partition. Each changed block contributes its covariance across
the cut; all other moment factors have norm at most the product
of their atom norms. Apply (9) to each such block. A given pair
`r in I,s in J` is in one common block in exactly the partitions
obtained by merging those two labels before partitioning. Thus

\[
\begin{aligned}
&\|\operatorname{Cum}(q_{Y_1},\ldots,q_{Y_n})\|\\
&\le\frac83
 \left(\sum_{\pi\text{ partition of }\{1,\ldots,n-1\}}
                      (|\pi|-1)!\right)
 \prod_{j=1}^n\|q_{Y_j}\|\\
&\hspace{8mm}\times
 \sum_{r\in I,s\in J}\sum_{i\in X_{Y_r},j\in X_{Y_s}}
                    e^{-\kappa\operatorname{dist}(i,j)}.
                                                               \tag{11}
\end{aligned}
\]

Repeated atom labels are allowed. They are occurrences in the
partition calculation, not a request for distinct supports.
No source coincidence or repeated polymer is suppressed.

## 3. The longest-edge cut and its exact decay loss

Form the complete graph of the `n` support occurrences, with
edge length `dist(X_{Y_r},X_{Y_s})`. This need not be a metric
on supports; nonnegative edge lengths suffice. Take a minimum
spanning tree and remove one of its longest edges.

Every edge crossing the resulting cut is at least as long as
the removed edge. Otherwise replacing it would reduce the tree
length. The longest edge is at least the total length divided
by `n-1`. Applying that cut in (11), and using
`AB <= (A+B)^2/4`, gives

\[
\begin{aligned}
&\|\operatorname{Cum}(q_{Y_1},\ldots,q_{Y_n})\|\\
&\le\frac23
 \left(\sum_{\pi\text{ partition of }\{1,\ldots,n-1\}}
                     (|\pi|-1)!\right)
 \left(\sum_{j=1}^n|X_{Y_j}|\right)^2
 \prod_{j=1}^n\|q_{Y_j}\|\\
&\quad\times\exp\left[-\frac\kappa{n-1}
  \min_T\sum_{\{r,s\}\in T}
        \operatorname{dist}(X_{Y_r},X_{Y_s})\right].         \tag{12}
\end{aligned}
\]

The minimum is over the labeled spanning trees on all `n`
occurrences. When some supports intersect their distance is
zero, and the same proof holds without a separation assumption.

The exponential of a negative minimum is the largest of the
corresponding tree exponentials, so it is bounded by their
sum. This is an upper bound, not an equality to a new
interaction expansion.

## 4. Complete rooted summation

For any such tree, join each connecting edge to its fine
support within distance `R_N+2`. The connected supports
themselves can be spanned using at most `sum_j |Y_j|` edges.
The marked-endpoint tree length is therefore at most

\[
 \sum_j|Y_j|+2(R_N+2)(n-1)
   +\sum_{\{r,s\}\in T}\operatorname{dist}(X_{Y_r},X_{Y_s}).
                                                               \tag{13}
\]

After insertion of the weight `exp(nu ell)`, each connector
has remaining decay `kappa/(n-1)-nu`. For a connector, its
closest-support kernel is bounded by the sum over all pairs
of sites on the two supports. Orient the labeled tree from
an atom containing the specified marked root, and sum leaves
inward. One edge pays

\[
          (5b_N)(b_N T_{\kappa/(n-1)-\nu}),                 \tag{14}
\]

together with one factor of the parent support size. The
first factor counts its possible outgoing combined sites;
the second uses the child's preimage-root bound in (3) and
the combined site sum (4).

There are at most `n` choices of the root atom and exactly
`n^(n-2)` labeled trees. The prefactor in (12) has

\[
\left(\sum_j|X_{Y_j}|\right)^2
\le25b_N^2 n\sum_{j=1}^n|Y_j|^2.                            \tag{15}
\]

In a fixed tree, the total support-size power from outgoing
edges is `n-1`; (15) adds two powers at one of `n` possible
vertices. For nonnegative integers with total `n+1`,

\[
\prod_j k_j!\le(n+1)!,\qquad
 |Y|^{k_j}e^{\nu|Y|}
 \le \frac{k_j!}{(a-\nu)^{k_j}}e^{a|Y|}.                    \tag{16}
\]

The second inequality follows by keeping the `k_j` term of
the positive exponential series; it includes `k_j=0`.
Apply (2) or (3) at each rooted atom. Multiplying
`(2/3)*25b_N^2`, the three factors `n` (root choice, (15),
location of the two extra powers), `n^(n-2)`, `(n+1)!`, and
the `n-1` factors (14), then dividing by the exact `n!`
of the exponential logarithm, proves (6).

All coefficient sums and all lattice positions have been
paid. Infinite atom sums are justified by the absolute
rooted majorants above. Periodic sums are bounded by the
cover sums (4), so the estimate is independent of volume.

## 5. Full normalized mass response

The complete normalized cumulant differentiation identity is
already established in [the existing mass-response paper][massresponse]
and [the complete physical mass-mark paper][massmarks]. The new
result here is its actual spatial payment in (8). The algebra
is recalled to identify every insertion being bounded.

At every finite volume the entire exterior generating
function has body one. Its formal logarithm and mass
derivatives are therefore algebraically defined. The
actual scalar law has score (7), including its normalization.
Differentiation of a connected coefficient gives exactly

\[
\begin{aligned}
\partial_m\operatorname{Cum}_m(q_2,\ldots,q_2)
={}&n\operatorname{Cum}_m(\partial_m q_2,q_2,\ldots,q_2)\\
&+\operatorname{Cum}_m(q_2,\ldots,q_2,\tfrac12\operatorname{Tr}G).
                                                               \tag{17}
\end{aligned}
\]

For example, this follows by differentiating the logarithm
of the joint generating function; subtraction of the scalar
normalizer is exactly the connected score insertion. The
score is a trace over the original entire fine spin/color
space. It is decomposed into its local atoms before summing,
so no factor of the total volume is charged.

Equation (17) is first an identity of complete polynomials.
Expand each complete insertion afterward into its supplied
connected atoms. The expansion of `partial_m q_2` may regroup
the inverse products; it need not be the termwise derivative
of a previously chosen atom labeling.

The counting proof of (6) also applies with one atom family
replaced by another, using the product of the corresponding
rooted bounds. For the first line of (17) there are `n`
choices of the differentiated atom. The second line has
`n+1` atoms but retains the original factor `1/n!`; its
bound is therefore `n+1` times the normalized `n+1`-atom
bound. Rooting at an actual source endpoint gives at most
`n` choices; allowing `n+1` is an upper bound. These
facts give exactly (8).

This derivation differentiates at fixed physical compact
links and original source coordinates. The mass-dependent
stationary point and finite whitening matrix in the proof
of the covariance estimate are only coordinates used to
bound an observable at the chosen mass. No derivative of
that coordinate representation has been silently dropped.

## 6. What this settles and what B08 still needs

Equations (6) and (8) give actual volume-independent
fixed-degree connected source and mass-response bounds on
the existing first-block domain. The proof uses the full
compact law, all original sources, its local Haar contacts
and its complete scalar score. It does not assume the
missing higher cumulant estimate as a hypothesis.

The proof gives spatial rates `kappa/(n-1)` and `kappa/n`.
Consequently there is **no positive spatial exponent
admitted by these bounds for every degree simultaneously**:

\[
 \bigcap_{n\ge2}(0,\kappa/n)=\varnothing.                    \tag{18}
\]

This is a limitation of the displayed majorants. It is not
a theorem that the actual measure lacks a stronger bound.
The partition factors and the spatial sums in (6)--(8)
also have not been summed at a fixed positive source
radius. Finite exterior nilpotence at each volume does not
make that uniform summation follow.

A fixed-rate all-order theorem needs an additional actual
connected structure. For context, Bertini--Cirillo--Olivieri
[prove tree decay][bco] from a specified local expansion of
the logarithms of partition functions, with consistent
boundary dependence and uniform decay. That hypothesis is
stronger than the single-law pair estimate used here; their
finite-range spin theorem is not asserted to apply directly
to this compact Majorana law.

For the proposed blocking argument, after such a supplier,
B08 still needs the prescribed
fixed-output-coupling trajectory, the original Ward endpoint
and slope bounds, the joint opposite-compensation estimate,
and the required physical-source/locality domain along that
trajectory. A different direct proof of B08 need not establish
this particular all-degree norm. Here even a fixed original-source
degree in the physical Ward functional receives contributions from
the higher retained degrees after their full integration; the
positive body normalization used above does not control that
signed physical normalization. This packet changes no criterion
or score.

## 7. Verification scope

The accompanying exact program checks the partition
multiplicities, the independent-cut cancellations, the
mass-score differentiation identity in a complete finite
auxiliary law, the longest-edge cut on finite metric
fixtures, and the rational counting constants. The
auxiliary law is not a Wilson lattice. These finite checks
do not prove volume uniformity; Sections 2--5 supply that
analytic argument at fixed degree. No Lean verification
is claimed.

[quartic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/quartic/complete_compact_quartic.md
[law]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md
[replica]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md
[massresponse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage45_20261124/mass/complete_mass_response.md
[massmarks]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage41_ward_20261124/mass_marks/complete_mass_mark_bounds.md
[bco]: https://arxiv.org/abs/1110.6034
